module

public import CoreLean.RetainedVectorCommutatorDivergence
public import CoreLean.RetainedVectorCommutatorConstraint

@[expose] public section

/-! Finite-sum bounds for the divergence remainder on its physical stencil. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds
  WalkCommutators SmallFieldDecay
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)
local notation "Rphys" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

omit [NeZero N] in
private theorem retained_vector_remainder_sum (μ : Fin 4) (B C E : Fin 4 → Mat)
    {K : ℝ} (hB : ∀ ν, ‖B ν‖ ≤ K) (hC : ∀ ν, ‖C ν‖ ≤ K) (hE : ∀ ν, ‖E ν‖ ≤ K) :
    ‖(∑ ν, if ν ≠ μ then B ν - C ν else 0) + ∑ ν, E ν‖ ≤ 10 * K := by
  classical
  refine (norm_add_le _ _).trans ?_
  have h₁ : ‖∑ ν, if ν ≠ μ then B ν - C ν else 0‖ ≤ 6 * K := by
    rw [← Finset.sum_filter]
    refine (norm_sum_le _ _).trans ?_
    have hCard : (Finset.univ.filter fun ν : Fin 4 => ν ≠ μ).card = 3 := by
      rw [Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _)]
      rfl
    calc
      _ ≤ ∑ _ν ∈ Finset.univ.filter (fun ν : Fin 4 => ν ≠ μ), (2 * K) :=
        Finset.sum_le_sum fun ν _ => (norm_sub_le _ _).trans (by linarith [hB ν, hC ν])
      _ = _ := by rw [Finset.sum_const, hCard, nsmul_eq_mul]; push_cast; ring
  have h₂ : ‖∑ ν, E ν‖ ≤ 4 * K := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ν : Fin 4, K := Finset.sum_le_sum fun ν _ => hE ν
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  linarith only [h₁, h₂]

omit [NeZero N] in
private theorem retained_vector_unrestricted_source_bound
    (U : Config N (SequenceAverages.N0 S)) (h : Fine → ℝ) (A : Forms)
    {m M : ℝ} (hm : 0 ≤ m) (hM : 0 ≤ M) (hVal : ∀ ν z, ‖A ν z‖ ≤ M)
    (hFirst : ∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ m)
    (hLink : ∀ b κ z (Z : Mat), ‖Ad (U.val ⟨z, κ, b⟩) Z‖ ≤ 2 * ‖Z‖)
    (μ : Fin 4) (i : Fin 20) (z : Fine) :
    ‖retainedVectorDivergenceRawSource U h μ i A z‖ ≤ 2 * m * M := by
  have h := retained_vector_divergence_source_bound Set.univ U h hm hFirst
    (fun b κ z _ _ => hLink b κ z) A μ i z
  simp only [retainedVectorDivergenceSource, LinearMap.comp_apply, piD_apply, Set.mem_univ, ite_true] at h
  have hNorm : retainedVectorRegionNorm A (retainedVectorNeighbours z) ≤ M := by
    apply Real.sSup_le _ hM
    rintro _ ⟨ν, y, _, rfl⟩
    exact hVal ν y
  exact h.trans (mul_le_mul_of_nonneg_left hNorm (by positivity))

set_option maxHeartbeats 2200000 in
-- The source truncation is justified on the actual stencil before using the row bounds.
/-- Assemble the quantitative divergence clause from the ten product
and curvature estimates at the retained field. -/
theorem retained_vector_commutator_divergence_of_inputs {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) {Ch CΔ C_Q : ℝ}
    (hCh : 0 ≤ Ch) (hCΔ : 0 ≤ CΔ) (hC_Q : 16 ≤ C_Q) :
    let h := hWDir S hM hR hD q
    let D := S.ef ⁻¹' ΩD
    let m := Ch / sM S q.1
    let hf := fun z => (h z : ℂ)
    WideDom S D →
    (∀ b κ z, ‖walkCubeCutoffDifference b κ h z‖ ≤ m) →
    (∀ b κ z (Z : Mat), ‖Ad (U.val ⟨z, κ, b⟩) Z‖ ≤ 2 * ‖Z‖) →
    (∀ x z, |h x - h z| ≤ a0 S * m * (Blocks.dinf x z : ℝ)) →
    (∀ (v : Forms) (w : ℕ × Fine × Fin 4), w ∈ QB S →
      ‖Qat S U v w‖ ≤ 2 * (((S.L : ℝ)^w.1)^4)⁻¹ *
        ∑ b ∈ Bq S w.1 w.2.1 w.2.2, ‖v b.2 b.1‖) →
    (∀ (v : Forms) {M : ℝ}, 0 ≤ M → (∀ ν z, ‖v ν z‖ ≤ M) →
      ∀ μ x, x ∈ bondsOf D μ → (∃ z ∈ retainedVectorStencil q.1 x, h z ≠ 0) →
      let an := sp S.L S.k (S.toDomSeq.sc x)
      ‖hf x • hessOp' (aC S) hG U v μ x - hessOp' (aC S) hG U (HL h v) μ x‖ ≤
        CΔ * S.L * m * an⁻¹ * M) →
    (∀ (v : Forms) {M : ℝ}, 0 ≤ M → (∀ ν z, ‖v ν z‖ ≤ M) →
      ∀ μ x, x ∈ bondsOf D μ → (∃ z ∈ retainedVectorStencil q.1 x, h z ≠ 0) →
      ∀ i k ν, let an := sp S.L S.k (S.toDomSeq.sc x)
      ‖restPart (aC S) (sFw U i) (sBw U k) hf (v ν) x‖ ≤ (4 + S.L) * m * an⁻¹ * M ∧
      ‖restPart (aC S) (sBw U k) (sFw U i) hf (v ν) x‖ ≤ (4 + S.L) * m * an⁻¹ * M) →
    RetainedVectorCommutatorDivergence hG D U q.1 h Ch CΔ C_Q := by
  classical
  intro h D m hf hWide hFirst hLink hLip hQ hCurv hRest
  let L : ℝ := S.L
  let C := retainedVectorCommutatorConstant S.L N CΔ C_Q
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hRMS : 2 * (S.L : ℝ) ≤ Rphys := by exact_mod_cast hRM
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg _
  have hCQ : 0 ≤ C_Q := by linarith
  have hC : 0 ≤ C := by dsimp only [C, retainedVectorCommutatorConstant]; positivity
  have hm : 0 ≤ m := div_nonneg hCh (sM_pos _).le
  refine ⟨retainedVectorDivergenceDirection, retainedVectorDivergenceSource D U h,
    retainedVectorDivergenceRemainder hG D U h, ?_⟩
  intro A _
  refine ⟨?_, ?_, ?_⟩
  · exact fun μ i z hz => retained_vector_divergence_source_supported D U h μ i A hz
  · exact fun μ i z => retained_vector_divergence_source_bound D U h hm hFirst
      (fun b κ z _ _ => hLink b κ z) A μ i z
  · intro μ x hx
    refine ⟨retained_vector_divergence_identity hG D U h A μ x, ?_⟩
    let X := retainedVectorStencil q.1 x
    let M := retainedVectorRegionNorm A X
    let an := sp S.L S.k (S.toDomSeq.sc x)
    have han : 0 < an := Lattices.sp_pos S.Lpos _
    have hM₀ : 0 ≤ M := retained_vector_region_norm_nonneg _ _
    have hR2 : 2 ≤ 2 * S.L * S.L ^ (q.1 : ℕ) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 S.Lpos) (Nat.one_le_pow _ _ S.Lpos)
    change ‖retainedVectorDivergenceRemainder hG D U h A μ x‖ ≤ C * m * an⁻¹ * M
    by_cases hActive : ∃ z ∈ X, h z ≠ 0
    · let V : Forms := fun ν z => if z ∈ X then A ν z else 0
      have hEq (ν : Fin 4) (z : Fine) (hz : z ∈ X) : A ν z = V ν z := by simp [V, hz]
      have hVal (ν : Fin 4) (z : Fine) : ‖V ν z‖ ≤ M := by
        by_cases hz : z ∈ X
        · simpa only [V, ite_eq_left hz] using retained_vector_region_value A X ν hz
        · simpa only [V, ite_eq_right hz, norm_zero] using hM₀
      have hK := retained_vector_commutator_stencil_congr hG hM hR hD hq hML hRMS hn U A V μ x hEq
      have hR := retained_vector_divergence_remainder_near_eq hG D U h A V μ x
        (fun ν z hz => hEq ν z (hz.trans hR2)) hK
      rw [hR, retained_vector_divergence_remainder_eq]
      dsimp only
      let B (ν : Fin 4) := restPart (aC S) (sBw U ν) (sFw U ν) hf (V μ) x
      let C' (ν : Fin 4) := restPart (aC S) (sBw U ν) (sFw U μ) hf (V ν) x
      let E (ν : Fin 4) := restPart (aC S) (sFw U μ) (sBw U ν) hf (V ν) x
      let H := fun i : Fin 20 =>
        let dir := retainedVectorDivergenceDirection μ i
        retainedCommutatorBoundary U D dir.1 dir.2 (retainedVectorDivergenceRawSource U h μ i V) x
      let R := (4 + L) * m * an⁻¹ * M
      have hRows (i k ν : Fin 4) := hRest V hM₀ hVal μ x hx hActive i k ν
      have hR₁ := retained_vector_remainder_sum (N := N) μ B C' E
        (fun ν => (hRows ν ν μ).2) (fun ν => (hRows μ ν ν).2) (fun ν => (hRows μ ν ν).1)
      have hR₂ := hCurv V hM₀ hVal μ x hx hActive
      have hR₃ := retained_vector_constraint_commutator_bound hRM U h V μ x hm hM₀ hC_Q hLip hQ hVal
      have hR₄ : ‖∑ i : Fin 20, H i‖ ≤ 80 * m * an⁻¹ * M := by
        refine (norm_sum_le _ _).trans ?_
        calc
          _ ≤ ∑ _i : Fin 20, 4 * m * an⁻¹ * M := by
            refine Finset.sum_le_sum fun i _ => ?_
            let dir := retainedVectorDivergenceDirection μ i
            let g := retainedVectorDivergenceRawSource U h μ i V
            exact retained_commutator_boundary_bound U hWide dir.1 dir.2 g hx.1 hm hM₀
              (retained_vector_unrestricted_source_bound U h V hm hM₀ hVal hFirst hLink μ i _)
              (hLink _ _ _ _)
          _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                      push_cast; ring
      have hParts : ‖((∑ ν : Fin 4, if ν ≠ μ then B ν - C' ν else 0) + ∑ ν, E ν) +
          (hf x • hessOp' (aC S) hG U V μ x - hessOp' (aC S) hG U (HL h V) μ x) +
          constraintCutoffComm U h V μ x + (∑ i : Fin 20, H i)‖ ≤
          10 * R + CΔ * L * m * an⁻¹ * M + 2^7 * N * C_Q * m * an⁻¹ * M +
            80 * m * an⁻¹ * M :=
        (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add ((norm_add_le _ _).trans (add_le_add hR₁ hR₂)) hR₃)) hR₄)
      refine hParts.trans ?_
      have hCoeff := VecCommutatorIII.Ccm_bound hL hCΔ hN hCQ
      have hCoeff' := mul_le_mul_of_nonneg_right hCoeff
        (mul_nonneg (mul_nonneg hm (inv_nonneg.mpr han.le)) hM₀)
      dsimp only [C, R, retainedVectorCommutatorConstant]
      change _ ≤ (2^9 * L^2 + L^2 * CΔ + 2^7 * N * L * C_Q) * m * an⁻¹ * M
      linarith only [hCoeff']
    · have hZero (z : Fine) (hz : z ∈ X) : h z = 0 := not_not.mp fun hh => hActive ⟨z, hz, hh⟩
      have hK := retained_vector_commutator_stencil_zero hG hM hR hD hq hML hRMS hn U A μ x hZero
      rw [retained_vector_divergence_remainder_cutoff_zero hG D U h A μ x
        (fun z hz => hZero z (hz.trans hR2)) hK, norm_zero]
      positivity

end

end CoreLean.WalkLocal
