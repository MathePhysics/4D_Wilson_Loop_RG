import CoreLean.LocalUnitsCommutatorLoc

/-! # `lem:local-units`(iii): `lem:vector-commutator`(i) at one bond, with the configuration near the bond

`retained_vector_commutator_pointwise_of_inputs` at a fixed bond `(x, μ)` of the Dirichlet domain, with the link bound at
the bonds based within `|·|_∞ ≤ 2` of `x` (`commDD_site_loc`) and the kernel bound of `Q` at the boxes through `(x, μ)`
(`retained_vector_constraint_commutator_bound_loc`) in place of the global ones; the proof is that of the global lemma. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SequenceAverages SequenceOperators PairConcrete SFBounds
  SmallFieldBlocks WalkCommutators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Rphys" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

omit [NeZero N] in
theorem region_derivative_value_loc (U : Config N (SequenceAverages.N0 S))
    (A : Forms) (X : Set Fine) (b : Bool) (κ ν : Fin 4) {z : Fine} (hz : z ∈ X) :
    ‖signedDiff b (aC S) U κ (A ν) z‖ ≤ retainedVectorRegionDerivativeNorm U A X := by
  apply le_csSup
  · apply (Set.finite_range
      (fun p : Bool × Fin 4 × Fin 4 × Fine =>
        ‖signedDiff p.1 (aC S) U p.2.1 (A p.2.2.1) p.2.2.2‖)).bddAbove.mono
    rintro _ ⟨b, κ, ν, z, _, rfl⟩
    exact ⟨(b, κ, ν, z), rfl⟩
  · exact ⟨b, κ, ν, z, hz, rfl⟩

omit [NeZero N] in
theorem active_site_scale_loc {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) {x z : Fine} (hz : z ∈ retainedVectorStencil q.1 x)
    (hh : hWDir S hM hR hD q z ≠ 0) :
    (q.1 : ℕ) ≤ S.toDomSeq.sc x + 1 := by
  let c := cubeC hM hR (q := q)
  have hη := a0_pos S
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hs := sM_pos (S := S) q.1
  have hSp : 0 ≤ sp S.L S.k q.1 := (Lattices.sp_pos S.Lpos _).le
  have hMLr : (12 : ℝ) * (S.L : ℝ)^2 ≤ (S.L : ℝ)^S.mM := by exact_mod_cast hML
  have hSz : 2 * S.L * sp S.L S.k q.1 ≤ sM S q.1 := by
    unfold sM
    push_cast
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg ((S.L : ℝ) - 1)]) hSp
  have hDist : dist (S.ef x) (S.ef z) ≤ 2 * S.L * sp S.L S.k q.1 := by
    rw [dist_comm, dist_eq_norm, norm_emb_sub S.Lpos (N0_eq S)]
    change Blocks.dinf z x ≤ 2 * S.L * S.L ^ (q.1 : ℕ) at hz
    have hZ : (Blocks.dinf z x : ℝ) ≤ 2 * S.L * (S.L : ℝ)^(q.1 : ℕ) := by exact_mod_cast hz
    exact (mul_le_mul_of_nonneg_right hZ hη.le).trans_eq (by rw [sp, mul_assoc])
  have hInside : dist (S.ef x) c ≤ 10 * sM S q.1 := by
    linarith only [hDist, hSz, hs, dist_triangle (S.ef x) (S.ef z) c,
      retained_vector_cutoff_active hD hh]
  exact sc_ge_of_near hM hR (inD_of_inDdir S hM hR hD hq) hInside

/-- **`lem:vector-commutator`(i) at the bond `(x, μ)` of the Dirichlet domain, with the configuration near the bond**:
`‖(K(h_□)A)(x, μ)‖ ≤ C_cm m_h(sup‖𝒟A‖ + a_j^{-1}sup‖A‖)` over the stencil of `x`, given the first differences of `h_□`,
its second differences at `x`, the links within `|·|_∞ ≤ 2` of `x`, the kernel bound of `Q` at the boxes through
`(x, μ)`, and the curvature commutator at `x`; the left side vanishes if `h_□` vanishes on the stencil. -/
theorem retained_vector_commutator_pointwise_loc {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (WalkBridge.toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
    (U : Config N (SequenceAverages.N0 S)) {Ch CΔ C_Q : ℝ}
    (hCh : 0 ≤ Ch) (hCΔ : 0 ≤ CΔ) (hC_Q : 16 ≤ C_Q) (μ : Fin 4) (x : Fine)
    (hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) μ)
    (hLip : ∀ x z, |hWDir S hM hR hD q x - hWDir S hM hR hD q z| ≤
      a0 S * (Ch / sM S q.1) * (Blocks.dinf x z : ℝ))
    (hSecond : (∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0) → ∀ (b₁ : Bool) κ₁ (b₂ : Bool) κ₂,
      |hWDir S hM hR hD q (x + sh b₁ κ₁ + sh b₂ κ₂) - hWDir S hM hR hD q (x + sh b₁ κ₁) -
          hWDir S hM hR hD q (x + sh b₂ κ₂) + hWDir S hM hR hD q x| ≤
        a0 S ^ 2 * (Ch / sM S q.1 / sM S q.1))
    (hLink : (∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0) →
      ∀ ν z (Z : Mat), Blocks.dinf z x ≤ 2 → ‖Ad (U ν z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U ν z)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hQ : (∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0) →
      ∀ (v : Forms) (w : ℕ × Fine × Fin 4), w ∈ QB S → (x, μ) ∈ Bq S w.1 w.2.1 w.2.2 →
      ‖Qat S U v w‖ ≤ 2 * (((S.L : ℝ)^w.1)^4)⁻¹ *
        ∑ b ∈ Bq S w.1 w.2.1 w.2.2, ‖v b.2 b.1‖)
    (hCurvature : ∀ (A : Forms) {M : ℝ}, 0 ≤ M → (∀ ν z, ‖A ν z‖ ≤ M) →
      (∃ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z ≠ 0) →
      ‖(hWDir S hM hR hD q x : ℂ) • hessOp' (aC S) hG U A μ x -
          hessOp' (aC S) hG U (HL (hWDir S hM hR hD q) A) μ x‖ ≤
        CΔ * (Ch / sM S q.1) * (sp S.L S.k q.1)⁻¹ * M)
    (A : Forms) :
    ‖retainedVectorCommutator hG U (hWDir S hM hR hD q) A μ x‖ ≤
        retainedVectorCommutatorConstant S.L N CΔ C_Q * (Ch / sM S q.1) *
          (retainedVectorRegionDerivativeNorm U A (retainedVectorStencil q.1 x) +
            (sp S.L S.k q.1)⁻¹ * retainedVectorRegionNorm A (retainedVectorStencil q.1 x)) ∧
      ((∀ z ∈ retainedVectorStencil q.1 x, hWDir S hM hR hD q z = 0) →
        retainedVectorCommutator hG U (hWDir S hM hR hD q) A μ x = 0) := by
  classical
  let h := hWDir S hM hR hD q
  let m := Ch / sM S q.1
  let a := a0 S
  let aj := sp S.L S.k q.1
  let X := retainedVectorStencil q.1 x
  let M := retainedVectorRegionNorm A X
  let M' := retainedVectorRegionDerivativeNorm U A X
  let m₂ := m / sM S q.1
  let C := retainedVectorCommutatorConstant S.L N CΔ C_Q
  have hRMS : 2 * (S.L : ℝ) ≤ Rphys := by exact_mod_cast hRM
  have hZero (hs : ∀ z ∈ X, h z = 0) : retainedVectorCommutator hG U h A μ x = 0 :=
    retained_vector_commutator_stencil_zero hG hM hR hD hq hML hRMS hn U A μ x hs
  refine ⟨?_, hZero⟩
  by_cases ha : ∃ z ∈ X, h z ≠ 0
  · let V : Forms := fun ν z => if z ∈ X then A ν z else 0
    have hVal : 0 ≤ M := retained_vector_region_norm_nonneg _ _
    have hm : 0 ≤ m := div_nonneg hCh (sM_pos _).le
    have ha₀ : 0 < a := a0_pos S
    have hs : 0 < sM S q.1 := sM_pos _
    have haj : 0 < aj := Lattices.sp_pos S.Lpos _
    have hm₂ : 0 ≤ m₂ := div_nonneg hm hs.le
    have hV (ν : Fin 4) (z : Fine) : ‖V ν z‖ ≤ M := by
      by_cases hz : z ∈ X
      · simpa only [V, ite_eq_left hz] using retained_vector_region_value A X ν hz
      · simpa only [V, ite_eq_right hz, norm_zero] using hVal
    have hVeq (ν : Fin 4) (z : Fine) (hz : z ∈ X) : A ν z = V ν z := by simp [V, hz]
    have hK := retained_vector_commutator_stencil_congr hG hM hR hD hq
      hML hRMS hn U A V μ x hVeq
    have hRad : 3 ≤ 2 * S.L * S.L ^ (q.1 : ℕ) := by
      have hL := S.three_le_L
      have hp := Nat.one_le_pow (q.1 : ℕ) S.L S.Lpos
      have he := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hL) hp
      omega
    have hVd (ν κ : Fin 4) (z : Fine) (hz : Blocks.dinf z x ≤ 2) :
        ‖Dfw (aC S) U κ (V ν) z‖ ≤ M' := by
      have hZ : z ∈ X := hz.trans ((by decide : 2 ≤ 3).trans hRad)
      have hx1 := dinf_add_unit_le S z x κ
      have hZ' : z + unit _ κ ∈ X := (show Blocks.dinf (z + unit _ κ) x ≤ 3 by omega).trans hRad
      have hB := region_derivative_value_loc U A X true κ ν hZ
      change ‖Dfw (aC S) U κ (A ν) z‖ ≤ M' at hB
      simpa only [Dfw, hVeq ν z hZ, hVeq ν _ hZ'] using hB
    have hFirst (b : Bool) (κ : Fin 4) (z : Fine) : |h (z + sh b κ) - h z| ≤ a * m := by
      have hd : (Blocks.dinf (z + sh b κ) z : ℝ) ≤ 1 := by
        exact_mod_cast dinf_shv_le S b κ z
      exact (hLip _ _).trans ((mul_le_mul_of_nonneg_left hd (mul_nonneg ha₀.le hm)).trans_eq (by ring))
    have hDD (b₁ : Bool) (κ₁ : Fin 4) (b₂ : Bool) (κ₂ ν : Fin 4) :
        ‖commDD (aC S) (sD b₁ U κ₁) (sD b₂ U κ₂) (fun z => (h z : ℂ)) (V ν) x‖ ≤
          8 * m * (2 * M') + m₂ * M :=
      (commDD_site_loc S U h (V ν) x b₁ κ₁ b₂ κ₂ ha₀ hm (hLink ha) hFirst
        (hSecond ha b₁ κ₁ b₂ κ₂) (hVd ν)).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hV ν x) hm₂))
    have hC := hCurvature V hVal hV ha
    have hQb := retained_vector_constraint_commutator_bound_loc hRM hn U h V μ x hm hVal hC_Q hLip (hQ ha) hV
    let O := SequenceAverages.constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U 1
    have hB := Kvec_bound (aC S) hG U O (fun z => (h z : ℂ)) V μ x
      (fun ν _ => ⟨hDD false ν true ν μ, hDD false ν true μ ν⟩) (fun ν => hDD true μ false ν ν)
      hC hQb
    change ‖retainedVectorCommutator hG U h V μ x‖ ≤ _ at hB
    obtain ⟨z, hz, hh⟩ := ha
    have hSc := active_site_scale_loc hD hq hML hz hh
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have hScl : aj ≤ (S.L : ℝ) * sp S.L S.k (S.toDomSeq.sc x) := by
      have hp := pow_le_pow_right₀ hL hSc
      rw [pow_succ'] at hp
      exact (mul_le_mul_of_nonneg_right hp ha₀.le).trans_eq (by rw [sp, mul_assoc])
    have hAi : (sp S.L S.k (S.toDomSeq.sc x))⁻¹ ≤ (S.L : ℝ) * aj⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (Lattices.sp_pos S.Lpos _) haj, one_mul]
      exact hScl
    have hsaj : aj ≤ sM S q.1 := by
      apply le_mul_of_one_le_left haj.le
      exact_mod_cast Nat.one_le_pow S.mM S.L S.Lpos
    have hm₂' : m₂ ≤ m * aj⁻¹ := by
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left hm haj hsaj
    have hM' : 0 ≤ M' := by
      have hp := region_derivative_value_loc U A X true 0 0
        (z := x) (by change Blocks.dinf x x ≤ _; rw [dinf_self'']; omega)
      exact (norm_nonneg _).trans hp
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hCQ₀ : 0 ≤ C_Q := by linarith
    have hC₁ : 160 ≤ C := by
      dsimp only [C, retainedVectorCommutatorConstant]
      have hL₂ : 1 ≤ (S.L : ℝ)^2 := one_le_pow₀ hL
      have hB : 0 ≤ 2^7 * (N : ℝ) * S.L * C_Q := by positivity
      nlinarith only [hL₂, mul_nonneg (sq_nonneg (S.L : ℝ)) hCΔ, hB]
    have hC₂ : 10 + CΔ + 2^7 * (N : ℝ) * S.L * C_Q ≤ C := by
      dsimp only [C, retainedVectorCommutatorConstant]
      have hL₂ : 1 ≤ (S.L : ℝ)^2 := one_le_pow₀ hL
      nlinarith only [hL₂, mul_le_mul_of_nonneg_right hL₂ hCΔ]
    have hQ' := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hAi (by positivity : 0 ≤ 2^7 * (N : ℝ) * C_Q * m)) hVal
    rw [hK]
    apply hB.trans
    change _ ≤ C * m * (M' + aj⁻¹ * M)
    have h1 := mul_le_mul_of_nonneg_right hC₁ (mul_nonneg hm hM')
    have h2 := mul_le_mul_of_nonneg_right hC₂
      (mul_nonneg (mul_nonneg hm (inv_nonneg.mpr haj.le)) hVal)
    have h3 := mul_le_mul_of_nonneg_right hm₂' hVal
    linarith only [hQ', h1, h2, h3]
  · have h0 : ∀ z ∈ X, h z = 0 := fun z hz => not_not.mp (fun hh => ha ⟨z, hz, hh⟩)
    rw [hZero h0, norm_zero]
    have hm : 0 ≤ m := div_nonneg hCh (sM_pos _).le
    have hC : 0 ≤ C := by dsimp only [C, retainedVectorCommutatorConstant]; positivity
    have hVal := retained_vector_region_norm_nonneg A X
    have hM' : 0 ≤ M' := by
      have hp := region_derivative_value_loc U A X true 0 0
        (z := x) (by change Blocks.dinf x x ≤ _; rw [dinf_self'']; omega)
      exact (norm_nonneg _).trans hp
    exact mul_nonneg (mul_nonneg hC hm)
      (add_nonneg hM' (mul_nonneg (inv_nonneg.mpr (Lattices.sp_pos S.Lpos _).le) hVal))

end

end CoreLean.WalkLocal
