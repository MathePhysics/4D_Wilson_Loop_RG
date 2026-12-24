module

public import CoreLean.RetainedVectorCommutatorActual
public import CoreLean.RetainedVectorCommutatorDivergenceBound
public import CoreLean.RetainedVectorCommutatorRest

@[expose] public section

/-! The divergence-form estimate at the physical retained configuration. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators WalkBridge PairConcrete SFBounds LatticeKappa
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ} [NeZero N]
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Bnd" => Bond (SequenceAverages.N0 S)

set_option maxHeartbeats 2600000 in
-- Unify the cutoff, short holonomy, and small-field chart at the same configuration.
/-- Divergence clause with actual signed differences and cutoff data,
including the boundary correction on a proper wide domain. -/
theorem retained_vector_commutator_divergence_at_field {G : GaugeGroup N} (hG : G.LieInput)
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    {q : (toScales S hM hR).Idx} (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 12 * S.L ^ 2 ≤ S.L ^ S.mM) (hmM : 2 ≤ S.mM)
    (hWide : WideDom S (S.ef ⁻¹' ΩD))
    (U₀ : Config N (SequenceAverages.N0 S)) (hU₀ : IsGField G U₀) (A : Forms)
    {α α₀ α₁ c Ch C_Q : ℝ} (hα₀ : 0 ≤ α) (hα : α ≤ 1 / 32)
    (hA : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U₀ A α)
    (h0 : 0 ≤ α₀) (h1 : 0 ≤ α₁) (hc : α₀ + α₁ ≤ c) (hc' : 640 * c ≤ 1)
    (hCh : 0 ≤ Ch) (hC_Q : 16 ≤ C_Q) :
    let P := toDomainsDirichlet S hM hR hD
    let s := sM S q.1
    let U := AverageHolo.moveC U₀ (truncD S (S.ef ⁻¹' ΩD) A)
    (∀ x x' : Fin 4 → ℝ, |P.hpu q x - P.hpu q x'| ≤
      Ch * PartitionUnity.dT (toScales S hM hR).hℓ x x' / s) →
    (∀ x ∈ P.ΩD, ∀ u v : Fin 4 → ℝ, ‖u‖ ≤ a0 S → ‖v‖ ≤ a0 S →
      |P.hpu q (x + u + v) - P.hpu q (x + u) - P.hpu q (x + v) + P.hpu q x| ≤
        Ch * (a0 S)^2 / s^2) →
    SmallOn G S q.1 (tcube S q.1 (cubeC hM hR (q := q)) 5) U α₀ α₁ →
    (∀ (v : Forms) (w : ℕ × Fine × Fin 4), w ∈ QB S →
      ‖Qat S U v w‖ ≤ 2 * (((S.L : ℝ)^w.1)^4)⁻¹ *
        ∑ b ∈ Bq S w.1 w.2.1 w.2.2, ‖v b.2 b.1‖) →
    RetainedVectorCommutatorDivergence hG (S.ef ⁻¹' ΩD) U q.1 (hWDir S hM hR hD q)
      Ch (252 * (N * Real.sqrt N)) C_Q := by
  intro P s U hLip hSecond hSmall hQ
  let h := hWDir S hM hR hD q
  let m := Ch / s
  let a_j := sp S.L S.k q.1
  let CΔ := 252 * (N * Real.sqrt N)
  let R := tcube S q.1 (cubeC hM hR (q := q)) 5
  have ha := a0_pos S
  have hs : 0 < s := sM_pos _
  have hm : 0 ≤ m := div_nonneg hCh hs.le
  have hCΔ : 0 ≤ CΔ := by dsimp only [CΔ]; positivity
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have haj : a0 S ≤ a_j := le_mul_of_one_le_left ha.le (one_le_pow₀ hL)
  have hp := ha.trans_le haj
  have hR₀ : 2 * S.L ≤ S.R * S.L ^ S.mM :=
    (show 2 * S.L ≤ S.R by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _))
  have hLip' (x z : Fine) : |h x - h z| ≤ a0 S * m * (Blocks.dinf x z : ℝ) := by
    have H := hLip (WalkBridge.lift S x) (WalkBridge.lift S z)
    rw [dT_lift] at H
    refine H.trans_eq ?_
    dsimp only [m]
    ring
  have hShort := retained_vector_commutator_short_hol G hWide U₀ hU₀ A hα₀ hα hA
  have hLink (b : Bool) (κ : Fin 4) (x : Fine) (Z : Mat) :
      ‖Ad (U.val ⟨x, κ, b⟩) Z‖ ≤ 2 * ‖Z‖ := by
    have H := hShort ([⟨x, κ, b⟩] : List Bnd) (by norm_num) Z
    simpa only [Config.hol, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] using H
  have hFirst (b : Bool) (κ : Fin 4) (x : Fine) :
      ‖walkCubeCutoffDifference b κ h x‖ ≤ m := by
    let z := walkCubeShift (S := S) b κ x
    have hd : Blocks.dinf z x ≤ 1 := by
      cases b
      · exact dinf_sub_unit x κ
      · exact dinf_add_unit x κ
    have hd' : (Blocks.dinf z x : ℝ) ≤ 1 := by exact_mod_cast hd
    have H := (hLip' z x).trans ((mul_le_mul_of_nonneg_left hd'
      (mul_nonneg ha.le hm)).trans_eq (mul_one _))
    change ‖(a0 S : ℂ)⁻¹ * ((h z : ℂ) - (h x : ℂ))‖ ≤ m
    rw [norm_mul, norm_inv, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ha.le, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left H (inv_nonneg.mpr ha.le)).trans_eq (by field_simp)
  have hn : 1 < SequenceAverages.N0 S := by
    rw [N0_eq]
    have hpow := Nat.one_le_pow (S.mT + S.k) S.L S.Lpos
    omega
  have hBounds (x : Fine) (hActive : ∃ z ∈ retainedVectorStencil q.1 x, h z ≠ 0) :
      let an := sp S.L S.k (S.toDomSeq.sc x)
      0 < an ∧ an ≤ S.L * a_j ∧ an ≤ s ∧
        ∀ w : Fine, Blocks.dinf w x ≤ 3 → w ∈ R := by
    obtain ⟨z, hz, hcut⟩ := hActive
    have hIn (w : Fine) (hw : Blocks.dinf w x ≤ 3) :=
      retained_vector_commutator_chart_sites hD hML hz hcut hw
    have hxc := hIn x (by rw [dinf_self'']; omega)
    change dist (S.ef x) (cubeC hM hR (q := q)) ≤ ((5 : ℝ) + 1) * s at hxc
    have hSc := sc_le_of_near hM hR (inD_of_inDdir S hM hR hD hq)
      (show dist (S.ef x) (cubeC hM hR (q := q)) ≤ 10 * s by linarith only [hxc, hs])
    let an := sp S.L S.k (S.toDomSeq.sc x)
    have han : 0 < an := Lattices.sp_pos S.Lpos _
    have hScale : an ≤ S.L * a_j := by
      have hPow := pow_le_pow_right₀ hL hSc
      rw [pow_succ'] at hPow
      change (S.L : ℝ)^S.toDomSeq.sc x * a0 S ≤ (S.L : ℝ) * ((S.L : ℝ)^(q.1 : ℕ) * a0 S)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hPow ha.le
    have hML' : 12 * (S.L : ℝ)^2 ≤ (S.L : ℝ)^S.mM := by exact_mod_cast hML
    have hM' : (S.L : ℝ) ≤ (S.L : ℝ)^S.mM := by nlinarith [sq_nonneg ((S.L : ℝ) - 1)]
    have hSz : S.L * a_j ≤ s := by
      change S.L * a_j ≤ ((S.L ^ S.mM : ℕ) : ℝ) * a_j
      push_cast
      exact mul_le_mul_of_nonneg_right hM' hp.le
    exact ⟨han, hScale, hScale.trans hSz, hIn⟩
  have hP : LatticePaths.PlaqBound U R (1 / 16 * (a0 S / a_j)^2) := by
    intro i k z _ hz
    exact retained_vector_commutator_plaquette hG U h0 h1 hSmall hc hc' i k z hz.1 hz.2.1 hz.2.2.1
      hz.2.2.2
  refine retained_vector_commutator_divergence_of_inputs hG hM hR hD hq hML hR₀
    (hn_of_mM S hmM) U hCh hCΔ hC_Q hWide hFirst hLink hLip' hQ ?_ ?_
  · intro v M hM' hVal μ x hx hActive
    obtain ⟨han, hScale, _, hIn⟩ := hBounds x hActive
    have hRow := retained_vector_curvature_commutator_bound hG hn U h v μ x haj hm hM' le_rfl hVal
      hLip' (fun ν z Z => hLink true ν z Z)
    have hRow' := hRow (fun i k y hik hy => by
      obtain ⟨h₁, h₂, h₃⟩ := retained_vector_plaquette_starts_near hy
      have h₄ := dinf_add_unit (y + unit _ i) k
      have h₅ := Blocks.dinf_triangle (y + unit _ i + unit _ k) (y + unit _ i) x
      exact hP i k y (ne_of_lt hik) ⟨hIn y (h₁.trans (by decide)), hIn _ (h₂.trans (by decide)),
        hIn _ (h₃.trans (by decide)), hIn _ (by omega)⟩)
    have hInv : a_j⁻¹ ≤ S.L * (sp S.L S.k (S.toDomSeq.sc x))⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ hp han, one_mul]
      exact hScale
    exact hRow'.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hInv (mul_nonneg hCΔ hm)) hM').trans_eq (by ring))
  · intro v M hM' hVal μ x hx hActive i k ν
    obtain ⟨han, hScale, hSz, hIn⟩ := hBounds x hActive
    have h₁ := dinf_sub_unit x k
    have h₂ := dinf_add_unit x i
    have h₃ := dinf_add_unit (x - unit _ k) i
    have h₄ := Blocks.dinf_triangle (x - unit _ k + unit _ i) (x - unit _ k) x
    exact retained_vector_restPart_bound U R h (v ν) x i k hm hM' haj han hScale hSz hP hShort
      (hIn x (by rw [dinf_self'']; omega)) (hIn _ (h₁.trans (by decide)))
      (hIn _ (h₂.trans (by decide))) (hIn _ (by omega)) (hVal ν) hFirst
      (fun b₁ κ₁ b₂ κ₂ => retained_vector_cutoff_second hM hR hD q hSecond x hx.1 b₁ b₂ κ₁ κ₂)

end

end CoreLean.WalkLocal
