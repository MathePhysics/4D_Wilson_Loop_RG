module

public import CoreLean.RetainedVectorCommutator
public import CoreLean.WalkUnitsL2SDD
public import CoreLean.RetainedWalkUnitsHolder

@[expose] public section

/-! The physical first and second bounds of the retained partition cutoff. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators WalkBridge PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)

private theorem retained_cutoff_periodic_moves
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (toScales S hM hR).Idx) (x : Fine) (b b' : Bool) (κ κ' : Fin 4) :
    let P := toDomainsDirichlet S hM hR hD
    (hWDir S hM hR hD q (x + sh b κ) =
        P.hpu q (WalkBridge.lift S x + vsh S b κ)) ∧
      (hWDir S hM hR hD q (x + sh b κ + sh b' κ') =
        P.hpu q (WalkBridge.lift S x + vsh S b κ + vsh S b' κ')) := by
  intro P
  obtain ⟨w, hw, he⟩ := lift_sh x b κ
  obtain ⟨w', hw', he'⟩ := lift_sh (x + sh b κ) b' κ'
  constructor
  · change P.hpu q (WalkBridge.lift S (x + sh b κ)) = _
    rw [he]
    exact hpu_periodic P q _ w hw
  · change P.hpu q (WalkBridge.lift S (x + sh b κ + sh b' κ')) = _
    rw [he', he]
    have e : WalkBridge.lift S x + vsh S b κ + w + vsh S b' κ' + w' =
        WalkBridge.lift S x + vsh S b κ + vsh S b' κ' + (w + w') := by abel
    rw [e]
    refine hpu_periodic P q _ (w + w') fun μ => ?_
    obtain ⟨m, hm⟩ := hw μ
    obtain ⟨m', hm'⟩ := hw' μ
    refine ⟨m + m', ?_⟩
    show w μ + w' μ = ((m + m' : ℤ) : ℝ) * ellT S.L S.mT
    rw [hm, hm', Int.cast_add, add_mul]

/-- The exact fine-lattice second differences hold at every retained
site, with the same coefficient as the continuous partition theorem. -/
theorem retained_vector_cutoff_second
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (toScales S hM hR).Idx) {Ch : ℝ}
    (hSecond : ∀ x ∈ (toDomainsDirichlet S hM hR hD).ΩD,
      ∀ u v : Fin 4 → ℝ, ‖u‖ ≤ a0 S → ‖v‖ ≤ a0 S →
      let P := toDomainsDirichlet S hM hR hD
      |P.hpu q (x + u + v) - P.hpu q (x + u) - P.hpu q (x + v) + P.hpu q x| ≤
        Ch * (a0 S)^2 / (sM S q.1)^2)
    (x : Fine) (hx : S.ef x ∈ ΩD) (b b' : Bool) (κ κ' : Fin 4) :
    let h := hWDir S hM hR hD q
    |h (x + sh b κ + sh b' κ') - h (x + sh b κ) - h (x + sh b' κ') + h x| ≤
      (a0 S)^2 * ((Ch / sM S q.1) / sM S q.1) := by
  intro h
  have hx' : WalkBridge.lift S x ∈ (toDomainsDirichlet S hM hR hD).ΩD := by
    change qT (ellT S.L S.mT) (WalkBridge.lift S x) ∈ ΩD
    rwa [qT_lift]
  have hB := hSecond _ hx' (vsh S b κ) (vsh S b' κ')
    (norm_vsh_le b κ) (norm_vsh_le b' κ')
  have hh := retained_cutoff_periodic_moves hM hR hD q x b b' κ κ'
  have hh' := retained_cutoff_periodic_moves hM hR hD q x b' b κ' κ
  dsimp only [h]
  rw [hh.2, hh.1, hh'.1]
  refine hB.trans_eq ?_
  simp only [div_eq_mul_inv]
  ring

/-- The continuous partition Lipschitz constant gives the physical
signed first-difference bound at every fine site. -/
theorem retained_vector_cutoff_first_physical
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (toScales S hM hR).Idx) {Ch : ℝ} (hCh : 0 ≤ Ch)
    (hLip : ∀ x x' : Fin 4 → ℝ,
      |(toDomainsDirichlet S hM hR hD).hpu q x - (toDomainsDirichlet S hM hR hD).hpu q x'| ≤
        Ch * PartitionUnity.dT (toScales S hM hR).hℓ x x' / sM S q.1)
    (b : Bool) (κ : Fin 4) (x : Fine) :
    ‖walkCubeCutoffDifference b κ (hWDir S hM hR hD q) x‖ ≤ Ch / sM S q.1 := by
  let h := hWDir S hM hR hD q
  let z := walkCubeShift (S := S) b κ x
  let m := Ch / sM S q.1
  have ha := a0_pos S
  have hm : 0 ≤ m := div_nonneg hCh (sM_pos (S := S) q.1).le
  have hd : Blocks.dinf z x ≤ 1 := by
    cases b
    · exact dinf_sub_unit x κ
    · exact dinf_add_unit x κ
  have hd' : (Blocks.dinf z x : ℝ) ≤ 1 := by exact_mod_cast hd
  have H := hLip (WalkBridge.lift S z) (WalkBridge.lift S x)
  rw [dT_lift] at H
  have hSize : |h z - h x| ≤ a0 S * m := by
    have H' : |h z - h x| ≤ (a0 S * m) * (Blocks.dinf z x : ℝ) := H.trans_eq (by dsimp only [m]; ring)
    exact H'.trans ((mul_le_mul_of_nonneg_left hd' (mul_nonneg ha.le hm)).trans_eq (mul_one _))
  change ‖(a0 S : ℂ)⁻¹ * ((h z : ℂ) - (h x : ℂ))‖ ≤ m
  rw [norm_mul, norm_inv, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha.le, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hSize (inv_nonneg.mpr ha.le)).trans_eq (by field_simp [ha.ne'])

set_option maxHeartbeats 1500000 in
/-- Physical normalization of the exact retained mixed cutoff difference. -/
theorem retained_vector_cutoff_second_physical
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (toScales S hM hR).Idx) {Ch : ℝ}
    (hSecond : ∀ x ∈ (toDomainsDirichlet S hM hR hD).ΩD,
      ∀ u v : Fin 4 → ℝ, ‖u‖ ≤ a0 S → ‖v‖ ≤ a0 S →
      let P := toDomainsDirichlet S hM hR hD
      |P.hpu q (x + u + v) - P.hpu q (x + u) - P.hpu q (x + v) + P.hpu q x| ≤
        Ch * (a0 S)^2 / (sM S q.1)^2)
    (b d : Bool) (κ ν : Fin 4) (x : Fine) (hx : S.ef x ∈ ΩD) :
    let h := hWDir S hM hR hD q
    ‖walkCubeCutoffDifference b κ (walkUnitRealCutoffDifference d ν h) x‖ ≤ Ch / (sM S q.1)^2 := by
  intro h
  let r := h (x + sh b κ + sh d ν) - h (x + sh b κ) - h (x + sh d ν) + h x
  have ha := a0_pos S
  have hR' : |r| ≤ (a0 S)^2 * ((Ch / sM S q.1) / sM S q.1) :=
    retained_vector_cutoff_second hM hR hD q hSecond x hx b d κ ν
  have hStep (b' : Bool) (i : Fin 4) (z : Fine) : walkCubeShift (S := S) b' i z = z + sh b' i := by
    cases b' <;> simp [walkCubeShift, sh, sub_eq_add_neg]
  have hEq : walkCubeCutoffDifference b κ (walkUnitRealCutoffDifference d ν h) x = ((aC S)^2)⁻¹ * (r : ℂ) := by
    change (aC S)⁻¹ * ((walkUnitRealCutoffDifference d ν h (walkCubeShift b κ x) : ℂ) -
      (walkUnitRealCutoffDifference d ν h x : ℂ)) = _
    rw [walkUnitRealCutoffDifference_cast, walkUnitRealCutoffDifference_cast]
    simp only [walkCubeCutoffDifference, hStep, r, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  rw [hEq, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha.le, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hR' (inv_nonneg.mpr (sq_nonneg _))).trans_eq
    (by field_simp [ha.ne', (sM_pos (S := S) q.1).ne'])

end

end CoreLean.WalkLocal
