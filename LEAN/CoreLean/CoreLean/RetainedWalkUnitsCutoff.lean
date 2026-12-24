module

public import CoreLean.RetainedWalkUnitsHolder
public import CoreLean.WalkVectorDirichletCutoff

@[expose] public section

/-! Physical cutoff differences from the partition estimates. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge SequenceAverages SmallFieldBlocks SmallFieldDecay SFBounds PairConcrete PartitionUnity

noncomputable section

variable {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)

private theorem walkCubeShift_eq_shift (b : Bool) (i : Fin 4) (z : Fine) :
    walkCubeShift (S := S) b i z = z + sh b i := by
  cases b <;> simp [walkCubeShift, sh, sub_eq_add_neg]

/-- Two physical signed cutoff differences at a retained site, using
the same second-difference constant as the partition of unity. -/
theorem retained_walk_unit_cutoff_second
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (WalkBridge.toScales S hM hR).Idx) {Ch C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hLip : ∀ x y, |prof x - prof y| ≤ C₁ * |x - y|)
    (hC₂ : 0 ≤ C₂)
    (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤
      C₂ * (|a| * |b|))
    (hCh : (1000 * C₂ + 6000000 * max C₁ 3 ^ 2) * (S.L : ℝ)^2 ≤ Ch)
    (b : Bool) (i : Fin 4) (d : Bool) (κ : Fin 4) (z : Fine) (hz : S.ef z ∈ ΩD) :
    let h := hWDir S hM hR hD q
    ‖walkCubeCutoffDifference d κ (walkUnitRealCutoffDifference b i h) z‖ ≤ Ch / (sM S q.1)^2 := by
  intro h
  let a := a0 S
  let M := sM S q.1
  let r := h (z + sh d κ + sh b i) - h (z + sh d κ) - h (z + sh b i) + h z
  have ha : 0 < a := a0_pos S
  have hStep := dir_cutoff_signed_second hM hR hD hC₁ hLip hC₂ hSecond q z hz d κ b i
  have hr : |r| ≤ Ch * a^2 / M^2 :=
    hStep.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCh (sq_nonneg a)) (sq_nonneg M))
  have hEq : walkCubeCutoffDifference d κ (walkUnitRealCutoffDifference b i h) z =
      ((aC S)^2)⁻¹ * (r : ℂ) := by
    change (aC S)⁻¹ * ((walkUnitRealCutoffDifference b i h (walkCubeShift d κ z) : ℂ) -
      (walkUnitRealCutoffDifference b i h z : ℂ)) = _
    rw [walkUnitRealCutoffDifference_cast, walkUnitRealCutoffDifference_cast]
    simp only [walkCubeCutoffDifference, walkCubeShift_eq_shift, r, Complex.ofReal_add, Complex.ofReal_sub]
    ring
  rw [hEq, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg ha.le, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hr (inv_nonneg.mpr (sq_nonneg a))).trans_eq (by
    change (a^2)⁻¹ * (Ch * a^2 / M^2) = Ch / M^2
    field_simp [ha.ne'])

/-- Convert the partition Lipschitz bound to variation across one determining block. -/
theorem retained_walk_unit_cutoff_variation
    (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (q : (WalkBridge.toScales S hM hR).Idx) {Ch : ℝ} (hCh : 0 ≤ Ch)
    (hLip : ∀ x x' : Fin 4 → ℝ,
      |(toDomainsDirichlet S hM hR hD).hpu q x - (toDomainsDirichlet S hM hR hD).hpu q x'| ≤
        Ch * PartitionUnity.dT (WalkBridge.toScales S hM hR).hℓ x x' / (WalkBridge.toScales S hM hR).s q.1)
    (p : Bp S) (x z : Fine)
    (hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1)
    (hz : z ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1) :
    |hWDir S hM hR hD q x - hWDir S hM hR hD q z| ≤
      (Ch / sM S q.1) * (a0 S * aB S p) := by
  have hd : Blocks.dinf x z ≤ S.L ^ S.toDomSeq.sc p.1 := by
    have h₁ := dinf_le_half S hx
    have h₂ := dinf_le_half S hz
    have h₃ := Blocks.dinf_triangle x p.1 z
    rw [Blocks.dinf_comm p.1 z] at h₃
    have hHalf := Blocks.two_half_add_one S.L_odd (S.toDomSeq.sc p.1)
    omega
  have hd' : (Blocks.dinf x z : ℝ) ≤ aB S p := by
    change (Blocks.dinf x z : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc p.1
    exact_mod_cast hd
  have h := hLip (lift S x) (lift S z)
  rw [dT_lift] at h
  change |hWDir S hM hR hD q x - hWDir S hM hR hD q z| ≤
    Ch * ((Blocks.dinf x z : ℝ) * a0 S) / sM S q.1 at h
  exact h.trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd' (a0_pos S).le) hCh)
    (sM_pos (S := S) q.1).le).trans_eq (by ring))

/-- The trace of the signed second cutoff bounds in the physical Laplacian. -/
theorem retained_walk_unit_cutoff_laplacian (h : Fine → ℝ) (z : Fine) {B : ℝ}
    (hSecond : ∀ i, ‖walkCubeCutoffDifference false i (walkUnitRealCutoffDifference true i h) z‖ ≤ B) :
    ‖WalkCommutators.lapF (aC S) (fun t => (h t : ℂ)) z‖ ≤ 4 * B := by
  unfold WalkCommutators.lapF
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin 4, B := Finset.sum_le_sum fun i _ => by
      have H := hSecond i
      rw [show WalkCommutators.dbw (aC S) i (WalkCommutators.dfw (aC S) i (fun t => (h t : ℂ))) z =
          walkCubeCutoffDifference false i (walkUnitRealCutoffDifference true i h) z by
        unfold WalkCommutators.dbw WalkCommutators.dfw
        change _ = (aC S)⁻¹ * ((walkUnitRealCutoffDifference true i h (walkCubeShift false i z) : ℂ) -
          (walkUnitRealCutoffDifference true i h z : ℂ))
        rw [walkUnitRealCutoffDifference_cast, walkUnitRealCutoffDifference_cast]
        rfl]
      exact H
    _ = _ := by simp

/-- A backward second difference can use the adjacent retained site. -/
theorem retained_walk_unit_cutoff_second_at_previous (h : Fine → ℝ) (i : Fin 4) (z : Fine) {B : ℝ}
    (hSecond : ‖walkCubeCutoffDifference true i (walkUnitRealCutoffDifference false i h)
      (z - unit (SequenceAverages.N0 S) i)‖ ≤ B) :
    ‖WalkCommutators.dbw (aC S) i (walkCubeCutoffDifference false i h) z‖ ≤ B := by
  let w := z - unit (SequenceAverages.N0 S) i
  have hw : walkCubeShift (S := S) true i w = z := by simp [w, walkCubeShift]
  have he : WalkCommutators.dbw (aC S) i (walkCubeCutoffDifference false i h) z =
      -walkCubeCutoffDifference true i (walkUnitRealCutoffDifference false i h) w := by
    unfold WalkCommutators.dbw
    change (aC S)⁻¹ * (walkCubeCutoffDifference false i h w - walkCubeCutoffDifference false i h z) =
      -((aC S)⁻¹ * ((walkUnitRealCutoffDifference false i h (walkCubeShift true i w) : ℂ) -
        (walkUnitRealCutoffDifference false i h w : ℂ)))
    rw [hw, walkUnitRealCutoffDifference_cast, walkUnitRealCutoffDifference_cast]
    ring
  rwa [he, norm_neg]

end

end CoreLean.WalkLocal
