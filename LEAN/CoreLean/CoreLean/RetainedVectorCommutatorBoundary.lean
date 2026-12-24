module

public import CoreLean.RetainedWalkCube
public import CoreLean.WalkVecDiv
public import CoreLean.WalkVecKSite

@[expose] public section

/-! Boundary correction for divergence terms of the vector commutator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds SmallFieldDecay PairConcrete WalkCommutators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {S : SeqDom} {N : ℕ}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)

/-- A signed physical difference as a linear operator on scalar forms. -/
def retainedCommutatorSignedDiffL (U : Config N (SequenceAverages.N0 S))
    (b : Bool) (κ : Fin 4) : Module.End ℂ Scalars where
  toFun := (sD b U κ).D (aC S)
  map_add' := fun u v => Shift.D_add (aC S) (sD b U κ) u v
  map_smul' c u := by
    simp only [Shift.D_eq, Shift.T_smul, ← smul_sub, RingHom.id_apply]
    exact smul_comm _ _ _

theorem retainedCommutatorSignedDiffL_apply (U : Config N (SequenceAverages.N0 S))
    (b : Bool) (κ : Fin 4) (g : Scalars) :
    retainedCommutatorSignedDiffL U b κ g = signedDiff b (aC S) U κ g := by
  cases b <;> rfl

/-- The part of a signed difference removed when its input is extended by
zero from the retained sites. -/
def retainedCommutatorBoundary (U : Config N (SequenceAverages.N0 S))
    (D : Set Fine) (b : Bool) (κ : Fin 4) : Module.End ℂ Scalars :=
  retainedCommutatorSignedDiffL U b κ * (1 - piD D)

/-- Splitting off the retained divergence source is an equality of linear maps. -/
theorem retained_commutator_boundary_split (U : Config N (SequenceAverages.N0 S))
    (D : Set Fine) (b : Bool) (κ : Fin 4) (g : Scalars) :
    signedDiff b (aC S) U κ g =
      signedDiff b (aC S) U κ (piD D g) + retainedCommutatorBoundary U D b κ g := by
  simp only [retainedCommutatorBoundary, mul_apply_eq_comp, LinearMap.sub_apply,
    one_apply_eq_self, map_sub, retainedCommutatorSignedDiffL_apply, add_sub_cancel]

open scoped Classical in
/-- At a retained site the boundary correction is the transported value
of the omitted neighbour, scaled by the fine spacing. -/
theorem retained_commutator_boundary_apply (U : Config N (SequenceAverages.N0 S))
    (D : Set Fine) (b : Bool) (κ : Fin 4) (g : Scalars) {x : Fine} (hx : x ∈ D) :
    retainedCommutatorBoundary U D b κ g x =
      if walkCubeShift b κ x ∈ D then 0 else
        (aC S)⁻¹ • walkCubeShiftTransport U b κ g x := by
  classical
  simp only [retainedCommutatorBoundary, mul_apply_eq_comp, LinearMap.sub_apply,
    one_apply_eq_self, retainedCommutatorSignedDiffL_apply]
  by_cases h : walkCubeShift b κ x ∈ D
  · rw [ite_eq_left h]
    cases b <;> simp [walkCubeShift] at h
    all_goals simp [signedDiff, Dfw, Dbw, Pi.sub_apply, piD_apply, hx, h, Ad]
  · rw [ite_eq_right h]
    cases b <;> simp [walkCubeShift] at h
    all_goals simp [signedDiff, walkCubeShiftTransport, walkCubeShift, Dfw, Dbw,
      Pi.sub_apply, piD_apply, hx, h, Config.val]

/-- A retained site with an exterior signed neighbour has scale zero in a
wide domain. This is the exact spacing needed for the boundary term. -/
theorem retained_commutator_boundary_scale {D : Set Fine} (hW : WideDom S D)
    (b : Bool) (κ : Fin 4) {x : Fine} (hx : walkCubeShift b κ x ∉ D) :
    S.toDomSeq.sc x = 0 := by
  have hd : Blocks.dinf (walkCubeShift b κ x) x ≤ 1 := by
    have h := dinf_shv_le S b κ x
    cases b
    · simpa [walkCubeShift, sh, sub_eq_add_neg] using h
    · simpa [walkCubeShift, sh] using h
  by_contra h₀
  have h₁ : 1 ≤ S.toDomSeq.sc x := by omega
  have hΩ : S.ef x ∈ S.Ω 1 := S.Ω_anti h₁ (S.ef_mem_sc x)
  exact hx (hW _ x hΩ (hd.trans (by have := S.Lpos; omega)))

/-- Bound the boundary term from the single-bond transport and the size
of the divergence source at its omitted neighbour. -/
theorem retained_commutator_boundary_bound (U : Config N (SequenceAverages.N0 S))
    {D : Set Fine} (hW : WideDom S D) (b : Bool) (κ : Fin 4) (g : Scalars)
    {x : Fine} (hx : x ∈ D) {m A : ℝ} (hm : 0 ≤ m) (hA : 0 ≤ A)
    (hVal : ‖g (walkCubeShift b κ x)‖ ≤ 2 * m * A)
    (hT : ‖walkCubeShiftTransport U b κ g x‖ ≤ 2 * ‖g (walkCubeShift b κ x)‖) :
    ‖retainedCommutatorBoundary U D b κ g x‖ ≤
      4 * m * (sp S.L S.k (S.toDomSeq.sc x))⁻¹ * A := by
  classical
  rw [retained_commutator_boundary_apply U D b κ g hx]
  by_cases hn : walkCubeShift b κ x ∈ D
  · rw [ite_eq_left hn, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hm)
      (inv_nonneg.mpr (Lattices.sp_pos S.Lpos _).le)) hA
  · have ha : ‖aC S‖ = a0 S := by
      rw [aC, Complex.norm_real, Real.norm_of_nonneg (a0_pos S).le]
    rw [ite_eq_right hn, norm_smul, norm_inv, ha,
      retained_commutator_boundary_scale hW b κ hn]
    simp only [sp, pow_zero, one_mul]
    have h := hT.trans (mul_le_mul_of_nonneg_left hVal (by norm_num))
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (a0_pos S).le)).trans_eq (by ring)

end

end CoreLean.WalkLocal
