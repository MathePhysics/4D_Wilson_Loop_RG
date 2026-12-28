module

public import CoreLean.GridMaps
public import CoreLean.StepActOps
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Topology.LocallyConstant.Algebra
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # The covariance of the new terms under the permutations of the coordinates

BALABAN_CORE.tex, `lem:permuted-grid-maps` and `thm:small-field-step`(i), the property (vi) of `def:regular-terms`. A permutation `P` of the
coordinates is a grid map of a domain onto its image, with `𝕋' = 𝕋`, the vector `v = 0`, and permuted directions. For a real pair the
averages of `sec:averaging` are good, since its plaquettes are small (`sgoodCOn_of_plaq`), and the old families correspond by their property
(vi). The theorem is `new_perm_covariant` (StepSymCov); here are the geometric statements.
* `apply_pos`, `applyT_pos`, `fineSet_perm`, `cubeUnion_perm`, `permutePair_apply`: the images under a permutation;
* `exists_permMap`: the permutation as a grid map. -/

open Set MeasureTheory Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField LatticePaths
  ActStep Contracted Contracted.Grid RetainedVariational GridMaps

variable {N : ℕ} [NeZero N]

section Perm

variable (S : SeqDom) (P : SignedPerm)

omit [NeZero N] in
lemma apply_pos (hP : ∀ μ, P.neg μ = false) {m : ℕ} (x : Site m) (ν : Fin 4) : P.apply x ν = x (P.σ.symm ν) := by
  show P.sgn (P.σ.symm ν) * x (P.σ.symm ν) = _
  unfold SignedPerm.sgn
  rw [hP]
  exact one_mul _

lemma applyT_pos (hP : ∀ μ, P.neg μ = false) {p : ℝ} (z : Tor p) (ν : Fin 4) : P.applyT z ν = z (P.σ.symm ν) := by
  unfold SignedPerm.applyT
  rw [hP]
  rfl

lemma ef_perm (x : Site (SequenceAverages.N0 S)) : S.ef (P.apply x) = P.applyT (S.ef x) :=
  add_right_cancel ((SFBounds.ef_add S (P.apply x) 0).symm.trans (P.ef_iso S x 0))

/-- `P(X̂) = (PX)^`. -/
lemma fineSet_perm (Y : Set (Tor (ellT S.L S.mT))) :
    RetainedSmallField.fineSet S (P.applyT '' Y) = P.apply '' RetainedSmallField.fineSet S Y := by
  ext x
  constructor
  · rintro ⟨z, hz, hzx⟩
    refine ⟨P.inv x, ?_, P.apply_inv' x⟩
    have e : S.ef (P.inv x) = z := P.applyT_inj' (by rw [← ef_perm, P.apply_inv', hzx])
    show S.ef (P.inv x) ∈ Y
    rw [e]; exact hz
  · rintro ⟨y, hy, rfl⟩
    exact ⟨S.ef y, hy, (ef_perm S P y).symm⟩

lemma dist_applyT (hP : ∀ μ, P.neg μ = false) {p : ℝ} (z w : Tor p) : dist (P.applyT z) (P.applyT w) = dist z w := by
  refine le_antisymm ((dist_pi_le_iff dist_nonneg).2 fun ν => ?_) ((dist_pi_le_iff dist_nonneg).2 fun ν => ?_)
  · rw [applyT_pos P hP, applyT_pos P hP]; exact dist_le_pi_dist z w _
  · have h := dist_le_pi_dist (P.applyT z) (P.applyT w) (P.σ ν)
    rwa [applyT_pos P hP, applyT_pos P hP, Equiv.symm_apply_apply] at h

variable {S}

/-- The image of a union of cubes. -/
lemma cubeUnion_perm (hP : ∀ μ, P.neg μ = false) {s : ℝ} {X : Set (Tor (ellT S.L S.mT))} (hX : IsCubeUnion S s X) :
    IsCubeUnion S s (P.applyT '' X) := by
  obtain ⟨C, hC, rfl⟩ := hX
  refine ⟨P.applyT '' C, ?_, ?_⟩
  · rintro _ ⟨c, hc, rfl⟩ ν
    rw [applyT_pos P hP]
    exact hC hc _
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, hc, hzc⟩ := mem_iUnion₂.1 hz
      exact mem_iUnion₂.2 ⟨_, ⟨c, hc, rfl⟩, Metric.mem_closedBall.2 ((dist_applyT P hP z c).le.trans (Metric.mem_closedBall.1 hzc))⟩
    · intro hy
      obtain ⟨_, ⟨c, hc, rfl⟩, hyc⟩ := mem_iUnion₂.1 hy
      have e : P.applyT (fun μ => y (P.σ μ)) = y := funext fun ν => by
        rw [applyT_pos P hP, Equiv.apply_symm_apply]
      refine ⟨_, mem_iUnion₂.2 ⟨c, hc, Metric.mem_closedBall.2 ?_⟩, e⟩
      rw [← dist_applyT P hP, e]
      exact Metric.mem_closedBall.1 hyc

variable (S)

/-- The transported pair at the image of a bond. -/
lemma permutePair_apply (hP : ∀ μ, P.neg μ = false) {X : Set (Tor (ellT S.L S.mT))} (q : PairOn (N := N) S X)
    {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (h : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S X))
    (h' : (P.σ μ, P.apply x) ∈ supportBondSet S (RetainedSmallField.fineSet S (P.applyT '' X))) :
    (permutePair S P q).1 ⟨(P.σ μ, P.apply x), h'⟩ = q.1 ⟨(μ, x), h⟩ ∧
      (permutePair S P q).2 ⟨(P.σ μ, P.apply x), h'⟩ = q.2 ⟨(μ, x), h⟩ := by
  constructor
  · show P.config 0 (pairConfig S q) (P.σ μ) (P.apply x) = _
    unfold SignedPerm.config
    have e : P.inv (P.apply x - 0) = x := (congrArg P.inv (sub_zero (P.apply x))).trans (P.inv_apply' x)
    rw [hP, Equiv.symm_apply_apply, e]
    exact dite_eq_left h
  · show P.form (pairConfig S q) (formValue S X q.2) (P.σ μ) (P.apply x) = _
    unfold SignedPerm.form
    rw [hP, P.inv_apply', Equiv.symm_apply_apply]
    exact dite_eq_left h

/-- **A permutation of the coordinates is a grid map** of any set of sites (`def:grid-maps` with `𝕋' = 𝕋` and `v = 0`). -/
theorem exists_permMap (n : ℕ) (hP : ∀ μ, P.neg μ = false) (X₀ : Set (Site (SequenceAverages.N0 S))) :
    ∃ τ : GridMap S S n X₀, τ.σ = P.σ ∧ ∀ x, τ.map x = P.apply x :=
  ⟨{ map := P.apply
     σ := P.σ
     isId := true
     id_spec := fun _ => ⟨rfl, fun x _ μ => by rw [apply_pos P hP, Equiv.symm_apply_apply]⟩
     lift := fun _ => 0
     v := 0
     corner := 0
     side := 0
     lift_spec := fun h => Bool.noConfusion h
     lift_box := fun h => Bool.noConfusion h
     side_lt := fun h => Bool.noConfusion h
     v_dvd := fun h => Bool.noConfusion h
     map_spec := fun h => Bool.noConfusion h }, rfl, fun _ => rfl⟩

end Perm

end WalkFamilies
end CoreLean
