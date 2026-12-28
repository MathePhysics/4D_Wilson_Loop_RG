module

public import CoreLean.CubeCountTorus
public import CoreLean.RetainedPairGeometry
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.P3B8
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(vi), LPV1a: the neighbourhood of `Y^{∼−2}` lies in `Y^{∼−1}`

`X^{∼−n} = ((X^c)^{∼n})^c` is a union of cubes of the grid (`isCubeUnion_tildeNeg`), and
`(Y^{∼−2})^∼ ⊆ Y^{∼−1}` (`tilde_tildeNeg_two`): a cube `c'` touching a cube `c` of `Y^{∼−2}` lies outside `(Y^c)^∼`,
for otherwise `c` would lie in `(Y^c)^{∼2}`; and a cube of the grid lies in `X^c` only if it is not contained in `X`,
its centre being in no other cube (`cells_inter`).
* `cubeCompl_anti`, `isCubeUnion_tildeNeg`, `centre_not_mem_other`, `tilde_tildeNeg_two`. -/

open Set

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages RetainedVariational

variable (S : SeqDom)
local notation "Torus" => Tor (ellT S.L S.mT)

theorem cubeCompl_anti {s : ℝ} {X X' : Set Torus} (h : X ⊆ X') : cubeCompl S s X' ⊆ cubeCompl S s X := by
  intro x hx
  obtain ⟨c, ⟨hcL, hcn⟩, hxc⟩ := mem_iUnion₂.1 hx
  refine mem_iUnion₂.2 ⟨c, ⟨hcL, fun hcG => hcn ⟨hcL, hcG.2.trans h⟩⟩, hxc⟩

theorem isCubeUnion_tildeNeg {s : ℝ} (n : ℕ) (X : Set Torus) : IsCubeUnion S s (tildeNeg S s n X) :=
  ⟨_, diff_subset, rfl⟩

/-- The centre of a cube of the grid lies in no other cube of the grid. -/
theorem centre_not_mem_other {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    {c c' : Torus} (hc : c ∈ Lat (ellT S.L S.mT) s) (hc' : c' ∈ Lat (ellT S.L S.mT) s) (hcc : c ∈ cell s c') :
    c = c' := by
  by_contra hne
  have hcself : c ∈ cell s c := mem_cell.2 (by rw [sub_self, norm_zero]; positivity)
  have h := (cells_inter hs hM hp hc hc' hne hcself hcc).1
  rw [sub_self, norm_zero] at h
  linarith

/-- **`(Y^{∼−2})^∼ ⊆ Y^{∼−1}`** (see the module documentation). -/
theorem tilde_tildeNeg_two {s : ℝ} {M : ℕ} (hs : 0 < s) (hM : 0 < M) (hp : ellT S.L S.mT = M * s)
    (Y : Set Torus) : tilde S s (tildeNeg S s 2 Y) ⊆ tildeNeg S s 1 Y := by
  set C := cubeCompl S s Y
  set T1 := tilde S s C
  set T2 := tilde S s T1
  have e1 : tildeIter S s 1 C = T1 := rfl
  have e2 : tildeIter S s 2 C = T2 := rfl
  have hT12 : T1 ⊆ T2 := fun x hx => Or.inl hx
  have hN2 : tildeNeg S s 2 Y = cubeCompl S s T2 := by simp only [tildeNeg, e2]; rfl
  have hN1 : tildeNeg S s 1 Y = cubeCompl S s T1 := by simp only [tildeNeg, e1]; rfl
  rw [hN2, hN1]
  intro x hx
  rcases hx with hx | hx
  · exact cubeCompl_anti S hT12 hx
  obtain ⟨c', ⟨hc'L, c, hcG, hT⟩, hxc'⟩ := mem_iUnion₂.1 hx
  refine mem_iUnion₂.2 ⟨c', ⟨hc'L, fun hc'G => ?_⟩, hxc'⟩
  -- `c'` in `T1` puts `c` in `T2`
  have hcT2 : cell s c ⊆ T2 := fun z hz => Or.inr (mem_iUnion₂.2 ⟨c, ⟨hcG.1, c', hc'G,
    by obtain ⟨w, hw1, hw2⟩ := hT; exact ⟨w, hw2, hw1⟩⟩, hz⟩)
  -- but the cube of `c` lies in `T2^c`
  have hcself : c ∈ cell s c := mem_cell.2 (by rw [sub_self, norm_zero]; positivity)
  obtain ⟨c'', ⟨hc''L, hc''n⟩, hcc''⟩ := mem_iUnion₂.1 (hcG.2 hcself)
  have hcc := centre_not_mem_other S hs hM hp hcG.1 hc''L hcc''
  subst hcc
  exact hc''n ⟨hc''L, hcT2⟩

end CoreLean.RetainedSmallField

end
