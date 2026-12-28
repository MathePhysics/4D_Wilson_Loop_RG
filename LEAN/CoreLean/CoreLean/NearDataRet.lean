module

public import CoreLean.BlockFormDirichletTest
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import CoreLean.RetainedGaugeTruncation
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:near-data-differences`: the bonds near `p` are retained

A layer bond whose ends lie in `□₀` is a bond of the layers of the support `□₀` (`retainedLayerBonds`): its ends are
points of `T^{(j)} ⊂ T^{(0)}`, images of fine sites (`T_zero_of_mem`, `range_emb`), in `□₀` (`mem_retained_of`).
* `mem_efImage_of`, `mem_retained_of`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- A point of `T^{(J)}` in `□₀` is the image of a fine site of `□₀`. -/
theorem mem_efImage_of (T : SeqDom) {J : ℕ} {X : Set (Tor (ellT T.L T.mT))} {x : Tor (ellT T.L T.mT)}
    (hx : x ∈ T.TL J) (hX : x ∈ X) : x ∈ T.ef '' (T.ef ⁻¹' X) := by
  have h0 : x ∈ T.TL 0 := SFBounds.T_zero_of_mem T hx
  rw [SeqDom.TL, ← range_emb (N := SequenceAverages.N0 T) T.Lpos (N0_eq T)] at h0
  obtain ⟨y, rfl⟩ := h0
  exact ⟨y, hX, rfl⟩

omit [NeZero N] in
/-- **A layer bond with both ends in `X` is retained** for the support `X`. -/
theorem mem_retained_of (T : SeqDom) {X : Set (Tor (ellT T.L T.mT))} (c : LBond T)
    (h1 : c.val.2.1 ∈ X) (h2 : T.bend c.scale c.val.2.1 c.val.2.2 ∈ X) :
    c ∈ retainedLayerBonds T (T.ef '' (T.ef ⁻¹' X)) :=
  ⟨mem_efImage_of T c.2.2.1 h1, mem_efImage_of T (Lattices.SeqDom.bend_mem T c.2.2.1 c.val.2.2) h2⟩

end RetainedSmallField
end CoreLean

end
