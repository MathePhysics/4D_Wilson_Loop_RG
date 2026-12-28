module

public import CoreLean.RetainedUnitLatticeStageC
public import CoreLean.RetainedPairGeometry
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import CoreLean.RetainedPairSpaceLayers
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA2a: `eq:argument-regular` in the layer form

The bounds `eq:argument-regular`, with the unit `a(x) = a₀L^{sc(x)}` of a point of the plaquette or of the bond, give
the bounds of `RetainedBaseFieldBounds` on every layer `Ω_j`: there `a(x) ≥ a_j`.
* `sp_le_vectorBlockSpacing`, `argumentRegular_baseBounds`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem sp_le_vectorBlockSpacing (S : SeqDom) {j : ℕ} {x : Site (SequenceAverages.N0 S)}
    (hx : x ∈ S.toDomSeq.Ω j) : sp S.L S.k j ≤ vectorBlockSpacing S x := by
  have hj : j ≤ S.toDomSeq.sc x := (S.toDomSeq.mem_iff x j).1 hx
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  unfold vectorBlockSpacing
  have e : sp S.L S.k j = SequenceAverages.a0 S * (S.L : ℝ) ^ j := by
    simp only [Lattices.sp, SequenceAverages.a0]; ring
  rw [e]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL hj) (SequenceAverages.a0_pos S).le

/-- **`eq:argument-regular` in the layer form** (see the module documentation). -/
theorem argumentRegular_baseBounds {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom}
    {Z : Set (Site (SequenceAverages.N0 S))} (U : Config N (SequenceAverages.N0 S)) {t : ℝ} (ht : 0 ≤ t)
    (hPl : ∀ μ ν x, μ ≠ ν → PlaqIn Z μ ν x →
      hs ((plaq U μ ν x : Mat) - 1) ≤ t * (SequenceAverages.a0 S / vectorBlockSpacing S x) ^ 2)
    (hJ : ∀ μ x, IsInteriorBond S Z μ x →
      vectorBlockSpacing S x ^ 3 * ‖current (PairConcrete.aC S) hG U μ x‖ ≤ t) :
    RetainedBaseFieldBounds (S := S) hG Z U t := by
  intro j _
  have hsp := Lattices.sp_pos S.Lpos (k := S.k) j
  have ha0 := SequenceAverages.a0_pos S
  refine ⟨fun μ ν x hP => ?_, fun μ x hx hx' hSix => ?_⟩
  · by_cases hμν : μ = ν
    · subst hμν
      rw [LatticePaths.plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
      positivity
    have hPZ : PlaqIn Z μ ν x := ⟨hP.1.1, hP.2.1.1, hP.2.2.1.1, hP.2.2.2.1⟩
    have hle := sp_le_vectorBlockSpacing S hP.1.2
    have hv := vectorBlockSpacing_pos S x
    refine (hPl μ ν x hμν hPZ).trans (mul_le_mul_of_nonneg_left ?_ ht)
    have : SequenceAverages.a0 S / vectorBlockSpacing S x ≤ SequenceAverages.a0 S / sp S.L S.k j :=
      div_le_div_of_nonneg_left ha0.le hsp hle
    exact pow_le_pow_left₀ (by positivity) this 2
  · have hI : IsInteriorBond S Z μ x :=
      ⟨⟨hx.1, hx'.1⟩, fun ν hν => ⟨plaqIn_swap (hSix ν hν).1, plaqIn_swap (hSix ν hν).2⟩⟩
    have hle := sp_le_vectorBlockSpacing S hx.2
    have hv := vectorBlockSpacing_pos S x
    have h1 := hJ μ x hI
    have h2 : ‖current (PairConcrete.aC S) hG U μ x‖ ≤ t / vectorBlockSpacing S x ^ 3 := by
      rw [le_div_iff₀ (by positivity), mul_comm]; exact h1
    refine h2.trans (div_le_div_of_nonneg_left ht (by positivity) (pow_le_pow_left₀ hsp.le hle 3))

end WalkFamilies
end CoreLean

end
