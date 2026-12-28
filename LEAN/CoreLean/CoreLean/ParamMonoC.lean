module

public import CoreLean.RetainedTripleSetCubicLocality
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-!
# The function with parameters does not depend on the set with which it is formed, C: the gradient

For two sets `Z' ⊆ Z`, the trace gradients of two potentials, on `Z` and on `Z'`, agree at the bonds of `Z'` if the
potentials agree near the point among the forms supported in `Z'` (`gradient_mono`): the proof of
`retainedTripleSet_gradient_congr_of_potential`, with the rays in the space of `Z'` and the compression onto `Z'`.
* `piF1_piF1_sub`, `gradient_mono`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology PairConcrete ConcretePairing

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Space[" hG "," Z "]" => retainedTripleFineSpace hG Z
local notation "Rows[" Z "]" => (retainedTripleSetRows (S := S) Z → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

omit [NeZero N] in
theorem piF1_piF1_sub {n : ℕ} {Ω Ω' : Set (Site n)} (h : Ω' ⊆ Ω) (A : Form1 N n) :
    piF1 hG Ω' (piF1 hG Ω A) = piF1 hG Ω' A := by
  funext μ x
  by_cases hx : x ∈ bondsOf Ω' μ
  · have hx' : x ∈ bondsOf Ω μ := ⟨h hx.1, h hx.2⟩
    simp [piF1, Set.indicator_apply, hx, hx', piProj_idem]
  · simp [piF1, Set.indicator_apply, hx]

/-- **The gradients on `Z` and on `Z'` agree at the bonds of `Z'`** if the potentials agree near the point among the
forms supported in `Z'`. -/
theorem gradient_mono {Z Z' : Set Torus} (hZ : Z' ⊆ Z) (V : Cfg) (J : Forms)
    (op : RetainedTripleSetOperators (S := S) hG Z) (op' : RetainedTripleSetOperators (S := S) hG Z')
    (D : Forms → Rows[Z]) (D' : Forms → Rows[Z']) (A : Space[hG,Z]) (A' : Space[hG,Z']) (hAA : A.val = A'.val)
    (hEq : ∀ᶠ B : Space[hG,Z'] in 𝓝 A',
      retainedTripleSetPotential hG Z V J op D B.val = retainedTripleSetPotential hG Z' V J op' D' B.val)
    (hAn : AnalyticAt ℂ D A.val) (hAn' : AnalyticAt ℂ D' A'.val) :
    retainedTripleCompress hG Z' (retainedTripleSetGradient hG Z V J op D A).val =
      retainedTripleSetGradient hG Z' V J op' D' A' := by
  let P := piF1 hG (S.ef ⁻¹' Z')
  let a := retainedLieProjection hG A.val
  let f (B : Lie[hG]) := retainedTripleSetPotential hG Z V J op D B.val
  let f' (B : Lie[hG]) := retainedTripleSetPotential hG Z' V J op' D' B.val
  let g := retainedPotentialGradient hG f a
  let g' := retainedPotentialGradient hG f' a
  have ha : a.val = A.val :=
    congrArg Subtype.val (retainedLieProjection_self hG ⟨A.val, retainedTripleFineSpace_mem_lie hG Z A⟩)
  have ha' : retainedLieProjection hG A'.val = a := by rw [← hAA]
  have hF : AnalyticAt ℂ f a := retainedTripleSet_potential_analytic hG Z V J op D a (by rwa [ha])
  have hF' : AnalyticAt ℂ f' a := retainedTripleSet_potential_analytic hG Z' V J op' D' a (by rw [ha, hAA]; exact hAn')
  apply Subtype.ext
  change piF1 hG (S.ef ⁻¹' Z') (piF1 hG (S.ef ⁻¹' Z) g) =
    piF1 hG (S.ef ⁻¹' Z') (retainedPotentialGradient hG f' (retainedLieProjection hG A'.val))
  rw [piF1_piF1_sub (Set.preimage_mono hZ), ha']
  change P g = P g'
  apply sub_eq_zero.1
  apply (ConcretePairing.pairForm1_nondegenerate (a0_pos S)).1
  intro W
  let B := retainedTripleCompress hG Z' W
  let b : Lie[hG] := ⟨B.val, retainedTripleFineSpace_mem_lie hG Z' B⟩
  have hMap : Tendsto (fun t : ℂ => A' + t • B) (𝓝 0) (𝓝 A') := by
    have hC : Continuous (fun t : ℂ => A' + t • B) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using (hC.continuousAt (x := (0 : ℂ))).tendsto
  have hRay : (fun t : ℂ => f (a + t • b)) =ᶠ[𝓝 0] fun t => f' (a + t • b) := by
    filter_upwards [hMap.eventually hEq] with t ht
    change retainedTripleSetPotential hG Z V J op D (a.val + t • b.val) =
      retainedTripleSetPotential hG Z' V J op' D' (a.val + t • b.val)
    rw [ha, hAA]
    exact ht
  have hG₀ := retainedPotentialGradient_direction hG hF b
  have hG₁ := retainedPotentialGradient_direction hG hF' b
  have hPair := hRay.deriv_eq
  rw [hG₀.deriv, hG₁.deriv] at hPair
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
  rw [CriticalSequence.piF1_symm hG (S.ef ⁻¹' Z'), CriticalSequence.piF1_symm hG (S.ef ⁻¹' Z')]
  rw [ConcretePairing.pairForm1_symm (aC S) g, ConcretePairing.pairForm1_symm (aC S) g']
  exact hPair

end WalkFamilies
end CoreLean
