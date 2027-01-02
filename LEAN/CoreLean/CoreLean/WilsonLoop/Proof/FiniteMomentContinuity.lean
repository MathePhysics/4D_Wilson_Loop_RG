module

import CoreLean.WilsonLoop.Core.FamilyPolarisation
public import CoreLean.WilsonLoop.Proof.FamilyCoefficientChain

/-!
# Continuity of the sum of two family moments on a fixed torus

## Main statements

* `continuous_polarisationBeta_comp_of_continuous_iteratedFDeriv` passes continuity of the
  complex Hessian at zero to the moment along a fixed real linear map.
* `continuous_polarisationBeta_comp_of_analyticOnNhd` obtains this continuity from a bound
  on a common ball of complex fields and parameter continuity at its real points.
* `DensityConstants.continuous_add_familyCoeff` proves continuity of the sum of the two
  moments used on the space of extended histories in [WL] `prop:coefficients`(ii).

## Implementation notes

The two totals at the minimal configurations are represented near zero up to constants
which may depend on the parameter. Remove the constants and use additivity before applying
Core `lem:parameter-continuity`. This needs a bound and real-point continuity only for the
sum. The parameter space need only be topological.

In a presentation by Core `def:polarisation`, the map `u` can incorporate both the map
`zoneField` on real bond fields and the identification of complex data with Lie fields.
The choice of this map and the minimiser constants precedes the choice of history.

For [WL] `eq:beta-definition` take the subtype of histories at the next order as the
parameter space on each cover. By `continuousOn_iff_continuous_domRestrict` the conclusion
then supplies the finite continuity input of `TubeSetting.exists_secondCoeff_of_cover`
once the presentations and bounds are available on all sufficiently large covers.
The radius and the bound may depend on the cover. Passage to the limit in [WL]
`lem:infinite-volume`(iii) uses separate estimates.

## References

* [WL] `def:construction`, `eq:polarisation-coefficient`, `eq:beta-definition`, `eq:beta-split`,
  `lem:infinite-volume`, `prop:coefficients`.
* Core `def:polarisation`, `eq:coefficient`, `lem:parameter-continuity`,
  `prop:coupling-continuity`.
-/

public section

open Set Filter Metric
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open ParameterContinuity

section Moment

variable {P : Type*} [TopologicalSpace P] {d n : ℕ} [NeZero n]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Continuity in a parameter of the complex Hessian at zero implies continuity of the
moment of the restriction along a fixed real linear map (Core `def:polarisation`,
`eq:coefficient`). The differentiability is in the field variable alone. -/
theorem continuous_polarisationBeta_comp_of_continuous_iteratedFDeriv
    {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace ℂ X]
    [IsScalarTower ℝ ℂ X] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedSpace ℂ W]
    [IsScalarTower ℝ ℂ W]
    (u : (Fin (d + 2) × (Fin (d + 2) → ZMod n) → V) →L[ℝ] X)
    {F : P → X → W} (hF : ∀ p, ContDiffAt ℂ 2 (F p) 0)
    (hc : Continuous fun p ↦ iteratedFDeriv ℂ 2 (F p) 0) :
    Continuous fun p ↦ polarisationBeta (F p ∘ u) := by
  -- Evaluate on fixed directions before summing over the sites and the trace basis.
  have hpol (B B' : Fin (d + 2) × (Fin (d + 2) → ZMod n) → V) :
      Continuous fun p ↦ polarisation (F p ∘ u) B B' := by
    refine (hc.eval (continuous_const (y := ![u B, u B']))).congr fun p ↦ ?_
    exact (polarisation_eq_iteratedFDeriv_of_eventuallyEq_comp u (hF p)
      (Eventually.of_forall fun _ ↦ rfl) B B').symm
  unfold polarisationBeta polarisationMoment polarisationKernel polarisationCoeff
  refine continuous_finsetSum _ fun x _ ↦ Continuous.const_smul ?_ _
  refine Continuous.const_smul ?_ _
  exact continuous_finsetSum _ fun i _ ↦ hpol _ _

/-- The finite moment of a bounded analytic family on a ball of complex Lie fields is
continuous in the parameter if its values at real fields are continuous in the parameter.
This is the differentiation step of Core `prop:coupling-continuity`, with the analytic
representatives, uniform bound and real-point continuity assumed here. -/
theorem continuous_polarisationBeta_comp_of_analyticOnNhd
    {N : ℕ} {G : GaugeGroup N} {hG : IsClosed G.mats} {I : Type*} [Fintype I]
    (u : (Fin (d + 2) × (Fin (d + 2) → ZMod n) → V) →L[ℝ] LieField (ι := I) G hG)
    {F : P → LieField (ι := I) G hG → ℂ} {r K : ℝ} (hr : 0 < r)
    (hF : ∀ p, AnalyticOnNhd ℂ (F p) (ball 0 r))
    (hb : ∀ p, ∀ Z ∈ ball 0 r, ‖F p Z‖ ≤ K)
    (hc : ∀ Z ∈ ball (0 : LieField (ι := I) G hG) r,
      (∀ i, Z.val i ∈ G.lie) → Continuous fun p ↦ F p Z) :
    Continuous fun p ↦ polarisationBeta (F p ∘ u) := by
  have h0 : (0 : LieField (ι := I) G hG) ∈ ball 0 r := mem_ball_self hr
  refine continuous_polarisationBeta_comp_of_continuous_iteratedFDeriv u (F := F)
    (fun p ↦ (hF p 0 h0).contDiffAt) ?_
  -- The real slice of the ball contains zero and is relatively open.
  let S := {Z : LieField (ι := I) G hG | Z ∈ ball 0 r ∧ ∀ i, Z.val i ∈ G.lie}
  have hS : S.Nonempty := ⟨0, h0, fun _ ↦ G.zero_mem_lie⟩
  have hSo : ∀ Z ∈ S, ∃ ε > 0, ∀ Y : LieField (ι := I) G hG,
      (∀ i, Y.val i ∈ G.lie) → ‖Y - Z‖ < ε → Y ∈ S := by
    intro Z hZ
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball Z hZ.1
    exact ⟨ε, hε, fun Y hY h ↦ ⟨hsub (by rwa [mem_ball, dist_eq_norm]), hY⟩⟩
  -- The parameter space may be empty, in which case the bound need not be nonnegative.
  have hD := (parameter_continuity G hG (D := ball 0 r) (V := S) (F := F)
    isOpen_ball (convex_ball _ _)
    (fun _ h ↦ h.1) (fun _ h ↦ h.2) hS hSo hF (le_max_right K 0)
    (fun p Z hZ ↦ (hb p Z hZ).trans (le_max_left _ _))
    (fun Z hZ ↦ hc Z hZ.1 hZ.2) 2).2
  -- Evaluate the jointly continuous Hessian at the trivial field.
  let z : ball (0 : LieField (ι := I) G hG) r := ⟨0, h0⟩
  exact hD.comp (f := fun p : P ↦ (p, z)) (continuous_id.prodMk continuous_const)

end Moment

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The sum of the two finite moments of [WL] `prop:coefficients`(ii) is continuous on
the parameter space of a fixed torus. The presentations of the totals near zero are
assumed here (expected from Core `def:polarisation` at the minimal configurations), as are
analyticity on a common ball, a uniform bound on the sum and continuity of the sum at
real data (expected from Core `prop:coupling-continuity`). The additive constants need
no parameter regularity. Taking `Ec = 0` and `Fc = 0` gives continuity of a single moment. -/
theorem DensityConstants.continuous_add_familyCoeff
    {C : CubeSystem} (c : DensityConstants C G) {j : ℕ} (hj : j + 1 ≤ C.k)
    {P : Type*} [TopologicalSpace P] {I : Type*} [Fintype I]
    (E Ec : P → RegularFamily N (C.pi (j + 1) hj) (C.cells (j + 1) hj))
    (u : (Fin 4 × Site (C.cellNum (j + 1)) → GaugeGroup.LieSpace c.hG) →L[ℝ]
      LieField (ι := I) G G.isClosed_mats)
    (F Fc : P → LieField (ι := I) G G.isClosed_mats → ℂ)
    {r K : ℝ} (hr : 0 < r)
    (hF : ∀ p, AnalyticOnNhd ℂ (F p) (ball 0 r))
    (hFc : ∀ p, AnalyticOnNhd ℂ (Fc p) (ball 0 r))
    (hb : ∀ p, ∀ Z ∈ ball 0 r, ‖F p Z + Fc p Z‖ ≤ K)
    (hc : ∀ Z ∈ ball (0 : LieField (ι := I) G G.isClosed_mats) r,
      (∀ i, Z.val i ∈ G.lie) → Continuous fun p ↦ F p Z + Fc p Z)
    (he : ∀ p, ∃ a b : ℂ,
      (∀ᶠ B in 𝓝 0, c.familyTotal hj (E p) B = F p (u B) + a) ∧
      (∀ᶠ B in 𝓝 0, c.familyTotal hj (Ec p) B = Fc p (u B) + b)) :
    Continuous fun p ↦ c.familyCoeff hj (E p) + c.familyCoeff hj (Ec p) := by
  have hsum := continuous_polarisationBeta_comp_of_analyticOnNhd (d := 2) u
    (F := fun p ↦ F p + Fc p) hr (fun p ↦ (hF p).add (hFc p)) hb hc
  refine hsum.congr fun p ↦ ?_
  obtain ⟨a, b, ha, hb'⟩ := he p
  -- Each moment reads only the germ modulo constants.
  rw [c.familyCoeff_eq_polarisationBeta_familyTotal, c.familyCoeff_eq_polarisationBeta_familyTotal,
    polarisationBeta_congr ha, polarisationBeta_congr hb',
    polarisationBeta_add_const, polarisationBeta_add_const]
  have hcomp (f : LieField (ι := I) G G.isClosed_mats → ℂ)
      (hf : AnalyticOnNhd ℂ f (ball 0 r)) : ContDiffAt ℝ 2 (f ∘ u) 0 :=
    contDiffAt_real_of_eventuallyEq_comp u (hf 0 (mem_ball_self hr)).contDiffAt
      (Eventually.of_forall fun _ ↦ rfl)
  exact polarisationBeta_add (d := 2) (hcomp _ (hF p)) (hcomp _ (hFc p))

end CoreLean.WilsonLoop
