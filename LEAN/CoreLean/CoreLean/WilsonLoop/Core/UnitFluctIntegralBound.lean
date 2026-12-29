module

public import CoreLean.WilsonLoop.Core.CutoffIntegralBound
public import CoreLean.WilsonLoop.Core.UnitFluctIntegral
public import CoreLean.WilsonLoop.Core.UnitGaussianNormalisation

/-!
# Measurability and a bound for the unit fluctuation integral

The cut-off in Core `eq:step-torus-identity` restricts the integral to the fields satisfying
`g ‖A(b)‖ ≤ t` at every bond. For arbitrary unit data, only the values of the exponent on
this domain enter the measurability hypothesis and the bound.

## Main statements

* `UnitFluctData.measurable_integral` gives measurability for families with fixed fluctuation
  bonds and coupling.
* `UnitFluctData.unitGaussianNormalisation_mul_integral_le` bounds the product of the Gaussian
  normalisation and the integral by the central factor times `e^C` times the domain volume.

## Implementation notes

Identifying the fluctuation bonds with a fixed set puts the parameter integrals on a common
space. The bound uses the change of variables in [WL] `lem:zero-coupling-family` before
applying the cut-off estimate to the exponent less half the quadratic form.

## References

* Core `def:unit-form`, `eq:step-torus-identity`.
* [WL] `eq:gaussian-normalisation`, `lem:zero-coupling-family`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-- **The unit fluctuation integral is Borel in a parameter** (Core,
`eq:step-torus-identity`). The coupling and the set `T` of fluctuation bonds are fixed.
The form is jointly Borel in the parameter and the fluctuation, and the exponent is jointly
Borel on the set which carries the cut-off. -/
theorem UnitFluctData.measurable_integral [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)] {α : Type*} [MeasurableSpace α]
    (D : α → UnitFluctData G L m) {T : Finset (Fin 4 × Site (L * m))} {g t : ℝ} {χ : ℝ → ℝ}
    (hT : ∀ x, (D x).d.sets.starBonds = T) (hg : ∀ x, (D x).g = g) (hχ : IsStepCutoff χ t)
    (hΓ : Measurable fun p : α × (T → LieSpace hG) ↦ unitRealForm hG (D p.1).d T p.2)
    (hX : Measurable ((Prod.snd ⁻¹' fluctDomain hG g t).domRestrict
      fun p : α × (T → LieSpace hG) ↦ (D p.1).exponent hG ((hT p.1).symm ▸ p.2))) :
    Measurable fun x ↦ (D x).integral hG χ := by
  have key (d : UnitFluctData G L m) (S : Finset (Fin 4 × Site (L * m)))
      (h : d.d.sets.starBonds = S) :
      d.integral hG χ = fluctIntegral (unitRealForm hG d.d S) χ d.g
        (fun A ↦ d.exponent hG (h.symm ▸ A)) := by
    subst S
    rfl
  simp_rw [fun x ↦ key (D x) T (hT x), hg]
  exact measurable_fluctIntegral hχ hΓ hX

/-- **The normalisation times the fluctuation integral on the unit lattice** (Core,
`eq:step-torus-identity`, [WL] `eq:gaussian-normalisation`). If the exponent less half the form is
bounded above by `C` on the cut-off domain, cancellation of the Gaussian density gives the
bound `z e^C |𝒜|`, where `z` is the central factor. -/
theorem UnitFluctData.unitGaussianNormalisation_mul_integral_le [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)]
    (D : UnitFluctData G L m) (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsRealUnitAverage G D.d.r L D.d.config D.d.sets.coarse)
    {χ : ℝ → ℝ} {t C : ℝ} (hχ : IsStepCutoff χ t) (hg : 0 < D.g)
    (hC : ∀ A ∈ fluctDomain hG D.g t, D.exponent hG A -
      unitRealForm hG D.d D.d.sets.starBonds A / 2 ≤ C) :
    unitGaussianNormalisation hG D.d * D.integral hG χ ≤
      centralFactor hG D.d.r L D.d.config D.d.sets.coarse *
        (Real.exp C * volume.real (fluctDomain hG (β := D.d.sets.starBonds) D.g t)) := by
  have : NeZero m := ⟨by omega⟩
  rw [unitGaussianNormalisation_eq hL hm hV, mul_assoc]
  exact mul_le_mul_of_nonneg_left (integral_exp_mul_fluctIntegral_le hχ hg hC)
    (centralFactor_nonneg hG _)

end CoreLean.WilsonLoop
