module

public import CoreLean.WilsonLoop.Core.CutoffIntegralBound
public import CoreLean.WilsonLoop.ForMathlib.Probability.GaussianFormSmul

/-!
# The fluctuation integral in the physical variable

In the torus identity of Core `thm:small-field-step`(iii), the fluctuation integral contains
the cut-off `∏ b, χ (g * ‖A b‖)`. Even the sharp cut-off is allowed. To vary the coupling
we use the physical variable `a = g • A` of the proof of Core `prop:coupling-continuity`.
The cut-off in this variable is independent of the coupling. This is the integral needed for
the continuity of the first coefficients in [WL] `prop:coefficients`(ii).

## Main statements

* `fluctIntegral_eq_fluctIntegral_one` replaces the coupling by one, the form `Q` by `g⁻² Q`
  and the exponent `X` by `a ↦ X (g⁻¹ • a)`.
* `analyticAt_fluctIntegral_coupling` gives real analyticity in a common parameter of the
  coupling, the form and the exponent.
* `analyticAt_log_fluctIntegral_coupling` gives the same conclusion for the logarithm in the
  step functional.

## Implementation notes

The Gaussian measure is normalised. Only the form in this measure changes under the
substitution. The separate Gaussian normalisation in `eq:step-torus-identity` is unchanged.
The form need only be analytic when evaluated at each fixed field. For the rescaled
form this amounts to analyticity of `p ↦ (g p ^ 2)⁻¹ * Q p a` for each `a`.

We apply `analyticAt_fluctIntegral` with coupling one on the fixed compact set of physical
fields with `‖a b‖ ≤ t` at each bond. At each point of this set we ask for analyticity
in a neighbourhood in parameter and field space. This avoids any regularity assumption on
the moving boundary of the cut-off.

For the sharp cut-off `χ = 1[· < t]` the exponent hypothesis still includes fields
with `‖a b‖ = t` at some bond. Compactness of the closed domain is what allows the
analyticity theorem for the integral to give a single neighbourhood of `p₀`.

## References

* Core `eq:step-torus-identity`, `thm:small-field-step`(iii), (v), `prop:coupling-continuity`.
* [WL] `prop:coefficients`(ii).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type*} [Fintype β]

/-! ### Change of variables -/

/-- Scaling a fluctuation by `c` multiplies the coupling in the cut-off of Core
`eq:step-torus-identity` by `|c|`. -/
theorem fluctCutoff_smul (χ : ℝ → ℝ) (g c : ℝ) (A : β → LieSpace hG) :
    fluctCutoff hG χ g (c • A) = fluctCutoff hG χ (g * |c|) A := by
  simp only [fluctCutoff, Pi.smul_apply, map_smul, norm_smul, Real.norm_eq_abs, mul_assoc]

/-- In the physical field `g • A` the integrand of Core `eq:step-torus-identity` has
coupling one in its cut-off. Only the argument of the exponent has to be rescaled. -/
theorem fluctIntegrand_one_smul {g : ℝ} (hg : 0 < g) (χ : ℝ → ℝ)
    (X : (β → LieSpace hG) → ℝ) (A : β → LieSpace hG) :
    fluctIntegrand χ 1 (fun a ↦ X (g⁻¹ • a)) (g • A) = fluctIntegrand χ g X A := by
  rw [fluctIntegrand, fluctCutoff_smul, abs_of_pos hg, one_mul, inv_smul_smul₀ hg.ne']
  rfl

/-- The fluctuation integral in the physical variable `a = g • A` (Core
`prop:coupling-continuity`). The Jacobian of the change of variables cancels in the
normalised Gaussian measure. The identity holds for arbitrary forms, cut-offs and exponents. -/
theorem fluctIntegral_eq_fluctIntegral_one (Q : QuadraticForm ℝ (β → LieSpace hG))
    (χ : ℝ → ℝ) {g : ℝ} (hg : 0 < g) (X : (β → LieSpace hG) → ℝ) :
    fluctIntegral Q χ g X =
      fluctIntegral ((g ^ 2)⁻¹ • Q) χ 1 (fun a ↦ X (g⁻¹ • a)) := by
  rw [fluctIntegral, fluctIntegral, ← integral_comp_smul_gaussianOfForm Q hg.ne']
  exact integral_congr_ae (.of_forall fun A ↦ (fluctIntegrand_one_smul hg χ X A).symm)

variable {χ : ℝ → ℝ} {t : ℝ}

/-- Positivity of the fluctuation integral of Core `eq:step-torus-identity` from continuity
of the exponent on the closed set of physical fields carrying the cut-off. -/
theorem fluctIntegral_pos_of_continuousOn_inv_smul {Q : QuadraticForm ℝ (β → LieSpace hG)}
    (hQ : Q.PosDef) (hχ : IsStepCutoff χ t) {g : ℝ} (hg : 0 < g)
    {X : (β → LieSpace hG) → ℝ}
    (hX : ContinuousOn (fun a ↦ X (g⁻¹ • a)) (fluctDomain hG 1 t)) :
    0 < fluctIntegral Q χ g X := by
  rw [fluctIntegral_eq_fluctIntegral_one Q χ hg]
  have hscaled : ((g ^ 2)⁻¹ • Q).PosDef := hQ.smul (inv_pos.mpr (pow_pos hg 2))
  exact fluctIntegral_pos hscaled hχ zero_le_one
    (integrable_fluctIntegrand_of_continuousOn hχ zero_lt_one hX)

/-! ### Analytic dependence on the coupling -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}
  {g : E → ℝ} {Q : E → QuadraticForm ℝ (β → LieSpace hG)} {X : E → (β → LieSpace hG) → ℝ}
  (hχ : IsStepCutoff χ t) (hg : AnalyticAt ℝ g p₀) (hg₀ : 0 < g p₀)
  (hQ : ∀ A, AnalyticAt ℝ (fun p ↦ Q p A) p₀) (hQ₀ : (Q p₀).PosDef)
  (hX : ∀ a ∈ fluctDomain hG 1 t, AnalyticAt ℝ
    (fun q : E × (β → LieSpace hG) ↦ X q.1 ((g q.1)⁻¹ • q.2)) (p₀, a))

include hχ hg hg₀ hQ hQ₀ hX

/-- The fluctuation integral is analytic in a parameter of the coupling, form and exponent.
The exponent must be jointly analytic in the parameter and physical field over `p₀` on the
closed cut-off domain. Positivity of the coupling and positive definiteness of the form
are required only at `p₀`.

This is an analytic tool for the proof of Core `prop:coupling-continuity`. The proposition
asserts continuity over a metric space of systems with continuous `g` and `β_j`
and is proved with `thm:small-field-step`(v) and tools T1, T2.
For [WL] `prop:coefficients`(ii) the old action
is analytic in the finite parameter `(g₀,…,gₙ, β₁,…,βₙ)`. We compose with the continuous map
from histories to this parameter, since the earlier coefficients are only continuous in
the history. -/
theorem analyticAt_fluctIntegral_coupling :
    AnalyticAt ℝ (fun p ↦ fluctIntegral (Q p) χ (g p) (X p)) p₀ := by
  have hscaled (a : β → LieSpace hG) :
      AnalyticAt ℝ (fun p ↦ ((g p ^ 2)⁻¹ • Q p) a) p₀ :=
    ((hg.pow 2).inv (pow_ne_zero 2 hg₀.ne')).mul (hQ a)
  have hI : AnalyticAt ℝ (fun p ↦ fluctIntegral ((g p ^ 2)⁻¹ • Q p) χ 1
      (fun a ↦ X p ((g p)⁻¹ • a))) p₀ :=
    analyticAt_fluctIntegral hχ zero_lt_one (Q := fun p ↦ (g p ^ 2)⁻¹ • Q p)
      hscaled (hQ₀.smul (inv_pos.mpr (pow_pos hg₀ 2))) (X := fun p a ↦ X p ((g p)⁻¹ • a)) hX
  -- The change of variables is valid throughout a neighbourhood of the base point.
  refine hI.congr ?_
  filter_upwards [hg.continuousAt.eventually (lt_mem_nhds hg₀)] with p hp
  exact (fluctIntegral_eq_fluctIntegral_one (Q p) χ hp (X p)).symm

/-- The logarithm of the fluctuation integral, the fluctuation part
of the step functional in Core `eq:step-torus-identity`, is analytic under the same hypotheses.

This is an analytic tool in the finite parameter `(g₀,…,gₙ, β₁,…,βₙ)` for the proof of
Core `prop:coupling-continuity`. The proposition asserts continuity over a metric space of
systems with continuous `g` and `β_j`
and is proved with `thm:small-field-step`(v) and tools T1, T2.
For [WL] `prop:coefficients`(ii), analyticity of the old action in these coordinates
allows us to take field derivatives before composing with the continuous map from
histories. The functions `β_j` of the history need only be continuous. -/
theorem analyticAt_log_fluctIntegral_coupling :
    AnalyticAt ℝ (fun p ↦ Real.log (fluctIntegral (Q p) χ (g p) (X p))) p₀ := by
  have hcont : ContinuousOn (fun a ↦ X p₀ ((g p₀)⁻¹ • a)) (fluctDomain hG 1 t) :=
    fun a ha ↦
      ((hX a ha).continuousAt.comp' (Continuous.prodMk_right p₀).continuousAt).continuousWithinAt
  have hpos : 0 < fluctIntegral (Q p₀) χ (g p₀) (X p₀) :=
    fluctIntegral_pos_of_continuousOn_inv_smul hQ₀ hχ hg₀ hcont
  exact (analyticAt_log hpos).comp_of_eq
    (analyticAt_fluctIntegral_coupling hχ hg hg₀ hQ hQ₀ hX) rfl

end CoreLean.WilsonLoop
