module

public import CoreLean.WilsonLoop.Core.DensityAxialBackground
public import CoreLean.WilsonLoop.Core.StepGaussianWeight
public import CoreLean.WilsonLoop.Core.TermExponent

@[expose] public section

/-!
# The inner exponent and the inner integral of a step — `def:inner-integral`

The step of a term of a density of the order `n` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:step-term`) integrates the exponent of the term at the background `U_n(A)` of the field
`eq:step-field`.  The proof of `lem:step-term` ("The Gaussian weight") writes the product of the
function `Φ = e^{𝒲(U_n) - E}` of the term, of the weight `e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)}` of the
gauge fixing and of the Jacobian ratio `𝒥 / 𝒥|_{A=0}` as the Gaussian weight of the step times
`e^{𝒲(U_{n+1}) - E + Θ(A)}`, with the exponent `Θ` of `eq:inner-exponent`; the integral over the
inner fluctuation of this weight is the inner integral `𝖨` of `eq:inner-integral`.  This file
defines these objects at the data of a step (`HistoryTests.BoundaryChangeStep`) and proves the
identity.

## Main definitions

In the namespace `HistoryTests.BoundaryChangeStep`, for a step `S`:
* `S.stepField A`: the field `eq:step-field`; `S.fieldData A`: the data of the step with that
  field on the layer `n`;
* `S.oldBackground A`: the configuration `U_n(A)`, the background of the old label at
  `S.fieldData A` (`Label.backgroundField`);
* `S.gaugeFixing A`: `𝐆(Γ_{n+1}, V_n(A))`; `S.jacobianRatio A`: `𝒥 / 𝒥|_{A=0}`;
* `S.fluctRemainder A`: the remainder `𝐏^{(n)}(g_n; A)` (`def:fluctuation-remainder`);
* `S.innerExponent t c D x A`: `Θ(A)` (`eq:inner-exponent`);
* `S.innerIntegral Λ ϑ Θ A^out`: `𝖨` (`eq:inner-integral`), for every exponent `Θ`.

## Main statements

* `CoreTerm.IsDensityTerm.backgroundField_eq_oldBackground`: the background of a term whose
  background is that of its label (`CoreTerm.HasAxialBackground`), at the data with the field
  `eq:step-field` at the scale `n`, is `U_n(A)`.
* `CoreTerm.IsDensityTerm.exponent_eq_exponentAt_oldBackground`: there the exponent of the term is
  `𝒲(U_n(A)) - E`, so that `Φ(V_n(A)) = e^{𝒲(U_n(A)) - E}` where `Φ` does not vanish.
* `HistoryTests.BoundaryChangeStep.neg_half_gaussForm_add_fluctRemainder`: `eq:fluctuation-weight`.
* `HistoryTests.BoundaryChangeStep.im_fluctRemainder`: `𝐏^{(n)}` is real at real `A`.
* `HistoryTests.BoundaryChangeStep.neg_half_gaussForm_add_innerExponent`:
  `-½⟨A, Γ A⟩ + Θ(A) = (𝒲(U_n(A)) - E) - (𝒲(U_{n+1}) - E) - g_n^{-2} 𝐆 + log(𝒥/𝒥|_{A=0})`.
* `HistoryTests.BoundaryChangeStep.stepGaussian_eq`: **the identity of the proof of
  `lem:step-term`**,
  `e^{𝒲(U_n(A)) - E} e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)} 𝒥/𝒥|_{A=0}
    = e^{𝒲(U_{n+1}) - E} exp(-½⟨A, Γ A⟩ + Θ(A))`.
  Its hypothesis `𝒥/𝒥|_{A=0} > 0` is discharged at the step of a fibre of the step identity by
  `HistoryTests.StepIdentitySetting.jacobianRatio_fibreStep_pos` (`Core/StepFibre.lean`), from
  `StepIdentitySetting.stepJacobianRatio_pos`.

## Implementation notes

* **The remainder `𝐏^{(n)}`.**  The Core defines `𝐏^{(n)}` by the explicit formula
  `eq:fluctuation-remainder`, for `𝔤^c`-valued `A` at a general pair `(U, J(U))`
  (`lem:remainder-local`), and derives `eq:fluctuation-weight` from it.  Here `𝐏^{(n)}` is
  *defined* as the remainder of `eq:fluctuation-weight` at the field of the step, for real `A` and
  at the pair `(U_{n+1}, J(U_{n+1}))` of the step, so that the identity holds by definition
  (`neg_half_gaussForm_add_fluctRemainder`); `Real.log` gives a junk value where
  `𝒥/𝒥|_{A=0} ≤ 0`.  It is complex-valued and real at real `A` (`im_fluctRemainder`).  That it
  equals the explicit formula is owed as a theorem once its ingredients (`h`, `D̃`, `σ`, `𝖶`, `𝐆₃`,
  `H₁`, `Δ₁`) have Lean; `lem:remainder-local` will need that formula.
* **Two exponents.**  The Core writes `𝒲` for the exponent `𝒲 - E` of `lem:step-term`
  (`CoreTerm.exponentAt`, the action at the position-dependent coupling `g_n(·)` included, the
  constant `E` subtracted) and `𝒲_n` for the exponent of `def:inner-integral`
  (`CoreTerm.reducedExponentAt`, the action at `g_n(·)^{-2} - g_n^{-2}`, no constant).  They differ
  by `E + g_n^{-2} A(U)` (`CoreTerm.reducedExponentAt_eq`); `Θ` is formed with `𝒲_n`.
* **`U_n(A)`** is the background of the old label at the data with the field `eq:step-field` on
  the layer `n` (`oldBackground`): the background which the term has at that field when its
  background is that of its label (`IsDensityTerm.backgroundField_eq_oldBackground`).  It is not a
  new minimiser.  At the order `0` it is the field itself, the background of the terms of `ϱ₀`
  being their datum `V₀` (`IsDensityTerm.background_eq_data`).  Its measurability in `A` is left
  to the construction: `HistoryTests.stepField` is continuous on its domain only.
* **`𝖨` for every exponent.**  `innerIntegral` takes the exponent `Θ` as an argument, so that the
  Gaussian algebra of the inner integral does not depend on the definition of `𝐏^{(n)}`; the
  exponent of a term is `innerExponent`.  It is a function of the outer *field* `A^out`, as in
  `def:inner-integral`; at the outer variable `A'^out` of a step it is read at
  `S.outerField Λ A'^out` (`BoundaryChangeConstants.Holds.regionInnerIntegral_eq`).  The threshold
  `ϑ` of the characteristic functions is a parameter (the Core: `ϑ_n`).
* **The couplings.**  The step carries its coupling `S.g`, the density its couplings `D.coupling`;
  the identity asks `S.g² = g_n²` (`D.coupling n`), which the Core's notation makes implicit.

## References

* Core, `def:inner-integral`, `eq:inner-exponent`, `eq:inner-integral`,
  `def:fluctuation-remainder`, `eq:fluctuation-weight`, `eq:step-gaussian`, `lem:step-term` and
  its proof ("The Gaussian weight"), `def:density`, `def:other-terms`(ii), `eq:step-field`,
  `eq:jacobian`, `lem:remainder-local`.
-/

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The objects of the Gaussian weight of a step -/

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-- **The field `eq:step-field` of a step** (Core, `thm:step-identity`): `V_n(A)`, the field
`exp(i[g_n C A - h D̃(g_n C A)]) V^{(n)}` on `𝖻(Ω_{n+1})`, `V_n` off it
(`HistoryTests.stepField`), at the field `W = M(V_n)` on `𝖼(Ω_{n+1})` (`coarseField`) and the
field `V^{out}_n = V_n` of the step. -/
def stepField (A : S.unitBonds → LieSpace S.P.hG) : GField G (C.cellNum n) :=
  HistoryTests.stepField H ℓ S.hLR σ.region S.W.sites S.V S.g A S.coarseField S.Vn

/-- **The data of a step at the field `eq:step-field`**: the data `V` of the step with the field
`V_n(A)` (`stepField`) on the layer `n`. -/
def fieldData (A : S.unitBonds → LieSpace S.P.hG) : Data G C.toScales :=
  Function.update S.V n (S.stepField A)

theorem fieldData_eq (A : S.unitBonds → LieSpace S.P.hG) :
    S.fieldData A = Function.update S.V n (S.stepField A) :=
  rfl

@[simp]
theorem fieldData_self (A : S.unitBonds → LieSpace S.P.hG) : S.fieldData A n = S.stepField A :=
  Function.update_self ..

@[simp]
theorem fieldData_of_ne (A : S.unitBonds → LieSpace S.P.hG) {k : ℕ} (hk : k ≠ n) :
    S.fieldData A k = S.V k :=
  Function.update_of_ne hk ..

/-- **The configuration `U_n(A)`** (Core, `def:inner-integral`, the proof of `lem:step-term`): the
minimal configuration of the sequence of the old label `ℓ` for the data with the field
`eq:step-field` at the scale `n` (`fieldData`), in the axial gauge of the rule of the tests,
continued off `W⁺` by `V₀` (`Label.backgroundField`; at the order `0`, the field itself).  It is
the background of the old term at that field, not a new minimiser: a term whose background is the
background of its label at its data has the background `U_n(A)` at a field whose data are those of
the step with `V_n(A)` on the layer `n` (`CoreTerm.IsDensityTerm.backgroundField_eq_oldBackground`).
-/
def oldBackground (A : S.unitBonds → LieSpace S.P.hG) : GField G C.size :=
  ℓ.backgroundField H.cubeTest H.𝔱 (S.fieldData A)

/-- **The gauge-fixing function `𝐆(Γ_{n+1}, V_n(A))` of a step** (Core, `eq:gauge-fixing-function`,
`eq:step-identity`): at the points `Γ_{n+1}` of `T^{(n+1)}` in `Ω_{n+1}` and the field
`eq:step-field`; `stepFieldWeight` carries `e^{-g_n^{-2} 𝐆}`. -/
def gaugeFixing (A : S.unitBonds → LieSpace S.P.hG) : ℝ :=
  H.𝔱.gaugeFixingFunction n hk
    ((C.cells (n + 1) hk).pointsIn ((C.r (n + 1) hk).unionSites σ.region))
    (S.stepField A)

/-- The weight `ζ(Ω^c_{n+1}) χ_n(Ω_n \ Ω^∼_{n+1}) e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n)}` of
`eq:step-identity` at the field `eq:step-field` of a step carries `e^{-g_n^{-2} 𝐆(Γ_{n+1}, V_n(A))}`
(`gaugeFixing`). -/
theorem stepFieldWeight_stepField (A : S.unitBonds → LieSpace S.P.hG)
    (V' : GField G (C.cellNum (n + 1))) :
    H.stepFieldWeight ℓ σ.region S.g (S.stepField A) V' =
      H.stepZeta ℓ hk S.g σ.region (S.stepField A) V' *
        H.regionTest n hk.le
          (ℓ.densityTestRegion \ (C.r (n + 1) hk).unionSites (enlarge σ.region))
          (S.stepField A) *
        Real.exp (-(1 / S.g ^ 2) * S.gaugeFixing A) :=
  rfl

/-- **The Jacobian ratio `𝒥 / 𝒥|_{A=0}` of a step** (Core, `eq:jacobian`, `eq:step-identity`):
`stepJacobianRatio` at the field `W = M(V_n)` (`coarseField`) and `V^{out}_n = V_n`. -/
def jacobianRatio (A : S.unitBonds → LieSpace S.P.hG) : ℝ :=
  H.stepJacobianRatio ℓ S.hLR σ.region S.W.sites S.V S.g A S.coarseField S.Vn

section Gaussian

variable [NeZero N]

/-- **The remainder `𝐏^{(n)}(g_n; A)` of the fluctuation at a step** (Core,
`def:fluctuation-remainder`, `eq:fluctuation-weight`), defined as the remainder of
`eq:fluctuation-weight`:
`𝐏^{(n)}(g_n; A) = -g_n⁻² [A(U_n(A)) - A(U_{n+1}) + 𝐆(Γ_{n+1}, V_n(A))] + log(𝒥 / 𝒥|_{A=0})
  + ½ ⟨A, C^*Δ^{(n)} C A⟩`,
with the coupling `g_n` of the step, `U_n(A)` (`oldBackground`), the background `U_{n+1}`
(`background`), the field `eq:step-field` and the form `Γ = C^*Δ^{(n)}C` (`gaussForm`).

This departs from the Core, which defines `𝐏^{(n)}` by the explicit formula
`eq:fluctuation-remainder` for `𝔤^c`-valued `A` at a general pair `(U, J(U))`
(`lem:remainder-local`) and derives `eq:fluctuation-weight` from it.  Here `𝐏^{(n)}` is defined
for real `A` only, at the pair `(U_{n+1}, J(U_{n+1}))` of the step, and `eq:fluctuation-weight`
holds by definition (`neg_half_gaussForm_add_fluctRemainder`); where `𝒥 / 𝒥|_{A=0} ≤ 0`, outside
the fibres of the step identity (`HistoryTests.StepIdentitySetting.stepJacobianRatio_pos`),
`Real.log` gives a junk value.  It is complex-valued, as the explicit formula on `𝔤^c` will be, and
real at real `A` (`im_fluctRemainder`).  The explicit formula is owed; the present definition will
then be the theorem `eq:fluctuation-weight` at real `A`. -/
def fluctRemainder (A : S.unitBonds → LieSpace S.P.hG) : ℂ :=
  -((S.g ^ 2)⁻¹ : ℝ) * (action (S.oldBackground A).toConfig - action S.background.toConfig +
      S.gaugeFixing A) + Real.log (S.jacobianRatio A) + S.gaussForm A / 2

/-- **`eq:fluctuation-weight` at a step** (Core, `def:fluctuation-remainder`): at the field of the
step,
`-g_n⁻² [A(U_n(A)) - A(U_{n+1}) + 𝐆(Γ_{n+1}, V_n(A))] + log(𝒥 / 𝒥|_{A=0})
  = -½ ⟨A, C^*Δ^{(n)} C A⟩ + 𝐏^{(n)}(g_n; A)`;
true by the definition of `fluctRemainder`. -/
theorem neg_half_gaussForm_add_fluctRemainder (A : S.unitBonds → LieSpace S.P.hG) :
    -(S.gaussForm A : ℂ) / 2 + S.fluctRemainder A =
      -((S.g ^ 2)⁻¹ : ℝ) * (action (S.oldBackground A).toConfig - action S.background.toConfig +
        S.gaugeFixing A) + Real.log (S.jacobianRatio A) := by
  rw [fluctRemainder]
  ring

/-- The remainder `𝐏^{(n)}(g_n; A)` is real at real `A`: the actions of the gauge fields `U_n(A)`
and `U_{n+1}` are real. -/
theorem im_fluctRemainder (A : S.unitBonds → LieSpace S.P.hG) : (S.fluctRemainder A).im = 0 := by
  have h (U : GField G C.size) : (CoreLean.action U.toConfig).im = 0 := by
    rw [← weightedAction_one]
    exact im_weightedAction_eq_zero _ U.isGaugeField_toConfig
  simp [fluctRemainder, h, -Complex.ofReal_pow]

variable (t : CoreTerm C G n) (c : DensityConstants C G) (D : DensityCouplings N C)

/-- **The exponent `Θ(A)` of the inner integral of a term** (Core, `eq:inner-exponent`):
`Θ(A) = 𝐏^{(n)}(g_n; A) + 𝒲_n(U_n(A)) - 𝒲_n(U_{n+1})`, with the remainder `fluctRemainder`, the
exponent `𝒲_n` of `def:inner-integral` (`CoreTerm.reducedExponentAt`, not the exponent `𝒲 - E` of
`lem:step-term`, `CoreTerm.exponentAt`) at the field `x` of the term, the configuration `U_n(A)`
(`oldBackground`) and the background `U_{n+1}` (`background`) of the step. -/
def innerExponent (x : t.Field) (A : S.unitBonds → LieSpace S.P.hG) : ℂ :=
  S.fluctRemainder A + t.reducedExponentAt c D x (S.oldBackground A) -
    t.reducedExponentAt c D x S.background

variable {t c D}

/-- **The exponent of the Gaussian weight of a term at a step** (Core, the proof of
`lem:step-term`, "The Gaussian weight"): for the coupling of the step equal to `g_n` up to sign,
`-½ ⟨A, Γ A⟩ + Θ(A) = (𝒲(U_n(A)) - E) - (𝒲(U_{n+1}) - E) - g_n⁻² 𝐆(Γ_{n+1}, V_n(A))
  + log(𝒥 / 𝒥|_{A=0})`,
from `eq:fluctuation-weight` (`neg_half_gaussForm_add_fluctRemainder`) and
`𝒲_n = 𝒲 + g_n⁻² A` (`CoreTerm.reducedExponentAt_eq`): the actions at the coupling `g_n` cancel. -/
theorem neg_half_gaussForm_add_innerExponent (x : t.Field) (A : S.unitBonds → LieSpace S.P.hG)
    (hg : S.g ^ 2 = D.coupling n ^ 2) :
    -(S.gaussForm A : ℂ) / 2 + S.innerExponent t c D x A =
      t.exponentAt c D x (S.oldBackground A) - t.exponentAt c D x S.background +
        ((-(1 / S.g ^ 2) * S.gaugeFixing A + Real.log (S.jacobianRatio A) : ℝ) : ℂ) := by
  rw [innerExponent, ← add_sub_assoc, ← add_assoc, neg_half_gaussForm_add_fluctRemainder,
    t.reducedExponentAt_eq, t.reducedExponentAt_eq, ← hg]
  push_cast
  ring

/-- **The identity of the Gaussian weight of a step** (Core, the proof of `lem:step-term`, "The
Gaussian weight", with `eq:step-gaussian`): at the field `eq:step-field`,

`e^{𝒲(U_n(A)) - E} e^{-g_n⁻² 𝐆(Γ_{n+1}, V_n)} 𝒥 / 𝒥|_{A=0}
  = e^{𝒲(U_{n+1}) - E} exp(-½ ⟨A, Γ A⟩ + Θ(A))`,

for the coupling of the step equal to `g_n` up to sign and a positive Jacobian ratio.  The
hypothesis `hJ` is discharged at the step of a fibre of the step identity by
`HistoryTests.StepIdentitySetting.jacobianRatio_fibreStep_pos` (`Core/StepFibre.lean`).
The factor `e^{𝒲(U_n(A)) - E}` is the function `Φ(V_n)` of the term where it does not vanish
(`CoreTerm.IsDensityTerm.exponent_eq_exponentAt_oldBackground`), and the factor
`e^{-g_n⁻² 𝐆}` is that of `stepFieldWeight` (`stepFieldWeight_stepField`).  With `𝐏^{(n)}`
defined as the remainder of `eq:fluctuation-weight` this is algebra
(`neg_half_gaussForm_add_innerExponent`) and `exp ∘ log` on the Jacobian ratio. -/
theorem stepGaussian_eq (x : t.Field) (A : S.unitBonds → LieSpace S.P.hG)
    (hg : S.g ^ 2 = D.coupling n ^ 2) (hJ : 0 < S.jacobianRatio A) :
    Complex.exp (t.exponentAt c D x (S.oldBackground A)) *
        (Real.exp (-(1 / S.g ^ 2) * S.gaugeFixing A) * S.jacobianRatio A : ℝ) =
      Complex.exp (t.exponentAt c D x S.background) *
        Complex.exp (-(S.gaussForm A : ℂ) / 2 + S.innerExponent t c D x A) := by
  have hexp : ((Real.exp (-(1 / S.g ^ 2) * S.gaugeFixing A) * S.jacobianRatio A : ℝ) : ℂ) =
      Complex.exp ((-(1 / S.g ^ 2) * S.gaugeFixing A + Real.log (S.jacobianRatio A) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, Real.exp_add, Real.exp_log hJ]
  rw [hexp, ← Complex.exp_add, ← Complex.exp_add, S.neg_half_gaussForm_add_innerExponent x A hg]
  exact congrArg Complex.exp (by ring)

end Gaussian

/-! ### The inner integral -/

section InnerIntegral

variable [NeZero N] (Λ : Finset (C.r (n + 1) hk).Idx)

/-- **The inner integral `𝖨` of a step** (Core, `def:inner-integral`, `eq:inner-integral`), for a
union `Λ = Λ_{n+1}` of cubes of `𝗋_{n+1}`, a threshold `ϑ` (the Core: `ϑ_n`), an exponent `Θ` of
the fields on `𝖻^*(Ω_{n+1})` and an outer field `A^out` on `𝖡^out`:

`𝖨 = z^{(n)}_in ∫ χ^{(n)}(Λ) exp(-½ ⟨A^in + a, Γ (A^in + a)⟩ + Θ(A)) dA^in`,

with `A = A^in + A^out`, `a = C^{(n)}(Λ) Γ A^out` (`innerMean`), the form `Γ` on the inner fields
(`innerGaussForm`), `z^{(n)}_in` (`centralFactorIn`) and the product `χ^{(n)}(Λ)` of the
characteristic functions of the fluctuation for the cubes of `Λ`, read at `A`; the integral runs
over all inner fields, with the Lebesgue measure.  The exponent of a term is `Θ = innerExponent`;
the definition is stated for every `Θ`, so that the Gaussian algebra does not depend on it.  At
the outer variable `A'^out` of a step the outer field is `S.outerField Λ A'^out`
(`BoundaryChangeConstants.Holds.regionInnerIntegral_eq`). -/
def innerIntegral (ϑ : ℝ≥0∞) (Θ : (S.unitBonds → LieSpace S.P.hG) → ℂ)
    (Aout : σ.outerBonds Λ → LieSpace S.P.hG) : ℂ :=
  S.centralFactorIn Λ • ∫ Ain, fluctPassProduct hk ϑ
      (fluctMagnitude S.g (S.fluct (σ.innerOuterFluct S.P.hG Λ Ain Aout)))
      (refine (C.s (n + 1) hk) (C.r (n + 1) hk) Λ) •
    Complex.exp (-(S.innerGaussForm Λ (Ain + S.innerMean Λ Aout) : ℂ) / 2 +
      Θ (σ.innerOuterFluct S.P.hG Λ Ain Aout))

end InnerIntegral

end HistoryTests.BoundaryChangeStep

/-! ### The background of a term at the field of a step -/

namespace CoreTerm

variable [NeZero N] {H : HistoryTests C G} {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ}
  {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}
  {Sp : DensitySpaces N C}

/-- **`U_n(A)` is the background of the old term at the field `eq:step-field`** (Core,
`def:inner-integral`, the proof of `lem:step-term`: "at the field `eq:step-field` the background of
the label is a minimal configuration `U_n(A)` of the old sequence"): for a term of the label of the
step whose background is the background of its label at its data (`HasAxialBackground`) in the
gauge of the rule of the tests, with the numbers of the tests, at a field whose data are those of
the step with the field `V_n(A)` on the layer `n` (`fieldData`), the background is `U_n(A)`
(`oldBackground`). -/
theorem IsDensityTerm.backgroundField_eq_oldBackground (ht : t.IsDensityTerm c D Sp)
    (hax : t.HasAxialBackground c H.𝔱) (hℓ : t.label = ℓ) (hP : c.cubeTest = H.cubeTest)
    {x : t.Field} {A : S.unitBonds → LieSpace S.P.hG} (hx : t.data x = S.fieldData A) :
    t.backgroundField x = S.oldBackground A := by
  rw [hax.backgroundField_eq ht, hℓ, hP, hx, HistoryTests.BoundaryChangeStep.oldBackground]

/-- **The exponent of the old term at the field `eq:step-field` is `𝒲(U_n(A)) - E`** (Core, the
proof of `lem:step-term`: `Φ(V_n) = e^{𝒲(U_n) - E}` where it does not vanish), under the hypotheses
of `backgroundField_eq_oldBackground`. -/
theorem IsDensityTerm.exponent_eq_exponentAt_oldBackground (ht : t.IsDensityTerm c D Sp)
    (hax : t.HasAxialBackground c H.𝔱) (hℓ : t.label = ℓ) (hP : c.cubeTest = H.cubeTest)
    {x : t.Field} {A : S.unitBonds → LieSpace S.P.hG} (hx : t.data x = S.fieldData A) :
    t.exponent c D x = t.exponentAt c D x (S.oldBackground A) := by
  rw [ht.exponent_eq_exponentAt, ht.backgroundField_eq_oldBackground hax hℓ hP hx]

end CoreTerm

end WilsonLoop

end CoreLean
