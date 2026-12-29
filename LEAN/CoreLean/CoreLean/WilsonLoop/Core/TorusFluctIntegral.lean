module

public import CoreLean.WilsonLoop.Core.StepWeights
public import CoreLean.WilsonLoop.Core.TorusBackground
public import CoreLean.WilsonLoop.Core.UnitFluctIntegral

/-!
# The fluctuation integral of a step on a torus

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:small-field-step`(iii),
`eq:step-torus-identity`) gives the total of the new terms of a step in the torus setting as the
logarithm of

`c_N ∏_c (σ₀ |det(L q_c)|)⁻¹ ∫ e^{-½⟨A, Γ A⟩} dA
  ∫ χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A)) dμ_{C^{(n)}(𝕋)}(A)`,

with `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + Σ_τ (𝐄_τ(U_n) - 𝐄_τ(U_{n+1}))` (`eq:localised-action`) and
`𝐏^{(n)}` the remainder of the fluctuation (`eq:fluctuation-weight`).  This file defines the objects
of this formula on every torus, for every field of the top layer and every old action `E`, and the
logarithm.  The old action of the earlier steps is in `Core/StepFunctional.lean`.

## Main definitions

* For the step `n → n + 1` on a torus, at a field `W` of `T^{(n+1)}` (the data of the torus
  setting) and a fluctuation `A` on `𝖻^*(𝕋)`: `torusMovedField` (`e^{iB'(gA)} V^{(n)}`),
  `torusGaussForm` (`Γ = C^* Δ^{(n)} C`), `torusJacobianRatio`, `torusGaugeFixing`,
  `torusRemainder` (`𝐏^{(n)}(g; A)`), `torusFieldExponent` and `torusBackgroundExponent` (the terms
  of the exponent which read the field of `T^{(n)}`, and those at the background `U_{n+1}`),
  `torusUnitFluctData` (the inputs on the unit lattice), `torusExponent` (`Σ_Y 𝐕(Y; A)` for an
  old action `E`), `torusCutoff` (`χ^{(n)}(A)`),
  `torusFluctIntegrand`, `torusFluctIntegral`, and `torusFluctData`, the data of
  `def:fluctuation-data` of the integral.
* `CoreLean.WilsonLoop.torusFluctFunctional`, `CoreLean.WilsonLoop.torusStepFunctional`: the
  logarithm of the fluctuation integral, and that plus `log Z^{(n)}(U_{n+1})`.

## Main statements

* `torusExponent_eq`: the exponent through the remainder,
  `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + E(U_n(A)) - E(U_{n+1})` (`eq:localised-action`).
* `torusRemainder_eq`: the remainder `𝐏^{(n)}` by the formula of `eq:fluctuation-weight`.
* `torusFluctIntegrand_eq_unitFluctData` and `torusFluctIntegral_eq_unitFluctData` identify the
  weight and its integral with those of the unit data.
* `torusReference_eq_fieldAverage`: the reference field `V^{(n)}` is the average of the order `n` of
  `U_{n+1}(W)`.
* `ofReal_torusFluctIntegral`: the fluctuation integral is `FluctuationData.integral` of
  `torusFluctData` (`eq:data-integral`).
* `torusStepFunctional_eq_log`: **the form of `eq:step-torus-identity`**,
  `torusStepFunctional = log(z^{(n)} ∫ χ^{(n)}(A) e^{-½⟨A, Γ A⟩ + Σ_Y 𝐕(Y; A)} dA)` in a real
  setting with `Γ` positive definite and a convergent integral; on the chain its hypotheses hold
  near `B = 0` (`ZeroCouplingSetting.eventually_isRealUnitAverage_posDef_stepGaussForm`, and
  `ZeroCouplingSetting.eventually_integrable_stepFluctIntegrand` in
  `Core/StepFluctIntegrable.lean`).

## Implementation notes

* **The remainder** `𝐏^{(n)}` is the remainder of `eq:fluctuation-weight` (`torusRemainder_eq`), as
  `HistoryTests.BoundaryChangeStep.fluctRemainder` defines it at a step of a history: the Core's
  explicit formula `eq:fluctuation-remainder` has no Lean yet.  It is the exponent of the
  fluctuation integral without old action.
* **The integrand, the integral and its data** are those of `Core/CutoffIntegral.lean`
  (`fluctIntegrand`, `fluctIntegral`, `fluctData`). Keeping `torusExponent` and `torusGaussForm`
  explicit lets Lean infer them in the integrability and analyticity results of
  `Core/CutoffIntegralBound.lean`.
* **The unit data** (`UnitFluctData`, `Core/UnitFluctIntegral.lean`) determine the exponent,
  the integrand and the integral for every cut-off. There the sizes of the lattices are
  variables, so that the transport between two readings of the same lattice is a substitution
  (`Core/StepFunctionalDilation.lean`).
* **The fluctuation integral** is the integral of `eq:data-integral` (`FluctuationData.integral`)
  of the data `torusFluctData`, with one potential `Σ_Y 𝐕(Y; A)` and no marked factors
  (`ofReal_torusFluctIntegral`); the potentials `𝐕(Y; A)` of `prop:localised-action`, which split
  the one potential into local ones, have no Lean yet.
* **The norm** of `χ(g ‖A(b)‖)` is the operator norm of the matrix `A(b)`, as in the step
  (`fluctMagnitude`).

## References

* [WL] `eq:beta-split`, `lem:zero-coupling-family`.
* Core `def:step-setting`, `prop:localised-action`, `def:fluctuation-remainder`,
  `eq:fluctuation-weight`, `thm:small-field-step`, `thm:fluctuation-integral`,
  `eq:data-integral`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)

/-! ### The objects of a step on the torus -/

variable (n : ℕ) (hn : n + 1 ≤ S.k)

/-- The sets of the coordinates of the step `n → n + 1` on the torus: the bonds `𝖼(𝕋)` of
`T^{(n+1)}` and `𝖻(𝕋)` of `T^{(n)}`, on the unit lattice of `T^{(n+1)}`. -/
abbrev torusStepSets : CoordinateSets S.L (S.cellNum (n + 1)) :=
  (DomainSeq.torus S e he R (n + 1) hn).stepCoordinateSets n hn

/-- **The fluctuation fields of the step** on the torus: the functions on `𝖻^*(𝕋)` with values in
`𝔤`, with the product of the Lebesgue measures of `𝔤`. -/
abbrev TorusFluct : Type _ := (torusStepSets S e he R n hn).starBonds → LieSpace hG

/-- **The field `V^{(n)} = M^n(U_{n+1})`** of the step at the field `W` of `T^{(n+1)}` (Core,
`def:step-setting`(iii), `eq:evaluation-field`), on the unit lattice of `T^{(n+1)}`: the reference
field of the coordinates of the fluctuation. -/
def torusReference (W : GField G (S.cellNum (n + 1))) : GField G (S.L * S.cellNum (n + 1)) :=
  (evaluationField hr (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG
    (TransportRule.mean S hr hG) a₀v a₁v n hn (Data.ofLayer (n + 1) W)).cast
    (S.L_mul_cellNum_succ (by omega)).symm

omit [NeZero N] [NeZero R] in
/-- **The reference field `V^{(n)}` is the average of the order `n` of `U_{n+1}(W)`** (Core,
`def:step-setting`(iii), `eq:evaluation-field`), read on the unit lattice of `T^{(n+1)}`. -/
theorem torusReference_eq_fieldAverage (W : GField G (S.cellNum (n + 1))) :
    torusReference hr hG S e he R a₀v a₁v n hn W =
      (fieldAverage S hr n (by omega) (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W)).cast
        (S.L_mul_cellNum_succ (by omega)).symm := by
  rw [torusReference, evaluationField,
    torusBackground_of_ne_zero hr hG S e he R a₀v a₁v hn n.succ_ne_zero]

/-- **The field `e^{iB'(gA)} V^{(n)}` of a fluctuation** (Core, `eq:fluctuation-coordinates`,
`eq:fluctuation-weight`): the coordinates `Ψ(W, gA)` at the reference field `V^{(n)}`
(`fluctCoord`), a gauge field of `T^{(n)}`. -/
def torusMovedField (g : ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) : GField G (S.cellNum n) :=
  (GField.glue (torusStepSets S e he R n hn).fine
    (fluctCoord hG r S.L (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn W) (g • A))
    (torusReference hr hG S e he R a₀v a₁v n hn W)).cast (S.L_mul_cellNum_succ (by omega))

/-- **The form `Γ = C^* Δ^{(n)}(U_{n+1}) C`** on the fluctuation fields (Core,
`thm:small-field-step`(iii)), at the background `U_{n+1}(W)` (`unitRealForm`); the sets of the data
`torusUnitData` are `torusStepSets` (`sets_torusUnitData`). -/
def torusGaussForm (W : GField G (S.cellNum (n + 1))) :
    QuadraticForm ℝ (TorusFluct hG S e he R n hn) :=
  unitRealForm hG (torusUnitData hG S e he R r n hn
      (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig)
    (torusStepSets S e he R n hn).starBonds

/-- The form in Core `eq:step-torus-identity` is the real form of the unit data at the
background, on the fluctuation bonds of the step (`def:unit-form`). -/
theorem torusGaussForm_eq_unitRealForm (W : GField G (S.cellNum (n + 1))) :
    torusGaussForm hr hG S e he R a₀v a₁v n hn W =
      unitRealForm hG (torusUnitData hG S e he R r n hn
        (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig)
        (torusStepSets S e he R n hn).starBonds :=
  rfl

/-- **The Jacobian ratio `𝒥(gA) / 𝒥(0)`** of the coordinates of the fluctuation (Core,
`eq:jacobian`, `eq:fluctuation-weight`) at the reference field `V^{(n)}`. -/
def torusJacobianRatio (g : ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) : ℝ :=
  fluctJacobian hG r S.L (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig (g • A) /
    fluctJacobian hG r S.L (torusStepSets S e he R n hn)
      (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig 0

/-- **The gauge-fixing function `𝐆(Γ_{n+1}, e^{iB'}V^{(n)})`** (Core, `eq:gauge-fixing-function`,
`eq:fluctuation-weight`), at all the points `Γ_{n+1}` of `T^{(n+1)}`, with the mean transports. -/
def torusGaugeFixing (g : ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) : ℝ :=
  (TransportRule.mean S hr hG).gaugeFixingFunction n hn Finset.univ
    (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)

/-- **The terms of the exponent of a step which read the field `V_n` of `T^{(n)}`** (Core,
`eq:fluctuation-weight`, `eq:localised-action`), for the coupling `g` and the old action `E`:
`-g⁻² (A(U_n(V_n)) + 𝐆(Γ_{n+1}, V_n)) + E(U_n(V_n))`. -/
def torusFieldExponent (g : ℝ) (E : GField G S.size → ℝ) (V : GField G (S.cellNum n)) : ℝ :=
  -(g ^ 2)⁻¹ * ((CoreLean.action
      (torusBackground hr hG S e he R a₀v a₁v n (by omega) V).toConfig).re +
      (TransportRule.mean S hr hG).gaugeFixingFunction n hn Finset.univ V) +
    E (torusBackground hr hG S e he R a₀v a₁v n (by omega) V)

/-- **The terms of the exponent of a step at the background `U_{n+1}`** (Core,
`eq:fluctuation-weight`, `eq:localised-action`), which the exponent subtracts:
`-g⁻² A(U_{n+1}) + E(U_{n+1})`.  They do not read the fluctuation. -/
def torusBackgroundExponent (g : ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) : ℝ :=
  -(g ^ 2)⁻¹ *
      (CoreLean.action (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).re +
    E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W)

/-- **The unit data of a step on the torus** (Core, `eq:fluctuation-weight`,
`eq:localised-action`, `eq:step-torus-identity`). The form is taken at `U_{n+1}(W)`, the
coordinates at its average `V^{(n)}`. The field function reads the moved field on `T^{(n)}`
and the constant is `E(U_{n+1}) - g⁻² A(U_{n+1})`. -/
@[simps]
def torusUnitFluctData (g : ℝ) (E : GField G S.size → ℝ) (W : GField G (S.cellNum (n + 1))) :
    UnitFluctData G S.L (S.cellNum (n + 1)) where
  d := torusUnitData hG S e he R r n hn
    (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig
  V := torusReference hr hG S e he R a₀v a₁v n hn W
  g := g
  K Y := torusFieldExponent hr hG S e he R a₀v a₁v n hn g E
    (Y.cast (S.L_mul_cellNum_succ (by omega)))
  c := torusBackgroundExponent hr hG S e he R a₀v a₁v n hn g E W

/-- **The exponent `Σ_Y 𝐕(Y; A)` of the fluctuation integral** for an old action `E` (Core,
`eq:localised-action`): `𝐏^{(n)}(g; A) + E(U_n(A)) - E(U_{n+1})`, `E(U) = Σ_τ 𝐄_τ(U)` the total of
the old terms (`torusOldAction`).  This formula is `torusExponent_eq`.  The definition is the
exponent of `torusUnitFluctData`, given by `torusFieldExponent` at the moved field, the log of the
Jacobian ratio and half the form `Γ`, less `torusBackgroundExponent`. -/
def torusExponent (g : ℝ) (E : GField G S.size → ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) : ℝ :=
  (torusUnitFluctData hr hG S e he R a₀v a₁v n hn g E W).exponent hG A

/-- The exponent in terms of the moved field and the background (Core,
`eq:fluctuation-weight`, `eq:localised-action`), before collecting the remainder. -/
theorem torusExponent_eq_fieldExponent (g : ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) (A : TorusFluct hG S e he R n hn) :
    torusExponent hr hG S e he R a₀v a₁v n hn g E W A =
      torusFieldExponent hr hG S e he R a₀v a₁v n hn g E
          (torusMovedField hr hG S e he R a₀v a₁v n hn g W A) +
        Real.log (torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A) +
        torusGaussForm hr hG S e he R a₀v a₁v n hn W A / 2 -
        torusBackgroundExponent hr hG S e he R a₀v a₁v n hn g E W := by
  rw [torusExponent]
  simpa only [torusUnitFluctData] using!
    (torusUnitFluctData hr hG S e he R a₀v a₁v n hn g E W).exponent_apply hG A

/-- **The remainder `𝐏^{(n)}(g; A)` of the fluctuation** on the torus (Core,
`def:fluctuation-remainder`), as the remainder of `eq:fluctuation-weight`:

`𝐏^{(n)}(g; A) = -g⁻² [A(U_n(A)) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})] + log(𝒥 / 𝒥|_{A=0})
  + ½ ⟨A, Γ A⟩`,

`A(·)` the Wilson action, `U_n(A)` the minimal configuration of the old sequence for the field
`e^{iB'}V^{(n)}` (`torusMovedField`) and `U_{n+1}` the background.  This formula is
`torusRemainder_eq`.  The definition is the exponent of the fluctuation integral (`torusExponent`)
without old action, `E = 0`.  As `HistoryTests.BoundaryChangeStep.fluctRemainder` at a step of a
history, it is defined for real `A` by `eq:fluctuation-weight`, of which the Core's explicit
formula `eq:fluctuation-remainder` is a theorem owed with it.  This is the third encoding of
`𝐏^{(n)}`, beside `HistoryTests.BoundaryChangeStep.fluctRemainder` (`Core/StepInnerIntegral.lean`)
and upstream's `RetainedUnit.fluctRemainder` (`RemP.lean`); the three are to be unified at the level
of the setting of a step. -/
def torusRemainder (g : ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) : ℝ :=
  torusExponent hr hG S e he R a₀v a₁v n hn g 0 W A

/-- **The remainder of the fluctuation is that of `eq:fluctuation-weight`** (Core,
`def:fluctuation-remainder`). -/
theorem torusRemainder_eq (g : ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) :
    torusRemainder hr hG S e he R a₀v a₁v n hn g W A =
      -(g ^ 2)⁻¹ * ((CoreLean.action (torusBackground hr hG S e he R a₀v a₁v n (by omega)
            (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)).toConfig).re -
          (CoreLean.action (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).re +
          torusGaugeFixing hr hG S e he R a₀v a₁v n hn g W A) +
        Real.log (torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A) +
        torusGaussForm hr hG S e he R a₀v a₁v n hn W A / 2 := by
  rw [torusRemainder, torusExponent_eq_fieldExponent]
  simp only [torusFieldExponent, torusBackgroundExponent, torusGaugeFixing, Pi.zero_apply]
  ring

/-- **The exponent of the fluctuation integral through the remainder** (Core,
`eq:localised-action`): `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + E(U_n(A)) - E(U_{n+1})`. -/
theorem torusExponent_eq (g : ℝ) (E : GField G S.size → ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) :
    torusExponent hr hG S e he R a₀v a₁v n hn g E W A =
      torusRemainder hr hG S e he R a₀v a₁v n hn g W A +
        E (torusBackground hr hG S e he R a₀v a₁v n (by omega)
          (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)) -
        E (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W) := by
  rw [torusExponent_eq_fieldExponent, torusFieldExponent, torusBackgroundExponent,
    torusRemainder_eq, torusGaugeFixing]
  ring

/-- **The cut-off `χ^{(n)}(A) = ∏_b χ(g ‖A(b)‖)`** of the fluctuation (Core,
`thm:small-field-step`(iii)), over the bonds of `𝖻^*(𝕋)` (`fluctCutoff`). -/
abbrev torusCutoff (χ : ℝ → ℝ) (g : ℝ) (A : TorusFluct hG S e he R n hn) : ℝ :=
  fluctCutoff hG χ g A

/-- **The integrand of the fluctuation integral of the torus**,
`χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A))` (Core, `eq:step-torus-identity`): the integrand `fluctIntegrand` with
the exponent `torusExponent`. -/
def torusFluctIntegrand (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) (A : TorusFluct hG S e he R n hn) : ℝ :=
  fluctIntegrand χ g (torusExponent hr hG S e he R a₀v a₁v n hn g E W) A

/-- The torus integrand of Core `eq:step-torus-identity` is the weight of its unit data. -/
theorem torusFluctIntegrand_eq_unitFluctData (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    torusFluctIntegrand hr hG S e he R a₀v a₁v n hn g χ E W =
      (torusUnitFluctData hr hG S e he R a₀v a₁v n hn g E W).integrand hG χ :=
  rfl

/-- The integrand of the fluctuation integral of the torus is `χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A))` (Core,
`eq:step-torus-identity`). -/
theorem torusFluctIntegrand_eq (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) (A : TorusFluct hG S e he R n hn) :
    torusFluctIntegrand hr hG S e he R a₀v a₁v n hn g χ E W A =
      torusCutoff hG S e he R n hn χ g A *
        Real.exp (torusExponent hr hG S e he R a₀v a₁v n hn g E W A) :=
  rfl

/-- **The fluctuation integral of the torus**, `∫ χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A)) dμ_{C^{(n)}(𝕋)}(A)`
(Core, `eq:step-torus-identity`), against the Gaussian measure of `Γ`: the integral `fluctIntegral`
with the exponent `torusExponent`.  It is the integral `UnitFluctData.integral` at
the data of the torus, and the integral `FluctuationData.integral` of `eq:data-integral` of the
data `torusFluctData`, with one potential and no marked factors (`ofReal_torusFluctIntegral`). -/
def torusFluctIntegral (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) : ℝ :=
  fluctIntegral (torusGaussForm hr hG S e he R a₀v a₁v n hn W) χ g
    (torusExponent hr hG S e he R a₀v a₁v n hn g E W)

/-- The fluctuation integral of Core `eq:step-torus-identity` on the torus is the integral
of the corresponding unit data. -/
theorem torusFluctIntegral_eq_unitFluctData (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W =
      (torusUnitFluctData hr hG S e he R a₀v a₁v n hn g E W).integral hG χ :=
  rfl

/-- The fluctuation integral of the torus is the integral of `torusFluctIntegrand` against the
Gaussian measure of `Γ` (Core, `eq:step-torus-identity`). -/
theorem torusFluctIntegral_eq_integral (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W =
      ∫ A, torusFluctIntegrand hr hG S e he R a₀v a₁v n hn g χ E W A
        ∂gaussianOfForm (torusGaussForm hr hG S e he R a₀v a₁v n hn W) := by
  rw [torusFluctIntegral_eq_unitFluctData, torusFluctIntegrand_eq_unitFluctData]
  exact (torusUnitFluctData hr hG S e he R a₀v a₁v n hn g E W).integral_def hG χ

variable {hr hG S e he R a₀v a₁v n hn} in
/-- For a positive definite form and a convergent integral, the fluctuation integral on the
torus is positive (Core, `eq:step-torus-identity`). -/
theorem torusFluctIntegral_pos {χ : ℝ → ℝ} {t g : ℝ} {E : GField G S.size → ℝ}
    {W : GField G (S.cellNum (n + 1))}
    (hΓ : (torusGaussForm hr hG S e he R a₀v a₁v n hn W).PosDef) (hχ : IsStepCutoff χ t)
    (hg : 0 ≤ g)
    (hint : Integrable (torusFluctIntegrand hr hG S e he R a₀v a₁v n hn g χ E W)
      (gaussianOfForm (torusGaussForm hr hG S e he R a₀v a₁v n hn W))) :
    0 < torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W := by
  rw [torusFluctIntegral_eq_unitFluctData]
  exact (torusUnitFluctData hr hG S e he R a₀v a₁v n hn g E W).integral_pos hG hΓ hχ hg hint

/-- **The data of the fluctuation integral of the torus** (Core, `def:fluctuation-data`).
`UnitFluctData.toFluctuationData` gives the cut-offs `χ(g ‖A(b)‖)` of the bonds and one potential
`Σ_Y 𝐕(Y; A)` (`torusExponent`), with no parameters or marked factors. -/
def torusFluctData (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    FluctuationData (torusStepSets S e he R n hn).starBonds (LieSpace hG) Unit Unit Empty
      fun _ ↦ ℂ :=
  (torusUnitFluctData hr hG S e he R a₀v a₁v n hn g E W).toFluctuationData hG χ

/-- **The fluctuation integral of the torus is the integral of `eq:data-integral`** of its data
(`UnitFluctData.ofReal_integral`), with the empty product `𝒳 = 1` of the marked factors. -/
theorem ofReal_torusFluctIntegral (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) :
    (torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W : ℂ) =
      (torusFluctData hr hG S e he R a₀v a₁v n hn g χ E W).integral
        (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Empty ↦ ℂ) (1 : ℂ))
        (torusGaussForm hr hG S e he R a₀v a₁v n hn W) () :=
  (torusUnitFluctData hr hG S e he R a₀v a₁v n hn g E W).ofReal_integral hG χ

/-- **The fluctuation part of the step functional**: the logarithm of the fluctuation integral,
the total of the family `𝐄_fl = 𝖤 / N_X` of the fluctuation integral proper ([WL]
`eq:beta-split`) up to a constant. -/
def torusFluctFunctional (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) : ℝ :=
  Real.log (torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W)

/-- **The step functional** of the step `n → n + 1` on the torus at a field `W` of `T^{(n+1)}`:
`log Z^{(n)}(U_{n+1}) + log ∫ χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A)) dμ_C(A)`, with the coupling `g`, the
cut-off `χ` and the old action `E`.  By Core `eq:step-torus-identity` and [WL]
`lem:zero-coupling-family` it is the total `Σ_z 𝐄^{(n+1)}(U_{n+1}, z)` of the first family of the
step, up to a constant; in the form of the identity it is the logarithm of
`z^{(n)} ∫ χ^{(n)}(A) e^{-½⟨A, Γ A⟩ + Σ_Y 𝐕(Y; A)} dA` (`torusStepFunctional_eq_log`). -/
def torusStepFunctional (g : ℝ) (χ : ℝ → ℝ) (E : GField G S.size → ℝ)
    (W : GField G (S.cellNum (n + 1))) : ℝ :=
  Real.log (gaussianNormalisation hG S e he R r n hn
      (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig) +
    torusFluctFunctional hr hG S e he R a₀v a₁v n hn g χ E W

/-! ### The form of `eq:step-torus-identity` -/

/-- **The step functional in the form of `eq:step-torus-identity`** (Core,
`thm:small-field-step`(iii); [WL], the proof of `lem:zero-coupling-family`): in a real setting with
`Γ` positive definite and a convergent fluctuation integral,

`log Z^{(n)}(U_{n+1}) + log ∫ χ^{(n)} e^{Σ_Y 𝐕} dμ_C
  = log (∏_{c ∈ 𝖼(𝕋)} |det(L q_c)|⁻¹ ∫ χ^{(n)}(A) e^{-½⟨A, Γ A⟩ + Σ_Y 𝐕(Y; A)} dA)`,

the right side of the identity without its constant `c_N σ₀^{-N_c}`: the two integrals of the
identity are one integral against the Lebesgue measure (`integral_exp_mul_fluctIntegral`), and
`Z^{(n)} = ∏_c |det(L q_c)|⁻¹ ∫ e^{-½⟨A, Γ A⟩} dA` (`gaussianNormalisation_eq`). -/
theorem torusStepFunctional_eq_log {χ : ℝ → ℝ} {t g : ℝ} {E : GField G S.size → ℝ}
    {W : GField G (S.cellNum (n + 1))}
    (hV : IsRealUnitAverage G r S.L (torusUnitData hG S e he R r n hn
        (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).config
      (torusStepSets S e he R n hn).coarse)
    (hΓ : (torusGaussForm hr hG S e he R a₀v a₁v n hn W).PosDef) (hχ : IsStepCutoff χ t)
    (hg : 0 ≤ g)
    (hint : Integrable (torusFluctIntegrand hr hG S e he R a₀v a₁v n hn g χ E W)
      (gaussianOfForm (torusGaussForm hr hG S e he R a₀v a₁v n hn W))) :
    torusStepFunctional hr hG S e he R a₀v a₁v n hn g χ E W =
      Real.log (centralFactor hG r S.L (torusUnitData hG S e he R r n hn
          (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).config
          (torusStepSets S e he R n hn).coarse *
        ∫ A, torusCutoff hG S e he R n hn χ g A *
          Real.exp (-torusGaussForm hr hG S e he R a₀v a₁v n hn W A / 2 +
            torusExponent hr hG S e he R a₀v a₁v n hn g E W A)) := by
  have hΓ' : (unitRealForm hG (torusUnitData hG S e he R r n hn
      (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig)
      (torusUnitData hG S e he R r n hn
        (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).sets.starBonds).PosDef :=
    hΓ
  have hZ := gaussianNormalisation_pos_of_posDef hV hΓ'
  have hI : 0 < torusFluctIntegral hr hG S e he R a₀v a₁v n hn g χ E W :=
    torusFluctIntegral_pos hΓ hχ hg hint
  rw [torusStepFunctional, torusFluctFunctional, ← Real.log_mul hZ.ne' hI.ne']
  refine congrArg Real.log ?_
  rw [gaussianNormalisation_eq hV, mul_assoc]
  exact congrArg (_ * ·)
    (integral_exp_mul_fluctIntegral (hΓ.integral_exp_neg_half_pos volume).ne' χ g _)

end Torus

end CoreLean.WilsonLoop
