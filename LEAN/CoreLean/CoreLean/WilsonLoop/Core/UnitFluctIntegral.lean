module

public import CoreLean.WilsonLoop.Core.CutoffIntegral
public import CoreLean.WilsonLoop.Core.FluctuationJacobian
public import CoreLean.WilsonLoop.Core.UnitCovariance

/-!
# The fluctuation integral of a step in the data of its unit lattice

The fluctuation integral of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:small-field-step`(iii), `eq:step-torus-identity`)

`∫ χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A)) dμ_{C^{(n)}}(A)`,

with the exponent `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + E(U_n(A)) - E(U_{n+1})` of `eq:localised-action`
and the remainder `𝐏^{(n)}` of `eq:fluctuation-weight`, reads the unit lattice of the step only
through the data of its quadratic form (`UnitFormData`: the radius, the average, the sets of the
coordinates), the reference field `V = V^{(n)}`, a function `K` of the field `e^{iB'(gA)} V` and a
constant `c`: its exponent is

`K(e^{iB'(gA)} V) + log(𝒥(gA) / 𝒥(0)) + ½ ⟨A, Γ A⟩ - c`.

This file defines the exponent in these terms and the integral with it (`fluctIntegral`,
`Core/CutoffIntegral.lean`).  The fluctuation integral of a torus (`torusFluctIntegral`,
`Core/TorusFluctIntegral.lean`) is this integral at the data of the torus, with
`K = -g⁻² (A(U_n(·)) + 𝐆) + E(U_n(·))` and `c = E(U_{n+1}) - g⁻² A(U_{n+1})`.

## Main definitions

* `UnitFluctData.exponent`, `UnitFluctData.integral`: the exponent
  and the integral.
* `UnitFluctData` bundles the inputs shared by the exponent, the integrand and the integral.
* `UnitFluctData.toFluctuationData` gives the cut-offs and the single potential of these data.

## Main statements

* `UnitFluctData.exponent_apply` gives the formula at a fluctuation.
* `UnitFluctData.cast_cast` composes transports along equalities of lattice sizes.
  `UnitFluctData.integral_cast` shows that these transports preserve the integral.
* `UnitFluctData.integral_pos` gives positivity for a positive definite form and a convergent
  integral.
* `UnitFluctData.integral_eq_exp_mul` factors out a summand of the background constant.
* `UnitFluctData.ofReal_integral` identifies the unit integral with Core `eq:data-integral`.

## Implementation notes

The sizes `L`, `m` of the lattices are variables here, while for a torus they are numbers of the
step, equal only propositionally for two readings of the same lattice.  With variables the
transport of the data in `UnitFluctData.cast` reduces to the identity by substitution.
The bundled operations take the cut-off separately. The abbreviations `integrand`, `integral`
and `toFluctuationData` let Lean unfold the projections during unification so the general
lemmas about `fluctIntegral` apply directly. The exponent itself is a definition to keep
unification from expanding the coordinates and Jacobians when comparing two bundles.

## References

* Core `thm:small-field-step`, `eq:step-torus-identity`, `eq:localised-action`,
  `eq:fluctuation-weight`, `eq:jacobian`, `def:unit-form`.
* Core `def:fluctuation-data`, `eq:data-integral`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-- **Inputs of the fluctuation integral on the unit lattice** (Core, `eq:fluctuation-weight`,
`eq:localised-action`, `eq:step-torus-identity`). The field function `K` and the constant `c`
separate the terms evaluated at the moved field from those at the background. The cut-off can
vary with these data fixed. -/
@[ext]
structure UnitFluctData (G : GaugeGroup N) (L m : ℕ) where
  /-- The data of the form `Γ`, including the coordinate sets and logarithm radius. -/
  d : UnitFormData N L m
  /-- The reference field `V^{(n)}`. In the Core its configuration is `d.config`.
  Here the field may be chosen independently of `d`. -/
  V : GField G (L * m)
  /-- The coupling scaling the fluctuation. -/
  g : ℝ
  /-- The terms evaluated at `e^{iB'(gA)} V`. -/
  K : GField G (L * m) → ℝ
  /-- The background constant subtracted in the exponent. -/
  c : ℝ

namespace UnitFluctData

section Cast

variable {G : GaugeGroup N} {L L' m m' : ℕ}

/-- The data of Core `eq:step-torus-identity` along equalities of the block size and the side
of the block lattice. The reference field moves forward and the argument of `K` moves back. -/
@[simps]
def cast (eL : L = L') (e : m = m') (D : UnitFluctData G L m) : UnitFluctData G L' m' where
  d := D.d.cast eL e
  V := D.V.cast (congrArg₂ (· * ·) eL e)
  g := D.g
  K Y := D.K (Y.cast (congrArg₂ (· * ·) eL e).symm)
  c := D.c

@[simp]
theorem cast_rfl (D : UnitFluctData G L m) : D.cast rfl rfl = D := by
  simp only [cast, UnitFormData.cast_rfl, GField.cast_rfl]

/-- Successive identifications of the block size and the side of the block lattice give
the same data as the composite identification (Core, `def:unit-form`). -/
@[simp]
theorem cast_cast {L'' m'' : ℕ} (eL : L = L') (e : m = m') (eL' : L' = L'') (e' : m' = m'')
    (D : UnitFluctData G L m) :
    (D.cast eL e).cast eL' e' = D.cast (eL.trans eL') (e.trans e') := by
  subst eL e eL' e'
  simp

end Cast

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput)
  {L L' m m' : ℕ} [NeZero (L * m)] (D : UnitFluctData G L m)

/-- **The exponent of the unit data** (Core, `eq:localised-action`, `eq:fluctuation-weight`).
At the field `e^{iB'(gA)} V` it reads `K`, adds the log of the Jacobian ratio and half the
quadratic form, and subtracts the background constant. -/
def exponent (A : D.d.sets.starBonds → LieSpace hG) : ℝ :=
  D.K (GField.glue D.d.sets.fine (fluctCoord hG D.d.r L D.d.sets D.V (D.g • A)) D.V) +
    Real.log (fluctJacobian hG D.d.r L D.d.sets D.V.toConfig (D.g • A) /
      fluctJacobian hG D.d.r L D.d.sets D.V.toConfig 0) +
    unitRealForm hG D.d D.d.sets.starBonds A / 2 - D.c

/-- The value of the exponent at a fluctuation, with the Jacobian ratio and the quadratic
term of Core `eq:fluctuation-weight` and the old action in `K` and `c` (`eq:localised-action`). -/
theorem exponent_apply (A : D.d.sets.starBonds → LieSpace hG) :
    D.exponent hG A =
      D.K (GField.glue D.d.sets.fine (fluctCoord hG D.d.r L D.d.sets D.V (D.g • A)) D.V) +
        Real.log (fluctJacobian hG D.d.r L D.d.sets D.V.toConfig (D.g • A) /
          fluctJacobian hG D.d.r L D.d.sets D.V.toConfig 0) +
        unitRealForm hG D.d D.d.sets.starBonds A / 2 - D.c :=
  rfl

/-- The integrand of Core `eq:step-torus-identity` with cut-off `χ` and the given unit data. -/
abbrev integrand (χ : ℝ → ℝ) : (D.d.sets.starBonds → LieSpace hG) → ℝ :=
  fluctIntegrand χ D.g (D.exponent hG)

/-- The integral of Core `eq:step-torus-identity` against the Gaussian of the form of `D.d`. -/
abbrev integral (χ : ℝ → ℝ) : ℝ :=
  fluctIntegral (unitRealForm hG D.d D.d.sets.starBonds) χ D.g (D.exponent hG)

/-- The integral in Core `eq:step-torus-identity` is invariant under transport along equalities
of the lattice sizes. -/
@[simp]
theorem integral_cast [NeZero (L' * m')] (eL : L = L') (e : m = m') (χ : ℝ → ℝ) :
    (D.cast eL e).integral hG χ = D.integral hG χ := by
  subst eL e
  rw [cast_rfl]

open ProbabilityTheory in
/-- The unit integral integrates the cut-off weight against the Gaussian of `Γ`
(Core, `eq:step-torus-identity`). -/
theorem integral_def (χ : ℝ → ℝ) :
    D.integral hG χ = ∫ A, D.integrand hG χ A ∂gaussianOfForm
      (unitRealForm hG D.d D.d.sets.starBonds) :=
  rfl

open MeasureTheory ProbabilityTheory in
/-- **Positivity of the integral in Core `eq:step-torus-identity`**. For a positive definite
form the Gaussian gives positive measure to the neighbourhood of zero on which the cut-off
equals one. -/
theorem integral_pos {χ : ℝ → ℝ} {t : ℝ}
    (hΓ : (unitRealForm hG D.d D.d.sets.starBonds).PosDef) (hχ : IsStepCutoff χ t) (hg : 0 ≤ D.g)
    (hint : Integrable (D.integrand hG χ)
      (gaussianOfForm (unitRealForm hG D.d D.d.sets.starBonds))) :
    0 < D.integral hG χ :=
  fluctIntegral_pos hΓ hχ hg hint

/-- The data of Core `def:fluctuation-data` for the unit integral. Each bond has cut-off
`χ(g ‖A(b)‖)`. The entire exponent is one potential, with no parameters or marked factors.
The conditions `FluctuationData.IsData` are separate from this construction. -/
abbrev toFluctuationData (χ : ℝ → ℝ) :
    FluctuationData D.d.sets.starBonds (LieSpace hG) Unit Unit Empty fun _ ↦ ℂ :=
  fluctData χ D.g (D.exponent hG)

/-- The unit integral of Core `eq:step-torus-identity`, viewed in `ℂ`, is the integral of
`eq:data-integral` with the empty product of marked factors equal to one. -/
theorem ofReal_integral (χ : ℝ → ℝ) :
    (D.integral hG χ : ℂ) = (D.toFluctuationData hG χ).integral
      (ContinuousMultilinearMap.constOfIsEmpty ℂ (fun _ : Empty ↦ ℂ) (1 : ℂ))
      (unitRealForm hG D.d D.d.sets.starBonds) () :=
  ofReal_fluctIntegral _ χ D.g (D.exponent hG)

/-- Splitting off a summand of the background constant in Core `eq:localised-action` subtracts
that summand from the exponent with the remaining constant. -/
theorem exponent_eq_sub {c a : ℝ} (hc : D.c = c + a) (A : D.d.sets.starBonds → LieSpace hG) :
    D.exponent hG A = { D with c := c }.exponent hG A - a := by
  simp only [exponent_apply, hc, sub_add_eq_sub_sub]

/-- A summand `a` of the background constant contributes a factor `exp (-a)` to the integral
of Core `eq:step-torus-identity`. -/
theorem integral_eq_exp_mul (χ : ℝ → ℝ) {c a : ℝ} (hc : D.c = c + a) :
    D.integral hG χ = Real.exp (-a) * { D with c := c }.integral hG χ := by
  rw [integral, funext (D.exponent_eq_sub hG hc), fluctIntegral_sub_const]

end UnitFluctData

end CoreLean.WilsonLoop
