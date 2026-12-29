module

public import CoreLean.ComponentWeight
public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import Mathlib.Analysis.Complex.Exponential

/-!
# The algebra of the weights of the components — `eq:weight-remainder`, `eq:component-weight`,
`eq:weight-change`, `eq:change-terms`

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:component-weight`,
`lem:component-weight`, `lem:change-terms`) replaces its Gaussian weight `e^{-½⟨A, SA⟩}` on the
functions `A` on the set `𝖡^out` of the outer bonds by the product over the components `𝒳` of
`Z_{n+1}` of the weights `e^{-½⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩}`, where `A_𝒳` is the restriction of `A` to the
bonds `𝖡^out_𝒳` of the component, which partition `𝖡^out`.  The difference is the remainder `𝔕`
(`eq:weight-remainder`); moving the weights from the outer field `σ = Ψ_{n+1}(A')` to the outer
variable `A'` costs `𝔚` (`eq:weight-change`).  This file gives the algebra of these identities,
**for every family of forms `𝔨_𝒳`** on a partition of the bonds, and every form `S`.

The Core's forms `𝔨_𝒳` are specific objects (`def:component-weight`(i)–(iv): the symmetric
parts of the sums of the walk terms `S_ι[U_ι]` at the localised minimisers `U_ι`); they are not
formalised yet.  The statements here are the identities which the Core applies to them, at any
family: `eq:component-weight` (`lem:component-weight`(ii)) and the algebraic part of
`eq:change-terms` (`lem:change-terms`(iii)).  The analytic parts of those lemmas (the positivity
(i), the bound (iii), the local terms (iv), (v) of `lem:component-weight`) are about the Core's
`𝔨_𝒳` and are not here.

## Main definitions

* `CoreLean.WilsonLoop.blockForm c 𝔨`: the block diagonal form `A ↦ Σ_𝒳 𝔨_𝒳(A_𝒳)` of a family of
  quadratic forms `𝔨_𝒳` on the functions on the parts `c ⁻¹' {𝒳}` of a partition `c : β → κ` of
  the bonds, `A_𝒳` the restriction of `A`.
* `CoreLean.WilsonLoop.weightRemainder c S 𝔨`: `𝔕 = ½(Σ_𝒳 𝔨_𝒳 - S)` (`eq:weight-remainder`), a
  quadratic form, for every form `S` on the functions on the bonds and every family `𝔨`.
* `CoreLean.WilsonLoop.weightChange c 𝔨 A σ`: `𝔚 = ½Σ_𝒳 (𝔨_𝒳(A_𝒳) - 𝔨_𝒳(σ_𝒳))`
  (`eq:weight-change`), for any two functions `A`, `σ`.

## Main statements

* `neg_half_mul_eq_sum_add_weightRemainder`, `exp_neg_half_mul_eq_prod_mul_exp_weightRemainder`,
  `cexp_neg_half_mul_eq_prod_mul_cexp_weightRemainder`: `eq:component-weight`,
  `e^{-½S(A)} = Π_𝒳 e^{-½𝔨_𝒳(A_𝒳)} e^{𝔕(A)}`, for every family `𝔨` (real and complex values;
  the complex one is upstream's `CoreLean.ComponentWeight.weight_identity`).
* `weightChange_eq_neg_half_polar`, `polar_blockForm`: `𝔚(A, σ) = -½(Σ_𝒳 𝔨_𝒳.polar(A_𝒳, δ_𝒳) +
  Σ_𝒳 𝔨_𝒳(δ_𝒳))` with `δ = σ - A`, where the polar form is `⟨A, Kδ⟩ + ⟨δ, KA⟩` for a kernel `K`
  of `𝔨`: the algebraic part of `lem:change-terms`(iv), a polynomial of the second degree in `A`
  and `δ` without a term of the second degree in `A` and without a constant term.
* `weightChange_self`, `weightChange_add_weightChange`: `𝔚(A, A) = 0`, and `𝔚` is additive along a
  chain of changes.
* `exp_neg_half_mul_mul_exp_eq_prod_mul_exp`: the algebraic form of `eq:change-terms`,
  `e^{-½S(σ)} e^{J} = Π_𝒳 e^{-½𝔨_𝒳(A_𝒳)} e^{𝔕(σ) + 𝔚(A, σ) + J}` for every family `𝔨` of real
  forms, all `A`, `σ` and every number `J` (in the Core, `J = Σ_b 𝗃_b` with
  `|det DΨ_{n+1}| = e^J`, `Core/ChangeTerms.lean`).  Real forms suffice there: at the background
  the weights of the components are the densities of positive measures (`lem:step-term`), so the
  Core's `𝔨_𝒳` and the form `S` of the outer field are real.

## Implementation notes

* **Forms.**  The pairings `⟨A, SA⟩` and `⟨A_𝒳, 𝔨_𝒳 A_𝒳⟩` are the values of quadratic maps
  (`QuadraticMap R M 𝕜`) over any commutative ring `R` with values in any field `𝕜` which is an
  `R`-algebra, as the Gaussian weight of a step is (`StepIdentitySetting.outerForm`, a
  `QuadraticForm ℝ`).  A quadratic form determines the symmetric part of its kernel, which is how
  the Core forms `𝔨_𝒳` ("the symmetric part of the restriction").  Values in `ℂ` over `R = ℝ`
  cover the Core's forms with complex kernels at real fields (`lem:component-weight`(i), (iv)).
* **The partition.**  The components are the fibres of a map `c : β → κ` to a finite type; `A_𝒳`
  is `Set.domRestrict (c ⁻¹' {𝒳}) A`, the linear map `LinearMap.funLeft` along `Subtype.val`.
  In the Core `β = 𝖡^out` and `c(b)` is the component of `Z_{n+1}` which contains an end of `b`
  outside `Λ_{n+1}` (the proof of `lem:component-weight`, "The bonds of a component").  The family
  `𝔨` is indexed by the fibres, so that the locality of `𝔨_𝒳` is in its type.
* **Upstream.**  `CoreLean.ComponentWeight` (`CoreLean/ComponentWeight.lean`) has the scalar form
  of `eq:component-weight` (`weight_identity`, for any numbers `q`, `q_𝒳`), used here for the
  complex case, and the kernel form of `𝔕` in the proof of (iii) (`remainder_split`).

## References

* Core, `def:component-weight`, `eq:weight-remainder`, `lem:component-weight`(ii) and its proof,
  `lem:change-terms`(iii), (iv) and their proofs, `eq:weight-change`, `eq:change-terms`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean

namespace WilsonLoop

variable {R 𝕜 β κ V : Type*} [CommRing R] [Field 𝕜] [Algebra R 𝕜] [AddCommGroup V] [Module R V]
  [Fintype κ]

/-! ### The block diagonal form of a family on a partition -/

/-- **The block diagonal form** of a family of quadratic forms `𝔨_𝒳` on the functions on the parts
`c ⁻¹' {𝒳}` of a partition of the bonds: `A ↦ Σ_𝒳 𝔨_𝒳(A_𝒳)`, with `A_𝒳` the restriction of `A`
(`QuadraticMap.pi` along the restrictions `LinearMap.funLeft`). -/
def blockForm (c : β → κ) (𝔨 : ∀ X, QuadraticMap R (c ⁻¹' {X} → V) 𝕜) :
    QuadraticMap R (β → V) 𝕜 :=
  (QuadraticMap.pi 𝔨).comp <|
    LinearMap.pi fun X ↦ LinearMap.funLeft R V (Subtype.val : c ⁻¹' {X} → β)

variable (c : β → κ) (S : QuadraticMap R (β → V) 𝕜) (𝔨 : ∀ X, QuadraticMap R (c ⁻¹' {X} → V) 𝕜)

@[simp]
theorem blockForm_apply (A : β → V) :
    blockForm c 𝔨 A = ∑ X, 𝔨 X ((c ⁻¹' {X}).domRestrict A) := by
  simp only [blockForm, QuadraticMap.comp_apply, QuadraticMap.pi_apply]
  rfl

/-- **The polar form of the block diagonal form** is the sum of the polar forms of the blocks. -/
theorem polar_blockForm (A B : β → V) :
    QuadraticMap.polar (blockForm c 𝔨) A B =
      ∑ X, QuadraticMap.polar (𝔨 X) ((c ⁻¹' {X}).domRestrict A) ((c ⁻¹' {X}).domRestrict B) := by
  simp only [QuadraticMap.polar, blockForm_apply, ← Finset.sum_sub_distrib]
  rfl

/-! ### The remainder: `eq:component-weight` -/

/-- **The remainder `𝔕`** of the product of the weights of the components (Core,
`eq:weight-remainder`): the quadratic form `𝔕 = ½(Σ_𝒳 𝔨_𝒳 - S)`, that is
`𝔕(A) = ½Σ_𝒳 𝔨_𝒳(A_𝒳) - ½S(A)` (`weightRemainder_apply`), for a partition `c` of the bonds into
the sets `c ⁻¹' {𝒳}`, a quadratic form `S` on the functions on the bonds and a quadratic form
`𝔨_𝒳` on the functions on the bonds of each `𝒳`.

This is the Core's `𝔕` for **any** family `𝔨`; the Core's own forms `𝔨_𝒳`
(`def:component-weight`(iv)) are not yet formalised. -/
def weightRemainder : QuadraticMap R (β → V) 𝕜 :=
  (2 : 𝕜)⁻¹ • (blockForm c 𝔨 - S)

theorem weightRemainder_apply (A : β → V) :
    weightRemainder c S 𝔨 A = 2⁻¹ * ∑ X, 𝔨 X ((c ⁻¹' {X}).domRestrict A) - 2⁻¹ * S A := by
  simp [weightRemainder, mul_sub]

/-- **`eq:component-weight` in the exponent** (Core, `lem:component-weight`(ii), for every family
`𝔨`): `-½S(A) = Σ_𝒳 -½𝔨_𝒳(A_𝒳) + 𝔕(A)`. -/
theorem neg_half_mul_eq_sum_add_weightRemainder (A : β → V) :
    -2⁻¹ * S A = ∑ X, -2⁻¹ * 𝔨 X ((c ⁻¹' {X}).domRestrict A) + weightRemainder c S 𝔨 A := by
  rw [weightRemainder_apply, ← Finset.mul_sum]
  ring

/-- **`eq:component-weight`** (Core, `lem:component-weight`(ii), for every family `𝔨` of real
quadratic forms): `e^{-½S(A)} = Π_𝒳 e^{-½𝔨_𝒳(A_𝒳)} · e^{𝔕(A)}`. -/
theorem exp_neg_half_mul_eq_prod_mul_exp_weightRemainder [Algebra R ℝ]
    (S : QuadraticMap R (β → V) ℝ) (𝔨 : ∀ X, QuadraticMap R (c ⁻¹' {X} → V) ℝ) (A : β → V) :
    Real.exp (-2⁻¹ * S A) =
      (∏ X, Real.exp (-2⁻¹ * 𝔨 X ((c ⁻¹' {X}).domRestrict A))) *
        Real.exp (weightRemainder c S 𝔨 A) := by
  rw [neg_half_mul_eq_sum_add_weightRemainder c S 𝔨 A, Real.exp_add, Real.exp_sum]

/-- **`eq:component-weight`** (Core, `lem:component-weight`(ii), for every family `𝔨` of quadratic
forms with complex values): `e^{-½S(A)} = Π_𝒳 e^{-½𝔨_𝒳(A_𝒳)} · e^{𝔕(A)}`.  Upstream's scalar
identity `CoreLean.ComponentWeight.weight_identity` at `q = S(A)`, `q_𝒳 = 𝔨_𝒳(A_𝒳)`. -/
theorem cexp_neg_half_mul_eq_prod_mul_cexp_weightRemainder [Algebra R ℂ]
    (S : QuadraticMap R (β → V) ℂ) (𝔨 : ∀ X, QuadraticMap R (c ⁻¹' {X} → V) ℂ) (A : β → V) :
    Complex.exp (-2⁻¹ * S A) = (∏ X, Complex.exp (-2⁻¹ * 𝔨 X ((c ⁻¹' {X}).domRestrict A))) *
      Complex.exp (weightRemainder c S 𝔨 A) := by
  classical
  have h := ComponentWeight.weight_identity (S A) fun X ↦ 𝔨 X ((c ⁻¹' {X}).domRestrict A)
  rw [one_div] at h
  rw [h, weightRemainder_apply]

/-! ### The change of the weights: `eq:weight-change`, `eq:change-terms` -/

/-- **The change `𝔚` of the weights of the components** under the change of variables (Core,
`eq:weight-change`): `𝔚(A, σ) = ½Σ_𝒳 (𝔨_𝒳(A_𝒳) - 𝔨_𝒳(σ_𝒳))`, the half difference of the block
diagonal form (`blockForm`) at `A` and at `σ`, for any family of quadratic forms `𝔨_𝒳` on the
functions on the bonds of the parts `c ⁻¹' {𝒳}` of a partition and any two functions `A`, `σ`.

The Core's `𝔚(A', h)` is this at its forms `𝔨_𝒳` (`def:component-weight`(iv), not yet
formalised), at the outer variable `A'` and `σ = Ψ_{n+1}(A'; h)` (`boundaryChange`). -/
def weightChange (A σ : β → V) : 𝕜 :=
  2⁻¹ * (blockForm c 𝔨 A - blockForm c 𝔨 σ)

/-- **The weights at `σ` are those at `A` times `e^{𝔚}`** (Core, the proof of
`lem:change-terms`(iii)), in the exponent: `Σ_𝒳 -½𝔨_𝒳(σ_𝒳) = Σ_𝒳 -½𝔨_𝒳(A_𝒳) + 𝔚(A, σ)`. -/
theorem sum_neg_half_mul_eq_sum_add_weightChange (A σ : β → V) :
    ∑ X, -2⁻¹ * 𝔨 X ((c ⁻¹' {X}).domRestrict σ) =
      ∑ X, -2⁻¹ * 𝔨 X ((c ⁻¹' {X}).domRestrict A) + weightChange c 𝔨 A σ := by
  rw [weightChange, blockForm_apply, blockForm_apply, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

@[simp]
theorem weightChange_self (A : β → V) : weightChange c 𝔨 A A = 0 := by
  simp [weightChange]

/-- **`𝔚` is additive along a chain of changes**: `𝔚(A, σ) + 𝔚(σ, τ) = 𝔚(A, τ)`. -/
theorem weightChange_add_weightChange (A σ τ : β → V) :
    weightChange c 𝔨 A σ + weightChange c 𝔨 σ τ = weightChange c 𝔨 A τ := by
  simp only [weightChange]
  ring

/-- **`𝔚` through the change `δ = σ - A`** (Core, the proof of `lem:change-terms`(iv), for every
family `𝔨`): `𝔚(A, σ) = -½(Σ_𝒳 𝔨_𝒳.polar(A_𝒳, δ_𝒳) + Σ_𝒳 𝔨_𝒳(δ_𝒳))` (with `polar_blockForm` and
`blockForm_apply`), where the polar form is `⟨A, Kδ⟩ + ⟨δ, KA⟩` for a kernel `K` of `𝔨`.  So `𝔚`
is a polynomial of the second degree in `A` and `δ` without a term of the second degree in `A`
and without a constant term. -/
theorem weightChange_eq_neg_half_polar (A σ : β → V) :
    weightChange c 𝔨 A σ =
      -2⁻¹ * (QuadraticMap.polar (blockForm c 𝔨) A (σ - A) + blockForm c 𝔨 (σ - A)) := by
  conv_lhs => rw [weightChange, ← add_sub_cancel A σ, QuadraticMap.map_add (blockForm c 𝔨)]
  ring

/-- **The algebraic form of `eq:change-terms`** (Core, `lem:change-terms`(iii) and its proof, for
every family `𝔨` of real quadratic forms): for all functions `A`, `σ` and every number `J`,
`e^{-½S(σ)} e^J = Π_𝒳 e^{-½𝔨_𝒳(A_𝒳)} · e^{𝔕(σ) + 𝔚(A, σ) + J}`.

In the Core, `A = A'` is the outer variable, `σ = Ψ_{n+1}(A'; h)`, and `e^J = |det DΨ_{n+1}|` with
`J = Σ_b 𝗃_b` (`lem:change-terms`(i); `exp_neg_half_mul_mul_abs_det_fderiv_boundaryChange_eq`).
Real forms suffice for the Core: its `𝔨_𝒳` and `S` are real at the background. -/
theorem exp_neg_half_mul_mul_exp_eq_prod_mul_exp [Algebra R ℝ] (S : QuadraticMap R (β → V) ℝ)
    (𝔨 : ∀ X, QuadraticMap R (c ⁻¹' {X} → V) ℝ) (A σ : β → V) (J : ℝ) :
    Real.exp (-2⁻¹ * S σ) * Real.exp J =
      (∏ X, Real.exp (-2⁻¹ * 𝔨 X ((c ⁻¹' {X}).domRestrict A))) *
        Real.exp (weightRemainder c S 𝔨 σ + weightChange c 𝔨 A σ + J) := by
  rw [neg_half_mul_eq_sum_add_weightRemainder c S 𝔨 σ,
    sum_neg_half_mul_eq_sum_add_weightChange c 𝔨 A σ, ← Real.exp_add, ← Real.exp_sum,
    ← Real.exp_add]
  congr 1
  ring

end WilsonLoop

end CoreLean
