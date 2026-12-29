module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.Tactic.LinearCombination
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.QuadraticForm.Basic

/-!
# The Schur complement of a quadratic form along a linear map — completing the square

Let `Q` be a quadratic form on a vector space `E` over a field `K` of characteristic `≠ 2`, and
`ι : E' →ₗ[K] E` a linear map from a finite-dimensional space along which the restriction
`Q ∘ ι` is nondegenerate (for instance positive definite, with `ι` injective).  Completing the
square in the variable `x ∈ E'` writes

`Q (ι x + y) = (Q ∘ ι) (x + a y) + S y`,

where the *shift* `a : E →ₗ E'` is determined by `(Q ∘ ι)(a y, x) = Q(y, ι x)` (polar forms), and
the *Schur complement* `S = Q - (Q ∘ ι) ∘ a` is a quadratic form on `E`.  For a block decomposition
`E = E_in ⊕ E_out`, `ι` the inclusion of `E_in`, and `Q(A) = ⟨A, Γ A⟩` for a symmetric operator
`Γ` with an invertible block `Γ_in`, this is `a = Γ_in⁻¹ Γ A^out` and
`S = Γ - Γ Γ_in⁻¹ Γ` on `E_out`, the Schur complement of `Γ_in` (Mathlib's
`Matrix.schur_complement_eq₁₁` for matrices).  The splitting of the Gaussian weight of a step of
the Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:gaussian-splitting`) is this
identity for the form `⟨A, Γ A⟩` of the unit lattice.

## Main definitions

* `QuadraticForm.schurShift Q ι`: the shift `a`, the zero map when `Q ∘ ι` is degenerate.
* `QuadraticForm.schurComplement Q ι`: the Schur complement `S = Q - (Q ∘ ι) ∘ a`.

## Main statements

* `QuadraticForm.associated_comp_schurShift`: the defining property of the shift.
* `QuadraticForm.apply_add_eq_comp_add_schurShift_add_schurComplement`: **completing the square**,
  `Q (ι x + y) = (Q ∘ ι) (x + a y) + S y`.
* `QuadraticForm.schurShift_apply_self`, `QuadraticForm.schurComplement_add_left`,
  `QuadraticForm.schurComplement_apply_self`: the shift of a vector of the range is its preimage,
  and `S` does not see the range of `ι`.
* `QuadraticForm.schurComplement_apply_eq_apply_sub`: `S y = Q (y - ι (a y))`, the value of `Q` at
  the component of `y` which is `Q`-orthogonal to the range of `ι`;
  `QuadraticForm.associated_schurComplement`: its polar form.
* `QuadraticForm.PosDef.comp_schurComplement`: for `Q` positive definite, `S` is positive definite
  on every subspace which meets the range of `ι` only in `0`.

The Gaussian integral over the variable of `E'` is
`QuadraticForm.integral_exp_neg_half_apply_add`
(`ForMathlib/Analysis/SpecialFunctions/Gaussian/Splitting.lean`).

## References

* Upstream's `CoreLean.gaussian_splitting`, `CoreLean.gaussian_splitting_integral` and
  `CoreLean.innerInverse` (`CoreLean/GaussianSplitting.lean`) state the same identity and integral
  for a symmetric matrix `Γ` on `ι ⊕ κ`, `Q = x ⬝ Γ x` and `ι = Sum.elim · 0`, with
  `a = innerInverse Γ *ᵥ (Γ *ᵥ A^out)`; the bridge deriving them from these statements is owed.
  Mathlib's `Matrix.schur_complement_eq₁₁` is the determinant identity of the block form.

A Mathlib candidate.
-/

@[expose] public section

open QuadraticMap

namespace QuadraticForm

section Field

variable {K E E' : Type*} [Field K] [Invertible (2 : K)] [AddCommGroup E] [Module K E]
  [AddCommGroup E'] [Module K E'] [FiniteDimensional K E']

open scoped Classical in
/-- **The shift of the Schur complement**: the linear map `a : E → E'` with
`(Q ∘ ι)(a y, x) = Q(y, ι x)` for the polar forms (`associated_comp_schurShift`), when the polar
form of `Q ∘ ι` is nondegenerate; the zero map otherwise (a junk value).  For a block decomposition
it is `Γ_in⁻¹ Γ A^out`, the mean `a = C^in Γ A^out` of Core `lem:gaussian-splitting`. -/
noncomputable def schurShift (Q : QuadraticForm K E) (ι : E' →ₗ[K] E) : E →ₗ[K] E' :=
  if h : (associated (Q.comp ι)).Nondegenerate then
    (LinearMap.BilinForm.toDual (associated (Q.comp ι)) h).symm.toLinearMap ∘ₗ ι.dualMap ∘ₗ
      associated Q
  else 0

/-- **The Schur complement of `Q` along `ι`**: `S = Q - (Q ∘ ι) ∘ a`, with the shift `a`
(`schurShift`).  For a block decomposition it is the form `Γ - Γ Γ_in⁻¹ Γ` on the outer
variables, the form of the outer field in Core `lem:gaussian-splitting`. -/
noncomputable def schurComplement (Q : QuadraticForm K E) (ι : E' →ₗ[K] E) : QuadraticForm K E :=
  Q - (Q.comp ι).comp (schurShift Q ι)

variable {Q : QuadraticForm K E} {ι : E' →ₗ[K] E}

theorem schurComplement_apply (y : E) :
    schurComplement Q ι y = Q y - Q (ι (schurShift Q ι y)) :=
  rfl

/-- **The defining property of the shift**: `(Q ∘ ι)(a y, x) = Q(y, ι x)`. -/
theorem associated_comp_schurShift (h : (associated (Q.comp ι)).Nondegenerate) (y : E) (x : E') :
    associated (Q.comp ι) (schurShift Q ι y) x = associated Q y (ι x) := by
  rw [schurShift, dite_eq_left_of_eq_true (eq_true h), LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearMap.BilinForm.apply_toDual_symm_apply, LinearMap.dualMap_apply]

/-- The shift is the only map with its defining property. -/
theorem schurShift_eq_iff (h : (associated (Q.comp ι)).Nondegenerate) (y : E) (a : E') :
    schurShift Q ι y = a ↔ ∀ x, associated (Q.comp ι) a x = associated Q y (ι x) := by
  refine ⟨fun ha x ↦ ha ▸ associated_comp_schurShift h y x, fun ha ↦ ?_⟩
  refine sub_eq_zero.1 (h.1 _ fun x ↦ ?_)
  rw [map_sub, LinearMap.sub_apply, associated_comp_schurShift h, ha, sub_self]

/-- **The shift of a vector of the range** of `ι` is its preimage. -/
theorem schurShift_apply_self (h : (associated (Q.comp ι)).Nondegenerate) (x : E') :
    schurShift Q ι (ι x) = x :=
  (schurShift_eq_iff h _ _).2 fun x' ↦ by rw [associated_comp, LinearMap.compl₁₂_apply]

/-- **Completing the square**: `Q (ι x + y) = (Q ∘ ι) (x + a y) + S y`, with the shift `a`
(`schurShift`) and the Schur complement `S` (`schurComplement`) (Core `lem:gaussian-splitting`,
`eq:gaussian-splitting`). -/
theorem apply_add_eq_comp_add_schurShift_add_schurComplement
    (h : (associated (Q.comp ι)).Nondegenerate) (x : E') (y : E) :
    Q (ι x + y) = (Q.comp ι) (x + schurShift Q ι y) + schurComplement Q ι y := by
  have hQ : ∀ u, Q u = associated Q u u := fun u ↦ (associated_eq_self_apply K Q u).symm
  have hk := associated_comp_schurShift h y x
  rw [associated_comp, LinearMap.compl₁₂_apply] at hk
  have s₁ := QuadraticMap.associated_isSymm K Q y (ι x)
  have s₂ := QuadraticMap.associated_isSymm K Q (ι (schurShift Q ι y)) (ι x)
  rw [schurComplement_apply, QuadraticMap.comp_apply, ι.map_add, hQ (ι x + y), hQ (ι x + _), hQ y,
    hQ (ι (schurShift Q ι y))]
  simp only [map_add, LinearMap.add_apply]
  linear_combination -s₁ + s₂ - 2 * hk

/-- **The Schur complement does not see the range of `ι`**: `S (ι x + y) = S y`. -/
theorem schurComplement_add_left (h : (associated (Q.comp ι)).Nondegenerate) (x : E') (y : E) :
    schurComplement Q ι (ι x + y) = schurComplement Q ι y := by
  have e₁ := apply_add_eq_comp_add_schurShift_add_schurComplement h 0 (ι x + y)
  rw [map_zero, zero_add, zero_add, (schurShift Q ι).map_add, schurShift_apply_self h] at e₁
  exact add_left_cancel (e₁.symm.trans (apply_add_eq_comp_add_schurShift_add_schurComplement h x y))

theorem schurShift_of_not_nondegenerate (h : ¬(associated (Q.comp ι)).Nondegenerate) :
    schurShift Q ι = 0 := by
  unfold schurShift
  exact dite_eq_right_of_eq_false (eq_false h)

/-- **The Schur complement vanishes on the range of `ι`**: `S (ι x) = 0`. -/
theorem schurComplement_apply_self (h : (associated (Q.comp ι)).Nondegenerate) (x : E') :
    schurComplement Q ι (ι x) = 0 := by
  rw [← add_zero (ι x), schurComplement_add_left h, map_zero]

/-- **The Schur complement is `Q` at the `Q`-orthogonal component**: `S y = Q (y - ι (a y))`. -/
theorem schurComplement_apply_eq_apply_sub (h : (associated (Q.comp ι)).Nondegenerate) (y : E) :
    schurComplement Q ι y = Q (y - ι (schurShift Q ι y)) := by
  rw [sub_eq_neg_add, ← map_neg, apply_add_eq_comp_add_schurShift_add_schurComplement h,
    neg_add_cancel, map_zero, zero_add]

/-- **The polar form of the Schur complement**: `S(y, y') = Q(y, y') - Q(y, ι (a y'))`. -/
theorem associated_schurComplement (h : (associated (Q.comp ι)).Nondegenerate) (y y' : E) :
    associated (schurComplement Q ι) y y' =
      associated Q y y' - associated Q y (ι (schurShift Q ι y')) := by
  rw [schurComplement, map_sub, LinearMap.sub_apply, LinearMap.sub_apply, associated_comp,
    LinearMap.compl₁₂_apply, associated_comp_schurShift h]

end Field

section Ordered

variable {K E E' E'' : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Invertible (2 : K)]
  [AddCommGroup E] [Module K E] [AddCommGroup E'] [Module K E'] [FiniteDimensional K E']
  [AddCommGroup E''] [Module K E''] {Q : QuadraticForm K E} {ι : E' →ₗ[K] E}

/-- **The Schur complement of a positive definite form is positive definite off the range of
`ι`**: for `Q` positive definite, `ι` injective and `j` injective with a range which meets the
range of `ι` only in `0`, `S ∘ j` is positive definite. -/
theorem PosDef.comp_schurComplement (hQ : Q.PosDef) (hι : Function.Injective ι)
    {j : E'' →ₗ[K] E} (hj : Function.Injective j)
    (hd : Disjoint (LinearMap.range j) (LinearMap.range ι)) :
    ((schurComplement Q ι).comp j).PosDef := fun z hz ↦ by
  have h := (hQ.comp_of_injective hι).nondegenerate_associated
  rw [QuadraticMap.comp_apply, schurComplement_apply_eq_apply_sub h]
  refine hQ _ fun h0 ↦ hz (hj ?_)
  have hmem : j z ∈ LinearMap.range j ⊓ LinearMap.range ι :=
    ⟨LinearMap.mem_range_self j z, sub_eq_zero.1 h0 ▸ LinearMap.mem_range_self ι _⟩
  rw [hd.eq_bot, Submodule.mem_bot] at hmem
  rw [hmem, map_zero]

end Ordered

end QuadraticForm
