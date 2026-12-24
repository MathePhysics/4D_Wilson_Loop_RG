module

public import Mathlib.Algebra.Module.Submodule.Equiv

@[expose] public section

/-!
# Linear maps carried to one another by linear equivalences

If linear equivalences `e_F : F ≃ F'` and `e_M : M ≃ M'` carry a map `D : F → M` to `D' : F' → M'`
(`D' ∘ e_F = e_M ∘ D`), the inverse equivalences carry `D'` back to `D`, and the range of `D'` is
the image of the range of `D` under `e_M`.

## Main statements

* `LinearEquiv.symm_apply_of_apply_eq`: `f (e⁻¹ x') = e'⁻¹ (f' x')` when `f' ∘ e = e' ∘ f`.
* `LinearMap.range_eq_map_of_comp_eq`: `ran D' = e_M (ran D)` when `D' ∘ e_F = e_M ∘ D`.

## Implementation notes

Both are Mathlib candidates: the first for `Mathlib/Algebra/Module/Equiv/Basic.lean`, the second
for `Mathlib/Algebra/Module/Submodule/Range.lean`, next to `LinearMap.range_comp`.
-/

variable {R F F' M M' : Type*} [Semiring R] [AddCommMonoid F] [Module R F] [AddCommMonoid F']
  [Module R F'] [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']

/-- **The inverse equivalences carry a transported map back**: if `f' ∘ e = e' ∘ f`, then
`f ∘ e⁻¹ = e'⁻¹ ∘ f'`. -/
theorem LinearEquiv.symm_apply_of_apply_eq {f : F → M} {f' : F' → M'} {e : F ≃ₗ[R] F'}
    {e' : M ≃ₗ[R] M'} (hf : ∀ x, f' (e x) = e' (f x)) (x' : F') :
    f (e.symm x') = e'.symm (f' x') := by
  rw [← e.apply_symm_apply x', hf, e'.symm_apply_apply, e.symm_apply_apply]

/-- **The range is transported by linear equivalences**: if `D' ∘ e_F = e_M ∘ D`, then
`ran D' = e_M (ran D)`. -/
theorem LinearMap.range_eq_map_of_comp_eq {D : F →ₗ[R] M} {D' : F' →ₗ[R] M'} (eF : F ≃ₗ[R] F')
    (eM : M ≃ₗ[R] M') (hD : D' ∘ₗ (eF : F →ₗ[R] F') = (eM : M →ₗ[R] M') ∘ₗ D) :
    LinearMap.range D' = (LinearMap.range D).map (eM : M →ₗ[R] M') := by
  rw [← LinearMap.range_comp, ← hD, LinearMap.range_comp_of_range_eq_top _ eF.range]
