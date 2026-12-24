module

public import Mathlib.LinearAlgebra.BilinearForm.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The form of the Hessian difference

Supplement `S-sec:symbols`, "The operators": the gauge invariance of the action gives the Ward
identity `S-eq:hessian-defect`, `⟨A, 𝐇 D λ⟩ = T(J, λ, A)`, with a form `T(J, ·, ·)` linear in the
current `J`.  With a gauge parameter `φ` and `Π_D = D φ`, it follows that the Hessian `𝐇` and its
gauge invariant part `h = (1 - Π_D)^T 𝐇 (1 - Π_D)` differ by the form of `S-eq:hessian-difference`,

`⟨A', 𝐇 A⟩ - ⟨(1 - Π_D) A', 𝐇 (1 - Π_D) A⟩ = T(J, φ_{A'}, A) + T(J, φ_A, A') - T(J, φ_A, D φ_{A'})`.

This file states that argument once, for a bilinear pairing on a module, on a submodule
of admissible forms on which `𝐇` is symmetric: the forms with values in `𝔤` for the real `ℓ²`
spaces (`Core/HessianDifference.lean`), in `𝔤^c` for upstream's complex pairing
(`Core/StepOperators.lean`).  It uses no property of `φ` beyond the Ward identity on its range.

## Main definitions

* `CoreLean.WilsonLoop.hessianDifferenceForm D φ T`: the form
  `(A', A) ↦ T(φ A', A) + T(φ A, A') - T(φ A, D φ A')`, linear in `T`.

## Main statements

* `CoreLean.WilsonLoop.hessianDifferenceForm_eq_sub`: under the Ward identity and the symmetry of
  `𝐇`, `hessianDifferenceForm D φ T A' A = ⟨A', 𝐇 A⟩ - ⟨(1 - Dφ) A', 𝐇 (1 - Dφ) A⟩` on the
  admissible forms.
* `CoreLean.WilsonLoop.hessianDifferenceForm_apply_swap`: under the same hypotheses the form is
  symmetric on the admissible forms; `hessianDifferenceForm_apply_sub_apply_swap` gives its
  antisymmetric part in general.

## Implementation notes

The form of `S-eq:hessian-difference` is not symmetric when the current `j` is not that of the
Ward identity (`hessianDifferenceForm_apply_sub_apply_swap`).  As in Core `def:landau-operators`,
where every operator is the symmetric operator of its form, `K(U, j)` is taken to be the operator
of its symmetric part, in both settings; at the current of the Ward identity this changes nothing
(`hessianDifferenceForm_apply_swap`).

## References

* Supplement `S-eq:gauge-invariant-hessian`, `S-eq:hessian-defect`, `S-eq:hessian-difference`.
-/

open LinearMap (BilinForm)

namespace CoreLean.WilsonLoop

variable {R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- **The form of the Hessian difference** (Supplement `S-eq:hessian-difference`): for a gauge
derivative `D`, a gauge parameter `φ` and a defect form `T`,
`(A', A) ↦ T(φ A', A) + T(φ A, A') - T(φ A, D φ A')`, linear in `T`.  It is not symmetric in
general (`hessianDifferenceForm_apply_sub_apply_swap`); under the Ward identity it is symmetric on
the admissible forms (`hessianDifferenceForm_apply_swap`). -/
def hessianDifferenceForm (D : F →ₗ[R] E) (φ : E →ₗ[R] F) :
    (F →ₗ[R] E →ₗ[R] R) →ₗ[R] BilinForm R E where
  toFun T := T.compl₁₂ φ LinearMap.id + (T.compl₁₂ φ LinearMap.id).flip -
    (T.compl₁₂ φ (D ∘ₗ φ)).flip
  map_add' T T' := by
    ext
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.flip_apply,
      LinearMap.compl₁₂_apply, LinearMap.id_apply]
    ring
  map_smul' c T := by
    ext
    simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.flip_apply, LinearMap.compl₁₂_apply, LinearMap.id_apply, RingHom.id_apply,
      smul_eq_mul]
    ring

@[simp]
theorem hessianDifferenceForm_apply (D : F →ₗ[R] E) (φ : E →ₗ[R] F) (T : F →ₗ[R] E →ₗ[R] R)
    (A' A : E) :
    hessianDifferenceForm D φ T A' A = T (φ A') A + T (φ A) A' - T (φ A) (D (φ A')) :=
  rfl

/-- **The antisymmetric part of the form of the Hessian difference**:
`β(A', A) - β(A, A') = T(φ A', D φ A) - T(φ A, D φ A')`.  For the defect form of a current `j`
with `D^T j ≠ 0` it does not vanish, so that the form `S-eq:hessian-difference` is not symmetric
for a general `j`. -/
theorem hessianDifferenceForm_apply_sub_apply_swap (D : F →ₗ[R] E) (φ : E →ₗ[R] F)
    (T : F →ₗ[R] E →ₗ[R] R) (A' A : E) :
    hessianDifferenceForm D φ T A' A - hessianDifferenceForm D φ T A A' =
      T (φ A') (D (φ A)) - T (φ A) (D (φ A')) := by
  simp only [hessianDifferenceForm_apply]
  ring

variable (B : BilinForm R E) (H : Module.End R E) (V : Submodule R E)
  (hH : ∀ X ∈ V, ∀ Y ∈ V, B X (H Y) = B Y (H X)) (D : F →ₗ[R] E) (φ : E →ₗ[R] F)
  (hDφ : ∀ A ∈ V, D (φ A) ∈ V) (T : F →ₗ[R] E →ₗ[R] R)
  (hward : ∀ X ∈ V, ∀ A ∈ V, B X (H (D (φ A))) = T (φ A) X)

include hH hDφ hward in
/-- **The Hessian difference from the Ward identity** (Supplement `S-eq:hessian-difference`): for a
pairing `B`, an operator `𝐇` symmetric on a submodule `V` of admissible forms, a gauge
derivative `D` and a gauge parameter `φ` with `D φ (V) ⊆ V`, and a form `T` satisfying the Ward
identity `B(X, 𝐇 D φ A) = T(φ A, X)` on `V` (`S-eq:hessian-defect` on the image of `V` by `φ`),
`T(φ A', A) + T(φ A, A') - T(φ A, D φ A') = B(A', 𝐇 A) - B((1 - Dφ) A', 𝐇 (1 - Dφ) A)` for
`A', A ∈ V`. -/
theorem hessianDifferenceForm_eq_sub {A' A : E} (hA' : A' ∈ V) (hA : A ∈ V) :
    hessianDifferenceForm D φ T A' A =
      B A' (H A) - B (A' - D (φ A')) (H (A - D (φ A))) := by
  have w1 := hward A' hA' A hA
  have w2 := hward A hA A' hA'
  have w3 := hward _ (hDφ A' hA') A hA
  have w4 := hH (D (φ A')) (hDφ A' hA') A hA
  rw [hessianDifferenceForm_apply, ← w1, ← w2, ← w3]
  simp only [map_sub, LinearMap.sub_apply]
  linear_combination (-1 : R) * w4

include hH hDφ hward in
/-- **Under the Ward identity the form of the Hessian difference is symmetric** on the admissible
forms: `β(A', A) = β(A, A')`, so that taking its symmetric part changes nothing at the current
of the Ward identity. -/
theorem hessianDifferenceForm_apply_swap {A' A : E} (hA' : A' ∈ V) (hA : A ∈ V) :
    hessianDifferenceForm D φ T A' A = hessianDifferenceForm D φ T A A' := by
  rw [hessianDifferenceForm_eq_sub B H V hH D φ hDφ T hward hA' hA,
    hessianDifferenceForm_eq_sub B H V hH D φ hDφ T hward hA hA', hH A' hA' A hA,
    hH _ (V.sub_mem hA' (hDφ A' hA')) _ (V.sub_mem hA (hDφ A hA))]

end CoreLean.WilsonLoop
