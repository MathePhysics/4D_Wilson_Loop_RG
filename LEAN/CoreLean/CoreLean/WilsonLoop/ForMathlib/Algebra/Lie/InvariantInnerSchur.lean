module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Lie.InvariantInner

/-!
# Schur's lemma for a simple real Lie algebra with an invariant inner product

Let `L` be a simple real Lie algebra with an invariant inner product `B`
(`LieAlgebra.IsInvariantInner`).  A real linear map `A` of `L` which commutes with every `ad x`,
`A ⁅x, y⁆ = ⁅x, A y⁆`, is a real multiple of the identity: the form `B (A x) y` is invariant,
hence a multiple of `B` (`IsInvariantInner.exists_eq_mul_of_lieInvariant`).  In particular `L`
carries no complex structure commuting with the adjoint action: it is not the realification of a
complex Lie algebra, which is the step from the simplicity of `L` to that of its complexification.

## Main statements

* `LieAlgebra.IsInvariantInner.exists_eq_smul_of_lie_comm`: `A x = c • x`.
* `LieAlgebra.IsInvariantInner.not_forall_apply_apply_eq_neg`: `A ∘ A ≠ -1`.
-/

@[expose] public section

namespace LieAlgebra.IsInvariantInner

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {B : LinearMap.BilinForm ℝ L}
  (hB : IsInvariantInner B)
include hB

/-- **Schur's lemma**: on a simple real Lie algebra with an invariant inner product, a real linear
map which commutes with the adjoint action is a real multiple of the identity. -/
theorem exists_eq_smul_of_lie_comm [FiniteDimensional ℝ L] [IsSimple ℝ L] (A : L →ₗ[ℝ] L)
    (hA : ∀ x y : L, A ⁅x, y⁆ = ⁅x, A y⁆) : ∃ c : ℝ, ∀ x, A x = c • x := by
  obtain ⟨c, hc⟩ := hB.exists_eq_mul_of_lieInvariant (B.comp A LinearMap.id) fun x y z ↦ by
    simp only [LinearMap.BilinForm.comp_apply, LinearMap.id_coe, id_eq, hA, hB.apply_lie_left]
  refine ⟨c, fun x ↦ sub_eq_zero.1 (hB.nondegenerate.1 _ fun y ↦ ?_)⟩
  have h := hc x y
  simp only [LinearMap.BilinForm.comp_apply, LinearMap.id_coe, id_eq] at h
  rw [map_sub, LinearMap.sub_apply, h, map_smul, LinearMap.smul_apply, smul_eq_mul, sub_self]

/-- **A simple real Lie algebra with an invariant inner product has no complex structure commuting
with the adjoint action**: no real linear map `A` with `A ⁅x, y⁆ = ⁅x, A y⁆` has `A (A x) = -x`
for all `x`.  By Schur's lemma `A = c`, and `c² = -1` has no real solution. -/
theorem not_forall_apply_apply_eq_neg [FiniteDimensional ℝ L] [IsSimple ℝ L] (A : L →ₗ[ℝ] L)
    (hA : ∀ x y : L, A ⁅x, y⁆ = ⁅x, A y⁆) : ¬∀ x, A (A x) = -x := by
  intro hAA
  have := IsSimple.nontrivial ℝ L
  obtain ⟨c, hc⟩ := hB.exists_eq_smul_of_lie_comm A hA
  obtain ⟨x, hx⟩ := exists_ne (0 : L)
  have h : (c * c + 1) • x = 0 := by
    rw [add_smul, one_smul, mul_smul, ← hc, ← hc, hAA, neg_add_cancel]
  rcases smul_eq_zero.1 h with h | h
  · nlinarith [mul_self_nonneg c]
  · exact hx h

end LieAlgebra.IsInvariantInner
