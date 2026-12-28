module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Lemmas
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# `Ring.inverse` of scalar multiples and of conjugates

`Ring.inverse x` is the inverse of `x` if `x` is a unit and `0` otherwise.  It is homogeneous of
degree `-1` under the nonzero scalars of a field over which the ring is an algebra
(`Ring.inverse_smul`), and it commutes with the conjugation of endomorphisms by a linear
equivalence (`LinearEquiv.ringInverse_conj`, from `map_ringInverse` for the ring isomorphism
`LinearEquiv.conj`), which preserves and reflects the units (`LinearEquiv.isUnit_conj_iff`).

## Main statements

* `Ring.inverse_smul`: `Ring.inverse (c • x) = c⁻¹ • Ring.inverse x` for `c ≠ 0`.
* `LinearEquiv.ringInverse_conj`: `Ring.inverse (e.conj f) = e.conj (Ring.inverse f)`.
* `LinearEquiv.isUnit_conj_iff`: `e.conj f` is a unit exactly when `f` is.
* `LinearMap.comp_smul_comp_ringInverse_comp_smul_comp`: `G Q^*(Q G² Q^*)⁻¹ Q G` does not change
  when `Q` and `Q^*` are composed with a linear equivalence and its inverse and multiplied by
  nonzero scalars, and `LinearMap.smul_comp_comp_ringInverse_comp_comp_smul`: nor when `G` is
  multiplied by a nonzero scalar.

## Implementation notes

A Mathlib candidate: `Ring.inverse_smul` for `Mathlib/Algebra/GroupWithZero/Units/Lemmas.lean`,
next to `map_ringInverse`, and the lemmas on `LinearEquiv.conj` for
`Mathlib/Algebra/Module/Equiv/Basic.lean`.
-/

@[expose] public section

/-- **`Ring.inverse` is homogeneous of degree `-1`**: in an algebra over a field, the inverse of
`c • x` for `c ≠ 0` is `c⁻¹` times that of `x`, both sides being `0` when `x` is not a unit. -/
theorem Ring.inverse_smul {𝕜 A : Type*} [Field 𝕜] [Ring A] [Algebra 𝕜 A] {c : 𝕜} (hc : c ≠ 0)
    (x : A) : Ring.inverse (c • x) = c⁻¹ • Ring.inverse x := by
  have hc' : IsUnit (algebraMap 𝕜 A c) := (IsUnit.mk0 c hc).map (algebraMap 𝕜 A)
  have hinv : Ring.inverse (algebraMap 𝕜 A c) = algebraMap 𝕜 A c⁻¹ := by
    rw [← mul_one (Ring.inverse _), ← map_one (algebraMap 𝕜 A), ← mul_inv_cancel₀ hc, map_mul,
      ← mul_assoc, Ring.inverse_mul_cancel _ hc', one_mul]
  rw [Algebra.smul_def, Algebra.smul_def, Ring.inverse_mul (Or.inl hc'), hinv, Algebra.commutes]

/-- **`Ring.inverse` commutes with the conjugation by a linear equivalence**: `e.conj` is a ring
isomorphism of the endomorphism rings (`LinearEquiv.conjRingEquiv`, `map_ringInverse`). -/
theorem LinearEquiv.ringInverse_conj {R M M' : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid M'] [Module R M'] (e : M ≃ₗ[R] M') (f : Module.End R M) :
    Ring.inverse (e.conj f) = e.conj (Ring.inverse f) :=
  (map_ringInverse e.conjRingEquiv f).symm

/-- **The conjugation by a linear equivalence preserves and reflects the units**: `e.conj` is a
ring isomorphism of the endomorphism rings (`LinearEquiv.conjRingEquiv`). -/
@[simp]
theorem LinearEquiv.isUnit_conj_iff {R M M' : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] [AddCommMonoid M'] [Module R M'] (e : M ≃ₗ[R] M') {f : Module.End R M} :
    IsUnit (e.conj f) ↔ IsUnit f :=
  isUnit_map_iff e.conjRingEquiv f

/-- **`G Q^*(Q G² Q^*)⁻¹ Q G` is invariant under the equivalences and the scalars**: replacing `Q`
by `b • (e ∘ Q)` and `Q^*` by `a • (Q^* ∘ e⁻¹)`, for a linear equivalence `e` and nonzero scalars
`a`, `b`, does not change it (`Ring.inverse_smul`, `LinearEquiv.ringInverse_conj`). -/
theorem LinearMap.comp_smul_comp_ringInverse_comp_smul_comp {𝕜 U V W : Type*} [Field 𝕜]
    [AddCommGroup U] [Module 𝕜 U] [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W] [Module 𝕜 W]
    (G : Module.End 𝕜 U) (Q : U →ₗ[𝕜] V) (Qs : V →ₗ[𝕜] U) (e : V ≃ₗ[𝕜] W) {a b : 𝕜}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    G ∘ₗ (a • (Qs ∘ₗ e.symm.toLinearMap)) ∘ₗ
        Ring.inverse ((b • (e.toLinearMap ∘ₗ Q)) ∘ₗ G ∘ₗ G ∘ₗ (a • (Qs ∘ₗ e.symm.toLinearMap))) ∘ₗ
        (b • (e.toLinearMap ∘ₗ Q)) ∘ₗ G =
      G ∘ₗ Qs ∘ₗ Ring.inverse (Q ∘ₗ G ∘ₗ G ∘ₗ Qs) ∘ₗ Q ∘ₗ G := by
  have hM : (b • (e.toLinearMap ∘ₗ Q)) ∘ₗ G ∘ₗ G ∘ₗ (a • (Qs ∘ₗ e.symm.toLinearMap)) =
      (a * b) • e.conj (Q ∘ₗ G ∘ₗ G ∘ₗ Qs) := by
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul, LinearMap.comp_assoc]
  rw [hM, Ring.inverse_smul (mul_ne_zero ha hb), LinearEquiv.ringInverse_conj,
    LinearEquiv.conj_apply]
  ext x
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearEquiv.coe_coe, map_smul,
    LinearEquiv.symm_apply_apply, smul_smul]
  convert one_smul 𝕜 _ using 2
  field_simp

/-- **`G Q^*(Q G² Q^*)⁻¹ Q G` is invariant under the scalings of `G`**: replacing `G` by `c • G`
for a nonzero scalar `c` does not change it (`Ring.inverse_smul`). -/
theorem LinearMap.smul_comp_comp_ringInverse_comp_comp_smul {𝕜 U V : Type*} [Field 𝕜]
    [AddCommGroup U] [Module 𝕜 U] [AddCommGroup V] [Module 𝕜 V]
    (G : Module.End 𝕜 U) (Q : U →ₗ[𝕜] V) (Qs : V →ₗ[𝕜] U) {c : 𝕜} (hc : c ≠ 0) :
    (c • G) ∘ₗ Qs ∘ₗ Ring.inverse (Q ∘ₗ (c • G) ∘ₗ (c • G) ∘ₗ Qs) ∘ₗ Q ∘ₗ (c • G) =
      G ∘ₗ Qs ∘ₗ Ring.inverse (Q ∘ₗ G ∘ₗ G ∘ₗ Qs) ∘ₗ Q ∘ₗ G := by
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
  rw [Ring.inverse_smul (mul_ne_zero hc hc)]
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
  convert one_smul 𝕜 _ using 2
  field_simp
