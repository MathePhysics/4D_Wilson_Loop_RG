module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.Complexification
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSesq

/-!
# Coercive operators on a complexification

Let `E` be a real inner product space and `V = E ⊕ iE` a complexification of it (`RealForm`), with
the extended inner product `b` (`RealForm.sesqExtend`).  A real operator `S` of `E` which is
coercive, `c ‖a‖² ≤ ⟪a, S a⟫`, has a coercive extension: `c b(v, v) ≤ Re b(S̃ v, v)`
(`RealForm.mul_re_sesqExtend_le_re_sesqExtend_extend`), since the real part of `b(S̃ v, v)` is
`⟪S a, a⟫ + ⟪S b, b⟫` at `v = a + ib`.  A complex operator coercive in this sense, with `c > 0`, is
bounded below, `c² b(v, v) ≤ b(T v, T v)`, hence injective, hence invertible in finite dimension,
with an inverse of norm at most `c⁻¹` for the norm of `b`.  This is the inequality of Supplement
`S-lem:coercive-step`.

## Main statements

* `RealForm.mul_re_sesqExtend_le_re_sesqExtend_extend`: the extension of a coercive operator is
  coercive.
* `RealForm.sq_mul_re_sesqExtend_le_re_sesqExtend_apply`: a coercive operator is bounded below.
* `RealForm.isUnit_of_mul_re_sesqExtend_le`, `RealForm.sq_mul_re_sesqExtend_ringInverse_le`: a
  coercive operator is invertible in finite dimension, with `‖T⁻¹‖ ≤ c⁻¹`.

## Implementation notes

Goes with `RealForm` (`Complex/RealForm.lean`), and with it a Mathlib candidate, next to the
complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-lem:coercive-step`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate RealInnerProductSpace

noncomputable section

namespace RealForm

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup V]
  [Module ℂ V] (e : RealForm E V)

/-- **The real part of the extended form at an extended operator**: at `v = a + ib`,
`Re b(S̃ v, v) = ⟪S a, a⟫ + ⟪S b, b⟫`. -/
theorem re_sesqExtend_extend_apply (S : E →ₗ[ℝ] E) (v : V) :
    (e.sesqExtend (innerₗ E) (e.extend S v) v).re =
      ⟪S (e.reHom v), e.reHom v⟫ + ⟪S (e.imHom v), e.imHom v⟫ := by
  obtain ⟨⟨a, b⟩, rfl⟩ := e.equiv.surjective v
  simp [extend_equiv, sesqExtend_apply]

/-- **The extension of a coercive operator is coercive**: if `c ‖a‖² ≤ ⟪a, S a⟫` on `E`, then
`c b(v, v) ≤ Re b(S̃ v, v)` on `V` for the extended inner product `b`
(`re_sesqExtend_extend_apply`, `sesqExtend_inner_self`). -/
theorem mul_re_sesqExtend_le_re_sesqExtend_extend {S : E →ₗ[ℝ] E} {c : ℝ}
    (h : ∀ a, c * ‖a‖ ^ 2 ≤ ⟪a, S a⟫) (v : V) :
    c * (e.sesqExtend (innerₗ E) v v).re ≤ (e.sesqExtend (innerₗ E) (e.extend S v) v).re := by
  rw [re_sesqExtend_extend_apply, sesqExtend_inner_self, Complex.ofReal_re, mul_add]
  exact add_le_add ((h _).trans_eq (real_inner_comm _ _)) ((h _).trans_eq (real_inner_comm _ _))

/-- **A coercive complex operator is injective**: if `c b(v, v) ≤ Re b(T v, v)` with `c > 0` for
the extended inner product `b`, then `T v = 0` forces `b(v, v) = 0`, so `v = 0`
(`sesqExtend_inner_self_eq_zero`). -/
theorem injective_of_mul_re_sesqExtend_le {T : V →ₗ[ℂ] V} {c : ℝ} (hc : 0 < c)
    (h : ∀ v, c * (e.sesqExtend (innerₗ E) v v).re ≤ (e.sesqExtend (innerₗ E) (T v) v).re) :
    Function.Injective T := by
  refine (injective_iff_map_eq_zero T).2 fun v hv ↦ (e.sesqExtend_inner_self_eq_zero).1 ?_
  have h₀ := h v
  rw [hv, map_zero, LinearMap.zero_apply, Complex.zero_re] at h₀
  rw [sesqExtend_inner_self] at h₀ ⊢
  rw [Complex.ofReal_re] at h₀
  have : ‖e.reHom v‖ ^ 2 + ‖e.imHom v‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h₀ hc) (by positivity)
  rw [this, Complex.ofReal_zero]

/-- **A coercive complex operator is invertible** in finite dimension
(`injective_of_mul_re_sesqExtend_le`). -/
theorem isUnit_of_mul_re_sesqExtend_le [FiniteDimensional ℝ E] {T : V →ₗ[ℂ] V} {c : ℝ}
    (hc : 0 < c)
    (h : ∀ v, c * (e.sesqExtend (innerₗ E) v v).re ≤ (e.sesqExtend (innerₗ E) (T v) v).re) :
    IsUnit T := by
  have := e.finiteDimensional_complex
  have hT := e.injective_of_mul_re_sesqExtend_le hc h
  exact (Module.End.isUnit_iff T).2 ⟨hT, LinearMap.injective_iff_surjective.1 hT⟩

/-- **A coercive complex operator is bounded below**: if `c b(v, v) ≤ Re b(T v, v)` with `c ≥ 0`
for the extended inner product `b`, then `c² b(v, v) ≤ b(T v, T v)`: expand
`0 ≤ b(T v - c v, T v - c v)`, `b` being conjugate symmetric (`conj_sesqExtend_inner`). -/
theorem sq_mul_re_sesqExtend_le_re_sesqExtend_apply {T : V →ₗ[ℂ] V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ v, c * (e.sesqExtend (innerₗ E) v v).re ≤ (e.sesqExtend (innerₗ E) (T v) v).re)
    (v : V) :
    c ^ 2 * (e.sesqExtend (innerₗ E) v v).re ≤ (e.sesqExtend (innerₗ E) (T v) (T v)).re := by
  set b := e.sesqExtend (innerₗ E)
  have hpos : 0 ≤ (b (T v - (c : ℂ) • v) (T v - (c : ℂ) • v)).re := by
    rw [sesqExtend_inner_self, Complex.ofReal_re]
    positivity
  have hsymm : (b v (T v)).re = (b (T v) v).re := by
    rw [← e.conj_sesqExtend_inner (T v) v, Complex.conj_re]
  simp only [map_sub, LinearMap.sub_apply, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
    Complex.conj_ofReal, smul_eq_mul, Complex.sub_re, Complex.re_ofReal_mul] at hpos
  rw [hsymm] at hpos
  nlinarith [h v]

/-- **The inverse of a coercive complex operator is bounded by the inverse of the constant**: if
`c b(v, v) ≤ Re b(T v, v)` with `c > 0`, then `c² b(T⁻¹ w, T⁻¹ w) ≤ b(w, w)`, that is
`‖T⁻¹‖ ≤ c⁻¹` for the norm of the extended inner product
(`sq_mul_re_sesqExtend_le_re_sesqExtend_apply`, `isUnit_of_mul_re_sesqExtend_le`). -/
theorem sq_mul_re_sesqExtend_ringInverse_le [FiniteDimensional ℝ E] {T : V →ₗ[ℂ] V} {c : ℝ}
    (hc : 0 < c)
    (h : ∀ v, c * (e.sesqExtend (innerₗ E) v v).re ≤ (e.sesqExtend (innerₗ E) (T v) v).re)
    (w : V) :
    c ^ 2 * (e.sesqExtend (innerₗ E) (Ring.inverse T w) (Ring.inverse T w)).re ≤
      (e.sesqExtend (innerₗ E) w w).re := by
  have hw : T (Ring.inverse T w) = w := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel T (e.isUnit_of_mul_re_sesqExtend_le hc h),
      one_apply_eq_self]
  simpa only [hw] using e.sq_mul_re_sesqExtend_le_re_sesqExtend_apply hc.le h (Ring.inverse T w)

end RealForm
