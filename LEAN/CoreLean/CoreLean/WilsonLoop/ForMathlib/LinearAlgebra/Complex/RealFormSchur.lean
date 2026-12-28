module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormExtend
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormRangeProj

/-!
# Positive definite operators and Schur complements on complexifications

Let `V`, `V'` be complexifications of finite-dimensional real inner product spaces `E`, `E'`
(`RealForm`), with the extended inner products `b` (`RealForm.sesqExtend`) and the adjoint `T^*`
of a complex linear map (`RealForm.adjoint`).

An operator `A` of `V` is *positive definite* (`RealForm.IsPosDef`) when it is self-adjoint and
`Re b(A v, v) > 0` for `v ≠ 0`.  It is then invertible (`RealForm.IsPosDef.isUnit`), its inverse
is positive definite (`RealForm.IsPosDef.ringInverse`), and so are `T^* A T` for every injective
`T` (`RealForm.IsPosDef.adjoint_comp_comp`) and `T A T^*` for every surjective `T`
(`RealForm.IsPosDef.comp_comp_adjoint`).

The *Schur complement* of `A` on the range of `T : V → V'` is
`A_T = A - A T (T^* A T)⁻¹ T^* A` (`RealForm.schurComplement`), with `Ring.inverse` for the
inverse: for `A = 1` it is `1 - R`, `R = T (T^* T)⁻¹ T^*` the orthogonal projection onto the range
of `T` (`RealForm.rangeProj`, `RealForm.schurComplement_one`).  It vanishes on the range of `T`
and its range is orthogonal to it, and **the operator `(1 - R) A_T (1 - R) + R` is invertible**
when `A` and `T^* A T` are and `T` is injective
(`RealForm.isUnit_compl_schurComplement_compl_add_rangeProj`): no positivity is needed, only that a
vector of `ker T^*` which `A_T` maps into the range of `T` vanishes.  For `A` positive definite and
`T` injective all the hypotheses hold
(`RealForm.IsPosDef.isUnit_compl_schurComplement_compl_add_rangeProj`).

These are the symbols at `U = 1` of the transverse form `Δ̃_j(1)`, the Schur complement of the
inverse of the covariance `S̃_j(1)` on the range of the gauge action `D̄_j(1)`, and of the
operator `A₁(1) = P_T Δ̃_j(1) P_T + Q(1)` of the split of the top level (Supplement
`S-prop:top-level` (a), (c), `S-sec:symbols`).

The complex linear extension of real operators of a finite-dimensional real form reflects the
units (`RealForm.extendAlgHom` is a local homomorphism), so it commutes with `Ring.inverse`
(`RealForm.extend_ringInverse`).

## Implementation notes

The Schur complement and the invertibility of `(1 - R) X (1 - R) + R` exist for operators of
inner product spaces: `LinearMap.schurComplement` (on a closed subspace),
`LinearMap.regularisedSchurComplement` (`M - M D (Dᵀ M D + P)⁻¹ Dᵀ M`, of which
`RealForm.schurComplement` is the case `P = 0`) and
`LinearMap.IsPositive.isUnit_comp_comp_add_comp_comp_adjoint`, for Mathlib's
`LinearMap.IsPositive`.  The fibres of the complex extensions of the operators of the levels are
complexifications `V` of real inner product spaces, given by a `RealForm` and carrying the
extended sesquilinear form `RealForm.sesqExtend`, so the statements here are written with the
adjoint and the positivity of the real form (`RealForm.adjoint`, `RealForm.IsPosDef`).  The
complexifications now carry their inner product spaces (`RealForm.WithInner`,
`Complex/RealFormInner.lean`), on which `RealForm.adjoint` is `LinearMap.adjoint`
(`RealForm.linearMap_adjoint_arrowCongr`) and `RealForm.IsPosDef` is positive definiteness
(`RealForm.isPosDef_iff`, `Complex/RealFormPosDef.lean`); what remains is to derive the results of
this file from the `LinearMap` versions through `LinearEquiv.conj e.toWithInner`.

Goes with `RealForm` (`Complex/RealForm.lean`), and with it a Mathlib candidate, next to the
complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.

## Main definitions

* `RealForm.IsPosDef e A`: `A` is self-adjoint and positive definite for the extended inner
  product.
* `RealForm.schurComplement e e' A T`: `A - A T (T^* A T)⁻¹ T^* A`.

## Main statements

* `RealForm.IsPosDef.isUnit`, `RealForm.IsPosDef.ringInverse`,
  `RealForm.IsPosDef.adjoint_comp_comp`, `RealForm.IsPosDef.comp_comp_adjoint`.
* `RealForm.isUnit_compl_schurComplement_compl_add_rangeProj`: `(1 - R) A_T (1 - R) + R` is
  invertible.
* `RealForm.extend_ringInverse`: `(S⁻¹)~ = (S̃)⁻¹`; `RealForm.extend_sub`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:top-level` (a), (c), `S-sec:symbols`.
-/

@[expose] public section

open Function

noncomputable section

namespace RealForm

/-! ### The extension reflects the units -/

section Extend

variable {E V : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [AddCommGroup V]
  [Module ℂ V] (e : RealForm E V)

omit [FiniteDimensional ℝ E] in
/-- **The extension commutes with differences.** -/
theorem extend_sub (S S' : Module.End ℝ E) : e.extend (S - S') = e.extend S - e.extend S' :=
  map_sub e.extendAlgHom S S'

/-- **The complex linear extension reflects the units**: if `S̃` is invertible, `S` is injective,
`S̃` extending `S` along the injective inclusion `E → V`, hence invertible. -/
instance isLocalHom_extendAlgHom : IsLocalHom e.extendAlgHom where
  map_nonunit S h := by
    refine (LinearMap.isUnit_iff_ker_eq_bot S).2 (LinearMap.ker_eq_bot'.2 fun a ha ↦ ?_)
    have hinj := ((Module.End.isUnit_iff _).1 h).1
    refine e.incl_injective (hinj ?_)
    rw [extendAlgHom_apply, extend_incl, ha, map_zero, map_zero]

/-- **The extension commutes with the inverse**: `(S⁻¹)~ = (S̃)⁻¹`, both `0` when `S` is not
invertible (`map_ringInverse`, `isLocalHom_extendAlgHom`). -/
theorem extend_ringInverse (S : Module.End ℝ E) :
    e.extend (Ring.inverse S) = Ring.inverse (e.extend S) :=
  map_ringInverse e.extendAlgHom S

end Extend

variable {E E' V V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (e : RealForm E V) (e' : RealForm E' V')

/-! ### Positive definite operators -/

/-- **A positive definite operator of a complexification**: `A` is self-adjoint for the extended
inner product `b` (`RealForm.adjoint`) and `Re b(A v, v) > 0` for every `v ≠ 0`. -/
def IsPosDef (A : Module.End ℂ V) : Prop :=
  e.adjoint e A = A ∧ ∀ v, v ≠ 0 → 0 < (e.sesqExtend (innerₗ E) (A v) v).re

namespace IsPosDef

variable {e e'} {A : Module.End ℂ V}

/-- **A positive definite operator is injective.** -/
theorem injective (hA : e.IsPosDef A) : Injective A :=
  (injective_iff_map_eq_zero A).2 fun v hv ↦ by
    by_contra h
    simpa [hv] using hA.2 v h

/-- **A positive definite operator is invertible.** -/
theorem isUnit [FiniteDimensional ℂ V] (hA : e.IsPosDef A) : IsUnit A :=
  (LinearMap.isUnit_iff_ker_eq_bot A).2 (LinearMap.ker_eq_bot.2 hA.injective)

/-- **The inverse of a positive definite operator is positive definite**:
`b(A⁻¹ v, v) = conj b(A w, w)` for `w = A⁻¹ v` (`conj_sesqExtend_inner`). -/
theorem ringInverse [FiniteDimensional ℂ V] (hA : e.IsPosDef A) : e.IsPosDef (Ring.inverse A) := by
  obtain ⟨u, rfl⟩ := hA.isUnit
  refine ⟨by rw [adjoint_ringInverse, hA.1], fun v hv ↦ ?_⟩
  set w := Ring.inverse (u : Module.End ℂ V) v
  have hvw : v = (u : Module.End ℂ V) w := by
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel _ u.isUnit, one_apply_eq_self]
  have hw : w ≠ 0 := fun h ↦ hv (by rw [hvw, h, map_zero])
  rw [hvw, ← e.conj_sesqExtend_inner, Complex.conj_re]
  exact hA.2 w hw

/-- **`T^* A T` is positive definite for `A` positive definite and `T` injective**:
`b(T^* A T v, v) = b'(A T v, T v)` (`isAdjointPair_adjoint`, `conj_sesqExtend_inner`). -/
theorem adjoint_comp_comp {A : Module.End ℂ V'} (hA : e'.IsPosDef A) {T : V →ₗ[ℂ] V'}
    (hT : Injective T) : e.IsPosDef (e.adjoint e' T ∘ₗ A ∘ₗ T) := by
  refine ⟨by rw [adjoint_comp e e' e, adjoint_comp e e' e', adjoint_adjoint, hA.1,
    LinearMap.comp_assoc], fun v hv ↦ ?_⟩
  have hb : e.sesqExtend (innerₗ E) ((e.adjoint e' T ∘ₗ A ∘ₗ T) v) v =
      e'.sesqExtend (innerₗ E') (A (T v)) (T v) := by
    rw [← e.conj_sesqExtend_inner, LinearMap.comp_apply, LinearMap.comp_apply,
      ← e.isAdjointPair_adjoint e' T, e'.conj_sesqExtend_inner]
  rw [hb]
  exact hA.2 _ fun h ↦ hv (hT (by rw [h, map_zero]))

/-- **`T A T^*` is positive definite for `A` positive definite and `T` onto**: `T^*` is injective
(`injective_adjoint_of_surjective`) and `T = (T^*)^*` (`IsPosDef.adjoint_comp_comp`). -/
theorem comp_comp_adjoint (hA : e.IsPosDef A) {T : V →ₗ[ℂ] V'} (hT : Surjective T) :
    e'.IsPosDef (T ∘ₗ A ∘ₗ e.adjoint e' T) := by
  have h := hA.adjoint_comp_comp (e := e') (injective_adjoint_of_surjective (e := e) (e' := e') hT)
  rwa [adjoint_adjoint] at h

end IsPosDef

/-! ### The Schur complement on the range of a map -/

/-- **The Schur complement of `A` on the range of `T`**: `A - A T (T^* A T)⁻¹ T^* A`, with the
adjoint for the extended inner products and `Ring.inverse`.  For `A = 1` it is the projection
`1 - T (T^* T)⁻¹ T^*` onto the orthogonal complement of the range of `T`
(`schurComplement_one`); it is the complex analogue of
`LinearMap.regularisedSchurComplement` without regularisation. -/
def schurComplement (A : Module.End ℂ V') (T : V →ₗ[ℂ] V') : Module.End ℂ V' :=
  A - A ∘ₗ T ∘ₗ Ring.inverse (e.adjoint e' T ∘ₗ A ∘ₗ T) ∘ₗ e.adjoint e' T ∘ₗ A

/-- **The Schur complement of the identity is the projection onto the orthogonal complement of
the range**: `1 - T (T^* T)⁻¹ T^*`. -/
theorem schurComplement_one (T : V →ₗ[ℂ] V') :
    e.schurComplement e' 1 T = 1 - e.rangeProj e' T := by
  simp only [schurComplement, rangeProj, Module.End.one_eq_id, LinearMap.id_comp,
    LinearMap.comp_id]

/-- **The range of the Schur complement is orthogonal to the range of `T`**: `T^* A_T = 0` when
`T^* A T` is invertible. -/
theorem adjoint_comp_schurComplement {A : Module.End ℂ V'} {T : V →ₗ[ℂ] V'}
    (h : IsUnit (e.adjoint e' T ∘ₗ A ∘ₗ T)) :
    e.adjoint e' T ∘ₗ e.schurComplement e' A T = 0 := by
  rw [schurComplement, LinearMap.comp_sub, sub_eq_zero]
  symm
  calc e.adjoint e' T ∘ₗ A ∘ₗ T ∘ₗ Ring.inverse (e.adjoint e' T ∘ₗ A ∘ₗ T) ∘ₗ
        e.adjoint e' T ∘ₗ A
      = ((e.adjoint e' T ∘ₗ A ∘ₗ T) * Ring.inverse (e.adjoint e' T ∘ₗ A ∘ₗ T)) ∘ₗ
          e.adjoint e' T ∘ₗ A := by
        simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc]
    _ = e.adjoint e' T ∘ₗ A := by
        rw [Ring.mul_inverse_cancel _ h, Module.End.one_eq_id, LinearMap.id_comp]

/-- **`(1 - R) A_T (1 - R) + R` is invertible**, `R = T (T^* T)⁻¹ T^*` the orthogonal projection
onto the range of `T` and `A_T` the Schur complement of `A` on that range, when `A` and `T^* A T`
are invertible and `T` is injective.  If `v` is in the kernel, then `R v = 0` (`R (1 - R) = 0`), so
`A_T v` lies in the range of `T` and in the kernel of `T^*`
(`adjoint_comp_schurComplement`): `A_T v = 0`, so `A v = A T w`, `v = T w` lies in the range of
`R`, and `v = R v = 0`. -/
theorem isUnit_compl_schurComplement_compl_add_rangeProj [FiniteDimensional ℂ V']
    {A : Module.End ℂ V'} (hA : IsUnit A) {T : V →ₗ[ℂ] V'} (hT : Injective T)
    (hTAT : IsUnit (e.adjoint e' T ∘ₗ A ∘ₗ T)) :
    IsUnit ((1 - e.rangeProj e' T) * e.schurComplement e' A T * (1 - e.rangeProj e' T) +
      e.rangeProj e' T) := by
  set R := e.rangeProj e' T
  set S := e.schurComplement e' A T
  have hTT : IsUnit (e.adjoint e' T ∘ₗ T) := by
    have := Module.Finite.of_injective T hT
    exact (e.isUnit_adjoint_comp_self_iff e' T).2 hT
  have hRR : R * R = R := e.rangeProj_comp_self e' T
  have hRT : R ∘ₗ T = T := e.rangeProj_comp_self_of_isUnit e' hTT
  refine (LinearMap.isUnit_iff_ker_eq_bot _).2 (LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_)
  -- `R v = 0`, since `R (1 - R) = 0`
  have hRf : R * ((1 - R) * S * (1 - R) + R) = R := by
    have h₀ : R * (1 - R) = 0 := by rw [mul_sub, mul_one, hRR, sub_self]
    rw [mul_add, ← mul_assoc, ← mul_assoc, h₀, zero_mul, zero_mul, zero_add, hRR]
  have hRv : R v = 0 := by rw [← hRf, mul_apply_eq_comp, hv, map_zero]
  have hv' : (1 - R) v = v := by rw [LinearMap.sub_apply, one_apply_eq_self, hRv, sub_zero]
  -- so `A_T v = R A_T v`, which vanishes since `T^* A_T = 0`
  have hSv : S v = 0 := by
    have h₁ : S v = R (S v) := by
      have h := hv
      rw [LinearMap.add_apply, mul_apply_eq_comp, mul_apply_eq_comp, hv', hRv,
        add_zero, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero] at h
      exact h
    rw [h₁]
    change T (Ring.inverse (e.adjoint e' T ∘ₗ T) ((e.adjoint e' T ∘ₗ S) v)) = 0
    rw [e.adjoint_comp_schurComplement e' hTAT, LinearMap.zero_apply, map_zero, map_zero]
  -- so `A v = A T w`: `v = T w` is in the range of `R`
  set w := (Ring.inverse (e.adjoint e' T ∘ₗ A ∘ₗ T) ∘ₗ e.adjoint e' T ∘ₗ A) v
  have hAv : A v = A (T w) := by
    rw [← sub_eq_zero, ← hSv]
    rfl
  have hvT : v = T w := ((Module.End.isUnit_iff A).1 hA).1 hAv
  calc v = R (T w) := by rw [← LinearMap.comp_apply R T, hRT, hvT]
    _ = 0 := by rw [← hvT, hRv]

/-- **For `A` positive definite and `T` injective, `(1 - R) A_T (1 - R) + R` is invertible**
(`isUnit_compl_schurComplement_compl_add_rangeProj`): `T^* A T` is positive definite
(`IsPosDef.adjoint_comp_comp`). -/
theorem IsPosDef.isUnit_compl_schurComplement_compl_add_rangeProj [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ V'] {A : Module.End ℂ V'} (hA : e'.IsPosDef A) {T : V →ₗ[ℂ] V'}
    (hT : Injective T) :
    IsUnit ((1 - e.rangeProj e' T) * e.schurComplement e' A T * (1 - e.rangeProj e' T) +
      e.rangeProj e' T) :=
  e.isUnit_compl_schurComplement_compl_add_rangeProj e' hA.isUnit hT
    (hA.adjoint_comp_comp (e := e) hT).isUnit

end RealForm
