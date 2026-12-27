module

public import CoreLean.CompressedInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Basic

/-!
# Invertibility of compressed kernels from a definiteness on the range of the projection

Upstream's compressed inverse (`CoreLean.CompressedInverse.cinv`) inverts an operator `T` of a
space `V` on the range of an idempotent `Π` through the compressed kernel
`ckern Π T = ΠTΠ + 1 - Π`.  On a space of finite dimension this kernel is invertible as soon as
`ΠT` has no kernel on the range of `Π` (`isUnit_ckern_of_forall`), the dual of upstream's
surjectivity criterion `ckern_isUnit_of` (`SFDirichletOps.lean`).

The operators of the Core (`def:operators`) are inverted this way on the forms with values in
`𝔤^c`, and their invertibility comes from a definiteness: `⟨x̄, Tx⟩ = 0` forces `x = 0`, where
`⟨·,·⟩` is a bilinear pairing for which `Π` is symmetric and `x ↦ x̄` a conjugation commuting with
`Π` (`isUnit_ckern_of_star`).  With the trace pairings and the pointwise conjugate transpose this is
the positivity of `T` for the Hilbert structure `(x, y) ↦ ⟨x̄, y⟩`.

## Main statements

* `CoreLean.CompressedInverse.injective_ckern`, `isUnit_ckern_of_forall`: `ckern Π T` is injective,
  and on a space of finite dimension a unit, when `Πx = x` and `Π(Tx) = 0` force `x = 0`.
* `CoreLean.CompressedInverse.isUnit_ckern_of_star`: the same when `⟨x̄, Tx⟩ = 0` forces `x = 0`
  on the range of `Π`.
* `CoreLean.CompressedInverse.P_eq_zero_of_cinv_eq_zero`, `pair_star_cinv`: the compressed inverse
  vanishes only on `ker Π`, and `⟨x̄, cinv x⟩ = ⟨w̄, Tw⟩` for `w = cinv x`.
* `CoreLean.ConcretePairing.pair_star_self_eq_zero_of_proj_transpose`: `ΠQ^*μ = 0` forces
  `(μ̄, μ) = 0` when `Q` is onto and `QΠ = πQ`.

## References

* Core `def:operators`, `thm:landau-operators`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace CompressedInverse

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {P T : Module.End ℂ V}

/-- **The compressed kernel is injective when `ΠT` has no kernel on the range of `Π`**: if
`ΠTΠx + x - Πx = 0`, then `ΠTΠx = 0` (apply `Π`), hence `x = Πx` and `Π(Tx) = 0`. -/
theorem injective_ckern (hP : ∀ x, P (P x) = P x)
    (h : ∀ x, P x = x → P (T x) = 0 → x = 0) : Function.Injective (ckern P T) := by
  refine (injective_iff_map_eq_zero (ckern P T)).2 fun x hx ↦ ?_
  have h₁ : P (T (P x)) = 0 := by rw [← P_ckern hP, hx, map_zero]
  have h₂ : P x = x := by
    have := hx
    rw [ckern_apply, h₁, zero_add, sub_eq_zero] at this
    exact this.symm
  exact h x h₂ (by rwa [h₂] at h₁)

/-- **On a space of finite dimension the compressed kernel is a unit when `ΠT` has no kernel on the
range of `Π`** (`injective_ckern`). -/
theorem isUnit_ckern_of_forall [FiniteDimensional ℂ V] (hP : ∀ x, P (P x) = P x)
    (h : ∀ x, P x = x → P (T x) = 0 → x = 0) : IsUnit (ckern P T) :=
  (Module.End.isUnit_iff _).2 ⟨injective_ckern hP h,
    LinearMap.injective_iff_surjective.mp (injective_ckern hP h)⟩

/-- **Invertibility from definiteness**: on a space of finite dimension, if `Π` is symmetric for a
bilinear form `B` and commutes with a map `x ↦ x̄`, and `B(x̄, Tx) = 0` forces `x = 0` on the range
of `Π`, then the compressed kernel `ΠTΠ + 1 - Π` is a unit: for `x = Πx` with `Π(Tx) = 0`,
`B(x̄, Tx) = B(Πx̄, Tx) = B(x̄, ΠTx) = 0`. -/
theorem isUnit_ckern_of_star [FiniteDimensional ℂ V] [Star V] (B : LinearMap.BilinForm ℂ V)
    (hP : ∀ x, P (P x) = P x) (hPB : ∀ x y, B (P x) y = B x (P y))
    (hPs : ∀ x, P (star x) = star (P x)) (h : ∀ x, P x = x → B (star x) (T x) = 0 → x = 0) :
    IsUnit (ckern P T) := by
  refine isUnit_ckern_of_forall hP fun x hx hT ↦ h x hx ?_
  calc B (star x) (T x) = B (star (P x)) (T x) := by rw [hx]
    _ = B (star x) (P (T x)) := by rw [← hPs, hPB]
    _ = 0 := by rw [hT, map_zero]

/-- **The compressed inverse vanishes only on the vectors killed by `Π`**, when the compressed
kernel is a unit: `Π(T(cinv x)) = Πx` (`P_T_cinv`). -/
theorem P_eq_zero_of_cinv_eq_zero (hP : ∀ x, P (P x) = P x) (hK : IsUnit (ckern P T)) {x : V}
    (h : cinv P T x = 0) : P x = 0 := by
  rw [← P_T_cinv hP hK x, h, map_zero, map_zero]

/-- **The form of the compressed inverse is the form of the operator at the image**: if `Π` is
idempotent, symmetric for `B` and commutes with `x ↦ x̄`, and `T` commutes with `x ↦ x̄` and is
symmetric on the range of `Π`, then `B(x̄, cinv x) = B(w̄, Tw)` for `w = cinv x`.  With a positive
`T` this is the positivity of the compressed inverse. -/
theorem pair_star_cinv [Star V] (B : LinearMap.BilinForm ℂ V) (hP : ∀ x, P (P x) = P x)
    (hPB : ∀ x y, B (P x) y = B x (P y)) (hPs : ∀ x, P (star x) = star (P x))
    (hT : ∀ a b, P a = a → P b = b → B (T a) b = B a (T b)) (hTs : ∀ x, T (star x) = star (T x))
    (hK : IsUnit (ckern P T)) (x : V) :
    B (star x) (cinv P T x) = B (star (cinv P T x)) (T (cinv P T x)) := by
  set w := cinv P T x
  have hw : P w = w := P_cinv hP x
  calc B (star x) w = B (P (star x)) w := by rw [hPB, hw]
    _ = B (star (P (T w))) w := by rw [hPs, P_T_cinv hP hK]
    _ = B (T (star w)) w := by rw [← hPs, hPB, hw, hTs]
    _ = B (star w) (T w) := hT _ _ (by rw [hPs, hw]) hw

end CompressedInverse

namespace ConcretePairing

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [Star W]

/-- **A function killed by the transpose of an onto map vanishes in the pairing**: if `Q` is onto,
`Q Π = π Q`, `Π` is symmetric, `Q^*` is the transpose of `Q`, `π μ̄ = μ̄` and `ΠQ^*μ = 0`, then
`(μ̄, μ) = (μ, QΠλ) = ⟨ΠQ^*μ, λ⟩ = 0` for `Qλ = μ̄`.  With a positive pairing this forces
`μ = 0`. -/
theorem pair_star_self_eq_zero_of_proj_transpose (BV : LinearMap.BilinForm ℂ V)
    (BW : LinearMap.BilinForm ℂ W) (hBW : ∀ a b, BW a b = BW b a) {Q : V →ₗ[ℂ] W}
    {Qs : W →ₗ[ℂ] V} (hQs : ∀ μ x, BV (Qs μ) x = BW μ (Q x)) {P : Module.End ℂ V}
    {π : Module.End ℂ W} (hPB : ∀ x y, BV (P x) y = BV x (P y)) (hQ : Function.Surjective Q)
    (hQP : ∀ x, Q (P x) = π (Q x)) {μ : W} (hμ : π (star μ) = star μ) (h : P (Qs μ) = 0) :
    BW (star μ) μ = 0 := by
  obtain ⟨l, hl⟩ := hQ (star μ)
  rw [hBW, ← hμ, ← hl, ← hQP, ← hQs, ← hPB, h, map_zero, LinearMap.zero_apply]

end ConcretePairing

end CoreLean
