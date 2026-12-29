module

public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The exponential of a Banach algebra as a map into the group of units

In a Banach algebra `𝔸` the exponential `NormedSpace.exp x` is invertible, with the inverse
`NormedSpace.exp (-x)`.  This file bundles it as a continuous map `NormedSpace.expUnit : 𝔸 → 𝔸ˣ`
into the topological group of units, which is the form in which the exponential meets the
subgroups of `𝔸ˣ` (the linear groups).

## Main definitions

* `NormedSpace.expUnit x`: `NormedSpace.exp x` as a unit of `𝔸`.
* `NormedAlgebra.ratOfReal`: a real normed algebra as a normed algebra over `ℚ`.

## Main statements

* `NormedSpace.val_expUnit`: `expUnit x` is `exp x`, in a complete normed `ℚ`-algebra.
* `NormedSpace.expUnit_add_of_commute`, `NormedSpace.expUnit_neg`, `NormedSpace.expUnit_zsmul`,
  `NormedSpace.expUnit_add_smul`, `NormedSpace.expUnit_intCast_smul`: the algebra of the
  exponential, in `𝔸ˣ`; `t ↦ expUnit (t • x)` is a one-parameter subgroup of `𝔸ˣ`.
* `NormedSpace.expUnit_units_conj`: `expUnit (u x u⁻¹) = u (expUnit x) u⁻¹`.
* `NormedSpace.continuous_expUnit`: `expUnit` is continuous for the topology of `𝔸ˣ`.

## Implementation notes

Like `NormedSpace.exp`, the map `expUnit` is defined on every topological ring and does not
refer to a field of scalars: where `exp x` is not a unit, the value is `1`.  Its properties are
stated, like those of `exp` in Mathlib (`NormedSpace.isUnit_exp`, `NormedSpace.exp_units_conj`),
for the complete normed `ℚ`-algebras.  In this way a statement on `expUnit` in a real or complex
Banach algebra does not mention a `ℚ`-algebra structure; its proof supplies one, for a real
algebra by the local instance `NormedAlgebra.ratOfReal`.

Mathlib has the statement `NormedSpace.isUnit_exp` and the instance-like
`NormedSpace.invertibleExp`; the bundled map is a Mathlib candidate, next to them in
`Mathlib/Analysis/Normed/Algebra/Exponential.lean`.
-/

@[expose] public section

open Filter Topology

/-- A real normed algebra, as a normed algebra over `ℚ`.  This is not an instance, since an
algebra may carry a `ℚ`-structure of its own.  The files on real Banach algebras make it a local
instance, for the properties of `NormedSpace.exp`, which Mathlib states for the normed
`ℚ`-algebras. -/
noncomputable abbrev NormedAlgebra.ratOfReal (𝔸 : Type*) [SeminormedRing 𝔸] [NormedAlgebra ℝ 𝔸] :
    NormedAlgebra ℚ 𝔸 :=
  .restrictScalars ℚ ℝ 𝔸

namespace NormedSpace

section TopologicalRing

variable {𝔸 : Type*} [Ring 𝔸] [TopologicalSpace 𝔸] [IsTopologicalRing 𝔸]

open Classical in
/-- The exponential `NormedSpace.exp x`, as a unit.  In a complete normed `ℚ`-algebra `exp x` is
a unit (`NormedSpace.isUnit_exp`) and this is `exp x` (`NormedSpace.val_expUnit`); where `exp x`
is not a unit, the value is `1`. -/
noncomputable def expUnit (x : 𝔸) : 𝔸ˣ :=
  if h : IsUnit (exp x) then h.unit else 1

theorem val_expUnit_of_isUnit {x : 𝔸} (h : IsUnit (exp x)) : (expUnit x : 𝔸) = exp x := by
  simp [expUnit, h]

end TopologicalRing

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℚ 𝔸] [CompleteSpace 𝔸]

@[simp, norm_cast]
theorem val_expUnit (x : 𝔸) : (expUnit x : 𝔸) = exp x :=
  val_expUnit_of_isUnit (isUnit_exp x)

theorem expUnit_eq_iff {x : 𝔸} {u : 𝔸ˣ} : expUnit x = u ↔ exp x = u := by
  rw [← Units.val_inj, val_expUnit]

@[simp]
theorem expUnit_zero : expUnit (0 : 𝔸) = 1 :=
  Units.ext (by rw [val_expUnit, exp_zero, Units.val_one])

/-- `exp (x + y) = exp x * exp y` in `𝔸ˣ`, for commuting `x` and `y`. -/
theorem expUnit_add_of_commute {x y : 𝔸} (h : Commute x y) :
    expUnit (x + y) = expUnit x * expUnit y :=
  Units.ext (by simp only [Units.val_mul, val_expUnit, exp_add_of_commute h])

@[simp]
theorem expUnit_neg (x : 𝔸) : expUnit (-x) = (expUnit x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← expUnit_add_of_commute (Commute.refl x).neg_left, neg_add_cancel,
    expUnit_zero]

theorem val_inv_expUnit (x : 𝔸) : ((expUnit x)⁻¹ : 𝔸ˣ) = exp (-x) := by
  rw [← expUnit_neg, val_expUnit]

theorem expUnit_nsmul (n : ℕ) (x : 𝔸) : expUnit (n • x) = expUnit x ^ n :=
  Units.ext (by rw [Units.val_pow_eq_pow_val, val_expUnit, val_expUnit, exp_nsmul])

theorem expUnit_zsmul (n : ℤ) (x : 𝔸) : expUnit (n • x) = expUnit x ^ n := by
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [natCast_zsmul, expUnit_nsmul, zpow_natCast]
  · rw [neg_smul, natCast_zsmul, expUnit_neg, expUnit_nsmul, zpow_neg, zpow_natCast]

/-- `expUnit (u x u⁻¹) = u (expUnit x) u⁻¹`. -/
theorem expUnit_units_conj (u : 𝔸ˣ) (x : 𝔸) :
    expUnit (u * x * ↑u⁻¹ : 𝔸) = u * expUnit x * u⁻¹ :=
  Units.ext (by simp only [Units.val_mul, val_expUnit, exp_units_conj u x])

/-- The exponential is continuous as a map into the units. -/
@[continuity, fun_prop]
theorem continuous_expUnit : Continuous (expUnit : 𝔸 → 𝔸ˣ) := by
  refine Units.continuous_iff.2 ⟨?_, ?_⟩
  · simpa only [Function.comp_def, val_expUnit] using exp_continuous (𝔸 := 𝔸)
  · simpa only [Function.comp_def, val_inv_expUnit] using
      (exp_continuous (𝔸 := 𝔸)).comp continuous_neg

theorem _root_.Filter.Tendsto.expUnit {α : Type*} {l : Filter α} {f : α → 𝔸} {a : 𝔸}
    (hf : Tendsto f l (𝓝 a)) : Tendsto (fun x ↦ expUnit (f x)) l (𝓝 (expUnit a)) :=
  (continuous_expUnit.tendsto a).comp hf

section Module

variable {R : Type*} [Ring R] [Module R 𝔸]

theorem expUnit_neg_smul (t : R) (x : 𝔸) : expUnit (-t • x) = (expUnit (t • x))⁻¹ := by
  rw [neg_smul, expUnit_neg]

theorem expUnit_intCast_smul (n : ℤ) (x : 𝔸) : expUnit ((n : R) • x) = expUnit x ^ n := by
  rw [Int.cast_smul_eq_zsmul, expUnit_zsmul]

/-- `t ↦ expUnit (t • x)` is additive: a one-parameter subgroup of `𝔸ˣ`. -/
theorem expUnit_add_smul [IsScalarTower R 𝔸 𝔸] [SMulCommClass R 𝔸 𝔸] (s t : R) (x : 𝔸) :
    expUnit ((s + t) • x) = expUnit (s • x) * expUnit (t • x) := by
  rw [add_smul, expUnit_add_of_commute (((Commute.refl x).smul_left s).smul_right t)]

end Module

end NormedSpace
