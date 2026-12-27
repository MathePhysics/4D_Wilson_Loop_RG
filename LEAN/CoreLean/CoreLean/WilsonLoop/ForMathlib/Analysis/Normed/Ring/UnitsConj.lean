module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Ring.Basic

/-!
# Conjugation by a unit near `1`

In a seminormed ring, conjugation by a unit `u` multiplies the distance of an element from `1` by at
most `‖u‖ ‖u⁻¹‖`, a number which is at most `2` for a unit within `1/4` of `1`.

## Main results

* `norm_le_one_add_of_norm_sub_one_le`: `‖a‖ ≤ 1 + δ` if `‖a - 1‖ ≤ δ`.
* `norm_mul_sub_one_le_of_norm_le_one`: `‖a b - 1‖ ≤ ‖a - 1‖ + ‖b - 1‖` if `‖a‖ ≤ 1`.
* `norm_mul_mul_sub_one_le`: `‖a b c - 1‖ ≤ (1 + α)(1 + β)(1 + γ) - 1` for factors within `α`, `β`,
  `γ` of `1`.
* `Units.norm_inv_sub_one_le_two_mul`: `‖u⁻¹ - 1‖ ≤ 2δ` if `‖u - 1‖ ≤ δ ≤ 1/2`.
* `Units.norm_conj_sub_one_le`: `‖u a u⁻¹ - 1‖ ≤ K δ` if `‖u‖ ‖u⁻¹‖ ≤ K` and `‖a - 1‖ ≤ δ`.
* `Units.norm_mul_norm_inv_le_two`: `‖u‖ ‖u⁻¹‖ ≤ 2` if `‖u - 1‖ ≤ 1/4`.
* `Units.norm_mul_mul_inv_mul_norm_inv_le`, `Units.norm_mul_mul_inv_mul_inv_sub_one_le`: for
  `v`, `w` near `1` the product `v m w⁻¹` has a condition number of at most `4 ‖m‖ ‖m⁻¹‖`, and is
  near `m`.

## Implementation notes

The condition `‖1‖ ≤ 1` is a hypothesis and not the class `NormOneClass`, since it holds also for
the matrices of size `0`.

A Mathlib candidate, for `Mathlib/Analysis/Normed/Ring/Basic.lean`.
-/

@[expose] public section

variable {R : Type*} [SeminormedRing R]

/-- **`‖a b - 1‖ ≤ ‖a - 1‖ + ‖b - 1‖` for `‖a‖ ≤ 1`**, as `a b - 1 = (a - 1) + a (b - 1)`: the
distances from `1` add along a product of elements of norm at most one (unitary matrices, the
values of a unitary representation). -/
theorem norm_mul_sub_one_le_of_norm_le_one {a b : R} (ha : ‖a‖ ≤ 1) :
    ‖a * b - 1‖ ≤ ‖a - 1‖ + ‖b - 1‖ := by
  have e : a * b - 1 = (a - 1) + a * (b - 1) := by noncomm_ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_mul_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) ha)))

/-- An element within `δ` of `1` has a norm of at most `1 + δ`, if `‖1‖ ≤ 1`. -/
theorem norm_le_one_add_of_norm_sub_one_le (h1 : ‖(1 : R)‖ ≤ 1) {a : R} {δ : ℝ}
    (ha : ‖a - 1‖ ≤ δ) : ‖a‖ ≤ 1 + δ := by
  rw [← add_sub_cancel (1 : R) a]
  exact (norm_add_le _ _).trans (add_le_add h1 ha)

/-- **Three factors near `1`**: `List.norm_prod_sub_one_le` for three factors. -/
theorem norm_mul_mul_sub_one_le {a b c : R} {α β γ : ℝ} (ha : ‖a - 1‖ ≤ α) (hb : ‖b - 1‖ ≤ β)
    (hc : ‖c - 1‖ ≤ γ) : ‖a * b * c - 1‖ ≤ (1 + α) * (1 + β) * (1 + γ) - 1 := by
  have hα := (norm_nonneg _).trans ha
  have hβ := (norm_nonneg _).trans hb
  have h := List.norm_prod_sub_one_le [a, b, c]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    ← mul_assoc] at h
  exact h.trans (by gcongr)

namespace Units

/-- The inverse of a unit within `δ ≤ 1/2` of `1` is within `2δ` of `1`. -/
theorem norm_inv_sub_one_le_two_mul (u : Rˣ) {δ : ℝ} (hu : ‖(u : R) - 1‖ ≤ δ) (hδ : δ ≤ 1 / 2) :
    ‖(↑u⁻¹ : R) - 1‖ ≤ 2 * δ := by
  refine (norm_inv_sub_one_le u hu (by linarith)).trans ((div_le_iff₀ (by linarith)).2 ?_)
  nlinarith [(norm_nonneg _).trans hu]

/-- Conjugation by a unit multiplies the distance from `1` by at most `‖u‖ ‖u⁻¹‖`. -/
theorem norm_conj_sub_one_le (u : Rˣ) {a : R} {K δ : ℝ} (hu : ‖(u : R)‖ * ‖(↑u⁻¹ : R)‖ ≤ K)
    (ha : ‖a - 1‖ ≤ δ) : ‖u * a * ↑u⁻¹ - 1‖ ≤ K * δ := by
  have e : u * a * ↑u⁻¹ - 1 = u * (a - 1) * ↑u⁻¹ := by
    simp only [mul_sub, sub_mul, mul_one, mul_inv]
  rw [e]
  calc _ ≤ ‖(u : R)‖ * ‖a - 1‖ * ‖(↑u⁻¹ : R)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = ‖(u : R)‖ * ‖(↑u⁻¹ : R)‖ * ‖a - 1‖ := by ring
    _ ≤ K * δ := mul_le_mul hu ha (norm_nonneg _) ((by positivity : (0 : ℝ) ≤ _).trans hu)

/-- `‖u‖ ‖u⁻¹‖ ≤ 2` for a unit within `1/4` of `1`, if `‖1‖ ≤ 1`. -/
theorem norm_mul_norm_inv_le_two (h1 : ‖(1 : R)‖ ≤ 1) (u : Rˣ) (hu : ‖(u : R) - 1‖ ≤ 1 / 4) :
    ‖(u : R)‖ * ‖(↑u⁻¹ : R)‖ ≤ 2 := by
  have h₁ := norm_le_one_add_of_norm_sub_one_le h1 hu
  have h₂ := norm_le_one_add_of_norm_sub_one_le h1
    (norm_inv_sub_one_le_two_mul u hu (by norm_num))
  nlinarith [norm_nonneg (u : R), norm_nonneg (↑u⁻¹ : R)]

/-- `‖v m w⁻¹‖ ‖(v m w⁻¹)⁻¹‖ ≤ 4K` if `‖m‖ ‖m⁻¹‖ ≤ K` and `v`, `w` are within `1/4` of `1`. -/
theorem norm_mul_mul_inv_mul_norm_inv_le (h1 : ‖(1 : R)‖ ≤ 1) {v m w : Rˣ} {K : ℝ}
    (hm : ‖(m : R)‖ * ‖(↑m⁻¹ : R)‖ ≤ K) (hv : ‖(v : R) - 1‖ ≤ 1 / 4)
    (hw : ‖(w : R) - 1‖ ≤ 1 / 4) :
    ‖(↑(v * m * w⁻¹) : R)‖ * ‖(↑(v * m * w⁻¹)⁻¹ : R)‖ ≤ 4 * K := by
  have h₁ := norm_mul_norm_inv_le_two h1 v hv
  have h₂ := norm_mul_norm_inv_le_two h1 w hw
  have h₃ : ‖(↑(v * m * w⁻¹) : R)‖ ≤ ‖(v : R)‖ * ‖(m : R)‖ * ‖(↑w⁻¹ : R)‖ := by
    rw [val_mul, val_mul]
    exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
  have h₄ : ‖(↑(v * m * w⁻¹)⁻¹ : R)‖ ≤ ‖(w : R)‖ * (‖(↑m⁻¹ : R)‖ * ‖(↑v⁻¹ : R)‖) := by
    rw [mul_inv_rev, mul_inv_rev, inv_inv, val_mul, val_mul]
    exact (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
  calc _ ≤ ‖(v : R)‖ * ‖(m : R)‖ * ‖(↑w⁻¹ : R)‖ *
        (‖(w : R)‖ * (‖(↑m⁻¹ : R)‖ * ‖(↑v⁻¹ : R)‖)) := by gcongr
    _ = (‖(v : R)‖ * ‖(↑v⁻¹ : R)‖) * (‖(w : R)‖ * ‖(↑w⁻¹ : R)‖) *
        (‖(m : R)‖ * ‖(↑m⁻¹ : R)‖) := by ring
    _ ≤ 2 * 2 * K := by gcongr
    _ = _ := by ring

/-- `‖(v m w⁻¹) m⁻¹ - 1‖ ≤ 4Kδ` if `‖m‖ ‖m⁻¹‖ ≤ K`, `1 ≤ K`, and `v`, `w` are within `δ ≤ 1/4` of
`1`. -/
theorem norm_mul_mul_inv_mul_inv_sub_one_le {v m w : Rˣ} {K δ : ℝ} (hK : 1 ≤ K)
    (hm : ‖(m : R)‖ * ‖(↑m⁻¹ : R)‖ ≤ K) (hv : ‖(v : R) - 1‖ ≤ δ) (hw : ‖(w : R) - 1‖ ≤ δ)
    (hδ : δ ≤ 1 / 4) : ‖(↑(v * m * w⁻¹ * m⁻¹) : R) - 1‖ ≤ 4 * K * δ := by
  have hδ₀ := (norm_nonneg _).trans hv
  have h₁ := norm_conj_sub_one_le m hm (norm_inv_sub_one_le_two_mul w hw (by linarith))
  have e : (↑(v * m * w⁻¹ * m⁻¹) : R) - 1 =
      (v - 1) * (m * ↑w⁻¹ * ↑m⁻¹ - 1) + (v - 1) + (m * ↑w⁻¹ * ↑m⁻¹ - 1) := by
    simp only [val_mul, mul_assoc]
    noncomm_ring
  have h₂ := (norm_add₃_le (a := ((v : R) - 1) * (m * ↑w⁻¹ * ↑m⁻¹ - 1)) (b := (v : R) - 1)
    (c := (m : R) * ↑w⁻¹ * ↑m⁻¹ - 1)).trans (add_le_add_left (add_le_add_left
      (norm_mul_le _ _) _) _)
  rw [e]
  have h₃ := norm_nonneg ((v : R) - 1)
  have h₄ := norm_nonneg ((m : R) * ↑w⁻¹ * ↑m⁻¹ - 1)
  have h₅ : δ ≤ K * δ := le_mul_of_one_le_left hδ₀ hK
  nlinarith

end Units
