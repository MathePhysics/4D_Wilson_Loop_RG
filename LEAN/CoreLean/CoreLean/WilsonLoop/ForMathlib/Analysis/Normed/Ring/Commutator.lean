module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Tactic.NoncommRing

/-!
# The commutators of near elements of a normed ring

## Main statements

* `norm_commutator_le`: `‖[p, q]‖ ≤ 2 ‖p‖ ‖q‖`.
* `norm_mul_sub_mul_le_of_norm_le`: `‖p q - p' q'‖ ≤ 2 c δ`, for `‖p‖, ‖q'‖ ≤ c` and
  `‖p - p'‖, ‖q - q'‖ ≤ δ`.
* `norm_commutator_sub_commutator_le`: `‖[p, q] - [p', q']‖ ≤ 4 c δ`.
* `norm_commutator_sub_commutator_le_add`: `‖[p, q] - [p', q']‖` is at most
  `2 (‖p - p'‖ ‖q‖ + ‖p'‖ ‖q - q'‖)`, with separate errors in the two entries.
-/

public section

variable {R : Type*} [NonUnitalSeminormedRing R] {p q p' q' : R} {c δ : ℝ}

theorem norm_commutator_le (p q : R) : ‖p * q - q * p‖ ≤ 2 * (‖p‖ * ‖q‖) := by
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_le p q, norm_mul_le q p, mul_comm ‖p‖ ‖q‖]

theorem norm_mul_sub_mul_le_of_norm_le (hp : ‖p‖ ≤ c) (hq' : ‖q'‖ ≤ c) (h₁ : ‖p - p'‖ ≤ δ)
    (h₂ : ‖q - q'‖ ≤ δ) : ‖p * q - p' * q'‖ ≤ 2 * (c * δ) := by
  have hc := (norm_nonneg p).trans hp
  have hδ := (norm_nonneg _).trans h₁
  calc ‖p * q - p' * q'‖ = ‖p * (q - q') + (p - p') * q'‖ := by noncomm_ring
    _ ≤ ‖p‖ * ‖q - q'‖ + ‖p - p'‖ * ‖q'‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ c * δ + δ * c := by gcongr
    _ = _ := by ring

theorem norm_commutator_sub_commutator_le (hp : ‖p‖ ≤ c) (hq : ‖q‖ ≤ c) (hp' : ‖p'‖ ≤ c)
    (hq' : ‖q'‖ ≤ c) (h₁ : ‖p - p'‖ ≤ δ) (h₂ : ‖q - q'‖ ≤ δ) :
    ‖(p * q - q * p) - (p' * q' - q' * p')‖ ≤ 4 * (c * δ) := by
  rw [sub_sub_sub_comm]
  refine (norm_sub_le _ _).trans ?_
  linarith [norm_mul_sub_mul_le_of_norm_le hp hq' h₁ h₂,
    norm_mul_sub_mul_le_of_norm_le hq hp' h₂ h₁]

/-- The difference of two commutators, with separate errors in the two entries. -/
theorem norm_commutator_sub_commutator_le_add (p q p' q' : R) :
    ‖(p * q - q * p) - (p' * q' - q' * p')‖ ≤ 2 * (‖p - p'‖ * ‖q‖ + ‖p'‖ * ‖q - q'‖) := by
  have e : (p * q - q * p) - (p' * q' - q' * p') =
      ((p - p') * q - q * (p - p')) + (p' * (q - q') - (q - q') * p') := by noncomm_ring
  rw [e, mul_add]
  exact (norm_add_le _ _).trans (add_le_add (norm_commutator_le _ _) (norm_commutator_le _ _))
