module

public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Order.Interval.Set.Pi
public import Mathlib.Tactic.Linarith

/-!
# Functions on a box of the integer lattice with bounded differences

Two points of a box `[lo, hi]` in `ℤ^ι` are joined by a chain of translations by unit vectors which
stays in the box, of length the `ℓ¹`-distance of the points.  A function whose differences along the
unit steps in the box are at most `C` is therefore `C`-Lipschitz for the `ℓ¹`-distance.

## Main statements

* `norm_sub_le_mul_sum_abs_of_mem_Icc`: the Lipschitz bound.
-/

public section

open Set

/-- **A function on a box of the integer lattice with differences at most `C` along the unit steps
is `C`-Lipschitz for the `ℓ¹`-distance.** -/
theorem norm_sub_le_mul_sum_abs_of_mem_Icc {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [SeminormedAddCommGroup E] {f : (ι → ℤ) → E} {lo hi : ι → ℤ} {C : ℝ}
    (hf : ∀ m ∈ Icc lo hi, ∀ i, m + Pi.single i 1 ∈ Icc lo hi →
      ‖f (m + Pi.single i 1) - f m‖ ≤ C)
    {m m' : ι → ℤ} (hm : m ∈ Icc lo hi) (hm' : m' ∈ Icc lo hi) :
    ‖f m' - f m‖ ≤ C * ∑ i, |((m' i - m i : ℤ) : ℝ)| := by
  suffices h : ∀ (k : ℕ) (m m' : ι → ℤ), m ∈ Icc lo hi → m' ∈ Icc lo hi →
      ∑ i, |m' i - m i| = k → ‖f m' - f m‖ ≤ C * k by
    have h0 : 0 ≤ ∑ i, |m' i - m i| := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    have h1 := h _ m m' hm hm' (Int.toNat_of_nonneg h0).symm
    have h2 : (((∑ i, |m' i - m i|).toNat : ℕ) : ℝ) = ∑ i, |((m' i - m i : ℤ) : ℝ)| := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
      push_cast
      rfl
    rwa [h2] at h1
  intro k
  induction k with
  | zero =>
    intro m m' _ _ h
    have : m' = m := funext fun i ↦ by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ abs_nonneg _).1 h i (Finset.mem_univ i)
      exact sub_eq_zero.1 (abs_eq_zero.1 this)
    simp [this]
  | succ k ih =>
    -- a unit step from `m` towards `m'`, for `m i < m' i`
    have step (m m' : ι → ℤ) (hm : m ∈ Icc lo hi) (hm' : m' ∈ Icc lo hi)
        (h : ∑ i, |m' i - m i| = (k + 1 : ℕ)) (i : ι) (hlt : m i < m' i) :
        ‖f m' - f m‖ ≤ C * (k + 1 : ℕ) := by
      have hmem : m + Pi.single i 1 ∈ Icc lo hi := by
        refine ⟨hm.1.trans fun j ↦ ?_, fun j ↦ ?_⟩ <;> rcases eq_or_ne j i with rfl | hj
        · simp
        · simp [hj]
        · simpa using (Int.add_one_le_iff.2 hlt).trans (hm'.2 j)
        · simpa [hj] using hm.2 j
      have hsum : ∑ j, |m' j - (m j + (Pi.single i 1 : ι → ℤ) j)| = k := by
        have e (j : ι) : |m' j - (m j + (Pi.single i 1 : ι → ℤ) j)| =
            |m' j - m j| - if j = i then 1 else 0 := by
          rcases eq_or_ne j i with rfl | hj
          · rw [Pi.single_eq_same, ite_eq_left rfl, abs_of_nonneg (by omega),
              abs_of_nonneg (by omega)]
            ring
          · simp [hj]
        rw [Finset.sum_congr rfl fun j _ ↦ e j, Finset.sum_sub_distrib, h]
        simp
      have h1 := ih _ m' hmem hm' hsum
      have h2 := norm_sub_le_norm_sub_add_norm_sub (f m') (f (m + Pi.single i 1)) (f m)
      have h3 := hf m hm i hmem
      push_cast
      linarith
    intro m m' hm hm' h
    obtain ⟨i, hne⟩ : ∃ i, m' i ≠ m i := by
      by_contra! hcon
      simp [hcon] at h
      omega
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · rw [norm_sub_rev]
      exact step m' m hm' hm (by simpa only [abs_sub_comm] using h) i hlt
    · exact step m m' hm hm' h i hlt
