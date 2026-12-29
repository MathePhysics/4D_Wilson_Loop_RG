module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Data.Fintype.EquivFin

/-!
# Integer boxes are connected by unit steps

A function of the integer points `m : ι → ℤ` of a box `Set.Icc lo hi` (for a finite index type
`ι`) which does not change along the unit steps `m ↦ m + Pi.single i 1` inside the box is
constant on the box: two points of the box are joined by a path of unit steps inside it
(`eq_of_mem_Icc_of_add_single_eq`, by induction on their `ℓ¹` distance).

A Mathlib candidate, near `Mathlib/Order/Interval/Set/Pi.lean`.
-/

@[expose] public section

open Set

variable {ι E : Type*} [Finite ι] [DecidableEq ι]

/-- **A function of the integer points of a box which does not change along the unit steps inside
the box is constant on the box**: two points of `Set.Icc lo hi ⊆ ι → ℤ` are joined by a path of
unit steps inside it (induction on their `ℓ¹` distance). -/
theorem eq_of_mem_Icc_of_add_single_eq {lo hi : ι → ℤ} {f : (ι → ℤ) → E}
    (hf : ∀ m i, m ∈ Icc lo hi → m + Pi.single i 1 ∈ Icc lo hi → f (m + Pi.single i 1) = f m)
    {m m' : ι → ℤ} (hm : m ∈ Icc lo hi) (hm' : m' ∈ Icc lo hi) : f m = f m' := by
  have := Fintype.ofFinite ι
  suffices H : ∀ D : ℕ, ∀ m ∈ Icc lo hi, ∑ i, (m i - m' i).natAbs = D → f m = f m' from
    H _ m hm rfl
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro m hm hD
  by_cases he : m = m'
  · rw [he]
  obtain ⟨σ, hσ⟩ : ∃ σ, m σ ≠ m' σ := by
    by_contra hcon
    push Not at hcon
    exact he (funext hcon)
  -- one unit step `s = ±1` in the direction `σ` towards `m'` stays in the box and gets closer
  have step (s : ℤ) (hs : s = 1 ∧ m σ < m' σ ∨ s = -1 ∧ m' σ < m σ) :
      m + Pi.single σ s ∈ Icc lo hi ∧
        ∑ τ, ((m + Pi.single σ s : ι → ℤ) τ - m' τ).natAbs < D := by
    have key : lo σ ≤ m σ + s ∧ m σ + s ≤ hi σ ∧
        (m σ + s - m' σ).natAbs < (m σ - m' σ).natAbs := by
      have : lo σ ≤ m σ := hm.1 σ
      have : m σ ≤ hi σ := hm.2 σ
      have : lo σ ≤ m' σ := hm'.1 σ
      have : m' σ ≤ hi σ := hm'.2 σ
      rcases hs with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> omega
    refine ⟨⟨fun τ ↦ ?_, fun τ ↦ ?_⟩,
      hD ▸ Finset.sum_lt_sum (fun τ _ ↦ ?_) ⟨σ, Finset.mem_univ _, by simpa using key.2.2⟩⟩
    · rcases eq_or_ne τ σ with rfl | hτ
      · simpa using key.1
      · simpa [Pi.single_eq_of_ne hτ] using hm.1 τ
    · rcases eq_or_ne τ σ with rfl | hτ
      · simpa using key.2.1
      · simpa [Pi.single_eq_of_ne hτ] using hm.2 τ
    · rcases eq_or_ne τ σ with rfl | hτ
      · simpa using key.2.2.le
      · simp [Pi.single_eq_of_ne hτ]
  rcases lt_or_gt_of_ne hσ with hlt | hgt
  · obtain ⟨hbox, hlt'⟩ := step 1 (Or.inl ⟨rfl, hlt⟩)
    rw [← hf m σ hm hbox]
    exact ih _ hlt' _ hbox rfl
  · obtain ⟨hbox, hlt'⟩ := step (-1) (Or.inr ⟨rfl, hgt⟩)
    have e : m + Pi.single σ (-1) + Pi.single σ 1 = m := by
      rw [add_assoc, ← Pi.single_add, neg_add_cancel, Pi.single_zero, add_zero]
    rw [← e, hf _ σ hbox (by rwa [e])]
    exact ih _ hlt' _ hbox rfl
