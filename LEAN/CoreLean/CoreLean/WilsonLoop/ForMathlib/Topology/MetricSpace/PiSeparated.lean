module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Separated families of bounded diameter in `ι → ℝ`

A family of points of `ι → ℝ`, with the sup distance, whose members are pairwise at distance at
least `a > 0` and at most `D`, has at most `(⌊D / a⌋₊ + 1) ^ card ι` members
(`Finset.card_le_of_dist_le_of_le_dist`): the coordinates, read from the lower corner of the
family in steps of `a`, take at most `⌊D / a⌋₊ + 1` values each, and two members with the same
values are at distance less than `a`.

Mathlib has the packing numbers of a set (`Metric.packingNumber`) and a bound for the separated
sets of a ball of a finite-dimensional normed space through the volume
(`Besicovitch.card_le_of_separated`, with the constant `5 ^ dim`); this is the elementary count in
a cube, with its explicit constant.

Mathlib candidate, for `Mathlib/Topology/MetricSpace/Pseudo/Pi.lean`.
-/

@[expose] public section

open Finset

/-- **A separated family of bounded diameter in `ι → ℝ` is small**: if the points `f i`, `i ∈ s`,
are pairwise at sup distance at most `D`, and two of them with different indices are at distance
at least `a > 0`, then `#s ≤ (⌊D / a⌋₊ + 1) ^ card ι`. -/
theorem Finset.card_le_of_dist_le_of_le_dist {ι α : Type*} [Fintype ι] {f : α → ι → ℝ}
    {s : Finset α} {a D : ℝ} (ha : 0 < a) (hD : ∀ i ∈ s, ∀ j ∈ s, dist (f i) (f j) ≤ D)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a ≤ dist (f i) (f j)) :
    #s ≤ (⌊D / a⌋₊ + 1) ^ Fintype.card ι := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  -- the lower corner of the family, and the coordinates read from it in steps of `a`
  set x : ι → ℝ := fun μ ↦ s.inf' hs fun i ↦ f i μ
  set q : α → ι → ℕ := fun i μ ↦ ⌊(f i μ - x μ) / a⌋₊
  have hx : ∀ i ∈ s, ∀ μ, 0 ≤ (f i μ - x μ) / a := fun i hi μ ↦
    div_nonneg (sub_nonneg.2 (inf'_le (fun i ↦ f i μ) hi)) ha.le
  have hmaps : ∀ i ∈ s, q i ∈ Fintype.piFinset fun _ : ι ↦ range (⌊D / a⌋₊ + 1) := by
    intro i hi
    refine Fintype.mem_piFinset.2 fun μ ↦ mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_))
    obtain ⟨j, hj, hxj⟩ := exists_mem_eq_inf' hs fun i ↦ f i μ
    refine div_le_div_of_nonneg_right ?_ ha.le
    rw [show x μ = f j μ from hxj]
    exact (le_abs_self _).trans ((dist_le_pi_dist (f i) (f j) μ).trans (hD i hi j hj))
  have hinj : Set.InjOn q s := by
    intro i hi j hj hij
    by_contra hne
    refine (hsep i hi j hj hne).not_gt ((dist_pi_lt_iff ha).2 fun μ ↦ ?_)
    have he : ⌊(f i μ - x μ) / a⌋₊ = ⌊(f j μ - x μ) / a⌋₊ := congrFun hij μ
    have h1 := Nat.floor_le (hx i hi μ)
    have h2 := Nat.lt_floor_add_one ((f i μ - x μ) / a)
    have h3 := Nat.floor_le (hx j hj μ)
    have h4 := Nat.lt_floor_add_one ((f j μ - x μ) / a)
    rw [he] at h1 h2
    have hlt : |(f i μ - x μ) / a - (f j μ - x μ) / a| < 1 := abs_sub_lt_iff.2 ⟨by linarith,
      by linarith⟩
    rw [← sub_div, abs_div, abs_of_pos ha, div_lt_one ha, sub_sub_sub_cancel_right] at hlt
    rwa [Real.dist_eq]
  calc #s ≤ #(Fintype.piFinset fun _ : ι ↦ range (⌊D / a⌋₊ + 1)) :=
        card_le_card_of_injOn q hmaps hinj
    _ = (⌊D / a⌋₊ + 1) ^ Fintype.card ι := by simp
