module

public import CoreLean.WalksGL1

@[expose] public section

/-! Reversing the lower bound on the length of a walk. -/

namespace CoreLean.WalksG

variable {X Q : Type*} [Fintype X] [DecidableEq X] (pts : Q → Finset X) (d : X → X → ℝ)

/-- Every chain through the walk is at least as long as the distance
between its endpoints. -/
theorem isLow_endpoint_distance (hTri : ∀ x y z, d x z ≤ d x y + d y z)
    (l : List Q) (x y : X) : IsLow pts d l x y (d x y) := by
  induction l generalizing x with
  | nil => exact le_rfl
  | cons q l ih =>
    intro z _
    exact IsLow_mono pts d l z y (sub_le_iff_le_add.2 (by rw [add_comm]; exact hTri x z y)) (ih z)

/-- The larger of two lower bounds on the chain lengths is a lower bound. -/
theorem isLow_max (l : List Q) (x y : X) {a b : ℝ}
    (ha : IsLow pts d l x y a) (hb : IsLow pts d l x y b) : IsLow pts d l x y (max a b) := by
  rcases le_total a b with h | h
  · simpa only [max_eq_right h] using hb
  · simpa only [max_eq_left h] using ha

private theorem isLow_append_of (l : List Q) (q : Q) (x y : X) {r : ℝ}
    (h : ∀ z ∈ pts q, IsLow pts d l x z (r - d z y)) : IsLow pts d (l ++ [q]) x y r := by
  induction l generalizing x r with
  | nil =>
    intro z hz
    have hz' := h z hz
    change r - d z y ≤ d x z at hz'
    change r - d x z ≤ d z y
    linarith only [hz']
  | cons q₁ l ih =>
    intro w hw
    apply ih
    intro z hz
    exact IsLow_mono pts d l w z (D₀ := r - d z y - d x w) (D₁ := r - d x w - d z y)
      (by linarith only) (h z hz w hw)

/-- A lower bound on all forward chain lengths is also a lower bound on
all chain lengths through the same cubes in reverse order. -/
theorem isLow_reverse (hSymm : ∀ x y, d x y = d y x) (l : List Q) (x y : X) {r : ℝ}
    (h : IsLow pts d l x y r) : IsLow pts d l.reverse y x r := by
  induction l generalizing x r with
  | nil =>
    change r ≤ d y x
    rw [← hSymm x y]
    exact h
  | cons q l ih =>
    rw [List.reverse_cons]
    refine isLow_append_of pts d l.reverse q y x fun z hz => ?_
    rw [← hSymm x z]
    exact ih z (h z hz)

/-- Moving the endpoint costs at most the distance between the two endpoints. -/
theorem isLow_move_end (hTri : ∀ x y z, d x z ≤ d x y + d y z)
    (l : List Q) (x y z : X) {r : ℝ} (h : IsLow pts d l x y r) :
    IsLow pts d l x z (r - d z y) := by
  induction l generalizing x r with
  | nil =>
    change r ≤ d x y at h
    change r - d z y ≤ d x z
    linarith only [h, hTri x z y]
  | cons q rest ih =>
    intro w hw
    exact IsLow_mono pts d rest w z (D₀ := r - d x w - d z y) (D₁ := r - d z y - d x w)
      (by linarith only) (ih w (h w hw))

/-- When the source is in the forward endpoint cube, the reversed walk can
insert the old starting cube and omit the old final cube. -/
theorem isLow_reverse_swap_ends (hSymm : ∀ x y, d x y = d y x)
    (hDiag : ∀ x, d x x = 0) (l : List Q) (q₀ qn : Q) {x y : X} {r : ℝ}
    (hy : y ∈ pts qn) (hTri : ∀ x y z, d x z ≤ d x y + d y z)
    (h : IsLow pts d (l ++ [qn]) x y r) : IsLow pts d (l.reverse ++ [q₀]) y x r := by
  have hf := IsLow_append pts d l qn x y r h y hy
  rw [hDiag y, sub_zero] at hf
  have hr := isLow_reverse pts d hSymm l x y hf
  exact isLow_append_of pts d l.reverse q₀ y x fun z _ =>
    isLow_move_end pts d hTri l.reverse y x z hr

end CoreLean.WalksG
