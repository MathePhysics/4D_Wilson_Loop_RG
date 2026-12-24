module

public import CoreLean.StepCubes
public import CoreLean.LatticesTorus
public import CoreLean.SequencesTorus

@[expose] public section

/-! # The cells of the centre of a cube of the step

The proof of `lem:remainder-local`: "For a cube `□` of the step let `Y_c(□)` be the union of the cubes of `π_n` which meet
the set of the points within the distance `Ma_n` of `□`, a union of `4⁴` cubes." With the side `a = Ma_n` and the
centre `y_□ = (k + ½)a` of `□` (a corner of `π_n`), these are the cells centred at `(k + j)a`, `j ∈ {−1, 0, 1, 2}⁴`
(`stepCells`). A point `w` with `|w_ν − y_ν| < ⅚a` in every coordinate lies in one of the cells `j ∈ {0, 1}⁴`
(`mem_stepCells_of_near`).
* `norm_coe_le_abs`, `near_cell_coord`, `stepCells`, `mem_stepCells_of_near`. -/

open Metric

noncomputable section

namespace CoreLean
namespace StepCubes

/-- `‖x mod p‖ ≤ |x|`. -/
theorem norm_coe_le_abs {p : ℝ} (hp : 0 < p) (x : ℝ) : ‖(x : AddCircle p)‖ ≤ |x| := by
  rw [AddCircle.norm_eq' p hp]
  have h := round_le (p⁻¹ * x) 0
  simp only [Int.cast_zero, sub_zero] at h
  calc p * |p⁻¹ * x - round (p⁻¹ * x)| ≤ p * |p⁻¹ * x| := mul_le_mul_of_nonneg_left h hp.le
    _ = |x| := by rw [abs_mul, abs_inv, abs_of_pos hp, ← mul_assoc, mul_inv_cancel₀ hp.ne', one_mul]

/-- **A point within `⅚a` of the corner `y` lies in the cell of side `a` centred at `y − ½a` or `y + ½a`.** -/
theorem near_cell_coord {p : ℝ} [Fact (0 < p)] {a : ℝ} (ha : 0 < a) {w y : AddCircle p}
    (h : ‖w - y‖ < 5 / 6 * a) : ∃ s : ℝ, (s = -(a / 2) ∨ s = a / 2) ∧ ‖w - (y + (s : AddCircle p))‖ ≤ a / 2 := by
  have hp : 0 < p := Fact.out
  set t := StepCubes.rep p (w - y)
  have ht : ((t : ℝ) : AddCircle p) = w - y := StepCubes.coe_rep p (w - y)
  have htm := StepCubes.rep_mem p (w - y)
  have htn : |t| < 5 / 6 * a := by
    have e : ‖((t : ℝ) : AddCircle p)‖ = |t| := (AddCircle.norm_coe_eq_abs_iff p hp.ne').2 (by
      rw [abs_of_pos hp]; exact abs_le.2 ⟨htm.1, htm.2.le⟩)
    rw [← e, ht]; exact h
  have hsub : ∀ s : ℝ, w - (y + (s : AddCircle p)) = ((t - s : ℝ) : AddCircle p) := fun s => by
    rw [AddCircle.coe_sub, ht, sub_add_eq_sub_sub]
  rcases lt_or_ge t 0 with htn0 | htn0
  · refine ⟨-(a / 2), Or.inl rfl, ?_⟩
    rw [hsub]
    refine (norm_coe_le_abs hp _).trans ?_
    rw [abs_le]
    constructor <;> linarith [neg_abs_le t]
  · refine ⟨a / 2, Or.inr rfl, ?_⟩
    rw [hsub]
    refine (norm_coe_le_abs hp _).trans ?_
    rw [abs_le]
    constructor <;> linarith [le_abs_self t]


open Lattices SeqDom

variable (S : SeqDom)

/-- **The cells of the centre `Y_c(□)`** of the cube `□` of the step with the corner index `k`: the cells of side
`a = Ma_n` centred at `(k + j)a`, `j ∈ {−1, 0, 1, 2}⁴`. -/
def stepCells (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) : Finset (Tor (ellT S.L S.mT)) :=
  Finset.univ.image fun j : Fin 4 → Fin 4 => fun ν =>
    ((((k ν : ℕ) : ℝ) + ((j ν : ℕ) : ℝ) - 1) * stepSide S n : AddCircle (ellT S.L S.mT))

/-- **A point within `⅚a` of the centre of `□` in every coordinate lies in a cell of `Y_c(□)`.** -/
theorem mem_stepCells_of_near (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (w : Tor (ellT S.L S.mT))
    (h : ∀ ν, ‖w ν - ((stepSide S n * ((k ν : ℕ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT))‖ <
      5 / 6 * stepSide S n) :
    ∃ c ∈ stepCells S n k, w ∈ cell (stepSide S n) c := by
  have ha := stepSide_pos S n
  choose s hs hsw using fun ν => near_cell_coord ha (h ν)
  set j : Fin 4 → Fin 4 := fun ν => if s ν = -(stepSide S n / 2) then 1 else 2
  refine ⟨fun ν => ((((k ν : ℕ) : ℝ) + ((j ν : ℕ) : ℝ) - 1) * stepSide S n : AddCircle (ellT S.L S.mT)),
    Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩, ?_⟩
  rw [mem_cell, pi_norm_le_iff_of_nonneg (by positivity)]
  intro ν
  have hc : ((((k ν : ℕ) : ℝ) + ((j ν : ℕ) : ℝ) - 1) * stepSide S n : AddCircle (ellT S.L S.mT)) =
      ((stepSide S n * ((k ν : ℕ) + 1 / 2) : ℝ) : AddCircle (ellT S.L S.mT)) + ((s ν : ℝ) : AddCircle _) := by
    rw [← AddCircle.coe_add]
    congr 1
    rcases hs ν with h1 | h1
    · have hj : j ν = 1 := if_pos h1
      rw [hj, h1, Fin.val_one, Nat.cast_one]; ring
    · have hne : s ν ≠ -(stepSide S n / 2) := by rw [h1]; linarith
      have hj : j ν = 2 := if_neg hne
      rw [hj, h1, Fin.val_two, Nat.cast_ofNat]; ring
  rw [Pi.sub_apply, hc]
  exact hsw ν

end StepCubes
end CoreLean
