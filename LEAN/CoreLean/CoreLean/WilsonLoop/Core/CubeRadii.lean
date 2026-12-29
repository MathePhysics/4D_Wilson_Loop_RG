module

public import CoreLean.WilsonLoop.Core.Scales

/-!
# Radii and physical sides of the component grids

## Main definitions

* `CubeSystem.IsRareStep` is the strict drop in the radius.
* `CubeSystem.NoConsecutiveRareFrom` rules out adjacent rare steps on an interval.
* `CubeSystem.componentSigma` and `CubeSystem.rSide` are `σ_j` and `s_j`.

## Main statements

* `CubeSystem.R_anti` says the radii do not increase with the order.
* `CubeSystem.R_succ_eq_or` gives the two possible relations between successive radii.
* `CubeSystem.isRareStep_iff` identifies a rare step with the drop by a factor of `L`.
* `CubeSystem.noConsecutiveRareFrom_iff` expresses the interval condition by radius equalities.
* `CubeSystem.rSide_eq` converts the side in sites to the physical side.
* `CubeSystem.rSide_succ_of_not_isRareStep` and `CubeSystem.rSide_succ_of_isRareStep`
  give the side after an ordinary and a rare step, respectively.

## Implementation notes

Only the radii at orders through `k` are constrained. The definition of `σ_j` tests
`j < k` so that its last value is independent of the radius at `k + 1`.

## References

Core `def:parameters`, `eq:spacings`, `def:component-sizes`(i), `lem:component-sizes`(i).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- The numbers `R_j` do not increase with the scale (Core, `def:parameters`). -/
theorem CubeSystem.R_anti (C : CubeSystem) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ C.k) :
    C.R j ≤ C.R i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    exact (Nat.pow_le_pow_right C.L_pos (C.eR_succ_le j (by omega))).trans (ih (by omega))

namespace CubeSystem

variable (C : CubeSystem) {j : ℕ}

/-- The alternatives for the radius in Core `lem:component-sizes`(i) already follow
from `def:parameters`. -/
theorem R_succ_eq_or (hj : j + 1 ≤ C.k) :
    C.R (j + 1) = C.R j ∨ C.R j = C.L * C.R (j + 1) := by
  rcases (C.eR_succ_le j hj).eq_or_lt with he | he
  · left
    exact congrArg (C.L ^ ·) he
  · right
    exact congrArg (C.L ^ ·) (le_antisymm (C.eR_le_succ j hj) he) |>.trans (pow_succ' ..)

/-- The strict drop of Core `def:component-sizes`(i) is exactly a drop by a factor
of `L` (Core `lem:component-sizes`(i)). -/
theorem R_succ_lt_iff (hj : j + 1 ≤ C.k) :
    C.R (j + 1) < C.R j ↔ C.R j = C.L * C.R (j + 1) := by
  refine ⟨fun h ↦ (C.R_succ_eq_or hj).resolve_left h.ne, fun h ↦ ?_⟩
  rw [h]
  exact lt_mul_of_one_lt_left (pow_pos C.L_pos _) C.one_lt_L

/-- The step from order `j` is rare if the radius drops (Core `def:component-sizes`(i)). -/
def IsRareStep (j : ℕ) : Prop := C.R (j + 1) < C.R j

instance (j : ℕ) : Decidable (C.IsRareStep j) :=
  inferInstanceAs (Decidable (C.R (j + 1) < C.R j))

/-- Rare steps in the multiplicative form of Core `lem:component-sizes`(i). -/
theorem isRareStep_iff (hj : j + 1 ≤ C.k) :
    C.IsRareStep j ↔ C.R j = C.L * C.R (j + 1) :=
  C.R_succ_lt_iff hj

/-- At an ordinary step the radius stays constant (Core `lem:component-sizes`(i)). -/
theorem not_isRareStep_iff (hj : j + 1 ≤ C.k) :
    ¬ C.IsRareStep j ↔ C.R (j + 1) = C.R j := by
  rw [IsRareStep, not_lt]
  exact ⟨fun h ↦ le_antisymm (C.R_anti (Nat.le_succ j) hj) h, Eq.ge⟩

/-- No two steps from consecutive orders in `[h, n)` are rare (Core
`lem:component-sizes`(i), the remark after `prop:step-locality`). -/
def NoConsecutiveRareFrom (h n : ℕ) : Prop :=
  ∀ j, h ≤ j → j + 1 < n → C.IsRareStep j → ¬ C.IsRareStep (j + 1)

/-- Through order `k`, absence of consecutive rare steps means that the radius stays
constant at one or both steps of each pair (Core `lem:component-sizes`(i)). -/
theorem noConsecutiveRareFrom_iff {h n : ℕ} (hn : n ≤ C.k) :
    C.NoConsecutiveRareFrom h n ↔
      ∀ j, h ≤ j → j + 1 < n → C.R (j + 1) = C.R j ∨ C.R (j + 2) = C.R (j + 1) := by
  unfold NoConsecutiveRareFrom
  refine forall_congr' fun j ↦ forall_congr' fun _ ↦ forall_congr' fun hj ↦ ?_
  rw [imp_iff_not_or, C.not_isRareStep_iff (j := j) (by omega),
    C.not_isRareStep_iff (j := j + 1) (by omega)]

/-- The side `σ_j` in units of `s_j` for the size test of Core `def:component-sizes`(i). -/
def componentSigma (j : ℕ) : ℕ := if j < C.k ∧ C.IsRareStep j then 78 else 100

/-- At a rare step `σ_j = 78` (Core `def:component-sizes`(i)). -/
theorem componentSigma_of_isRareStep (hj : j < C.k) (h : C.IsRareStep j) :
    C.componentSigma j = 78 := by
  simp [componentSigma, hj, h]

/-- At an ordinary step `σ_j = 100` (Core `def:component-sizes`(i)). -/
theorem componentSigma_of_not_isRareStep (h : ¬ C.IsRareStep j) : C.componentSigma j = 100 := by
  simp [componentSigma, h]

/-- At the last order `σ_k = 100` (Core `def:component-sizes`(i)). -/
@[simp] theorem componentSigma_last : C.componentSigma C.k = 100 := by
  simp [componentSigma]

/-- The physical side `s_j = M R_j a_j` of a cube of `𝗋_j` (Core `def:component-sizes`). -/
noncomputable def rSide (j : ℕ) : ℝ := (C.M : ℝ) * C.R j * C.spacing j

/-- The physical side is the number of sites per side times the finest spacing
(Core `def:component-sizes` and `eq:spacings`). -/
theorem rSide_eq (hj : j ≤ C.k) :
    C.rSide j = (C.r j hj).side * C.spacing 0 := by
  rw [← div_eq_iff (C.spacing_pos 0).ne', rSide, mul_div_assoc, C.spacing_div_spacing, r_side]
  simp

/-- At an ordinary step the side grows by a factor of `L` (Core `lem:component-sizes`(i)). -/
theorem rSide_succ_of_R_eq (h : C.R (j + 1) = C.R j) :
    C.rSide (j + 1) = C.L * C.rSide j := by
  rw [rSide, rSide, h, C.spacing_succ]
  ring

/-- At a rare step the side stays the same (Core `lem:component-sizes`(i)). -/
theorem rSide_succ_of_R_eq_mul (h : C.R j = C.L * C.R (j + 1)) :
    C.rSide (j + 1) = C.rSide j := by
  rw [rSide, rSide, h, Nat.cast_mul, C.spacing_succ]
  ring

/-- An ordinary step multiplies the physical side by `L` (Core `lem:component-sizes`(i)). -/
theorem rSide_succ_of_not_isRareStep (hj : j + 1 ≤ C.k) (h : ¬ C.IsRareStep j) :
    C.rSide (j + 1) = C.L * C.rSide j :=
  C.rSide_succ_of_R_eq ((C.not_isRareStep_iff hj).1 h)

/-- A rare step preserves the physical side (Core `lem:component-sizes`(i)). -/
theorem rSide_succ_of_isRareStep (hj : j + 1 ≤ C.k) (h : C.IsRareStep j) :
    C.rSide (j + 1) = C.rSide j :=
  C.rSide_succ_of_R_eq_mul ((C.isRareStep_iff hj).1 h)

end CubeSystem

end CoreLean.WilsonLoop
