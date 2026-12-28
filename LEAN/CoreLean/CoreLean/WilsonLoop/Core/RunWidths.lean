module

public import CoreLean.WilsonLoop.Core.LabelShift
public import CoreLean.WilsonLoop.Core.StepLocality

/-!
# The widths of the densities of a run

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the remark before `prop:step-locality`: the widths
of the densities of the construction are derived, not chosen.  The density `ϱ₀` is local with the
width `3`; the step from the order `n` takes a width `c` to `max {⌈c ρ_n⌉, 10} + 2`
(`prop:step-locality`, `CubeSystem.stepWidth`), and the operation which follows takes it to
`max {3c + 3, 101}` (`prop:operation-locality`, `operationWidth`).  The width `c_n` of the fresh
density of the order `n` is the width of the operation of the order `n`
(`def:treated-components`(v)).

This file defines these widths for a cube system and compares them on the cube systems of two runs
([WL] `sec:two-runs`, `CubeSystem.IsShift`).

## Main definitions

* `CubeSystem.densityWidth C n`: the width of the density `ϱ_n` of the order `n`.
* `CubeSystem.freshWidth C n`: the width `c_n` of the fresh density of the order `n`, and `3` for
  `n = 0`.

## Main statements

* `CubeSystem.densityWidth_le`, `CubeSystem.freshWidth_le`: the bounds `312` and `103` of the
  remark (`CubeSystem.width_le`).
* `CubeSystem.densityWidth_one`: after the first step and operation the width is `101`.
* `CubeSystem.operationWidth_stepWidth_of_R_eq`: an ordinary step and the operation which follows
  take every width of at most `30 L` to `101`.
* `CubeSystem.IsShift.densityWidth_succ_of_two_le`,
  `CubeSystem.IsShift.freshWidth_succ_of_three_le`: the widths of run B at the shared scale `n`
  are those of run A, from the shared scale `2` (densities) and `3` (fresh densities) on, for
  `L ≥ 11` when the first two steps of run A are not both rare.

## Implementation notes

* **The widths of the two runs at the first shared scales.**  Run B has one more step, from its
  order `0`, so its density of the shared scale `1` has passed one more step and operation; the
  widths of the two runs at a shared scale can differ when the step from the shared scale `0` is
  rare.  Then the widths of the densities (after the operation) differ at the shared scale `1`
  (run A: `101`; run B: `312`), and the widths of the operations, those of the fresh densities,
  which the labels read, differ at the shared scale `1` (`12` and `103`) and, for `L ≤ 31`, at the
  shared scale `2` (`12` and `max(⌈312/L⌉, 10) + 2`).  An ordinary step forgets the width, and two
  consecutive steps are not both rare for small couplings (Core `lem:component-sizes`(i),
  `AdmissibleConstants.eventually_noConsecutiveRareFrom`), so the widths of the densities agree
  from the shared scale `2` on and those of the operations from the shared scale `3` on.

## References

* Core, the remark before `prop:step-locality`, `prop:step-locality`, `prop:operation-locality`,
  `def:treated-components`(v), `lem:component-sizes`(i).
* [WL] `sec:two-runs`, `lem:shared-parameters`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace CubeSystem

variable (C : CubeSystem)

/-- **The width of the density of the order `n` of a run** (Core, the remark before
`prop:step-locality`): `ϱ₀` is local with the width `3`, and the step from the order `n` and the
operation which follows take the width `c` to `max {3c' + 3, 101}` with
`c' = max {⌈c ρ_n⌉, 10} + 2`. -/
def densityWidth : ℕ → ℕ
  | 0 => 3
  | n + 1 => operationWidth (C.stepWidth n (densityWidth n))

/-- **The width `c_n` of the fresh density of the order `n`** (Core, the remark before
`prop:step-locality`), which is the width of the operation of the order `n`
(`def:treated-components`(v)): the width of `T ϱ_{n-1}`, and the width `3` of `ϱ₀` for `n = 0`. -/
def freshWidth : ℕ → ℕ
  | 0 => 3
  | n + 1 => C.stepWidth n (C.densityWidth n)

@[simp] theorem densityWidth_zero : C.densityWidth 0 = 3 := rfl

theorem densityWidth_succ (n : ℕ) :
    C.densityWidth (n + 1) = operationWidth (C.stepWidth n (C.densityWidth n)) :=
  rfl

@[simp] theorem freshWidth_zero : C.freshWidth 0 = 3 := rfl

theorem freshWidth_succ (n : ℕ) : C.freshWidth (n + 1) = C.stepWidth n (C.densityWidth n) :=
  rfl

/-- The operation of the order `n + 1` takes the width of the fresh density to that of `ϱ_{n+1}`. -/
theorem densityWidth_succ_eq_operationWidth (n : ℕ) :
    C.densityWidth (n + 1) = operationWidth (C.freshWidth (n + 1)) :=
  rfl

/-- The width of an operation is at least `3` (`def:treated-components`(v)). -/
theorem three_le_freshWidth (n : ℕ) : 3 ≤ C.freshWidth n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    rw [freshWidth_succ, stepWidth]
    omega

/-- **The widths of the densities of a run are at most `312`** (Core, the remark before
`prop:step-locality`), for `L ≥ 11` and no two consecutive rare steps. -/
theorem densityWidth_le (hL : 11 ≤ C.L) (hrare : C.NoConsecutiveRareFrom 0 C.k) {n : ℕ}
    (hn : n ≤ C.k) : C.densityWidth n ≤ 312 :=
  (C.width_le hL rfl (fun _ _ ↦ rfl) hrare).1 n hn

/-- **The widths of the fresh densities of a run are at most `103`** (Core, the remark before
`prop:step-locality`), for `L ≥ 11` and no two consecutive rare steps. -/
theorem freshWidth_le (hL : 11 ≤ C.L) (hrare : C.NoConsecutiveRareFrom 0 C.k) {n : ℕ}
    (hn : n ≤ C.k) : C.freshWidth n ≤ 103 := by
  cases n with
  | zero => simp
  | succ n => exact (C.width_le hL rfl (fun _ _ ↦ rfl) hrare).2.1 n hn

/-- **An ordinary step forgets the width**: an ordinary step, `R_{n+1} = R_n`, and the operation
which follows take every width `c ≤ 30 L` to `101` (Core, the remark before
`prop:step-locality`). -/
theorem operationWidth_stepWidth_of_R_eq {n : ℕ} (h : C.R (n + 1) = C.R n) {c : ℕ}
    (hc : c ≤ 30 * C.L) : operationWidth (C.stepWidth n c) = 101 := by
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have : ⌈(c : ℝ) / C.L⌉₊ ≤ 30 :=
    Nat.ceil_le.2 ((div_le_iff₀ hL).2 (by exact_mod_cast hc))
  rw [C.stepWidth_of_R_eq h, operationWidth]
  omega

/-- **The width of `ϱ₁` is `101`**, after an ordinary or a rare first step. -/
theorem densityWidth_one (hk : 1 ≤ C.k) : C.densityWidth 1 = 101 := by
  rw [densityWidth_succ, densityWidth_zero]
  rcases C.R_succ_eq_or (j := 0) hk with h | h
  · exact C.operationWidth_stepWidth_of_R_eq h (by have := C.L_pos; omega)
  · rw [C.stepWidth_of_R_eq_mul h]
    rfl

/-- **The first two steps are not both rare** if the exponent of the cube size grows by at most one
over them, `R_0 ≤ L R_2`. -/
theorem noConsecutiveRareFrom_zero_two (h : C.eR 0 ≤ C.eR 2 + 1) : C.NoConsecutiveRareFrom 0 2 := by
  intro j _ hj h0 h1
  obtain rfl : j = 0 := by omega
  have hL : 1 < C.L := by have := C.three_le_L; omega
  rw [IsRareStep, R, R, Nat.pow_lt_pow_iff_right hL] at h0 h1
  simp only [zero_add, Nat.reduceAdd] at h0 h1
  omega

/-! ### The widths of two runs -/

namespace IsShift

variable {C C' : CubeSystem} (hC : C.IsShift C')
include hC

/-- The cube size of run B at the shared scale `j` is that of run A. -/
theorem R_succ (j : ℕ) : C'.R (j + 1) = C.R j := by
  rw [R, R, hC.L_eq, hC.eR_succ]

/-- The ratio `ρ` of run B at the shared scale `n` is that of run A. -/
theorem sideRatio_succ (n : ℕ) : C'.sideRatio (n + 1) = C.sideRatio n := by
  rw [sideRatio, sideRatio, hC.R_succ, hC.R_succ, hC.L_eq]

/-- The step of run B from the shared scale `n` changes the widths as that of run A does. -/
theorem stepWidth_succ (n c : ℕ) : C'.stepWidth (n + 1) c = C.stepWidth n c := by
  rw [stepWidth, stepWidth, hC.sideRatio_succ]

/-- **Once the widths of the densities of the two runs agree at a shared scale, they agree at every
later one**: the steps and the operations of the two runs at the shared scales change the widths
alike. -/
theorem densityWidth_succ_add {m : ℕ} (hm : C'.densityWidth (m + 1) = C.densityWidth m) (i : ℕ) :
    C'.densityWidth (m + i + 1) = C.densityWidth (m + i) := by
  induction i with
  | zero => exact hm
  | succ i ih =>
    rw [show m + (i + 1) + 1 = m + i + 1 + 1 by omega, densityWidth_succ, ih, hC.stepWidth_succ,
      ← densityWidth_succ, add_assoc]

/-- **The widths of the densities of run B at the shared scales `n ≥ 2` are those of run A**
(Core, the remark before `prop:step-locality`), for `L ≥ 11` when the first two steps of run A are
not both rare: an ordinary step from the shared scale `0` or `1` takes the widths of both runs to
`101`. -/
theorem densityWidth_succ_of_two_le (hL : 11 ≤ C.L) (hk : 2 ≤ C.k)
    (hrare : C.NoConsecutiveRareFrom 0 2) {n : ℕ} (hn : 2 ≤ n) :
    C'.densityWidth (n + 1) = C.densityWidth n := by
  suffices h2 : C'.densityWidth (1 + 1 + 1) = C.densityWidth (1 + 1) by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hn
    simpa only [Nat.add_right_comm 2 i 1] using hC.densityWidth_succ_add h2 i
  have h1 : C.densityWidth 1 = 101 := C.densityWidth_one (by omega)
  have h1' : C'.densityWidth 1 = 101 := C'.densityWidth_one (by rw [hC.k_eq]; omega)
  rcases C.R_succ_eq_or (j := 0) (by omega) with h0 | h0
  · -- an ordinary step from the shared scale `0`
    refine hC.densityWidth_succ_add (m := 1) ?_ 1
    rw [densityWidth_succ, h1', hC.stepWidth_succ, h1, C.operationWidth_stepWidth_of_R_eq h0
      (by omega)]
  · -- a rare step from the shared scale `0`, and an ordinary one from `1`
    have h1o : C.R 2 = C.R 1 := by
      refine ((C.noConsecutiveRareFrom_iff hk).1 hrare 0 le_rfl (by omega)).resolve_left
        fun h ↦ ?_
      have hpos : 0 < C.R 1 := pow_pos C.L_pos _
      rw [← h] at h0
      nlinarith
    have h2' : C'.densityWidth 2 = 312 := by
      rw [densityWidth_succ, h1', hC.stepWidth_succ, C.stepWidth_of_R_eq_mul h0]
      rfl
    rw [densityWidth_succ, densityWidth_succ C, h2', hC.stepWidth_succ, h1,
      C.operationWidth_stepWidth_of_R_eq h1o (by omega),
      C.operationWidth_stepWidth_of_R_eq h1o (by omega)]

/-- **The widths of the operations of run B at the shared scales `n ≥ 3` are those of run A**
(Core, the remark before `prop:step-locality`, `def:treated-components`(v)), for `L ≥ 11` when the
first two steps of run A are not both rare. -/
theorem freshWidth_succ_of_three_le (hL : 11 ≤ C.L) (hk : 2 ≤ C.k)
    (hrare : C.NoConsecutiveRareFrom 0 2) {n : ℕ} (hn : 3 ≤ n) :
    C'.freshWidth (n + 1) = C.freshWidth n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [freshWidth_succ, freshWidth_succ, hC.stepWidth_succ,
    hC.densityWidth_succ_of_two_le hL hk hrare (by omega)]

end IsShift

end CubeSystem

end WilsonLoop

end CoreLean
