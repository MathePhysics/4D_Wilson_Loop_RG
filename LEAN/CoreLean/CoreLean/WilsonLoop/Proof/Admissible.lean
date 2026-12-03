import CoreLean.WilsonLoop.Proof.ChordArcBound
import CoreLean.WilsonLoop.Proof.RefineLift

/-!
# Admissible loops

A loop is admissible if its chord–arc constant is at most `Λ_*` ([WL] `def:admissible`).  This
file draws the consequences of the upper bound `Λ(C) ≤ max(2, P(C) / (2 δ(C)))` for the
hypothesis `CoreLean.WilsonLoop.Loop.ChordArcLE` of the theorem.

## Main results

* `CoreLean.WilsonLoop.Loop.chordArcLE_half_perimeter`: `Λ(C) ≤ max(2, P(C)/2)`, since
  `δ(C) ≥ 1`.  Every loop is admissible for `Λ_* = max(2, P(C)/2)`.
* `CoreLean.WilsonLoop.Loop.chordArcLE_refine`: on every finer lattice the same bound holds with
  the number `P_q(C)` of the bonds of the lattice on which the loop is given: the chord–arc
  constant is bounded uniformly in the lattice on which the loop is read ([WL] l.119).
* `CoreLean.WilsonLoop.Ensemble.admissible_of_perimeter_le`: an ensemble whose loops have at
  most `B` bonds is admissible for `Λ_* = max(2, B/2)`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

namespace Loop

/-- `Λ(C) ≤ max(2, P(C)/2)`: every loop is admissible for a bound which depends on its perimeter
only. -/
theorem chordArcLE_half_perimeter [NeZero n] (C : Loop n) :
    C.ChordArcLE (max 2 ((C.perimeter : ℝ) / 2)) := by
  refine C.chordArcLE_max.mono (max_le_max le_rfl ?_)
  have hδ := C.one_le_separation
  have hP : (0 : ℝ) ≤ C.perimeter := Nat.cast_nonneg _
  rw [div_le_div_iff₀ (by linarith) two_pos]
  nlinarith

/-- **The chord–arc constant does not grow when a loop is read on a finer lattice**: on the
lattice with `r` times as many sites per side, `Λ(C) ≤ max(2, P_q(C)/2)` with the number
`P_q(C)` of the bonds of the loop on the lattice on which it is given, whatever `r` is. -/
theorem chordArcLE_refine [NeZero n] (C : Loop n) (r : ℕ) (hr : 0 < r) :
    (C.refine r hr).ChordArcLE (max 2 ((C.perimeter : ℝ) / 2)) := by
  have : NeZero (r * n) := ⟨Nat.mul_ne_zero hr.ne' (NeZero.ne n)⟩
  refine (C.refine r hr).chordArcLE_max.mono (max_le_max le_rfl ?_)
  have hδ := C.le_separation_refine r hr
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hP : (0 : ℝ) ≤ C.perimeter := Nat.cast_nonneg _
  rw [C.perimeter_refine r hr, Nat.cast_mul, div_le_div_iff₀ (by linarith) two_pos]
  nlinarith

end Loop

/-- An ensemble whose loops have at most `B` bonds is admissible for `Λ_* = max(2, B/2)`: the
class of the ensembles to which [WL] Theorem 1.5 applies is not empty for any ensemble, once
`Λ_*` and with it the blocking factor are chosen large enough ([WL] l.144). -/
theorem Ensemble.admissible_of_perimeter_le {N : ℕ} {G : GaugeGroup N} [NeZero n]
    (E : Ensemble n G) {B : ℝ} (hB : ∀ p ∈ E.loops, (p.1.perimeter : ℝ) ≤ B) :
    E.Admissible (max 2 (B / 2)) := fun p hp ↦
  p.1.chordArcLE_half_perimeter.mono (max_le_max le_rfl (by linarith [hB p hp]))

end WilsonLoop

end CoreLean
