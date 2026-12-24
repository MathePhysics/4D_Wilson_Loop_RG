module

public import CoreLean.WilsonLoop.Proof.ChordArcBound
public import CoreLean.WilsonLoop.Proof.EnsembleDistance

@[expose] public section

/-!
# Admissible loops

A loop is admissible if its chord–arc constant is at most `Λ_*` ([WL] `def:admissible`).  This
file draws the consequences of the upper bound `Λ(C) ≤ max(2, P(C) / (2 δ(C)))` for the
hypothesis `CoreLean.WilsonLoop.Loop.ChordArcLE` of the theorem.

## Main results

* `CoreLean.WilsonLoop.Loop.chordArcLE_half_perimeter`: `Λ(C) ≤ max(2, P(C)/2)`, since
  `δ(C) ≥ 1`.  Every loop is admissible for `Λ_* = max(2, P(C)/2)`.
* `CoreLean.WilsonLoop.Loop.chordArcLE_refine_half_perimeter`: on every finer lattice the same
  bound holds with the number `P_q(C)` of the bonds of the lattice on which the loop is given.
* `CoreLean.WilsonLoop.Ensemble.admissible_refine_iff`: an ensemble read on a finer lattice is
  admissible if and only if the ensemble is ([WL], before `rem:chord-arc`), from
  `CoreLean.WilsonLoop.Loop.chordArcLE_refine_iff`.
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

/-- A loop read on any finer lattice is admissible for the bound `max(2, P_q(C)/2)`, with the
number `P_q(C)` of its bonds on the lattice on which it is given: by
`CoreLean.WilsonLoop.Loop.chordArcLE_refine_iff` the chord–arc constant is that of the loop,
whatever the finer lattice. -/
theorem chordArcLE_refine_half_perimeter [NeZero n] (C : Loop n) (r : ℕ) (hr : 0 < r) :
    (C.refine r hr).ChordArcLE (max 2 ((C.perimeter : ℝ) / 2)) :=
  (C.chordArcLE_refine_iff r hr).2 C.chordArcLE_half_perimeter

end Loop

/-- An ensemble whose loops have at most `B` bonds is admissible for `Λ_* = max(2, B/2)`: the
class of the ensembles to which [WL] Theorem 1.5 applies is not empty for any ensemble, once
`Λ_*` and with it the blocking factor are chosen large enough ([WL], before
`eq:representation-constant`). -/
theorem Ensemble.admissible_of_perimeter_le {N : ℕ} {G : GaugeGroup N} [NeZero n]
    (E : Ensemble n G) {B : ℝ} (hB : ∀ p ∈ E.loops, (p.1.perimeter : ℝ) ≤ B) :
    E.Admissible (max 2 (B / 2)) := fun p hp ↦
  p.1.chordArcLE_half_perimeter.mono (max_le_max le_rfl (by linarith [hB p hp]))

/-- **An ensemble is admissible on a finer lattice if and only if it is admissible**: the
chord–arc constants of its loops do not depend on the lattice on which they are read
([WL], before `rem:chord-arc`). -/
theorem Ensemble.admissible_refine_iff {N : ℕ} {G : GaugeGroup N} [NeZero n] (E : Ensemble n G)
    (r : ℕ) (hr : 0 < r) {Λ : ℝ} : (E.refine r hr).Admissible Λ ↔ E.Admissible Λ := by
  constructor
  · intro h p hp
    exact (p.1.chordArcLE_refine_iff r hr).1
      (h (p.1.refine r hr, p.2) (Ensemble.mem_loops_refine.2 ⟨p, hp, rfl⟩))
  · intro h q hq
    obtain ⟨p, hp, rfl⟩ := Ensemble.mem_loops_refine.1 hq
    exact (p.1.chordArcLE_refine_iff r hr).2 (h p hp)

end WilsonLoop

end CoreLean
