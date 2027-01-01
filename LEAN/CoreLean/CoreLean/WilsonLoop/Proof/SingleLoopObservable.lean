module

public import CoreLean.WilsonLoop.Proof.ConditionalWord
public import CoreLean.WilsonLoop.Proof.DressedLoopRun
import CoreLean.WilsonLoop.Lattice.StraightComposition

/-!
# The observable of a single loop on nested lattices

## Main definitions and statements

* `Ensemble.singleLoop C π` pairs one loop with one representation. Its admissibility and
  representation constant are those of the loop and the representation, respectively.
* `ParameterConstants.TubeSetting.loopObservable_refine` identifies the observable of the
  refined loop in the conditional word with the observable of the original singleton ensemble.

## Implementation notes

`Loop.hol_cast_refine` composes the two refinements before taking the character. The intermediate
and fine lattice sizes can be given independently, so that both readings use the same field.

## References

* [WL] `def:loop-ensemble`, `def:admissible`, `eq:representation-constant`,
  `eq:ensemble-observable`, `sec:loop-ensembles` and the paragraph before `eq:recover-step`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open CoreLean

namespace Ensemble

variable {N n : ℕ} {G : GaugeGroup N}

/-- The one-loop ensemble of [WL] `def:loop-ensemble`(iii). -/
def singleLoop (C : Loop n) (π : Irrep G) : Ensemble n G :=
  ⟨[(C, π)], List.cons_ne_nil _ _, List.pairwise_singleton _ _⟩

@[simp]
theorem loops_singleLoop (C : Loop n) (π : Irrep G) :
    (singleLoop C π).loops = [(C, π)] := rfl

/-- For a single loop, [WL] `def:admissible` is just its chord–arc bound. -/
@[simp]
theorem admissible_singleLoop_iff (C : Loop n) (π : Irrep G) (Λ : ℝ) :
    (singleLoop C π).Admissible Λ ↔ C.ChordArcLE Λ := by
  simp [Admissible]

/-- The maximum after [WL] `eq:representation-constant` for a single representation. -/
@[simp]
theorem repConst_singleLoop (C : Loop n) (π : Irrep G) :
    (singleLoop C π).repConst = π.repConst := by
  simp [repConst, max_eq_left π.repConst_nonneg]

/-- The product in [WL] `eq:ensemble-observable` for one loop is its normalised character
evaluated on the holonomy. -/
@[simp]
theorem observable_singleLoop (C : Loop n) (π : Irrep G) (r : ℕ) (V : GField G (r * n)) :
    (singleLoop C π).observable r V = π.character (C.hol r V) := by
  simp [observable]

end Ensemble

/-- Reading a loop first on a lattice `s` times finer and then on one `r` times finer gives
the holonomy for the single refinement by `t = r * s` ([WL] `sec:loop-ensembles`, the remark
after `def:loop-ensemble`). Both readings transport the same field along the size equalities. -/
theorem Loop.hol_cast_refine {N n n' m r s t : ℕ} {G : GaugeGroup N} [NeZero n] [NeZero m]
    (C : Loop n) (hs : 0 < s) (e : s * n = n') (hrt : r * s = t) (V : GField G m)
    (h : m = r * n') (h' : m = t * n) :
    ((C.refine s hs).cast e).hol r (V.cast h) = C.hol t (V.cast h') := by
  subst n' t
  have : NeZero s := ⟨hs.ne'⟩
  have : NeZero (r * (s * n)) := ⟨h ▸ NeZero.ne m⟩
  rw [← GField.cast_cast h (Nat.mul_assoc r s n).symm]
  exact GField.hol_refinePath_refinePath r s (V.cast h) _ C.bonds

/-- For [WL] `eq:recover-step`, the single-loop observable read at order `j ≤ i` after
refinement is the ensemble observable of [WL] `eq:ensemble-observable` at order `i`, as
functions of the fine field. The lattices are nested (`sec:loop-ensembles`, the remark after
`def:loop-ensemble`). The size equality `e` follows from `S.cellNum_eq_cellNum_mul_pow hj hi`
by symmetry and commutativity of multiplication. -/
theorem ParameterConstants.TubeSetting.loopObservable_refine
    {N L : ℕ} [NeZero L] {G : GaugeGroup N} {PC : ParameterConstants L}
    (S : PC.TubeSetting) (π : Irrep G) {i j : ℕ} (hi : i ≤ S.mT + S.k)
    (hj : j ≤ i) (C : Loop (S.cubeSystem.cellNum i))
    (e : L ^ (i - j) * S.cubeSystem.cellNum i = S.cubeSystem.cellNum j) :
    S.loopObservable π (hj.trans hi)
      ((C.refine (L ^ (i - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _)).cast e) =
      S.ensembleObservable hi (Ensemble.singleLoop C π) := by
  funext V
  rw [loopObservable, ensembleObservable, Ensemble.observable_singleLoop]
  have hpow : L ^ j * L ^ (i - j) = L ^ i := by
    rw [← pow_add, Nat.add_sub_of_le hj]
  exact congrArg π.character (C.hol_cast_refine _ e hpow V
    (S.cellNum_zero_eq_pow_mul (hj.trans hi)) (S.cellNum_zero_eq_pow_mul hi))

end CoreLean.WilsonLoop
