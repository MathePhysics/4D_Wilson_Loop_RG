module

public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.EnsembleDistance
public import CoreLean.WilsonLoop.Proof.LengthsAtStep
public import CoreLean.WilsonLoop.Proof.StepLoops

/-!
# The loops of an ensemble read at a step of the construction

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:count`) counts the cubes
and the traversals along the loops of a term at the step `k + 1` from three properties of the
loops on the lattice of that step (`CoreLean.WilsonLoop.IsStepLoops`): chord–arc constants at
most `Λ̄`, segments of at least `L² M` bonds, and distances of at least `L² M` between two loops.
They are those of `lem:stopping-index`: a loop at level `q`, read on the lattice of the step
`k ≤ K' = K - j_q`, has all its segments and its distances to the other loops at least
`a_k = L^{j_q - q} L^{K' - k} ≥ L² M R_k` (`eq:lengths-at-step`).

This file derives them.  An ensemble of admissible loops of a lattice, read on the lattice `t`
times finer (`refinePath`) and seen from the lattice `r` times finer, `t = s r`, gives loops at a
step with lengths `a = r` (`CoreLean.WilsonLoop.Ensemble.isStepLoops_refinePath`); on a tube
setting, the loops of an ensemble on the lattice of the order `j₀`, read on the fine lattice
(`ParameterConstants.TubeSetting.loopPath`), are loops at every step `j ≤ j₀`, `j + r = j₀`, with
`a = L^r` (`ParameterConstants.TubeSetting.isStepLoops_loopPath`); and at a level `q`, for
`j₀ = K - q` and `j ≤ K'`, `L^r = a_j ≥ L³ M ≥ L² M`
(`ParameterConstants.TubeSetting.isStepLoops_loopPath_of_add_stoppingIndex_le`).  The number `a_j`
and the whole chain of `eq:lengths-at-step` are those of `Proof/LengthsAtStep.lean`
(`StoppingData.stepScale`, `StoppingData.lengths_at_step`).

## Main statements

* `CoreLean.WilsonLoop.Ensemble.isStepLoops_refinePath`: the loops of an admissible ensemble,
  refined, are loops at a step, with lengths `r`.
* `ParameterConstants.TubeSetting.isStepLoops_loopPath`: the same for the loops of an ensemble of a
  tube setting on the fine lattice, at the step `j`.
* `ParameterConstants.TubeSetting.pow_eq_stepScale`: the refinement `L^r` is the number `a_j` of
  `Proof/LengthsAtStep.lean` (`StoppingData.stepScale`).
* `ParameterConstants.TubeSetting.pow_two_mul_M_le_pow_of_add_stoppingIndex_le`: `L² M ≤ a_j` at a
  step `j ≤ K'` ([WL] `eq:lengths-at-step`, the last chain, without `R_j`; the whole chain is
  `StoppingData.lengths_at_step`).
* `ParameterConstants.TubeSetting.isStepLoops_loopPath_of_add_stoppingIndex_le`: **[WL]
  `lem:stopping-index`** in the form which `sec:count` uses.

## References

* [WL] `lem:stopping-index`, `eq:lengths-at-step`, `eq:stopping-identity-index`, `sec:count`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

/-- **The loops of an admissible ensemble, refined, are loops at a step** ([WL]
`lem:stopping-index`, `eq:lengths-at-step`): the loops `C_c` of an ensemble of loops with
chord–arc constants at most `Λ`, read on the lattice `t = s r` times finer (`refinePath`,
transported to a lattice with `N'` sites per side), are the loops `C_c` refined `r` times read on
the lattice `s` times finer than that; their segments and their distances are at least `r` bonds
(`Loop.le_shortestSegment_refine`, `Loop.le_dist_refine`). -/
theorem Ensemble.isStepLoops_refinePath {n : ℕ} [NeZero n] {E : Ensemble n G} {Λ : ℝ}
    (hE : E.Admissible Λ) {s r t N' : ℕ} (hst : s * r = t) (hr : 0 < r) [NeZero (r * n)]
    (h : t * n = N') :
    IsStepLoops (fun c : Fin E.loops.length ↦ (refinePath t E.loops[c].1.bonds).map (Bond.cast h))
      s (r * n) (by rw [← Nat.mul_assoc, hst, h]) (fun c ↦ E.loops[c].1.refine r hr) Λ r where
  eq_refinePath _ := (map_cast_refinePath_refinePath hst _ h _).symm
  chordArcLE c := (Loop.chordArcLE_refine_iff _ r hr).2 (hE _ (List.getElem_mem _))
  le_shortestSegment c := E.loops[c].1.le_shortestSegment_refine r hr
  le_dist _ _ hc _ _ ht ht' z z' := Loop.le_dist_refine r hr (E.disjoint_getElem hc) ht ht' z z'

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)

/-- The fine lattice holds `L^j` bonds of the lattice `L^r` times finer than the lattice of the
order `j₀ = j + r` per bond. -/
theorem pow_mul_pow_mul_cellNum_eq_size {j₀ j r : ℕ} (hj : j₀ ≤ S.mT + S.k) (hjr : j + r = j₀) :
    L ^ j * (L ^ r * S.cubeSystem.cellNum j₀) = S.cubeSystem.size := by
  rw [← Nat.mul_assoc, ← pow_add, hjr]
  exact (S.cellNum_zero_eq_pow_mul hj).symm.trans S.cubeSystem.cellNum_zero

/-- **The loops of an ensemble on the fine lattice are loops at every step** ([WL]
`lem:stopping-index`, `eq:lengths-at-step`): for an ensemble of loops with chord–arc constants at
most `Λ` on the lattice of the order `j₀`, read on the fine lattice (`loopPath`), and a step
`j = j₀ - r`, the fine loops are the loops refined `L^r` times read on the lattice of the step `j`,
with segments and distances of at least `L^r` bonds of that lattice. -/
theorem isStepLoops_loopPath [NeZero L] {j₀ : ℕ} (hj : j₀ ≤ S.mT + S.k)
    {E : Ensemble (S.cubeSystem.cellNum j₀) G} {Λ : ℝ} (hE : E.Admissible Λ) {j r : ℕ}
    (hjr : j + r = j₀) :
    IsStepLoops (S.loopPath hj E) (L ^ j) (L ^ r * S.cubeSystem.cellNum j₀)
      (S.pow_mul_pow_mul_cellNum_eq_size hj hjr)
      (fun c ↦ E.loops[c].1.refine (L ^ r) (pow_pos (NeZero.pos L) r)) Λ (L ^ r) :=
  Ensemble.isStepLoops_refinePath hE (by rw [← pow_add, hjr]) _ _

/-- **The refinement of the loops at a step is `a_j`** ([WL] `lem:stopping-index`): at a level
`q` and a step `j` with `j + j_q ≤ K` (`j ≤ K' = K - j_q`), a bond of `𝕋_q` (the lattice of the
order `K - q`) is `L^r = a_j = L^{j_q - q} L^{K' - j}` bonds of the lattice of the step `j`
(`StoppingData.stepScale`), for `j + r = K - q`. -/
theorem pow_eq_stepScale {q j r : ℕ}
    (hjK : j + (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q ≤ S.K)
    (hjr : j + r = S.K - q) :
    L ^ r = (PC.stoppingDataOf S.tube).stepScale S.tube.gbar q
      (S.K - (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q - j) := by
  have hq := StoppingData.level_le_stoppingIndex (D := PC.stoppingDataOf S.tube)
    S.tube.gbar_pos S.gbar_lt_one.le q
  rw [StoppingData.stepScale, ← pow_add]
  congr 1
  omega

/-- **[WL] `eq:lengths-at-step`, the last chain, without `R_j`**: at a level `q` and a step `j`
with `j + j_q ≤ K` (`j ≤ K'`), a bond of `𝕋_q` is `a_j = L^r ≥ L³ M ≥ L² M` bonds of the lattice
of the step `j`, for `j + r = K - q` (`pow_eq_stepScale`), by
`StoppingData.cube_mul_cubeSize_stoppingIndex_le` (`a_j ≥ L³ M R_{K'} L^{K'-j}`).  The whole chain
of `eq:lengths-at-step`, with `R_j`, is `StoppingData.lengths_at_step`. -/
theorem pow_two_mul_M_le_pow_of_add_stoppingIndex_le {q j r : ℕ}
    (hjK : j + (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q ≤ S.K)
    (hjr : j + r = S.K - q) : S.cubeSystem.L ^ 2 * S.cubeSystem.M ≤ L ^ r := by
  set D := PC.stoppingDataOf S.tube
  set d := S.K - D.stoppingIndex S.tube.gbar q - j
  have hL := S.cubeSystem.L_pos
  rw [cubeSystem_L] at hL
  have h := D.cube_mul_cubeSize_stoppingIndex_le S.tube.gbar_pos S.gbar_lt_one.le q d
  rw [S.pow_eq_stepScale hjK hjr, StoppingData.stepScale]
  refine le_trans ?_ h
  rw [CubeSystem.M, cubeSystem_L, cubeSystem_eM, mul_assoc, mul_assoc]
  have h1 : 1 ≤ D.cubeSize S.tube.gbar (D.stoppingIndex S.tube.gbar q) * L ^ d :=
    Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (pow_pos hL _).ne' (pow_pos hL _).ne')
  calc L ^ 2 * L ^ PC.m ≤ L ^ 3 * L ^ PC.m :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hL (by omega))
    _ = L ^ 3 * (L ^ D.m * 1) := by rw [mul_one]; rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1)

/-- **[WL] `lem:stopping-index`, the loops at a step**, in the form which `sec:count` uses: for an
ensemble of loops with chord–arc constants at most `Λ` at a level `q` (on the lattice `𝕋_q` of the
order `K - q`), read on the fine lattice (`loopPath`), and a step `j` with `j + j_q ≤ K`
(`j ≤ K' = K - j_q`, with the stopping index `j_q` of the tube, `def:stopping-index`), the fine
loops are the loops refined `L^r = a_j` times (`j + r = K - q`), read on the lattice of the step
`j`, with chord–arc constants at most `Λ`, and segments and distances of at least `L² M` bonds of
that lattice (`a_j ≥ L² M`, `pow_two_mul_M_le_pow_of_add_stoppingIndex_le`). -/
theorem isStepLoops_loopPath_of_add_stoppingIndex_le [NeZero L] {q : ℕ} (hq : S.K - q ≤ S.mT + S.k)
    {E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G} {Λ : ℝ} (hE : E.Admissible Λ) {j r : ℕ}
    (hjK : j + (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q ≤ S.K)
    (hjr : j + r = S.K - q) :
    IsStepLoops (S.loopPath hq E) (L ^ j) (L ^ r * S.cubeSystem.cellNum (S.K - q))
      (S.pow_mul_pow_mul_cellNum_eq_size hq hjr)
      (fun c ↦ E.loops[c].1.refine (L ^ r) (pow_pos (NeZero.pos L) r)) Λ
      (S.cubeSystem.L ^ 2 * S.cubeSystem.M) :=
  (S.isStepLoops_loopPath hq hE hjr).mono (S.pow_two_mul_M_le_pow_of_add_stoppingIndex_le hjK hjr)

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
