module

public import CoreLean.WilsonLoop.Proof.ConditionalWord
public import CoreLean.WilsonLoop.Proof.LevelTubeSetting

/-!
# The level of the squares for recovery — [WL] `eq:recover-step`

## Main statements

* `StoppingData.stoppingIndex_le_iff` tests whether the stopping index is at most `a` by
  evaluating the stopping inequality at `a` itself.
* `ParameterConstants.TubeSetting.exists_square_level` finds a level `q' ≥ q` at which one
  bond has length `squareUnit` in traversals of order `j`, with step `j + 1` still allowed.

## Implementation notes

For step `j + 1` put `a = K - (j + 1)`. The cube in the stopping function at `a` is
`R^{[a+1]} = R_j`. Reading a bond one order earlier contributes another factor of `L`.
The level `a - q̄(a)` depends only on the tube, cutoff and step, so both squares in the
comparison can use it on any common cover.

## References

* [WL] `def:stopping-index`, `eq:stopping-function`, `lem:stopping-index`, `lem:tube-cubes`(ii)
  and the recovery argument before `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop

variable {L : ℕ}

/-- The stopping inequality of [WL] `def:stopping-index` holds exactly from the stopping
index onwards. The numerical hypothesis `hstep` (`TubeSetting.step_le` for a tube)
gives growth by at most one per step for the cube exponent in `eq:stopping-function`
by `lem:tube-cubes`(ii). -/
theorem StoppingData.stoppingIndex_le_iff {D : StoppingData L} {gbar : ℝ}
    (hg : 0 < gbar) (hg1 : gbar < 1)
    (hstep : (1 + D.b' * gbar ^ 2 / Real.log (gbar ^ (-2 : ℤ))) ^ D.r ≤ (L : ℝ))
    {q a : ℕ} :
    D.stoppingIndex gbar q ≤ a ↔ q + D.qbar gbar a ≤ a := by
  constructor
  · intro ha
    have hb := D.add_qbar_stoppingIndex_le hg hg1.le q
    set b := D.stoppingIndex gbar q
    have h := D.cubeExp_add_le hg hg1 hstep (b + 1) (a - b)
    rw [show b + 1 + (a - b) = a + 1 by omega] at h
    unfold StoppingData.qbar at hb ⊢
    omega
  · intro ha
    exact Nat.sInf_le (s := {i : ℕ | q + D.qbar gbar i ≤ i}) ha

namespace ParameterConstants.TubeSetting

variable {PC : ParameterConstants L} (S : PC.TubeSetting)

/-- In traversals of order `j`, the square unit for step `j + 1` is `L` times the power
in [WL] `eq:stopping-function` at depth `K - (j + 1)` (before `eq:recover-step`). -/
theorem squareUnit_eq_pow_one_add_qbar {j : ℕ} (hj : j + 1 ≤ S.K) :
    PC.squareUnit S.tube S.K (j + 1) =
      L ^ (1 + (PC.stoppingDataOf S.tube).qbar S.tube.gbar (S.K - (j + 1))) := by
  rw [PC.squareUnit_succ (S := S) rfl rfl, S.cubeSystem_R, StoppingData.cubeSize,
    show S.cubeSystem.M = L ^ (PC.stoppingDataOf S.tube).m from rfl, ← pow_add, ← pow_add,
    StoppingData.qbar, show S.K - (j + 1) + 1 = S.K - j by omega]
  congr 1
  omega

/-- The grid identity before [WL] `eq:recover-step`. If step `j + 1` is allowed at level
`q`, it is allowed at some level `q' ≥ q` whose bond has length `L⁴ M R_j` on the lattice
of order `j` (`lem:stopping-index`, `eq:lengths-at-step`). -/
theorem exists_square_level {j q : ℕ}
    (hj : j + 1 + (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q ≤ S.K) :
    ∃ q', q ≤ q' ∧ q' + j + 1 ≤ S.K ∧
      j + 1 + (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q' ≤ S.K ∧
      PC.squareUnit S.tube S.K (j + 1) = L ^ (S.K - q' - j) := by
  let D := PC.stoppingDataOf S.tube
  let g := S.tube.gbar
  let a := S.K - (j + 1)
  have hstop (r : ℕ) : D.stoppingIndex g r ≤ a ↔ r + D.qbar g a ≤ a :=
    D.stoppingIndex_le_iff S.tube.gbar_pos S.gbar_lt_one S.step_le
  have hjK : j + 1 ≤ S.K := by omega
  have hq := (hstop q).mp (Nat.le_sub_of_add_le' hj)
  let q' := a - D.qbar g a
  have heq : q' + D.qbar g a = a := Nat.sub_add_cancel (by omega)
  have hq' := (hstop q').mpr heq.le
  refine ⟨q', Nat.le_sub_of_add_le hq, by omega, Nat.add_le_of_le_sub' hjK hq', ?_⟩
  rw [show S.K - q' - j = 1 + D.qbar g a by omega]
  exact S.squareUnit_eq_pow_one_add_qbar hjK

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
