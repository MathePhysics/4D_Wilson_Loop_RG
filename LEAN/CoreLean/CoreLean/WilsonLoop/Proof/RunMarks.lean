module

public import CoreLean.WilsonLoop.Core.AdmissibleDepth
public import CoreLean.WilsonLoop.Proof.HistoryDensity

/-!
# The marks of the terms of a run, and the condition (iv) of the small and old components

The operation of the order `n + 1` of a run acts on the small and old components of the terms of
`F_{n+1} T ϱ_n` (`RunData.oldComponents`), whose condition (iv) of `def:treated-components` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) is read from the marks which the run carries
(`RunData.runMarks`).  The Core states (iv) on the components which the operations of the orders
`h ≤ j < n` have left untreated or have made components of the second class.  This file proves that
for the densities of a run the two are the same.

The proof needs that the components which the earlier operations have left lie in the regions of
large fields of the later terms.  An operation of the order `n` keeps those of the orders `j ≥ H`
there if its order `h = n - N_n` is at most `H`.  So the orders `h` of the operations must not
decrease along the run.  For run data of a tube this is the monotonicity of the depths, [WL]
`lem:depth`(i); for the run data of an admissible system of parameters it is
`RunData.IsConstructionSetting.oldOrder_mono` (`Proof/StepDensity.lean`).

## Main statements

* `RunData.hasRemainingMarksIn_next`, `RunData.hasRemainingMarksIn_run`: the components which the
  operations of a run have left lie in the regions of large fields of its terms.
* `RunData.mem_oldComponents_run_iff`: the components on which the operations of a run act are the
  small and old components of the Core, (i)–(v).
* `ParameterConstants.TubeSetting.IsRunData.oldOrder_mono`: the orders `h = n - N_n` do not
  decrease;
  `ParameterConstants.TubeSetting.IsRunData.mem_oldComponents_historyDensity_iff`: the statement for
  the densities of a history, with no condition on the depths.

## References

* Core, `def:treated-components`, `def:local-density`, `def:r-operation`, `thm:r-operation`,
  `def:admissible`.
* [WL], `def:construction`, `def:depth`, `lem:depth`(i).
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

open Cubes

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}

namespace RunData

variable (𝔇 : RunData C G) {H : ℕ}

/-- **The remaining components lie in the regions of large fields of the terms of `F T ϱ`** if they
do for the terms of `ϱ`. -/
theorem hasRemainingMarksIn_fresh {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le} (h : ϱ.HasRemainingMarksIn .historyMark H 𝔥) (a : ℝ) :
    (𝔇.fresh f hk a).HasRemainingMarksIn .historyMark H (𝔇.freshMarks f hk 𝔥 a) :=
  h.stepOptIndex Density.StepMarks.historyMark_mem_plain (𝔇.stepData f hk)

/-- **One step of a run keeps the remaining components in the regions of large fields** (Core, the
new label after `lem:r-integrals`): those of the orders `j ≥ H`, if the order `h` of the operation
is at most `H`. -/
theorem hasRemainingMarksIn_next {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm}
    {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le} (h : ϱ.HasRemainingMarksIn .historyMark H 𝔥)
    (hH : (𝔇.op (n + 1)).IsActive C (n + 1) → (𝔇.op (n + 1)).oldOrder (n + 1) ≤ H) (a : ℝ) :
    (𝔇.next f hk 𝔥 a).HasRemainingMarksIn .historyMark H (𝔇.nextMarks f hk 𝔥 a) :=
  (𝔇.hasRemainingMarksIn_fresh h a).rCoreMeanOnIndex _ _ _ _ _ _
    (Density.plainAt_stepOptIndex Density.StepMarks.historyMark_mem_plain _) hH

variable {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- **The components which the operations of a run have left lie in the regions of large fields of
its terms**: those of the orders `j ≥ H`, if the orders `h` of the operations are at most `H`. -/
theorem hasRemainingMarksIn_run : ∀ (n : ℕ) (h : n ≤ C.k),
    (∀ j ≤ n, (𝔇.op j).IsActive C j → (𝔇.op j).oldOrder j ≤ H) →
      (𝔇.run f₀ a n h).HasRemainingMarksIn .historyMark H (𝔇.runMarks f₀ a n h)
  | 0, _, _ => Density.hasRemainingMarksIn_zero
  | n + 1, h, hH => 𝔇.hasRemainingMarksIn_next
      (hasRemainingMarksIn_run n (Nat.le_of_succ_le h) fun j hj ↦ hH j (hj.trans n.le_succ))
      (hH (n + 1) le_rfl) (a n)

/-- **The components on which the operations of a run act are the small and old components of the
Core** (`def:treated-components`): a component of a term of `F_{n+1} T ϱ_n` is one of them iff it
has (i)–(iii) and (v) (`Label.IsSmallOld`) and no component which the operation of an order
`h ≤ j < n + 1` has left untreated or made a component of the second class
(`CubeSystem.remainingCubes`, `Label.mem_touchComponents_remainingCubes_operationIndex`) lies in it.  The
order `h` of the operation is at least those of the earlier operations, which for a tube is
`ParameterConstants.TubeSetting.IsRunData.oldOrder_mono` and for the setting of the construction
`RunData.IsConstructionSetting.oldOrder_mono`. -/
theorem mem_oldComponents_run_iff (h : n + 1 ≤ C.k)
    (hh : (𝔇.op (n + 1)).IsActive C (n + 1) → ∀ j ≤ n, (𝔇.op j).IsActive C j →
      (𝔇.op j).oldOrder j ≤ (𝔇.op (n + 1)).oldOrder (n + 1)) (b : ℝ)
    (i : (𝔇.fresh (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h b).Index)
    {X : Finset (C.pi (n + 1) h).Idx} :
    X ∈ 𝔇.oldComponents (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
        (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) b i ↔
      ((𝔇.fresh (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h b).term i).label.IsSmallOld
          (𝔇.op (n + 1)).toOperationParams X ∧
        ∀ j (hj : j ≤ C.k), (𝔇.op (n + 1)).oldOrder (n + 1) ≤ j → j < n + 1 →
          ∀ Y ∈ touchComponents (C.remainingCubes .historyMark
              (𝔇.freshMarks (𝔇.runForm f₀ a n (Nat.le_of_succ_le h)) h
                (𝔇.runMarks f₀ a n (Nat.le_of_succ_le h)) b i) j hj),
            ¬(C.r j hj).unionSites Y ⊆ (C.pi (n + 1) h).unionSites X := by
  by_cases hact : (𝔇.op (n + 1)).IsActive C (n + 1)
  · exact Label.mem_markedOldComponents_iff
      (𝔇.hasRemainingMarksIn_fresh (𝔇.hasRemainingMarksIn_run f₀ a n _ (hh hact)) b i)
      fun _ ↦ le_rfl
  · exact iff_of_false (fun hX ↦ hact (Label.mem_markedOldComponents.1 hX).1.isActive)
      fun hX ↦ hact hX.1.isActive

end RunData

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}

/-- **The orders `h = n - N_n` of the operations of a tube do not decrease** ([WL] `lem:depth`(i):
`N_n` is nonincreasing in `n`), at the orders at which some component can be small and old. -/
theorem IsRunData.oldOrder_mono (hR : S.IsRunData 𝔇) {j j' : ℕ} (hjj' : j ≤ j') (hj' : j' ≤ S.k)
    (h : (𝔇.op j).IsActive S.cubeSystem j) (h' : (𝔇.op j').IsActive S.cubeSystem j') :
    (𝔇.op j).oldOrder j ≤ (𝔇.op j').oldOrder j' := by
  -- an active operation has a start of the depth, so that its depth is that of [WL] `def:depth`
  have key : ∀ i ≤ S.k, (𝔇.op i).IsActive S.cubeSystem i →
      (𝔇.op i).depth = (PC.stoppingDataOf S.tube).depth S.tube.gbar PC.ν (S.K - i) := by
    intro i hi hact
    have hstart := hact.isDepthStart
    rw [hR.depth_eq, S.depth_cubeSystem hi
      ((depthZero_le_of_isDepthStart hi hstart).trans hstart.2.1)]
  have hN : (𝔇.op j').depth ≤ (𝔇.op j).depth := by
    rw [key j (hjj'.trans hj') h, key j' hj' h']
    exact StoppingData.depth_mono S.tube.gbar_pos S.gbar_lt_one S.step_le PC.ν_nonneg (by omega)
  unfold OperationParams.oldOrder
  omega

/-- **The components on which the operations of the construction act are the small and old
components of the Core**, (i)–(v) of `def:treated-components`, for the densities `ϱ^h_n` of a
history of a tube (`RunData.mem_oldComponents_run_iff`). -/
theorem IsRunData.mem_oldComponents_historyDensity_iff (hR : S.IsRunData 𝔇)
    (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (h : n + 1 ≤ S.k) (b : ℝ)
    (i : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h b).Index)
    {X : Finset (S.cubeSystem.pi (n + 1) h).Idx} :
    X ∈ 𝔇.oldComponents (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
        (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) b i ↔
      ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h b).term i).label.IsSmallOld
          (𝔇.op (n + 1)).toOperationParams X ∧
        ∀ j (hj : j ≤ S.k), (𝔇.op (n + 1)).oldOrder (n + 1) ≤ j → j < n + 1 →
          ∀ Y ∈ touchComponents (S.cubeSystem.remainingCubes .historyMark
              (𝔇.freshMarks (S.historyForm 𝔇 β x n (Nat.le_of_succ_le h)) h
                (S.historyMarks 𝔇 β x n (Nat.le_of_succ_le h)) b i) j hj),
            ¬(S.cubeSystem.r j hj).unionSites Y ⊆ (S.cubeSystem.pi (n + 1) h).unionSites X :=
  𝔇.mem_oldComponents_run_iff _ _ h
    (fun hact _ hj hact' ↦ hR.oldOrder_mono (hj.trans n.le_succ) h hact' hact) b i

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
