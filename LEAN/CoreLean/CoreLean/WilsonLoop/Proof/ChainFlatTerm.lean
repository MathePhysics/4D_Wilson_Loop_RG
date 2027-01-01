module

public import CoreLean.WilsonLoop.Proof.ChainRunSetting
import CoreLean.WilsonLoop.Proof.SmallFieldTermRun

/-!
# The term with trivial marks at every order of a chain run

## Main statements

* `ChainRunSetting.density_succ`: the recurrence of the density. That of the marks is
  `TubeSetting.historyMarks_succ`.
* `ChainRunSetting.exists_trivialMarks_noLargeFields` supplies the term `ℓ₀` of
  [WL] `sec:reference-gas` at every order, including zero.
* `ChainRunSetting.exists_noLargeFields` forgets the marks. In particular the flat witness
  of [WL] `prop:interior-groups` can be chosen before choosing a term to compare with it.

## Implementation notes

The density and its marks satisfy the same recursion as those of the history. The step
numbers of the run suffice for the induction of Core `lem:numbers-form` on each prefix.
This chooses one term. Other terms with the same label may have different formations.

## References

* [WL] `thm:inductive-step`, `prop:interior-groups`, `sec:reference-gas`, `prop:large-field-weight`.
* Core `def:local-density`, `lem:numbers-form`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  (Z : PC.ChainRunSetting G P eMc O Hc)

/-- The successor density is the result of the step, the history factor and the operation
([WL] `def:construction`, `eq:history-factor`). -/
theorem density_succ (n : ℕ) (h : n + 1 ≤ Z.k) :
    Z.density (n + 1) h =
      Z.runData.next (Z.setting.historyForm Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le h)) h
        (Z.setting.historyMarks Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le h))
        (TubeSetting.historyCoeff Z.run.β Z.run.x n) :=
  Z.setting.historyDensity_succ Z.runData Z.run.β Z.run.x n h

/-- **The term of the trivial index at every order** ([WL] `sec:reference-gas`, proof of
`prop:large-field-weight`). The marks are trivial and all small-field regions are the torus.
The step numbers up to this order suffice to carry the initial term through the successful
steps and the operations (Core `lem:numbers-form`). -/
theorem exists_trivialMarks_noLargeFields (n : ℕ) (hn : n ≤ Z.k) :
    ∃ i : (Z.density n hn).Index,
      Z.setting.historyMarks Z.runData Z.run.β Z.run.x n hn i = (fun _ ↦ .trivial) ∧
      ((Z.density n hn).term i).label.NoLargeFields := by
  obtain ⟨i, hmarks, htop⟩ := Z.setting.hasTrivialTopTerm_historyDensity Z.runData Z.run.β
    Z.run.x Z.isRunData hn (fun j hj ↦ Z.isStepNumbers j (hj.trans_le hn))
  exact ⟨i, hmarks, Label.noLargeFields_iff_eq_top.2 htop⟩

/-- **Every density of the run contains a term without large fields** ([WL]
`prop:interior-groups`, `sec:reference-gas`), independently of any given term. -/
theorem exists_noLargeFields (n : ℕ) (hn : n ≤ Z.k) :
    ∃ i, ((Z.density n hn).term i).label.NoLargeFields :=
  (Z.exists_trivialMarks_noLargeFields n hn).imp fun _ hi ↦ hi.2

end CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting
