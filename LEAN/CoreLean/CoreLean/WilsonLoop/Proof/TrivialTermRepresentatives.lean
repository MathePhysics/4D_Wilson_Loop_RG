module

public import CoreLean.WilsonLoop.Core.TrivialTermRepresentative
public import CoreLean.WilsonLoop.Proof.TrivialTermValue

/-!
# Continuous representatives through the step and the operation

A term with the label of `ℓ₀` has a density in the block field, determined up to null sets ([WL]
`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`,
`eq:flat-value-ratio`).  That it has a representative continuous on a region
(`ExpansionTerm.HasContinuousRepresentativeOn`) is kept by the two parts of
`ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n`, on the terms which come from a term with the label of `ℓ₀`.  The
regions are `topReach n`, which contain the trivial field.

## Main statements

* `RunData.hasContinuousRepresentativeOn_term_next`: the operation keeps the representatives of the
  terms of `F T ϱ` with the label of `ℓ₀`.
* `TubeSetting.hasContinuousRepresentativeOn_term_historyFresh`: the step carries the
  representatives of the terms of `ϱ^h_n` with the label of `ℓ₀` from `topReach n` to
  `topReach (n + 1)`.

## Implementation notes

* **The terms not treated here.**  The operation also gives the label of `ℓ₀` to terms which it
  forms from a term with large fields by treating all of its components (`Label.rLabel`).  Nothing
  is stated about the representatives of these single terms, so the two statements do not compose to
  an induction along the run.
* **The value at the trivial field does not need them.**  The source evaluates the density of the
  whole part with the label of `ℓ₀` (Supplement `S-prop:flat-values`).  That its sum has a
  representative continuous at the trivial field is `TubeSetting.HasContinuousFlatSum`
  (`Proof/ContinuousFlatSum.lean`), which follows from a run of the Core with the same joint laws
  whose spaces of pairs agree with those of each step (`StepFrame.SeqAgree`;
  `TubeSetting.HasJointLaws.hasContinuousFlatSum`).
* The continuity is that of a representative, not of the integrand: the operation reads data which
  `ROperationData.IsConstruction` determines only almost everywhere.

## References

* [WL] `sec:reference-gas`, `eq:flat-value-ratio`; Supplement `S-prop:flat-values`; Core
  `lem:step-term`, `thm:step-density`, `def:r-operation`, `thm:r-operation`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The operation keeps the continuous representatives of the terms with the label of `ℓ₀`**
(Core, `def:r-operation`; [WL] `sec:reference-gas`): a term of `𝐑 F T ϱ` formed from a term of
`F T ϱ` with the label of `ℓ₀` has a representative continuous on `U` if that term has one, the
operation of the order `n + 1` treating none of its components
(`Density.hasContinuousRepresentativeOn_term_rCoreMeanOn`). -/
theorem RunData.hasContinuousRepresentativeOn_term_next {C : CubeSystem} (𝔇 : RunData C G) {n : ℕ}
    {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} {a : ℝ} (p : (𝔇.next f hk 𝔥 a).Index)
    (hp : ((𝔇.fresh f hk a).term p.1.1).label = Label.top C (n + 1) hk)
    {U : Set (GField G (C.cellNum (n + 1)))}
    (h : ((𝔇.fresh f hk a).term p.1.1).HasContinuousRepresentativeOn U) :
    ((𝔇.next f hk 𝔥 a).term p).HasContinuousRepresentativeOn U :=
  Density.hasContinuousRepresentativeOn_term_rCoreMeanOn (F := 𝔇.freshForm f hk a) _ _ _ _ _ _ _
    Density.markedOldComponents_subset p ⟨𝔇.nextForm f hk 𝔥 a p⟩ hp h

/-- **The step carries the continuous representatives of the terms with the label of `ℓ₀`** (Core,
`lem:step-term`, `thm:step-density`; [WL] `sec:reference-gas`; Supplement `S-prop:flat-values`): if
every term of `ϱ^h_n` with the label of `ℓ₀` has a representative continuous on `topReach n`, every
term of the fresh density `F_{n+1} T ϱ^h_n` with that label has one continuous on
`topReach (n + 1)`, the region which the fluctuations of these steps carry to `topReach n`
(`mem_topReach_succ`), for the numbers of the steps up to `n`. -/
theorem ParameterConstants.TubeSetting.hasContinuousRepresentativeOn_term_historyFresh {L : ℕ}
    {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
    (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n + 1 ≤ S.k)
    (hnum : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (h : ∀ i, ((S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).term i).label =
        Label.top S.cubeSystem n (Nat.le_of_succ_le hn) →
      ((S.historyDensity 𝔇 β x n (Nat.le_of_succ_le hn)).term i).HasContinuousRepresentativeOn
        (S.topReach 𝔇 β x n (Nat.le_of_succ_le hn)))
    (p : (𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn (historyCoeff β x n)).Index)
    (hp : ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term p).label = Label.top S.cubeSystem (n + 1) hn) :
    ((𝔇.fresh (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn
      (historyCoeff β x n)).term p).HasContinuousRepresentativeOn
        (S.topReach 𝔇 β x (n + 1) hn) := by
  have hF := S.stepData_factorHyp_historyDensity 𝔇 β x hR hop hx hn hnum
  have hU := fun V ↦ (S.mem_topReach_succ 𝔇 β x hn (V := V)).1
  revert p hp
  dsimp only [RunData.fresh]
  cases hσ : 𝔇.stepData (S.historyForm 𝔇 β x n (Nat.le_of_succ_le hn)) hn with
  | none => exact fun p ↦ p.elim
  | some σ =>
    exact Density.hasContinuousRepresentativeOn_term_mulFactor_step σ _ (hF σ hσ)
      (fun i hi φ V hV ↦ hU V hV σ hσ i hi φ) h

end WilsonLoop

end CoreLean
