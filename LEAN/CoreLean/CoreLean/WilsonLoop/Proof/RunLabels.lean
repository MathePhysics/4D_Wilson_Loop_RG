module

public import CoreLean.WilsonLoop.Core.LabelValue
public import CoreLean.WilsonLoop.Core.SeparatedLabels
public import CoreLean.WilsonLoop.Proof.HistoryDensity

/-!
# The labels of the terms of a run are separated

The step and the operation keep the labels of a density separated, with confined and isolated relic
regions (`Label.IsSpaced`; Core, `lem:labels-separated`, `lem:relic-reach`(i)).  So the labels of
the terms of a run have these properties if those of the first density do, in particular along the
run of a history of a tube.

## Main statements

* `Density.isSpaced_label_step`, `Density.isSpaced_label_rOperationMean`: the labels of `T ϱ` and of
  `𝐑ϱ`.
* `RunData.isSpaced_label_next`, `RunData.isSpaced_label_run`: the labels along a run.
* `ParameterConstants.TubeSetting.isSpaced_label_historyDensity`,
  `ParameterConstants.TubeSetting.isSpaced_label_numeratorDensity`: the labels of the terms of
  `ϱ^h_n` and `N_n`.

## References

* Core, `lem:labels-separated`, `lem:relic-reach`(i).
* [WL] `def:construction`, `eq:numerator-integral`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  {n : ℕ}

namespace Density

variable {ϱ : Density C G n} {c : DensityConstants C G}

/-- **The labels of the terms of `T ϱ` are spaced if those of `ϱ` are** (Core,
`lem:labels-separated`). -/
theorem isSpaced_label_step {hk : n < C.k} (h : ∀ i, (ϱ.term i).label.IsSpaced)
    (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index) : ((ϱ.step σ).term p).label.IsSpaced :=
  (h p.1).step _ (σ.setting p.1).hLR

/-- The same for step data which need not exist (`Density.stepOpt`). -/
theorem isSpaced_label_stepOpt {hk : n < C.k} (h : ∀ i, (ϱ.term i).label.IsSpaced)
    (σ : Option (ϱ.StepData c hk)) :
    ∀ p : (ϱ.stepOpt σ).Index, ((ϱ.stepOpt σ).term p).label.IsSpaced :=
  forall_term_stepOpt (p := (·.label.IsSpaced)) fun σ _ ↦ isSpaced_label_step h σ

/-- **The labels of the terms of `𝐑ϱ` are spaced if those of `ϱ` are** (Core,
`lem:labels-separated`), for the operation which integrates the old fields of the first class. -/
theorem isSpaced_label_rCoreMeanOn {P : ROperationParams} {F : ∀ i, (ϱ.term i).ComponentForm}
    {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P) (S : ϱ.ComponentSets)
    (h : ∀ i, (ϱ.term i).label.IsSpaced) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ)
    (𝔱 : TransportRule G C.toScales) (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.IsSpaced :=
  (h p.1).rLabel _ (C.lt_L_mul_R_of_le_L hL n)

end Density

namespace RunData

variable (𝔇 : RunData C G)

/-- **The labels of the terms of `𝐑 F T ϱ` are spaced if those of `ϱ` are.** -/
theorem isSpaced_label_next {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
    {𝔥 : ϱ.TermMarks hk.le} (h : ∀ i, (ϱ.term i).label.IsSpaced) (a : ℝ)
    (p : (𝔇.next f hk 𝔥 a).Index) : ((𝔇.next f hk 𝔥 a).term p).label.IsSpaced :=
  have h' : ∀ i, ((𝔇.fresh f hk a).term i).label.IsSpaced :=
    Density.isSpaced_label_stepOpt h (𝔇.stepData f hk)
  Density.isSpaced_label_rCoreMeanOn (c := 𝔇.c) (𝔇.nextData f hk 𝔥 a)
    (𝔇.oldComponents f hk 𝔥 a) h' 𝔇.hL (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c.𝔱 p

/-- **The labels of the terms of the densities of a run are spaced** if those of `ϱ₀` are. -/
theorem isSpaced_label_run {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm)
    (h₀ : ∀ i, (ϱ₀.term i).label.IsSpaced) (a : ℕ → ℝ) :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index),
      ((𝔇.run f₀ a n h).term i).label.IsSpaced
  | 0, _ => h₀
  | n + 1, h => 𝔇.isSpaced_label_next (isSpaced_label_run f₀ h₀ a n (Nat.le_of_succ_le h)) _

end RunData

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **The labels of the terms of `ϱ^h_n` are separated, with confined and isolated relic regions**
(Core, `lem:labels-separated`, `lem:relic-reach`(i)): the label of `ϱ₀` is without large fields. -/
theorem isSpaced_label_historyDensity (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).label.IsSpaced :=
  𝔇.isSpaced_label_run _ (fun _ ↦ Label.isSpaced_zero) _ n hn i

/-- **The labels of the terms of the numerator `N_n` are separated, with confined and isolated relic
regions**: they are those of `ϱ^h_n`. -/
theorem isSpaced_label_numeratorDensity (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
    (hW : Measurable W) (n : ℕ) (hn : n ≤ S.k) (i : (S.numeratorDensity 𝔇 β x W hW n hn).Index) :
    ((S.numeratorDensity 𝔇 β x W hW n hn).term i).label.IsSpaced :=
  S.isSpaced_label_historyDensity 𝔇 β x n hn i

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
