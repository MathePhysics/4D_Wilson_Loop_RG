module

public import CoreLean.WilsonLoop.Core.MinimalOrbitRegular
public import CoreLean.WilsonLoop.Proof.CascadeSmallness
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.RunBackgroundCritical

/-!
# The backgrounds of the terms of a run are regular fields

Core `sec:regular-values`, “The background”: at a field of the history set where `χ_n(Ω_n)` does not
vanish the data of a term of a history density are regular with the constant `δ̄_n`
(`prop:history-regular`(i)), so its background, a minimal configuration of these data, lies in
`𝔘_{W⁺}(B₃ δ̄_n)` (`thm:minimiser`(i)).  This constant is small with `γ`.

## Main statements

* `CoreTerm.HasAxialBackground.background_mem_regularFields`: an axial background over regular data.
* `WLConstruction.background_mem_regularFields_historyDensity`: the terms of a history density.
* `eventually_background_mem_regularFields`: the constant is below any given bound, uniformly for
  small `γ`.

## References

* Core `sec:regular-values`, `thm:minimiser`(i), (i′), `prop:history-regular`(i),
  `lem:cascade-factor`(i), `def:density`(i).
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **An axial background over regular data is a regular field** (Core `thm:minimiser`(i) with (i′),
`def:density`(i)): at an order `n ≥ 1`, if the numbers of the density have the conclusion of
`thm:minimiser` and the data of the term are regular on `W⁺` with a constant `0 ≤ ε₁ ≤ a^v_1` at the
fields of the history set where `χ_n(Ω_n)` does not vanish, then at these fields the background lies
in `𝔘_{W⁺}(B₃ε₁)`. -/
theorem CoreTerm.HasAxialBackground.background_mem_regularFields {C : CubeSystem} {n : ℕ}
    {t : CoreTerm C G n} {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales}
    (h : t.HasAxialBackground c 𝔱) (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) (hn : 1 ≤ n)
    {ε₁ : ℝ} (hε₀ : 0 ≤ ε₁) (hε : ε₁ ≤ c.a₁v) (hreg : t.DataRegular c ε₁) {x : t.Field}
    (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0) :
    t.background x ∈ regularFields t.label.toDomainSeq t.label.supportPlus c.hG
      (c.minimiser.B₃ * ε₁) := by
  obtain ⟨W, hW⟩ := c.isOfMinimiser_boundaryParams.exists_support_toDomainSeq_eq_supportPlus t.label
  have H := c.isOfMinimiser_boundaryParams.minimiserHyp hK c.boundaryParams.eMc_le_eM
    t.label.toDomainSeq W
  rw [hW] at H
  exact H.minimalOrbit.mem_regularFields_of_isMinimal hε₀ hε (hreg x hx hχ)
    (h.background_isMinimal H.containsLayerBlocks H.minimalOrbit (hreg.mono hε) hn x hx hχ)

namespace ZeroCouplingSetting

variable [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants}

/-- **The backgrounds of the terms of a history density are regular fields** (Core
`sec:regular-values`, “The background”; `prop:history-regular`(i), `thm:minimiser`(i)): at a field
of the history set where the test function does not vanish, with the constant `B₃ δ̄_n`, if
`δ̄_n ≤ a^v_1`. -/
theorem WLConstruction.background_mem_regularFields_historyDensity (w : P.WLConstruction T)
    (S : w.PC.TubeSetting) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) {n : ℕ} (hn : n ≤ S.k) (hn₁ : 1 ≤ n)
    (hδ : w.PC.admissibleConstants.cascadeThreshold L S.ref n ≤ P.K.a₁v)
    (t : CoreTerm S.cubeSystem G n)
    (ht : t ∈ Set.range (S.historyDensity (w.runFamily.runData S) β x n hn).term)
    {y : t.Field} (hy : y ∈ t.history) (hχ : t.testFunction (w.runFamily.runData S).c y ≠ 0) :
    t.background y ∈ regularFields t.label.toDomainSeq t.label.supportPlus
      (w.runFamily.runData S).c.hG
      (P.K.B₃ * w.PC.admissibleConstants.cascadeThreshold L S.ref n) := by
  obtain ⟨i, rfl⟩ := ht
  have hR := w.runFamily.isRunData S
  have hreg := w.isWLConstruction.isWLRun.hasRegularHistories S
  have hS := w.isWLConstruction.isWLRun.toIsSettingRun
  have hdata := CoreTerm.dataRegular_of_hasHistory (S.stateLocal_historyForm _ β x n hn i)
    (S.hasHistories_historyDensity _ β x hn i) (hreg.historyRegular hR) hn₁
    fun _ hj ↦ hreg.δ_le hR hj
  rw [← hR.δ_eq] at hδ ⊢
  rw [← (hS.hasPreCouplingNumbers S).B₃_eq]
  rw [← (hS.hasPreCouplingNumbers S).a₁v_eq] at hδ
  exact ((w.runFamily.runData S).hasAxialBackground_term_run _ _ n hn
    i).background_mem_regularFields (hS.isMinimalOrbit S) hn₁ (hR.δ_pos n).le hδ hdata hy hχ

/-- **The backgrounds of the terms are regular with any given constant for small `γ`** (Core
`sec:regular-values`, “The background”; `lem:cascade-factor`): for every `α > 0`, at all orders
`n ≥ 1`, uniformly in the torus and the history. -/
theorem eventually_background_mem_regularFields (P : ZeroCouplingSetting G L) (T : TermConstants)
    (C : PreCouplingConstants L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) (R : P.WLConstruction T → Prop) {α : ℝ} (hα : 0 < α) :
    P.ForallWLConstructionsBelow T C eMc O Hc R fun w ↦ ∀ S : w.PC.TubeSetting,
      ∀ (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (n : ℕ) (hn : n ≤ S.k), 1 ≤ n →
      ∀ t ∈ Set.range (S.historyDensity (w.runFamily.runData S) β x n hn).term,
      ∀ y ∈ t.history, t.testFunction (w.runFamily.runData S).c y ≠ 0 →
        t.background y ∈ regularFields t.label.toDomainSeq t.label.supportPlus
          (w.runFamily.runData S).c.hG α := by
  have he : ∀ᶠ e : ℝ in 𝓝 0, P.K.B₃ * e ≤ α ∧ e ≤ P.K.a₁v :=
    ((show Continuous fun e : ℝ ↦ P.K.B₃ * e by fun_prop).continuousAt
      |>.eventually (eventually_le_nhds (by simpa using hα))).and
        (eventually_le_nhds P.K.a₁v_pos)
  refine ⟨.const 1 one_pos, ?_⟩
  filter_upwards [C.eventually_cascadeBackgroundThreshold_ref he] with γ h w hw _ _
  intro S β x n hn hn₁ t ht y hy hχ
  obtain ⟨hγ, heq⟩ := hw.exists_PC_eq
  have hsmall : ∀ S : w.PC.TubeSetting, ∀ j,
      P.K.B₃ * w.PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j ≤ α ∧
        w.PC.admissibleConstants.cascadeBackgroundThreshold L S.ref j ≤ P.K.a₁v := by
    rw [heq]
    exact h hγ
  have hle : w.PC.admissibleConstants.cascadeThreshold L S.ref n ≤
      w.PC.admissibleConstants.cascadeBackgroundThreshold L S.ref n :=
    AdmissibleConstants.cascadeThreshold_le_cascadeBackgroundThreshold w.PC.odd_L.pos
      (S.ref_pos n) (one_le_two.trans (S.two_le_log_ref n))
  obtain ⟨h₁, h₂⟩ := hsmall S n
  exact regularFields_mono
    ((mul_le_mul_of_nonneg_left hle (zero_le_one.trans P.K.one_le_B₃)).trans h₁)
    (w.background_mem_regularFields_historyDensity S β x hn hn₁ (hle.trans h₂) t ht hy hχ)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
