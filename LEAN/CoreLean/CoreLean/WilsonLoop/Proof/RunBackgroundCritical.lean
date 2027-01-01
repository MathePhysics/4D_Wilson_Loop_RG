module

public import CoreLean.WilsonLoop.Core.ChainMinimiserSetting
public import CoreLean.WilsonLoop.Core.CriticalCurrent
public import CoreLean.WilsonLoop.Core.DensityAxialBackground
public import CoreLean.WilsonLoop.Proof.ChainRunSetting
public import CoreLean.WilsonLoop.Proof.NumeratorIntegral

/-!
# The backgrounds of the run are critical — Core `def:density`(i), `thm:minimiser`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:density`(i)) takes as the background
`U_n` of a term of a density, at the orders `n ≥ 1`, the minimal configuration on `W⁺` with the data
of the term, in the axial gauge; by `thm:minimiser` it is critical when the data are regular
(`prop:history-regular`(i)), as `prop:chain-membership`(i) and [WL] `sec:carried-complex`(b) use.

This file proves it for the terms of the densities of a run.  The backgrounds of the terms of the
operation `𝐑` are the backgrounds of their labels at their data (`CoreTerm.HasAxialBackground`,
`ROperationData.hasAxialBackground_rCoreTerm`), so every term of a run of an order `n ≥ 1` has an
axial background with no hypothesis (`RunData.hasAxialBackground_term_run`).  At a field of the
history set at which `χ_n(Ω_n)` does not vanish, an axial background is critical on `W⁺` if the
numbers of the density have the conclusion of `thm:minimiser` (`MinimiserConstants.IsMinimalOrbit`)
and the data are regular with a constant at most `a^v_1`
(`CoreTerm.HasAxialBackground.isCritical_background`): `W⁺` is a support of the sequence of the
label (`Label.exists_support_toDomainSeq_eq_supportPlus`), on which `thm:minimiser` holds at the
numbers of the density (`BoundaryParams.IsOfMinimiser.minimiserHyp`), so the background is minimal
(`HasAxialBackground.background_isMinimal`) and then critical
(`MinimalOrbit.isCritical_of_isMinimal`).

Along a chain run of the construction (`ParameterConstants.ChainRunSetting`), on a torus which
admits the step `k`, the integrand of a term does not vanish only on its history set and where
`χ_n(Ω_n)` does not vanish (`TubeSetting.hasHistorySupport_historyDensity`, with the hypotheses of
the operation), and there the data are regular with the constant `δ̄_n` (`prop:history-regular`(i),
`TubeSetting.HasRegularHistories.historyRegular`); `thm:minimiser` holds at the numbers of the run,
which are those of the setting `P` of the zero coupling (`ChainRunSetting.isMinimalOrbit`).  So the
background of a field of the support of a term is stationary if `δ̄_n ≤ a^v_1`
(`ChainRunSetting.TermField.isStationary_background`); at the orders `n < k` this follows from the
numbers of the step (`ChainRunSetting.TermField.δ_le_a₁v`), and at every order from `ḡ` small
(`ChainRunSetting.exists_isStationary_background`).

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.HasAxialBackground.minimalOrbit_and_isMinimal_background`: an axial
  background is minimal on `W⁺` at these fields, where `thm:minimiser` holds.
* `CoreLean.WilsonLoop.CoreTerm.HasAxialBackground.isCritical_background`: an axial background is
  critical on `W⁺` at the fields of the history set where `χ_n(Ω_n)` does not vanish, under
  `thm:minimiser` and the regularity of the data.
* `RunData.hasAxialBackground_term_run`: the terms of a run have axial backgrounds.
* `ChainRunSetting.TermField.isStationary_background`: the background of a field of the support of
  a term of the run is stationary.

## References

* Core, `def:density`(i), `thm:minimiser`, `lem:axial-representative`, `prop:history-regular`(i),
  `prop:chain-membership`(i).
* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:carried-complex`(b).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace CoreTerm

variable {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {𝔱 : TransportRule G C.toScales}

/-- **An axial background is minimal on `W⁺`** (Core, `def:density`(i), `thm:minimiser`(i) with
(i′), `lem:axial-representative`): at an order `n ≥ 1`, if the numbers of the density have the
conclusion of `thm:minimiser` (`MinimiserConstants.IsMinimalOrbit`) and the data of the term are
regular on `W⁺` with the constant `a^v_1` at the fields of the history set where `χ_n(Ω_n)` does
not vanish, then `thm:minimiser` holds on `W⁺` and at these fields the background is minimal in
`𝔘_{W⁺}(a^v_0) ∩ 𝔙_{W⁺}(V)`. -/
theorem HasAxialBackground.minimalOrbit_and_isMinimal_background (h : t.HasAxialBackground c 𝔱)
    (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) (hn : 1 ≤ n) (hreg : t.DataRegular c c.a₁v)
    {x : t.Field} (hx : x ∈ t.history) (hχ : t.testFunction c x ≠ 0) :
    MinimalOrbit c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.a₀v c.a₁v c.minimiser.B₃ ∧
      IsMinimal c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.a₀v (t.data x)
        (t.background x) := by
  obtain ⟨W, hW⟩ := c.isOfMinimiser_boundaryParams.exists_support_toDomainSeq_eq_supportPlus t.label
  have H := c.isOfMinimiser_boundaryParams.minimiserHyp hK c.boundaryParams.eMc_le_eM
    t.label.toDomainSeq W
  rw [hW] at H
  exact ⟨H.minimalOrbit,
    h.background_isMinimal H.containsLayerBlocks H.minimalOrbit hreg hn x hx hχ⟩

/-- **An axial background is critical** (Core, `def:density`(i), `thm:minimiser`(ii) with (i′),
`lem:axial-representative`): at an order `n ≥ 1`, if the numbers of the density have the
conclusion of `thm:minimiser` (`MinimiserConstants.IsMinimalOrbit`) and the data of the term are
regular on `W⁺` with a constant `ε₁ ≤ a^v_1` at the fields of the history set where `χ_n(Ω_n)`
does not vanish (`DataRegular`, `prop:history-regular`(i)), then at these fields the background of
the term is critical in `𝔘_{W⁺}(a^v_0) ∩ 𝔙_{W⁺}(V)`. -/
theorem HasAxialBackground.isCritical_background (h : t.HasAxialBackground c 𝔱)
    (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) (hn : 1 ≤ n) {ε₁ : ℝ} (hε : ε₁ ≤ c.a₁v)
    (hreg : t.DataRegular c ε₁) {x : t.Field} (hx : x ∈ t.history)
    (hχ : t.testFunction c x ≠ 0) :
    IsCritical c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.a₀v (t.data x)
      (t.background x) := by
  obtain ⟨H, hmin⟩ := h.minimalOrbit_and_isMinimal_background hK hn (hreg.mono hε) hx hχ
  exact H.isCritical_of_isMinimal (le_max_right _ _) (max_le hε c.minimiser.a₁v_pos.le)
    (hreg.mono (le_max_left _ 0) x hx hχ) hmin

/-- **An axial background is stationary** (`isCritical_background`, `IsCritical.isStationary`). -/
theorem HasAxialBackground.isStationary_background (h : t.HasAxialBackground c 𝔱)
    (hK : c.minimiser.IsMinimalOrbit c.hr c.hG) (hn : 1 ≤ n) {ε₁ : ℝ} (hε : ε₁ ≤ c.a₁v)
    (hreg : t.DataRegular c ε₁) {x : t.Field} (hx : x ∈ t.history)
    (hχ : t.testFunction c x ≠ 0) :
    IsStationary t.label.toDomainSeq t.label.supportPlus c.hG (t.background x) :=
  (h.isCritical_background hK hn hε hreg hx hχ).isStationary

end CoreTerm

namespace RunData

variable {C : CubeSystem} (𝔇 : RunData C G) {ϱ₀ : Density C G 0}
  (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ)

/-- **The terms of a run have axial backgrounds** (Core, `def:density`(i), `thm:inductive`): at
every order `n ≥ 1` the terms are those of the operation `𝐑` with a further factor in the integrand
(`Density.rCoreMeanOn`), whose backgrounds are the backgrounds of their labels at their data
(`ROperationData.hasAxialBackground_rCoreTerm`), formed with the transport rule of the constants of
the run.  No hypothesis is needed. -/
theorem hasAxialBackground_term_run :
    ∀ (n : ℕ) (h : n ≤ C.k) (i : (𝔇.run f₀ a n h).Index),
      ((𝔇.run f₀ a n h).term i).HasAxialBackground 𝔇.c 𝔇.c.𝔱
  | 0, _, _ => fun h ↦ absurd h (by norm_num)
  | _ + 1, _, _ => fun _ _ ↦ rfl

variable {𝔇} in
/-- **`δ̄_n ≤ a^v_1` from the numbers of the step `n`**: they give `δ̄_n ≤ c₈`
(`RunData.IsStepNumbers.le_c₈`), and `10 B₃ L² c₈ ≤ a^v_1` (`MinimiserConstants.IsC₈Choice`). -/
theorem IsStepNumbers.δ_le_a₁v {g : ℕ → ℝ} {n : ℕ} (h : 𝔇.IsStepNumbers g n)
    (hO : 𝔇.c.minimiser.IsOldTestsConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc 𝔇.O) :
    𝔇.δ n ≤ 𝔇.c.a₁v := by
  have hδ : 𝔇.δ n ≤ 𝔇.O.c₈ := (le_max_right _ _).trans h.le_c₈
  have hc := hO.isC₈Choice.ten_mul_B₃_mul_le
  have hB := 𝔇.c.minimiser.one_le_B₃
  have ha := 𝔇.c.minimiser.a₁v_pos
  have hL : (1 : ℝ) ≤ (C.L : ℝ) ^ 2 :=
    one_le_pow₀ (by exact_mod_cast (𝔇.hL.trans' (by norm_num) : 1 ≤ _))
  rcases le_or_gt 𝔇.O.c₈ 0 with h0 | h0
  · exact hδ.trans (h0.trans ha.le)
  · refine hδ.trans (le_trans ?_ hc)
    have : (1 : ℝ) ≤ 10 * 𝔇.c.minimiser.B₃ * (C.L : ℝ) ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right this h0.le]

end RunData

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Z : PC.ChainRunSetting G P eMc O Hc}
  (z : Z.TermField)

namespace TermField

/-- **The term of a field of the support has an axial background**
(`RunData.hasAxialBackground_term_run`). -/
theorem hasAxialBackground : z.term.HasAxialBackground Z.runData.c Z.runData.c.𝔱 :=
  Z.runData.hasAxialBackground_term_run _ _ z.n z.n_le z.i

/-- **A field of the support of a term lies in its history set, and `χ_n(Ω_n)` does not vanish
there** (Core, `def:density`(iv)), on a torus which admits the step `k`, where the numbers of the
run have the hypotheses of the operation (`TubeSetting.IsOperationNumbers`): the terms of the run
are carried by these fields (`TubeSetting.hasHistorySupport_historyDensity`). -/
theorem mem_history :
    z.y ∈ z.term.history ∧ z.term.testFunction Z.runData.c z.y ≠ 0 := by
  have hs : z.term.HasHistorySupport Z.runData.c :=
    Z.setting.hasHistorySupport_historyDensity Z.runData Z.run.β Z.run.x Z.isRunData
      Z.isOperationNumbers Z.isHistory z.n_le
      (fun j hj ↦ Z.isStepNumbers j (hj.trans_le z.n_le)) z.i
  exact hs z.y z.integrand_ne_zero

/-- **The data of the term are regular on `W⁺` with the constant `δ̄_n`** (Core,
`prop:history-regular`(i)), as the numbers of the run have the hypotheses of the proposition
(`TubeSetting.HasRegularHistories`): the data have a history at the points of the history set
(`TubeSetting.hasHistories_historyDensity`), and `δ̄_j ≤ δ̄_n` for `j ≤ n`. -/
theorem dataRegular :
    z.term.DataRegular Z.runData.c (Z.runData.δ z.n) :=
  CoreTerm.dataRegular_of_hasHistory
    (Z.runData.stateLocal_runForm _ _ (Density.stateLocal_initialForm _) z.n z.n_le z.i)
    (Z.setting.hasHistories_historyDensity Z.runData Z.run.β Z.run.x z.n_le z.i)
    (Z.hasRegularHistories.historyRegular Z.isRunData) z.one_le
    (fun _ hj ↦ Z.hasRegularHistories.δ_le Z.isRunData hj)

/-- **`δ̄_n ≤ a^v_1` at the orders `n < k`**, from the numbers of the step `n`
(`RunData.IsStepNumbers.δ_le_a₁v`). -/
theorem δ_le_a₁v (hn : z.n < Z.k) : Z.runData.δ z.n ≤ Z.runData.c.a₁v :=
  (Z.isStepNumbers z.n hn).δ_le_a₁v Z.isRunData.isOldTestsConstants

/-- **The background of a field of the support of a term of the run is stationary** (Core,
`def:density`(i), `thm:minimiser`(ii), `prop:history-regular`(i), as in `prop:chain-membership`(i);
[WL] `sec:carried-complex`(b)), on a torus which admits the step `k`, if `δ̄_n ≤ a^v_1`: the numbers
of the run have the conclusion of `thm:minimiser` (`ChainRunSetting.isMinimalOrbit`), the
hypotheses of `prop:history-regular`(i) and those of `thm:r-operation`. -/
theorem isStationary_background (hδ : Z.runData.δ z.n ≤ Z.runData.c.a₁v) :
    IsStationary z.term.label.toDomainSeq z.term.label.supportPlus Z.runData.c.hG
      (z.term.background z.y) :=
  z.hasAxialBackground.isStationary_background Z.isMinimalOrbit z.one_le hδ z.dataRegular
    z.mem_history.1 z.mem_history.2

/-- **The background of a field of the support of a term of the run of an order `n < k` is
stationary** (`isStationary_background`, with `δ̄_n ≤ a^v_1` from the numbers of the step `n`,
`δ_le_a₁v`). -/
theorem isStationary_background_of_lt (hn : z.n < Z.k) :
    IsStationary z.term.label.toDomainSeq z.term.label.supportPlus Z.runData.c.hG
      (z.term.background z.y) :=
  z.isStationary_background (z.δ_le_a₁v hn)

end TermField

end ParameterConstants.ChainRunSetting

end WilsonLoop

end CoreLean
