module

public import CoreLean.WilsonLoop.Core.ActionFluctuation
public import CoreLean.WilsonLoop.Core.BackgroundBaseBridge
public import CoreLean.WilsonLoop.Core.BackgroundFieldDecay
public import CoreLean.WilsonLoop.Core.MinimalOrbitRegular
public import CoreLean.WilsonLoop.Core.StepOldData
public import CoreLean.WilsonLoop.Core.TorusComparison
public import CoreLean.WilsonLoop.Core.TorusMovedField

/-!
# The field of the moves of a step — `prop:action-fluctuation`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:action-fluctuation`) identifies the
minimal configuration of the old sequence `Ω_1 ⊃ ⋯ ⊃ Ω_n` of a step for the data `V_o` moved on
the layer `n` by `e^{iB'}`: it is `(e^{ia₀𝓗(B')}U_{n+1})^w`, with the background field `𝓗` of
`thm:background-field` at the base `(V_o, U_{n+1})` of the old sequence.  This file proves the
proposition, `DomainSeq.exists_isStepMoveField`, for the fields of moves of
`Core/ActionFluctuation.lean` (`DomainSeq.IsStepMoveField`), from upstream's background field
(`RetainedVariational.exists_backgroundField`); `Core/StepMoveFieldNumbers.lean` proves it at given
numbers of `thm:background-field`.

## Main statements

* `CoreLean.WilsonLoop.IsMinimal.of_mem_regularFields`: a minimal field of a class is minimal in
  every smaller class which contains it.
* `CoreLean.WilsonLoop.MinimalOrbit.isBackgroundBase_of_isCritical`: at numbers at which
  `thm:minimiser` holds on the torus, a critical configuration of regular data in a small class
  `𝔘(α)` is a base of upstream's background field, for upstream's numbers.
* `CoreLean.WilsonLoop.MinimalOrbit.isMinimal_gauge_move_of_criticalField`: upstream's regular
  critical moved configuration `(e^{ia₀𝓗}U)^w` of moved data is our minimal configuration.
* `CoreLean.RetainedVariational.IsBackgroundFieldOn.isStepMoveField`: upstream's background field
  at the base of a step is a field of moves of the step.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isCritical_truncate_update`,
  `isRegularData_truncate_update`, `isMinimal_truncate_update`: in the setting of a step, a minimal
  configuration is critical and minimal for the old sequence and the data `V_o` with its average on
  the layer `n`, which are regular (the remark after `def:step-setting`).
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isBackgroundBase_truncate`: in the setting of a
  step, the minimal configuration is a base of upstream's background field of the old sequence.
* `CoreLean.WilsonLoop.DomainSeq.exists_isStepMoveField`: **`prop:action-fluctuation`**.

## Implementation notes

* **The numbers.**  The numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` in the statement are
  arbitrary, and need not be upstream's numbers `a'_0, B'_3` of its existence of the minimiser,
  nor satisfy `a^v_0 ≤ c₂` (the threshold under which our classes `𝔘(α)` are upstream's).  The
  proof reads the configurations in a small class `𝔘(γ)`, `γ = B'_3 t` below `a^v_0`, `a'_0` and
  `c₂`, where both problems agree: a critical configuration of the class `𝔘(γ)` is critical in
  `𝔘(a^v_0)`, hence minimal there (`thm:minimiser`(ii), `MinimalOrbit.isMinimal_of_isCritical`),
  hence minimal in `𝔘(γ)`, which is upstream's minimality in the class `𝔘(γ)`; and upstream's
  minimiser in `𝔘(a'_0)` lies in `𝔘(γ)`, so that the two are minimal in `𝔘(a'_0)`
  (`RetainedVariational.MinimalField.mono_class`).
* **The radius.**  The Core raises the regularity constant `ε₁` of the base to `a₈/C_d`, so that
  the polydisc of `thm:background-field` has a radius `a₈` independent of `ε₁`.  Here the base
  constant is the number `t` itself, with `a₈ = C_d t`; the data of the old sequence are regular
  with `max(ε₁, 2 max(B₃, 0)ε₁) ≤ t`.
* **The bounds.**  `thm:background-field`(iv) integrated along the segment, one bond at a time
  (`RetainedVariational.IsBackgroundFieldOn.size_le`), gives the constant `B₆` of upstream, and
  the moment of the rows of the move is at most the sum over the bonds of `T^{(n)}`
  (`DomainSeq.retainedComparisonMoment_layerMatRows_le`).
* **The rank `N = 0`.**  Upstream's background field is stated for `N ≥ 1`, and the constant
  `avgDomainConst N r L` vanishes at `N = 0`.  There the group is trivial and the zero field of
  moves has all the properties, so the proposition holds for every `N` without a hypothesis.
* `IsMinimal.of_mem_regularFields` belongs next to `IsCritical.of_mem_regularFields`
  (`Core/CriticalFields.lean`), a file with over a thousand modules downstream.

## References

* Core, `prop:action-fluctuation`, `def:step-setting` and the remark after it,
  `thm:background-field`(ii)–(iv), `eq:background-derivative`, `thm:minimiser`(i), (ii),
  `def:minimal`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField _root_.CoreLean.GaugeGroup RetainedVariational

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ}

open Finset (univ)

omit [NeZero R] in
/-- **A minimal field of a class is minimal in a smaller class which contains it** (Core,
`def:minimal`): if `U` is minimal in `𝔘_W(ε₀) ∩ 𝔙_W(V)` and lies in `𝔘_W(ε)`, `ε ≤ ε₀`, then it is
minimal in `𝔘_W(ε) ∩ 𝔙_W(V)`, a subset of the first. -/
theorem IsMinimal.of_mem_regularFields {ε₀ ε : ℝ} {V : Data G S} {U : SupportField G W}
    (h : IsMinimal hr D W hG ε₀ V U) (hε : ε ≤ ε₀) (hU : U ∈ regularFields D W hG ε) :
    IsMinimal hr D W hG ε V U :=
  ⟨⟨hU, h.1.2⟩, h.2.of_subset fun _ hX ↦ ⟨regularFields_mono hε hX.1, hX.2⟩⟩

section NeZero

variable [NeZero N]

/-- **A critical configuration in a small class is a base for upstream's numbers** (Core,
`thm:minimiser`(i), (ii), `thm:background-field`): at numbers `a^v_0, a^v_1, B₃` at which
`thm:minimiser` holds on the torus (`MinimalOrbit`), for data `V` regular with a constant
`0 ≤ ε ≤ a^v_1` and a field `U` critical in `𝔘(α) ∩ 𝔙(V)`, if `V` has upstream's base `U'` with
the numbers `a'_0`, `B'_3` and a constant `t` with `α ≤ B'_3 t` and `0 ≤ B'_3 t ≤ a^v_0, a'_0, c₂`,
then `(V, U)` is a base with the same numbers and constant.  `U` is critical in `𝔘(B'_3 t)`, hence
in `𝔘(a^v_0)`, hence minimal there (`MinimalOrbit.isMinimal_of_isCritical`) and in `𝔘(B'_3 t)`
(`IsMinimal.of_mem_regularFields`), which is upstream's minimality in that class
(`isMinimal_restrict_univ_iff`); `U'` lies in `𝔘(B'_3 t)`, so `U` is minimal in `𝔘(a'_0)`
(`RetainedVariational.MinimalField.mono_class`).  Unlike
`MinimalOrbit.isBackgroundBase_of_isBackgroundBase`, no bound on `a^v_0` is needed. -/
theorem MinimalOrbit.isBackgroundBase_of_isCritical (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr D univ hG a₀v a₁v B₃) {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε)
    (hεa : ε ≤ a₁v) (hV : IsRegularData hr D univ V ε) {α : ℝ} {U : GField G S.size}
    (hU : IsCritical hr D univ hG α V (restrict univ U)) {a₀' B₃' t : ℝ}
    {U' : Config N (SequenceAverages.N0 D.toSeqDom)}
    (h' : IsBackgroundBase D.toSeqDom hG a₀' B₃' t (V.toLayer D) U') (hα : α ≤ B₃' * t)
    (hγ : 0 ≤ B₃' * t) (hγa : B₃' * t ≤ a₀v) (hγa' : B₃' * t ≤ a₀')
    (hγc : B₃' * t ≤ regAvgSmallConst G r S.L) :
    IsBackgroundBase D.toSeqDom hG a₀' B₃' t (V.toLayer D) (U.toConfig.cast D.size_eq_N0) := by
  have hUγ : restrict univ U ∈ regularFields D univ hG (B₃' * t) := regularFields_mono hα hU.1.1
  have hmin := (H.isMinimal_of_isCritical hRM D.containsLayerBlocks_univ hε hεa hV
    ((hU.of_mem_regularFields hUγ).mono hγa)).of_mem_regularFields hγa hUγ
  have hUreg := (restrict_univ_mem_regularFields_iff hG hγ U).1 hUγ
  exact ⟨h'.nonneg, h'.regularData, h'.mem_carrier, hUreg,
    ((isMinimal_restrict_univ_iff hr hRM hG hγ hγc U).1 hmin).mono_class h'.minimalField
      (retained_regularField_mono hG _ _ hγa' hUreg) h'.regularField,
    hU.criticalField_cast⟩

/-- **Upstream's regular critical moved configuration is our minimal configuration** (Core,
`eq:moved-minimiser`, `thm:minimiser`(ii)): at numbers at which `thm:minimiser` holds on the torus,
for data `V` regular with a constant `0 ≤ ε ≤ a^v_1`, if upstream's configuration
`(e^{ia₀𝓗}U)^w` (`AverageHolo.moveC`, for a form `𝓗` with values in `𝔤` and `w` with values in
`G`) has the data `V`, lies in `𝔘(γ)`, `0 ≤ γ ≤ a^v_0, c₂`, and is critical, then the gauge field
`(e^{ia₀𝓗}U)^w` is minimal in our `𝔘(a^v_0) ∩ 𝔙(V)`: it is critical in `𝔘(γ)`
(`isCritical_restrict_univ_iff`), hence in `𝔘(a^v_0)`, hence minimal
(`MinimalOrbit.isMinimal_of_isCritical`). -/
theorem MinimalOrbit.isMinimal_gauge_move_of_criticalField (hRM : 2 * S.L ≤ R * S.L ^ e)
    (H : MinimalOrbit hr D univ hG a₀v a₁v B₃) {V : Data G S} {ε : ℝ} (hε : 0 ≤ ε)
    (hεa : ε ≤ a₁v) (hV : IsRegularData hr D univ V ε) (U : GField G S.size) {Hf : Form1 N S.size}
    (hHf : ∀ μ x, Hf μ x ∈ G.lie)
    {w : Site (SequenceAverages.N0 D.toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hw : ∀ x, w x ∈ G.carrier) {γ : ℝ} (hγ : 0 ≤ γ) (hγa : γ ≤ a₀v)
    (hγc : γ ≤ regAvgSmallConst G r S.L)
    (hfib : (AverageHolo.moveC (U.toConfig.cast D.size_eq_N0)
        (PairConcrete.aC D.toSeqDom • Form1.cast D.size_eq_N0 Hf)).gauge w ∈
      DataFibre D.toSeqDom G (V.toLayer D))
    (hreg : RetainedGauge.RegularField D.toSeqDom hG
      ((AverageHolo.moveC (U.toConfig.cast D.size_eq_N0)
        (PairConcrete.aC D.toSeqDom • Form1.cast D.size_eq_N0 Hf)).gauge w) γ)
    (hcrit : CriticalField D.toSeqDom hG
      ((AverageHolo.moveC (U.toConfig.cast D.size_eq_N0)
        (PairConcrete.aC D.toSeqDom • Form1.cast D.size_eq_N0 Hf)).gauge w)) :
    IsMinimal hr D univ hG a₀v V
      (restrict univ (U.spacingMove hHf fun y ↦ ⟨w (y.cast D.size_eq_N0), hw _⟩)) := by
  have e := GField.cast_toConfig_gauge_spacing_move D U hHf hw
  have hc := (isCritical_restrict_univ_iff hr hRM hG hγ hγc _).2
    ⟨e ▸ hfib, e ▸ hreg, e ▸ hcrit⟩
  exact H.isMinimal_of_isCritical hRM D.containsLayerBlocks_univ hε hεa hV (hc.mono hγa)

/-- **Upstream's background field at the base of a step is a field of moves of the step** (Core,
`prop:action-fluctuation`, from `thm:background-field`(ii)–(iv) and `thm:minimiser`(ii)): in the
setting of a step of the order `n`, where `thm:minimiser` holds for the old sequence `D.truncate n`
(`MinimalOrbit`), a background field `(φ, w)` of the old sequence at the base `(V_o, U)`, `V_o` the
data `V` with `M^n(U)` on the layer `n`, on the complex polydisc of the radius `ρ`, with the
regularity constant `ε'` and the constant `B'_3` of its class, gives the field of moves
`B' ↦ φ(B')` read at the complex rows of the moves of the layer `n` (`DomainSeq.layerRowsC`), if
`ε' ≤ a^v_1` is below the threshold `avgDomainConst` of the regular data and `B'_3 ε' ≤ a^v_0` below
that of the classes, `regAvgSmallConst`. -/
theorem _root_.CoreLean.RetainedVariational.IsBackgroundFieldOn.isStepMoveField
    (hRM : 2 * S.L ≤ R * S.L ^ e) {n : ℕ} (hn : n ≤ S.k)
    (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃) {V : Data G S}
    {U : GField G S.size} {aV0 ρ ε' B₃' B₆ B₆' δ₂ βb : ℝ}
    {φ : (SequenceIndex.LBond (D.truncate n).toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
      Form1 N (SequenceAverages.N0 (D.truncate n).toSeqDom)}
    {w : (SequenceIndex.LBond (D.truncate n).toSeqDom → Matrix (Fin N) (Fin N) ℂ) →
      Site (SequenceAverages.N0 (D.truncate n).toSeqDom) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hφ : IsBackgroundFieldOn (D.truncate n).toSeqDom hG aV0
      (Data.toLayer (D.truncate n) (Function.update V n (fieldAverage S hr n hn U)))
      (U.toConfig.cast (D.truncate n).size_eq_N0) ρ ε' B₃' B₆ B₆' δ₂ βb φ w)
    (hB₆ : 0 ≤ B₆) (hε' : 0 ≤ ε') (hε'a : ε' ≤ a₁v) (hε'c : ε' ≤ avgDomainConst N r S.L)
    (hγ : 0 ≤ B₃' * ε') (hγa : B₃' * ε' ≤ a₀v) (hγc : B₃' * ε' ≤ regAvgSmallConst G r S.L) :
    D.IsStepMoveField hr hG a₀v a₁v n hn V U ρ B₆ δ₂
      fun B ↦ Form1.cast (D.truncate n).size_eq_N0.symm (φ ((D.truncate n).layerRowsC hG n B)) := by
  have hd := (D.truncate n).size_eq_N0
  have hmem : ∀ B ∈ Metric.ball (0 : Fin 4 × Site (S.cellNum n) → G.lieCSubmodule hG) ρ,
      (D.truncate n).layerRowsC hG n B ∈ rowPolydiscC G _ ρ := fun B hB ↦
    (D.truncate n).layerRowsC_mem_rowPolydiscC n (mem_ball_zero_iff.1 hB).le
  -- the real moves: their rows are real, in the polydisc, and move the data of the old sequence
  have hreal : ∀ B : Fin 4 × Site (S.cellNum n) → LieSpace hG,
      (fun c ↦ LieSpace.toLieC hG (B c)) ∈ Metric.ball 0 ρ →
        (D.truncate n).layerRows hG n B ∈ rowPolydisc G _ ρ := fun B hB ↦
    ⟨fun c ↦ DomainSeq.lieRows_mem_lie _ c, by
      rw [← DomainSeq.layerRowsC_toLieC]; exact (hmem _ hB).2⟩
  have hdata : ∀ B : Fin 4 × Site (S.cellNum n) → LieSpace hG,
      (oldMovedData hr hG n hn V U B).toLayer (D.truncate n) =
        retainedBackgroundMovedData
          (Data.toLayer (D.truncate n) (Function.update V n (fieldAverage S hr n hn U)))
          ((D.truncate n).layerRows hG n B) := fun B ↦ by
    rw [oldMovedData_eq_expMul, DomainSeq.toLayer_expMul]
    rfl
  have hregB : ∀ B : Fin 4 × Site (S.cellNum n) → LieSpace hG,
      (fun c ↦ LieSpace.toLieC hG (B c)) ∈ Metric.ball 0 ρ →
        IsRegularData hr (D.truncate n) univ (oldMovedData hr hG n hn V U B) a₁v := fun B hB ↦ by
    have h := hφ.regularData _ (hreal B hB)
    rw [← hdata] at h
    exact ((isRegularData_univ_iff_of_le_avgDomainConst hr hRM hε'c).2 h).mono hε'a
  refine ⟨fun B hB ↦ ?_, ?_, fun B hB μ ν x ↦ ?_, hregB, fun B hB ↦ ?_⟩
  · -- the holomorphy
    exact ((LinearMap.toContinuousLinearMap (Form1.castₗ (N := N) hd.symm).toLinearMap).analyticAt
      _).comp ((hφ.analyticOnNhd _ (hmem B hB)).comp
        (((D.truncate n).layerRowsC hG n).analyticAt B))
  · -- `𝓗(0) = 0`
    simp only [map_zero, hφ.map_zero]
    exact map_zero (Form1.castₗ (N := N) hd.symm)
  · -- the bound of `thm:background-field`(iv), integrated
    refine (hφ.spacing_mul_norm_add_le (D.truncate n) (U₀ := U.toConfig) (hmem B hB)
      (by rw [Form1.cast_cast, Form1.cast_rfl]) μ ν x).trans ?_
    exact mul_le_mul_of_nonneg_left
      ((D.truncate n).retainedComparisonMoment_layerMatRows_le hn
        (fun b ↦ (B b : Matrix (Fin N) (Fin N) ℂ))
        δ₂ x) hB₆
  · -- the minimality of the moved configuration at real moves
    have hBr := hreal B hB
    simp only [DomainSeq.layerRowsC_toLieC]
    have hHc : Form1.cast hd (Form1.cast hd.symm (φ ((D.truncate n).layerRows hG n B))) =
        φ ((D.truncate n).layerRows hG n B) := by
      rw [Form1.cast_cast, Form1.cast_rfl]
    have hHf := Form1.cast_apply_mem hd.symm (hφ.landauCriticalField _ hBr).mem_lie
    have hmin := hφ.minimalField _ hBr
    have hregW := hφ.regularField _ hBr
    have hcrW := (hφ.axialCriticalField _ hBr).criticalField
    rw [← hdata] at hmin
    rw [← hHc] at hmin hregW hcrW
    have hw := hφ.gauge_mem_carrier _ hBr
    refine ⟨hHf, fun y ↦ ⟨w ((D.truncate n).layerRows hG n B) (y.cast hd), hw _⟩, ?_⟩
    convert hold.isMinimal_gauge_move_of_criticalField hRM (hε'.trans hε'a) le_rfl (hregB B hB) U
      hHf hw hγ hγa hγc hmin.1 hregW hcrW using 3
    rw [DomainSeq.layerRowsC_toLieC]

end NeZero

namespace DomainSeq

section OldSequence

variable {Mc n : ℕ} {V : Data G S} {ε₁ : ℝ}

/-- **A minimal configuration of a step lies in `𝔘(max(B₃, 0) ε₁)`** (Core, `thm:minimiser`(i)):
in the setting of a step with `ε₁ ≤ a^v_1`, a minimal configuration `U` of the sequence for the
data `V` lies in `𝔘(B₃ ε₁) ⊆ 𝔘(max(B₃, 0) ε₁)` (`MinimalOrbit.mem_regularFields_of_isMinimal`). -/
theorem IsStepSetting.mem_regularFields_max_of_isMinimal
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hε₁ : ε₁ ≤ a₁v) {U : GField G S.size}
    (hU : IsMinimal hr D univ hG a₀v V (restrict univ U)) :
    restrict univ U ∈ regularFields D univ hG (max B₃ 0 * ε₁) :=
  regularFields_mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hset.nonneg)
    (hset.minimalOrbit.mem_regularFields_of_isMinimal hset.nonneg hε₁ hset.isRegularData hU)

variable [NeZero N]

/-- **A minimal configuration of a step is critical for the old sequence** (Core, the remark after
`def:step-setting`, "`U_{n+1}` … is critical for the old sequence"): in the setting of a step of
the order `n` with `2L ≤ RM` and `ε₁ ≤ a^v_1`, a minimal configuration `U` of the new sequence for
the data `V` is critical in `𝔘(α) ∩ 𝔙(V_o)`, `α = max(B₃, 0) ε₁`, for the old sequence
`D.truncate n` and the data `V_o` with `M^n(U)` on the layer `n` (`thm:minimiser`(ii),
`IsCritical.truncate_update`). -/
theorem IsStepSetting.isCritical_truncate_update
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hn : n ≤ S.k) (hε₁ : ε₁ ≤ a₁v) {U : GField G S.size}
    (hU : IsMinimal hr D univ hG a₀v V (restrict univ U)) :
    IsCritical hr (D.truncate n) univ hG (max B₃ 0 * ε₁)
      (Function.update V n (fieldAverage S hr n hn U)) (restrict univ U) :=
  IsCritical.truncate_update hRM hn <| IsCritical.of_mem_regularFields
    (hset.minimalOrbit.isCritical_of_isMinimal hset.nonneg hε₁ hset.isRegularData hU)
    (hset.mem_regularFields_max_of_isMinimal hε₁ hU)

/-- **The data of the old sequence of a step are regular** (Core, the remark after
`def:step-setting`, "The data of the old sequence … is regular with the constant `2B₃ε₁`"): in
the setting of a step of the order `n` with `2L ≤ RM`, `ε₁ ≤ a^v_1` and `α = max(B₃, 0) ε₁ ≤ c₂`
(`regAvgSmallConst`), for a minimal configuration `U` of the new sequence for the data `V`, the
data `V_o` with `M^n(U)` on the layer `n` are regular for the old sequence `D.truncate n` with the
constant `max(ε₁, 2α)` (`DomainSeq.isRegularData_truncate_update`). -/
theorem IsStepSetting.isRegularData_truncate_update
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hn : n ≤ S.k) (hε₁ : ε₁ ≤ a₁v) (hc : max B₃ 0 * ε₁ ≤ regAvgSmallConst G r S.L)
    {U : GField G S.size} (hU : IsMinimal hr D univ hG a₀v V (restrict univ U)) :
    IsRegularData hr (D.truncate n) univ (Function.update V n (fieldAverage S hr n hn U))
      (max ε₁ (2 * (max B₃ 0 * ε₁))) :=
  D.isRegularData_truncate_update hn hRM hset.isRegularData hU.1.2 hset.max_mul_nonneg hc
    (DomainSeq.HasSmallPlaquettes.of_restrict_mem_regularFields_univ hG hset.max_mul_nonneg
      (hset.mem_regularFields_max_of_isMinimal hε₁ hU) hn)

/-- **A minimal configuration of a step is minimal for the old sequence** (Core, the remark after
`def:step-setting`, "Hence `U_{n+1}` is the minimal configuration of the old sequence for this
data"): in the setting of a step of the order `n` with `2L ≤ RM` and `ε₁ ≤ a^v_1`, where
`thm:minimiser` holds for the old sequence `D.truncate n` (`MinimalOrbit`), a minimal
configuration `U` of the new sequence for the data `V` is minimal in `𝔘(a^v_0) ∩ 𝔙(V_o)` for the
old sequence, `V_o` the data with `M^n(U)` on the layer `n`, if `α = max(B₃, 0) ε₁` is at most
`a^v_0` and `c₂`: `U` is critical for the old sequence (`isCritical_truncate_update`), `V_o` are
regular with `max(ε₁, 2α) ≤ a^v_1` (`isRegularData_truncate_update`, `two_mul_max_mul_le`), and a
critical configuration is minimal (`MinimalOrbit.isMinimal_of_isCritical`). -/
theorem IsStepSetting.isMinimal_truncate_update
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hn : n ≤ S.k) (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃) (hε₁ : ε₁ ≤ a₁v)
    (hα : max B₃ 0 * ε₁ ≤ a₀v) (hc : max B₃ 0 * ε₁ ≤ regAvgSmallConst G r S.L)
    {U : GField G S.size} (hU : IsMinimal hr D univ hG a₀v V (restrict univ U)) :
    IsMinimal hr (D.truncate n) univ hG a₀v (Function.update V n (fieldAverage S hr n hn U))
      (restrict univ U) :=
  hold.isMinimal_of_isCritical hRM (D.truncate n).containsLayerBlocks_univ
    (hset.nonneg.trans (le_max_left _ _)) (max_le hε₁ (hset.two_mul_max_mul_le hε₁))
    (hset.isRegularData_truncate_update hRM hn hε₁ hc hU)
    ((hset.isCritical_truncate_update hRM hn hε₁ hU).mono hα)

/-- **The base of a step** (Core, the remark after `def:step-setting`, `thm:background-field`): in
the setting of a step of the order `n` with `ε₁`, where `thm:minimiser` holds for the old sequence
`D.truncate n`, a minimal configuration `U` of the new sequence for the data `V` is a base of
upstream's background field of the old sequence, for the data `V_o` with `M^n(U)` on the layer `n`,
with upstream's numbers `a'_0, B'_3` and a constant `t ≥ (1 + 2 max(B₃, 0)) ε₁`, below the
thresholds `a^v_1` and `avgDomainConst` of the data, if `B'_3 ≥ 1` and `B'_3 t` is below
`a^v_0`, `a'_0` and the threshold `regAvgSmallConst` of the classes.  The data `V_o` are regular
with `max(ε₁, 2 max(B₃, 0) ε₁) ≤ t` (`isRegularData_truncate_update`), so they have one of
upstream's bases (`hex`), and `U` is critical in `𝔘(max(B₃, 0) ε₁)` for the old sequence
(`isCritical_truncate_update`, `MinimalOrbit.isBackgroundBase_of_isCritical`). -/
theorem IsStepSetting.isBackgroundBase_truncate
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hn : n ≤ S.k) (hold : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃)
    {U : GField G S.size} (hU : IsMinimal hr D univ hG a₀v V (restrict univ U)) {a₀' B₃' t : ℝ}
    (hex : RegularData (D.truncate n).toSeqDom
        (Data.toLayer (D.truncate n) (Function.update V n (fieldAverage S hr n hn U))) t →
      ∃ U' : Config N (SequenceAverages.N0 (D.truncate n).toSeqDom),
        IsBackgroundBase (D.truncate n).toSeqDom hG a₀' B₃' t
          (Data.toLayer (D.truncate n) (Function.update V n (fieldAverage S hr n hn U))) U')
    (ht : (1 + 2 * max B₃ 0) * ε₁ ≤ t) (hta : t ≤ a₁v) (htc : t ≤ avgDomainConst N r S.L)
    (hB₃' : 1 ≤ B₃') (hγa : B₃' * t ≤ a₀v) (hγa' : B₃' * t ≤ a₀')
    (hγc : B₃' * t ≤ regAvgSmallConst G r S.L) :
    IsBackgroundBase (D.truncate n).toSeqDom hG a₀' B₃' t
      (Data.toLayer (D.truncate n) (Function.update V n (fieldAverage S hr n hn U)))
      (U.toConfig.cast (D.truncate n).size_eq_N0) := by
  have hε0 := hset.nonneg
  set α := max B₃ 0 * ε₁
  have hε₁t : ε₁ ≤ t := by nlinarith [le_max_right B₃ 0]
  have h2α : 2 * α ≤ t := by nlinarith
  have hεo : max ε₁ (2 * α) ≤ t := max_le hε₁t h2α
  have ht0 : 0 ≤ t := hε0.trans hε₁t
  have htγ : t ≤ B₃' * t := le_mul_of_one_le_left ht0 hB₃'
  have hVo := hset.isRegularData_truncate_update hRM hn (hε₁t.trans hta) (by linarith) hU
  obtain ⟨U', hU'⟩ := hex (((isRegularData_univ_iff_of_le_avgDomainConst hr hRM
    (hεo.trans htc)).1 hVo).mono hεo)
  exact hold.isBackgroundBase_of_isCritical hRM (hε0.trans (le_max_left _ _)) (hεo.trans hta) hVo
    (hset.isCritical_truncate_update hRM hn (hε₁t.trans hta) hU) hU' (by linarith)
    (by positivity) hγa hγa' hγc

end OldSequence

/-- **`prop:action-fluctuation` for `N ≥ 1`** (`exists_isStepMoveField`): upstream's background
field `(φ, w)` (`RetainedVariational.exists_backgroundField`) of the old sequence `D.truncate n` at
the base `(V_o, U)` (`IsStepSetting.isBackgroundBase_truncate`), with the base constant `t`, is a
field of moves (`IsBackgroundFieldOn.isStepMoveField`).  The constant `t` is
`c / (C'_d B'_3)`, `c` the least of the thresholds, so that the class `𝔘(B'_3 C'_d t)` of the
background field is `𝔘(c)`. -/
theorem exists_isStepMoveField_of_neZero [NeZero N] [ConnectedSpace G.carrier] (hG : G.LieInput)
    {L : ℕ} (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∃ B₆ ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ),
      0 < a₀v → 0 < a₁v → ∃ a₈ > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ {U : GField G S.size}, IsMinimal hr D univ hG a₀v V (SupportField.restrict univ U) →
        ∃ 𝓗, D.IsStepMoveField hr hG a₀v a₁v n (Nat.le_of_succ_le hn) V U a₈ B₆ δ 𝓗 := by
  obtain ⟨Mc₀, aV0', aV1', B₃', Cd, Cd', _, B₆, _, δ₂, _, haV0', haV1', hB₃', hCd, hCd', -, hB₆,
      -, hδ₂, -, -, hbg⟩ := exists_backgroundField hG G.isClosed_mats G.isConnected_carrier L
    (βd := 1 / 2) (δMax := 1) (by norm_num) (by norm_num) one_pos
  refine ⟨max Mc₀ L, B₆, hB₆, δ₂, hδ₂, fun {r} hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  have hL0 : 0 < L := by omega
  have hCd'1 : 1 ≤ Cd' := by linarith
  -- the number `c` below all the thresholds, the base constant `t` and the bound `ε₀ = t / K`
  set c := min (min a₀v a₁v)
    (min (regAvgSmallConst G r L) (min (avgDomainConst N r L) (min aV0' aV1'))) with hc
  have hc0 : 0 < c := lt_min (lt_min ha₀ ha₁) (lt_min (regAvgSmallConst_pos G hr.pos hL0)
    (lt_min (avgDomainConst_pos hr.pos hL0) (lt_min haV0' haV1')))
  have hca₀ : c ≤ a₀v := (min_le_left _ _).trans (min_le_left _ _)
  have hca₁ : c ≤ a₁v := (min_le_left _ _).trans (min_le_right _ _)
  have hcreg : c ≤ regAvgSmallConst G r L := (min_le_right _ _).trans (min_le_left _ _)
  have hcavg : c ≤ avgDomainConst N r L :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcaV : c ≤ min aV0' aV1' :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcaV1 : c ≤ aV1' := hcaV.trans (min_le_right _ _)
  set t := c / (Cd' * B₃') with ht
  have ht0 : 0 < t := div_pos hc0 (by nlinarith)
  have hγ' : B₃' * (Cd' * t) = c := by
    rw [ht]
    field_simp
  have hCdt : Cd' * t ≤ c := hγ' ▸ le_mul_of_one_le_left (by positivity) hB₃'
  have htc : t ≤ c := (le_mul_of_one_le_left ht0.le hCd'1).trans hCdt
  have hγt : B₃' * t ≤ c := hγ' ▸ mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left ht0.le hCd'1) (by linarith)
  set K := 1 + 2 * max B₃ 0 with hK
  have hK1 : 1 ≤ K := by have := le_max_right B₃ 0; linarith
  refine ⟨Cd * t, by positivity, t / K, div_pos ht0 (by linarith),
    fun {S} hSL {e he R} _ {D n} hn {V ε₁} hset hold hε₁ {U} hU ↦ ?_⟩
  rw [← hSL] at hcreg hcavg
  have hn' : n ≤ S.k := by omega
  have hRM := hset.two_mul_L_le (hSL ▸ le_max_right _ _)
  obtain ⟨hex, hmain⟩ := hbg (D.truncate n).toSeqDom hSL
    ((le_max_left _ _).trans hset.blockSize_le) hset.twentySeven_le_R
  have hbase := hset.isBackgroundBase_truncate hRM hn' hold hU
    (fun h ↦ hex _ t (Data.toLayer_mem _ _) ht0.le (htc.trans hcaV1) h)
    (by rwa [le_div_iff₀ (by linarith), mul_comm] at hε₁) (htc.trans hca₁) (htc.trans hcavg) hB₃'
    (hγt.trans hca₀) (hγt.trans (hcaV.trans (min_le_left _ _))) (hγt.trans hcreg)
  obtain ⟨-, φ, w, hφ, -⟩ := hmain (hCdt.trans hcaV1) hbase
  exact ⟨_, hφ.isStepMoveField hRM hn' hold hB₆ (by positivity)
    (hCdt.trans hca₁) (hCdt.trans hcavg) (by positivity) (hγ'.le.trans hca₀)
    (hγ'.le.trans hcreg)⟩

/-- **`prop:action-fluctuation` at `N = 0`**: the group of the `0 × 0` matrices is trivial, and the
zero field of moves has the properties of `IsStepMoveField` for all numbers `a^v_0, a^v_1 ≥ 0`
and `B₆ ≥ 0`. -/
private theorem isStepMoveField_zero_of_eq_zero (hN : N = 0) (ha₀ : 0 ≤ a₀v) (ha₁ : 0 ≤ a₁v) {n : ℕ}
    (hn : n ≤ S.k) (V : Data G S) (U : GField G S.size) (a₈ δ : ℝ) {B₆ : ℝ} (hB₆ : 0 ≤ B₆) :
    D.IsStepMoveField hr hG a₀v a₁v n hn V U a₈ B₆ δ 0 := by
  subst hN
  have hdev : ∀ {m : ℕ} [NeZero m] (W : GField G m) p, (plaqDev W p : ℝ) = 0 := fun W p ↦ by
    rw [Subsingleton.elim W 1, plaqDev_one, NNReal.coe_zero]
  refine ⟨analyticOnNhd_const, rfl, fun B _ μ ν x ↦ ?_, fun B _ j _ p _ _ ↦ (hdev _ p).trans_le ha₁,
    fun B _ ↦ ⟨fun _ _ ↦ G.zero_mem_lie, fun _ ↦ 1,
      ⟨⟨fun j _ p _ ↦ (hdev _ p).trans_le (by positivity), fun j _ b _ _ ↦
        (norm_of_subsingleton _).trans_le (div_nonneg ha₀ (pow_nonneg (S.spacing_pos _).le _))⟩,
      fun _ _ _ _ _ _ ↦ Subsingleton.elim _ _⟩, fun X _ ↦ (congrArg _ (Subsingleton.elim _ X)).le⟩⟩
  rw [norm_of_subsingleton, norm_of_subsingleton, mul_zero, mul_zero, add_zero]
  positivity

/-- **The action in the fluctuation** (Core, `prop:action-fluctuation`, with
`thm:background-field`(ii) and (iv)): for a connected group and `L ≥ 28` there are a block size
`M_c` and numbers `B₆ ≥ 0` and `δ > 0`, depending on `L` and `G` only, such that for the logarithm
radius `r_G` and the numbers `a^v_0, a^v_1 > 0` and `B₃` of `thm:minimiser` there are a radius
`a₈ > 0` of the moves and a bound `ε₀ > 0` on `ε₁` with the following property.  In the setting
of a step of the order `n` (`DomainSeq.IsStepSetting`) with `ε₁ ≤ ε₀`, in which `thm:minimiser`
holds for the old sequence, for every minimal configuration `U` of the new sequence for the data
`V` (for instance `U_{n+1}`, `IsStepSetting.isMinimal_stepBackgroundField`), there is a field `𝓗`
of the moves `B'` of the field `M^n(U)` of the layer `n` with the properties of `IsStepMoveField`
on the polydisc `‖B'‖_∞ < a₈`: at real `B'`, the minimal configuration of the old sequence for
the data with the field `e^{iB'}M^n(U)` on the layer `n` is `(e^{ia₀𝓗(B')}U)^w`, and so
`A(U_n(e^{iB'}V^{(n)})) = A(e^{ia₀𝓗(B')}U)` (`IsStepMoveField.action_orderBackground_eq`).

The Core's proof: `U` is a minimal and critical configuration of the old sequence for the data
`V_o` with `M^n(U)` on the layer `n`, in `𝔘(B₃ε₁)` (the remark after `def:step-setting`); the moved
data are regular with `2B₃ε₁ + 8√N a₈ ≤ a^v_1`; `lem:nearby-critical` at the base `U`, with the
constraint field `𝔟`, `‖𝔟‖_{∞,(-1)} = ‖B'‖_∞ ≤ a₈`, gives the critical configuration
`(e^{ia₀𝓗(𝔟)}U)^{u_*}` of the moved data in `𝔘(a^v_0)`, which by `thm:minimiser`(ii) lies in the
orbit of the minimal one.  The holomorphy and the bounds are those of `thm:background-field`(ii),
(iv) at the base `U` of the old sequence, with the regularity constant `ε₁` raised to `a₈/C_d`.

The statement takes every move of the layer `n`, not only those carried by `𝖻(𝒪)`; the old
sequence does not read the bonds without an end in `Ω_n`.  It assumes `a^v_0 > 0`, as the numbers
of `thm:minimiser` are (`MinimiserConstants.a₀v_pos`): at `a^v_0 ≤ 0` the sets `𝔘(a^v_0)` of the
minimal configurations carry no information. -/
theorem exists_isStepMoveField [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∃ B₆ ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ),
      0 < a₀v → 0 < a₁v → ∃ a₈ > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ {U : GField G S.size}, IsMinimal hr D univ hG a₀v V (SupportField.restrict univ U) →
        ∃ 𝓗, D.IsStepMoveField hr hG a₀v a₁v n (Nat.le_of_succ_le hn) V U a₈ B₆ δ 𝓗 := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exact ⟨0, 1, zero_le_one, 1, one_pos, fun {_} _ _ _ _ ha₀ ha₁ ↦ ⟨1, one_pos, 1, one_pos,
      fun {_} _ {_ _ _} _ {_ _} hn {V _} _ _ _ {U} _ ↦
        ⟨0, isStepMoveField_zero_of_eq_zero hN ha₀.le ha₁.le _ V U 1 1 zero_le_one⟩⟩⟩
  · have : NeZero N := ⟨hN.ne'⟩
    exact exists_isStepMoveField_of_neZero hG hL

end DomainSeq

end CoreLean.WilsonLoop
