module

public import CoreLean.WilsonLoop.Core.ComponentGaugeAction
public import CoreLean.WilsonLoop.Core.DataBondsLocality
public import CoreLean.WilsonLoop.Core.DensityAxialBackground
public import CoreLean.WilsonLoop.Core.HistoryFactor
public import CoreLean.WilsonLoop.Core.LabelGaugeGroup
public import CoreLean.WilsonLoop.Core.StepBackgroundCovariance
public import CoreLean.WilsonLoop.Core.StepSupport
public import CoreLean.WilsonLoop.Core.MinimiserSupport
public import CoreLean.WilsonLoop.Core.WeightedActionCongr

/-!
# The factor of a history is invariant — `eq:history-factor`, `thm:step-density`

The operation `F_{n+1}` of Core `thm:step-density` (`Continuum Limit Drafts/BALABAN_CORE.tex`) and
of [WL] `eq:history-factor` multiplies the integrand of a new term by `exp(c A(φ_{n+1}, U_{n+1}))`
(`CoreTerm.historyFactor`).  This file shows that the factor is invariant under the gauge
transformations of the label, at **every** field of the term, so that the invariance of the
integrand of a term passes to the term with the factor, whether it is known at every field or at
almost every one.

Where the data are regular on `W⁺`, the background is covariant (Core `lem:problem-covariance` with
`thm:minimiser`(ii)) and the action is gauge invariant (`lem:action`(ii)).  Where they are not, the
transformed data are not regular either, both backgrounds are the junk value `1` on `W⁺`, and the
plaquettes on which `φ_n` does not vanish, based in `Λ_n ⊆ Ω₁`, have their bonds in `W⁺`: so the two
actions agree there too, and no history set is needed.

## Main statements

* `Label.isAxialGauge_gauge`: the group of a separated label preserves the axial gauge of its
  sequence of domains.
* `CoreTerm.HasAxialBackground.historyFactor_eq_exp_stepBackgroundField`: for an axial background,
  the factor of a history is the exponential of the action at the background of the data on `W⁺`.
* `CoreTerm.isInvariant_historyFactor`: the factor of a history is invariant, for a term of an order
  `n ≥ 1` with an axial background whose function `φ_n` vanishes off `Λ_n`.

## References

* Core `thm:step-density`, `lem:step-term`, `lem:problem-covariance`, `thm:minimiser`(ii),
  `lem:action`(ii), `def:density`(i); [WL] `eq:history-factor`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks

variable {N : ℕ}

variable {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

namespace Label

/-- **The group of a separated label preserves the axial gauge of its sequence of domains** (Core,
the proof of `lem:step-term`: `ũ` "is constant on the blocks of the points of the determining
set"). -/
theorem isAxialGauge_gauge {ℓ : Label C n} {w : Site C.size → G.carrier} (h : ℓ.Separated)
    (hw : w ∈ ℓ.gaugeGroup G)
    {𝔱 : TransportRule G C.toScales} {r : ℝ} {hr : G.IsLogRadius r} {F : GField G C.size}
    (hF : ℓ.toDomainSeq.IsAxialGauge 𝔱 hr F) : ℓ.toDomainSeq.IsAxialGauge 𝔱 hr (F.gauge w) := by
  have key (x : Site C.size) (i : ℕ) (hi : i ≤ C.k) (hx : i ≤ ℓ.toDomainSeq.toDomSeq.sc x) :
      w ((C.cells i hi).centre ((C.cells i hi).cubeOf x)) = w x := by
    rcases i with _ | i
    · rw [C.centre_cubeOf_cells_of_eq_zero hi rfl]
    · have hxΩ : x ∈ ℓ.Ω (i + 1) := (ℓ.toDomainSeq.toDomSeq.mem_iff x (i + 1)).2 hx
      have hin : i < n := by
        by_contra! hlt
        rw [ℓ.Ω_of_lt _ (by omega)] at hxΩ
        exact notMem_empty _ hxΩ
      exact gaugeGroup_apply_centre_of_Ω h hw hin hxΩ
  exact hF.gauge fun x i hi ↦ (key x _ _ hi).trans (key x _ _ hi.le).symm

end Label

namespace CoreTerm

variable [NeZero N] {t : CoreTerm C G n} {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales}
  {f : t.ComponentForm} {a : f.GaugeAction}

/-- **The factor of a history in terms of the data** (Core, `thm:step-density`, `def:density`(i);
[WL] `eq:history-factor`): for a term of an order `n ≥ 1` whose background is the axial one for a
rule `𝔱` (`HasAxialBackground`), if `W⁺` contains the blocks of the bonds of the layers it reads and
the minimal orbit theorem holds on `W⁺` (`thm:minimiser`, `thm:support`), the factor
`exp(s A(φ_n, U_n))` is the exponential of the action at the background of the data on `W⁺`
(`HasAxialBackground.background_eq_axialMinimiser`). -/
theorem HasAxialBackground.historyFactor_eq_exp_stepBackgroundField
    (hb : t.HasAxialBackground c 𝔱)
    (hWL : t.label.toDomainSeq.ContainsLayerBlocks t.label.supportPlus) {B₃ : ℝ}
    (H : MinimalOrbit c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.a₀v c.a₁v B₃)
    (hn : 1 ≤ n) (s : ℝ) (x : t.Field) :
    t.historyFactor s x = Complex.exp (s * weightedAction (t.action.cutoff n)
      (stepBackgroundField c.hr t.label.toDomainSeq t.label.supportPlus c.hG 𝔱 c.a₀v c.a₁v
        (t.data x)).toConfig) := by
  rw [historyFactor, backgroundConfig_eq, CoreTerm.backgroundField_eq,
    hb.background_eq_axialMinimiser hWL H hn]
  rfl

/-- **The factor of a history is invariant under the gauge transformations of the label**, at every
field (Core, `thm:step-density`; [WL] `eq:history-factor`; `lem:problem-covariance`,
`thm:minimiser`(ii), `lem:action`(ii)): for a term of an order `n ≥ 1` with a separated label, whose
state transforms with its fields, whose background is the axial one and whose function `φ_n`
vanishes off `Λ_n`, in the setting of `thm:minimiser`.  Where the data are not regular on `W⁺` the
background is a junk value which the action does not see (the module docstring). -/
theorem isInvariant_historyFactor (h : a.StateCovariant) (hb : t.HasAxialBackground c 𝔱)
    (hn : 1 ≤ n) (hℓ : t.label.Separated)
    (hS : c.historyTests.MinimiserSetting c.minimiser c.hr c.hG c.eMc)
    (hφ : ∀ x ∉ t.label.Λ n, t.action.cutoff n x = 0) (s : ℝ) :
    a.IsInvariant (t.historyFactor s) := fun w x ↦ by
  have hU := hS.minimiserHyp_supportPlus t.label
  rw [hb.historyFactor_eq_exp_stepBackgroundField hU.containsLayerBlocks hU.minimalOrbit hn,
    hb.historyFactor_eq_exp_stepBackgroundField hU.containsLayerBlocks hU.minimalOrbit hn]
  -- the background as a function of the data
  set U := stepBackgroundField c.hr t.label.toDomainSeq t.label.supportPlus c.hG 𝔱 c.a₀v c.a₁v
  have hΩ : t.label.toDomainSeq.Ω (n + 1) = ∅ := t.label.Ω_of_lt _ n.lt_succ_self
  have hdata : U (t.data (a.fieldAct w x)) = U ((t.data x).gauge w.1) :=
    DomainSeq.stepBackgroundField_congr_of_eqOn_dataBonds hΩ (h.data_fieldAct w x)
      hU.containsΩOneBonds
  have key : weightedAction (t.action.cutoff n) (U ((t.data x).gauge w.1)).toConfig =
      weightedAction (t.action.cutoff n) (U (t.data x)).toConfig := by
    by_cases hreg : IsRegularData c.hr t.label.toDomainSeq t.label.supportPlus (t.data x) c.a₁v
    · rw [show U ((t.data x).gauge w.1) = (U (t.data x)).gauge w.1 from
        DomainSeq.stepBackgroundField_gauge hU.two_mul_L_le hU.containsLayerBlocks
          hU.containsΩOneBonds hU.minimalOrbit hU.a₁v_nonneg hreg w.1
          fun _ ↦ Label.isAxialGauge_gauge hℓ w.2]
      exact weightedAction_gauge _ _ _
    · have hreg' := (isRegularData_gauge_iff c.hr t.label.toDomainSeq t.label.supportPlus
        (t.data x) w.1 c.a₁v).not.2 hreg
      refine weightedAction_congr_of_plaq fun z hz μ ν hμν ↦ ?_
      have hzΩ : z ∈ t.label.Ω 1 :=
        t.label.Λ_subset_Ω_one hn (by_contra fun hzΛ ↦ hz (hφ z hzΛ))
      have hW (y : Site C.size) (hy : dinf y z ≤ 2) : y ∈ t.label.supportPlus :=
        hU.hasCollar y z hzΩ (hy.trans (by have := C.L_pos; omega))
      have h1 (y : Site C.size) (κ : Fin 4) : dinf (y + unit _ κ) y ≤ 1 := dinf_add_unit y κ
      have hp : (z, μ, ν) ∈ plaquettesIn t.label.supportPlus := by
        refine mem_plaquettesIn.2 ⟨hμν, plaqCorners_subset_iff.2 ⟨hW _ (by simp), hW _ ?_, hW _ ?_,
          hW _ ?_⟩⟩
        · exact (h1 z μ).trans one_le_two
        · exact (h1 z ν).trans one_le_two
        · exact (dinf_triangle _ _ _).trans (add_le_add (h1 _ ν) (h1 z μ))
      change plaq (SupportField.extend _ _).toConfig μ ν z =
        plaq (SupportField.extend _ _).toConfig μ ν z
      rw [axialMinimiser_of_not_isRegularData hreg, axialMinimiser_of_not_isRegularData hreg']
      exact SupportField.plaq_extend_congr _ _ _ hp
  rw [hdata, key]

end CoreTerm

end WilsonLoop

end CoreLean
