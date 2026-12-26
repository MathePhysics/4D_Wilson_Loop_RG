module

public import CoreLean.WilsonLoop.Core.FreeMinimiserContinuity
public import CoreLean.WilsonLoop.Core.HistoryFactor
public import CoreLean.WilsonLoop.Core.StepTopLayer

/-!
# The factor of a history is continuous in the data where they are regular

The factor `F` of a history (Core `thm:step-density`; [WL] `eq:history-factor`) multiplies the
integrand of a term by `exp(c A(φ_n, U_n))`, with the background `U_n`, the minimiser of the data
of the term on `W⁺` (`def:density`(i), `thm:minimiser`).  The minimiser is unique up to the gauge
transformations of `𝒢_𝐁`, and the action does not see them (`lem:action`(ii)), so the factor is a
continuous function of the data where they are regular (`continuousOn_comp_axialMinimiser`, from
`thm:minimiser`(ii); the Core uses this in the proof of `lem:step-term`: "continuous functions of
the data where they are defined").  This file proves it for a family of fields of a term along
which the data move continuously, and so carries the continuity of the factor to the new terms of a
step (`CoreTerm.continuousAt_historyFactor_newStepTerm_univ_of_mem_regularSet`).

## Main statements

* `DomainSeq.MinimiserHyp.continuousOn_comp_extend_axialMinimiser`: a continuous gauge invariant
  function of the minimiser of regular data, continued off `W` by a fixed field, is continuous in
  the data.
* `HistoryTests.MinimiserSetting.minimiserHyp_supportPlus`: the hypotheses of `thm:minimiser` hold
  on `W⁺` for the sequence of every label.
* `CoreTerm.continuousOn_historyFactor_comp`: along a family of fields of a term with an axial
  background whose data move continuously and keep their datum of the order `0`, the factor of a
  history is continuous where the data are regular.

## References

* Core `thm:step-density`, `thm:minimiser`(ii), `lem:action`(ii), `def:density`(i), the proof of
  `lem:step-term`; [WL] `eq:history-factor`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### Gauge invariant functions of the continued minimiser -/

section Minimiser

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {W : Finset (Site S.size)} {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ}

/-- **The gauge invariant functions of the continued minimiser are continuous in the data** (Core,
`thm:minimiser`(ii); the proof of `lem:step-term`): under the hypotheses of `thm:minimiser` on `W`,
for data `d x` which depend continuously on `x` at the orders `i ≤ j`, `Ω_{j+1} = ∅`, every
continuous function `φ` of the gauge fields of the torus which the gauge transformations do not
change, taken at the minimiser of the data continued off `W` by a fixed field `B`, is continuous on
the set of the `x` at which the data are regular with the constant `a^v_1`: a transformation of
`𝒢_𝐁` acts on the continuation as on the field (`ContainsΩOneBonds.extend_gauge`), so that
`continuousOn_comp_axialMinimiser` applies. -/
theorem DomainSeq.MinimiserHyp.continuousOn_comp_extend_axialMinimiser {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (H : D.MinimiserHyp hr W hG a₀v a₁v B₃)
    {d : X → Data G S} {j : ℕ} (hΩ : D.Ω (j + 1) = ∅) (hd : ∀ i ≤ j, Continuous fun x ↦ d x i)
    {φ : GField G S.size → Y} (hφ : Continuous φ)
    (hinv : ∀ (u : Site S.size → G.carrier) U, φ (U.gauge u) = φ U) (B : GField G S.size) :
    ContinuousOn (fun x ↦ φ ((axialMinimiser hr D W hG 𝔱 a₀v a₁v (d x)).extend B))
      {x | IsRegularData hr D W (d x) a₁v} :=
  continuousOn_comp_axialMinimiser H hΩ hd (hφ.comp (SupportField.continuous_extend B))
    fun u hu U ↦ by
      simp only [Function.comp_apply, H.containsΩOneBonds.extend_gauge hu, hinv]

end Minimiser

/-! ### The hypotheses of `thm:minimiser` on `W⁺` -/

namespace HistoryTests.MinimiserSetting

variable {C : CubeSystem} {H : HistoryTests C G} {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc)

include hS in
/-- **The hypotheses of `thm:minimiser` hold on `W⁺` for the sequence of every label** (Core,
`def:density`(i), `thm:minimiser`, `thm:support`): `W⁺` is a support of the sequence
(`exists_support_toDomainSeq_eq_supportPlus`), on which `minimiserHyp` applies. -/
theorem minimiserHyp_supportPlus {n : ℕ} (ℓ : Label C n) :
    ℓ.toDomainSeq.MinimiserHyp H.cubeTest.hr ℓ.supportPlus H.cubeTest.hG H.cubeTest.a₀v
      H.cubeTest.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := hS.exists_support_toDomainSeq_eq_supportPlus ℓ
  exact hW ▸ hS.minimiserHyp hS.eMc_le_eM _ W

end HistoryTests.MinimiserSetting

/-! ### The factor of a history along a family of fields -/

namespace CoreTerm

variable {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {eMc : ℕ}

/-- **The factor of a history is continuous in the data where they are regular** (Core,
`thm:step-density`, `thm:minimiser`(ii), `lem:action`(ii); the proof of `lem:step-term`): for a term
of an order `n ≥ 1` whose background is the axial one for the rule `𝔱` of the tests
(`HasAxialBackground`), in the setting of `thm:minimiser`, and a family `g` of its fields along
which the data move continuously and keep their datum `B` of the order `0`, the factor
`exp(a A(φ_n, U_n))` at `g x` is continuous on the set of the `x` at which the data are regular on
`W⁺` with the constant `a^v_1`: the background is the minimiser of the data
(`HasAxialBackground.background_eq_axialMinimiser`), continued off `W⁺` by `B`, and the action is
gauge invariant (`weightedAction_gauge`). -/
theorem continuousOn_historyFactor_comp (hb : t.HasAxialBackground c c.historyTests.𝔱)
    (hS : c.historyTests.MinimiserSetting K hr hG eMc) (hn : 1 ≤ n) {X : Type*}
    [TopologicalSpace X] {g : X → t.Field} (hd : ∀ i ≤ n, Continuous fun x ↦ t.data (g x) i)
    {B : GField G C.size} (hB : ∀ x, (t.data (g x)).background = B) (a : ℝ) :
    ContinuousOn (fun x ↦ t.historyFactor a (g x))
      {x | IsRegularData c.hr t.label.toDomainSeq t.label.supportPlus (t.data (g x)) c.a₁v} := by
  have hU := hS.minimiserHyp_supportPlus t.label
  have hback (x : X) : t.historyFactor a (g x) =
      Complex.exp (a * weightedAction (t.action.cutoff n)
        ((axialMinimiser c.hr t.label.toDomainSeq t.label.supportPlus c.hG c.historyTests.𝔱 c.a₀v
          c.a₁v (t.data (g x))).extend B).toConfig) := by
    rw [historyFactor, backgroundConfig_eq, backgroundField_eq,
      hb.background_eq_axialMinimiser hU.containsLayerBlocks hU.minimalOrbit hn, hB]
  simp only [hback]
  exact hU.continuousOn_comp_extend_axialMinimiser (t.label.Ω_of_lt _ n.lt_succ_self) hd
    (Complex.continuous_exp.comp (continuous_const.mul
      ((continuous_weightedAction _).comp GField.continuous_toConfig)))
    (fun u U ↦ congrArg (fun z ↦ Complex.exp (a * z)) (weightedAction_gauge _ _ _)) B

end CoreTerm

end WilsonLoop

end CoreLean
