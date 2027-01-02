module

public import CoreLean.WilsonLoop.Proof.StoppingRuns
import CoreLean.WilsonLoop.Core.GridTestsSymm
import CoreLean.WilsonLoop.Core.LabelNoLargeFieldsAt

/-!
# Cutoffs and couplings for the action at the stopping order

The proof of Supplement `prop:two-run-stopping` cancels the action counterterms above
a common order against the position-dependent coupling. The remaining coefficient is
`-g_l⁻²` at order `l` in run A and uses order `l + 1` in run B. This file supplies the
data for that cancellation in each run.

## Main statements

* `Label.innerΛ_eq_univ_of_Z_eq_empty` gives the full torus as the inner region
  at every order through `l` if there are no large fields at `l`.
* `Label.AreCutoffs.eq_one_of_Z_eq_empty` gives unit cutoffs through any order `l`
  with no large fields, allowing large fields at later orders.
* `CoreTerm.IsDensityTerm.cutoff_eq_one_of_Z_eq_empty` applies this cutoff identity
  to any term satisfying Core `def:density`.
* `IsHistoryCoreRun.inv_coupling_sq_eq` identifies the inverse squares of the couplings of every
  density of a Core run with the history.
* `IsHistoryCoreRun.couplingDefect_eq_historyCoeff` identifies the defects of every density of a
  Core run with the exponents of the history factors, and
  `IsHistoryCoreRun.couplingDefect_eq_zero` gives their vanishing along a flow.
* `ZeroCouplingSetting.WLConstruction.IsCoreRun.stopped_action_data` gives the vanishing coupling
  defects, the running inverse squares and the cutoffs of each term of the density of the Core run
  at any order up to the stopping step.

## Implementation notes

The history factor is indexed by the step from `j` to `j + 1`. Thus at order `n` the
defect vanishes for `j < n`, while the coupling identity includes `j = n`. At `n = K - j_q`
the data come from the Core run of `HasDensities.forallStoppingRuns_exists_isCoreRun`. In a Core
run the coefficients of scale `j + 1` are prescribed in the density of order `j + 1`. The density
of order `n` has the same ones by `IsHistoryCoreRun.density_couplings_eqUpTo` (Core
`thm:step-density`(ii)), which rests on the clause `couplings_eqUpTo` assumed in
`IsHistoryCoreRun`.

For a young pair, `ComponentHistory.IsYoung.Z_eq_empty` applies before the birth
threshold, shifted by one in run B by `PreservesHistory.isYoung_succ_iff`.

## References

* Supplement `prop:two-run-stopping`, `eq:stopped-density`.
* [WL] `eq:beta-definition`, `eq:history-factor`, `eq:young-old`.
* Core `def:density`(i), `eq:coupling-defect`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

/-- In Supplement `prop:two-run-stopping`, if there are no large fields at order `l`,
the inner region of Core `def:density`(i) is the full torus at every order `j ≤ l`. -/
theorem Label.innerΛ_eq_univ_of_Z_eq_empty {C : CubeSystem} {n l j : ℕ}
    {ℓ : Label C n} {hj : j ≤ C.k} (hZ : ℓ.Z l = ∅) (hjl : j ≤ l) :
    ℓ.innerΛ j hj = univ := by
  rw [Label.innerΛ, Label.Λ_eq_univ_of_Z_eq_empty hZ hjl, CubeGrid.shrinkSites,
    inner_univ, Cubes.shrink_univ, CubeGrid.unionSites_univ]

/-- In Supplement `prop:two-run-stopping`, the absence of large fields at order `l`
makes every cutoff of orders `1, …, l` identically one by Core `def:density`(i).
No condition on the large-field regions after `l` is needed. -/
theorem Label.AreCutoffs.eq_one_of_Z_eq_empty {C : CubeSystem} {n l : ℕ}
    {ℓ : Label C n} {φ : ℕ → Site C.size → ℝ} (hφ : ℓ.AreCutoffs φ)
    (hl : l ≤ n) (hZ : ℓ.Z l = ∅) :
    ∀ j ∈ range l, φ (j + 1) = 1 := by
  intro j hj
  have hjl : j + 1 ≤ l := mem_range.mp hj
  have hjn := hjl.trans hl
  funext x
  apply (hφ (j + 1) (hjn.trans ℓ.ord_le) (Nat.succ_pos j) hjn).eq_one
  rw [Label.innerΛ_eq_univ_of_Z_eq_empty hZ hjl]
  exact mem_univ x

/-- In Supplement `prop:two-run-stopping`, a term of Core `def:density`(i) with no
large fields at order `l` has unit cutoffs at all positive orders through `l`. -/
theorem CoreTerm.IsDensityTerm.cutoff_eq_one_of_Z_eq_empty
    {N n : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {C : CubeSystem} {t : CoreTerm C G n} {c : DensityConstants C G}
    {D : DensityCouplings N C} {Sp : DensitySpaces N C} (ht : t.IsDensityTerm c D Sp)
    {l : ℕ} (hl : l ≤ n) (hZ : t.label.Z l = ∅) :
    ∀ j ∈ range l, t.action.cutoff (j + 1) = 1 :=
  ht.cutoff.eq_one_of_Z_eq_empty hl hZ

namespace ParameterConstants.TubeSetting.IsHistoryCoreRun

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
  {K : DensityConstructionConstants} {F : CoreRunNumbers G L} {β₁ βc : ℕ → (ℕ → ℝ) → ℝ}
  {x : ℕ → ℝ} {R : S.HistoryRun G}

/-- The inverse squares of the couplings of every density of a Core run are the entries of the
history ([WL] `def:construction`), including the last order in Supplement `eq:stopped-density`. -/
theorem inv_coupling_sq_eq (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k) :
    ∀ j ≤ n, ((R.density n hn).density.couplings.coupling j ^ 2)⁻¹ = x j := by
  intro j hj
  rw [h.isWL.coupling_eq n hn j (hj.trans hn), ← zpow_neg_two_eq_inv_sq]
  exact S.parameterSystem_coupling_zpow x (hx.pos (hj.trans hn)).le

/-- The defect of Core `eq:coupling-defect` at the step from `j` to `j + 1`, in every density of
order `n > j` of a Core run, is the exponent of [WL] `eq:history-factor`. -/
theorem couplingDefect_eq_historyCoeff (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k) {j : ℕ} (hj : j < n) :
    (R.density n hn).density.couplings.couplingDefect j = historyCoeff (β₁ + βc) x j := by
  have hjk := hj.trans_le hn
  obtain ⟨hβ, hβc⟩ := h.density_β_succ hjk
  rw [(h.density_couplings_eqUpTo hj hn).couplingDefect_eq, DensityCouplings.couplingDefect,
    zpow_neg_two_eq_inv_sq, zpow_neg_two_eq_inv_sq, h.inv_coupling_sq_eq hx hjk j j.le_succ,
    h.inv_coupling_sq_eq hx hjk (j + 1) le_rfl, hβ, hβc, historyCoeff, Pi.add_apply, Pi.add_apply]
  ring

/-- If the history is a flow of the coefficients through order `n` ([WL] `def:construction`), the
defects of Core `eq:coupling-defect` vanish in the density of order `n` of a Core run. -/
theorem couplingDefect_eq_zero (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    (hflow : ∀ j < n, historyCoeff (β₁ + βc) x j = 0) :
    ∀ j < n, (R.density n hn).density.couplings.couplingDefect j = 0 :=
  fun j hj ↦ (h.couplingDefect_eq_historyCoeff hx hn hj).trans (hflow j hj)

end ParameterConstants.TubeSetting.IsHistoryCoreRun

namespace ZeroCouplingSetting.WLConstruction

variable
  {N L : ℕ} [NeZero N] [NeZero L] {G : GaugeGroup N} [CompactSpace G.carrier]
  {P : ZeroCouplingSetting G L} {T : TermConstants} {w : P.WLConstruction T}
  {g : ℝ} {hg : 0 < g} {hle : g ≤ w.rg.constants.γ₀} {mT q K n : ℕ}
  {hk : n + w.rg.stoppingIndex g q ≤ K} {K₀ : DensityConstructionConstants}

/-- The data for the action cancellation in Supplement `eq:stopped-density` in the density of order
`n ≤ K - j_q` of a Core run along the running couplings ([WL] `thm:densities`(ii)). The defects
vanish, the inverse squares agree with the flow through `n`, and in each term the cutoffs are one
through any order with empty large-field region. -/
theorem IsCoreRun.stopped_action_data {F : CoreRunNumbers G L}
    {R : (w.levelTubeSetting hg hle K q mT n hk).HistoryRun G}
    (h : w.IsCoreRun K₀ F (w.levelTubeSetting hg hle K q mT n hk) (w.rg.invSq K g) R) :
    (∀ j < n, (R.density n le_rfl).density.couplings.couplingDefect j = 0) ∧
    (∀ j ≤ n, ((R.density n le_rfl).density.couplings.coupling j ^ 2)⁻¹ = w.rg.invSq K g j) ∧
    ∀ i : (R.density n le_rfl).density.Index, ∀ l ≤ n,
      ((R.density n le_rfl).density.term i).label.Z l = ∅ →
        ∀ j ∈ range l, ((R.density n le_rfl).density.term i).action.cutoff (j + 1) = 1 := by
  have hx := isHistory_levelTubeSetting (hg := hg) (hle := hle) (mT := mT) hk
  refine ⟨h.couplingDefect_eq_zero hx le_rfl fun j hj ↦ ?_, h.inv_coupling_sq_eq hx le_rfl,
    fun i _ hl ↦ ((h.isDensity n le_rfl).term i).cutoff_eq_one_of_Z_eq_empty hl⟩
  exact historyCoeff_flowCoeff_eq_zero (w := w) (hg := hg) (hle := hle)
    (hj.trans_le ((Nat.le_add_right n _).trans hk))

end ZeroCouplingSetting.WLConstruction

end CoreLean.WilsonLoop
