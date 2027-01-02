module

public import CoreLean.WilsonLoop.Proof.SummedEndpointTermBound
public import CoreLean.WilsonLoop.Proof.SummedTermBounds
public import CoreLean.WilsonLoop.Proof.TwoRunHistoryEstimates
import CoreLean.WilsonLoop.Proof.CanonicalLoops

/-!
# History numerators at the stopping step

## Main statements

* `ZeroCouplingSetting.WLConstruction.hasHistoryNumeratorBounds_of_holdsAtStopping` bounds
  the numerator of each history by its mass times the exponential in [WL] `eq:term-bound`.
* `exists_eventually_hasHistoryNumeratorBounds_of_hasDensities` chooses the coefficient
  `C_w = C_fam + 1` before the coupling bounds for the construction.

## Implementation notes

An operation sums over families (Supplement `S-prop:ensemble-operation`(ii)). We keep the
summed endpoint family until the estimate has been integrated for each label and history.
Passing first to the sum over a label would lose the separation by history needed to remove
old components in [WL] `sec:cauchy-proof`. The estimate is uniform in the data supplied for
the trivial term, so we can change the observable and its normalisation before choosing them.

## References

[WL] `cor:dressed-every-step`, `lem:cross-total`, `eq:attached-weight`, `lem:term-bound`,
`eq:attached-condition`, `lem:old-component`, `app:constants`.
Supplement `S-prop:ensemble-operation`(ii), `S-def:matched-terms`(iii).
-/

@[expose] public section

open scoped ENNReal

namespace CoreLean.WilsonLoop

/-- Transport the integrated bound of [WL] `eq:term-bound` for all stopping data.
The type of these data depends on both the observable and the normalisation. -/
private theorem numeratorBoundWith_historyStoppingTerms_of_eq
    {N L : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier]
    {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
    {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ}
    {W W' : GField G (S.cubeSystem.cellNum 0) → ℂ} {hW : Measurable W} {hW' : Measurable W'}
    {n : ℕ} {hn : n ≤ S.k} {κ κ' : ℂ} {B Cw : ℝ}
    {hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ∞}
    {hb : ∃ b, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ b}
    {hb' : ∃ b, ∀ i y, ‖S.carriedLoop 𝔇 β x W' hW' n hn i y‖ ≤ b}
    (h : ∀ D, (S.historyStoppingTerms 𝔇 β x W hW n hn κ hfin hb D).NumeratorBoundWith
      (S.descentHistory 𝔇 β x W hW n hn κ hfin hb D).volume B Cw)
    (eW : W = W') (eκ : κ = κ') :
    ∀ D, (S.historyStoppingTerms 𝔇 β x W' hW' n hn κ' hfin hb' D).NumeratorBoundWith
      (S.descentHistory 𝔇 β x W' hW' n hn κ' hfin hb' D).volume B Cw := by
  subst W' κ'
  exact h

namespace ZeroCouplingSetting.WLConstruction

variable {N L : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} {w : P.WLConstruction T}

/-- **The integrated form of [WL] `eq:term-bound` for each history at stopping.**
Summed families are assumed here (expected from `cor:dressed-every-step` and Supplement
`S-prop:ensemble-operation`(ii)). Assume also the scale inequalities of `lem:cross-total` and
`eq:attached-condition`, with stage-zero exponents and nondecreasing class constants as in
`app:constants`. The exponent depends on the coupling and ensemble and works at every
cutoff above the stopping index. History volumes are read by descent through the relics
(Supplement `S-def:matched-terms`(iii)). -/
theorem hasHistoryNumeratorBounds_of_holdsAtStopping {Λ : ℝ}
    {c : ℝ → DressedRunConstants Λ w.PC.A₁ w.PC.p₀}
    (h : w.HoldsAtStopping (P.summedFamilyProperty Λ) c) (hr : w.HasCrossRatesAtStopping c)
    (hA : w.AttachedConditionAtStopping c) (hPC : w.PC.toConstructionExponents.IsStageZero)
    (hΛ : 0 < Λ) (hmono : MonotoneOn c (Set.Ici 0)) :
    w.HasHistoryNumeratorBounds Λ ((c 0).Cfam + 1) := by
  obtain ⟨B₁, B₂, -, -, hB⟩ :=
    ParameterConstants.ChainRunSetting.exists_numeratorBoundWith_at_stopping
      P w.eMc w.O w.Hc hPC hΛ (c 0)
  intro mT q hmq
  refine ⟨fun g E ↦
    (c E.repConst).remainderFactor * (B₁ * logPowerRate 2 (6 * w.PC.p₀) g) * E.perimeterSum +
    (c E.repConst).insertionFactor * (B₂ * logPowerRate 2 w.PC.insertionExponent g) *
      E.perimeterSum, ?_⟩
  intro g hg hle E hE hq K hK
  have hcell := cellNum_sub_stoppingTubeSetting (hg := hg) (hle := hle) (mT := mT) hK.le
  obtain ⟨F, W', hF⟩ := h hg hle hmq hK (E.cast hcell) ((E.admissible_cast hcell).2 hE)
    ((E.repConst_cast hcell).symm ▸ hq)
  rw [E.repConst_cast hcell] at hF
  have hc : c 0 ≤ c E.repConst := hmono Set.self_mem_Ici E.repConst_nonneg E.repConst_nonneg
  have hidx := stoppingIndex_stoppingTubeSetting (hg := hg) (hle := hle) (mT := mT) hK.le
  have hnum := hB (c E.repConst) hc (w.stoppingChainRunSetting hg hle hK.le hmq) (q := q)
    (sub_level_le_stoppingTubeSetting hg hle hmq hK.le) (E.cast hcell) le_rfl
    (hidx.trans_lt hK) (congrArg (K - ·) hidx.symm)
    (hidx.symm ▸ hr.one_le_νx hg hle hK E.repConst_nonneg hq)
    (hidx.symm ▸ hr.one_le_ν hg hle hK E.repConst_nonneg hq)
    (hA hg hle hK E.repConst_nonneg hq) hF
  dsimp only
  rw [← E.perimeterSum_cast hcell]
  exact numeratorBoundWith_historyStoppingTerms_of_eq hnum (E.castObservable_cast hcell _)
    (E.ensembleStepFactor_stop_cast hcell w.rg K q g)

end ZeroCouplingSetting.WLConstruction

/-- **The numerator estimate used to remove old components** ([WL] `lem:old-component`,
`sec:cauchy-proof`). For the fixed numbers of the run, choose `C_w ≥ 1` by
`eq:attached-weight` before choosing the bounds on `γ_♯` and `γ` (`app:constants`).

The summed families along the runs come from `ParameterConstants.TubeSetting.exists_summedLoopFor`,
which rests on the open `exists_canonicalLoops` ([WL] `thm:inductive-step`,
`cor:dressed-every-step` and Supplement `S-prop:ensemble-operation`(ii)).
The densities and the same `K_m`, `a_⋆`, `s` and `M₀` throughout the construction are assumed here
(expected from [WL] `thm:densities`, `lem:infinite-volume`(i) and Core `def:step-regions`(vi),
`eq:a-star`, `sec:constants`). The estimate concerns integrated numerators only. -/
theorem exists_eventually_hasHistoryNumeratorBounds_of_hasDensities {N : ℕ} (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦ ∃ Cw : ℝ, 1 ≤ Cw ∧
      P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K p.core ∧ w.HasFixedNumbers p)
        (·.HasHistoryNumeratorBounds Λstar Cw) := by
  have := hsimple.neZero
  refine (ParameterConstants.TubeSetting.exists_summedLoopFor Λstar hΛ hL).mono ?_
  rintro P T C eMc O Hc K p _ ⟨hC, hs⟩
  refine (hs.summedLoopFor.exists_forallWLConstructionsBelow_of_holdsAtStopping T hC hΛ hL
    (fun w ↦ w.HasHistoryNumeratorBounds Λstar)
    ZeroCouplingSetting.WLConstruction.hasHistoryNumeratorBounds_of_holdsAtStopping).imp ?_
  exact fun _ h ↦ ⟨h.1, h.2.mono_left fun _ hw ↦ by simpa using hw⟩

end CoreLean.WilsonLoop
