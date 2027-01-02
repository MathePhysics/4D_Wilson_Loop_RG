module

public import CoreLean.WilsonLoop.Proof.EndpointInduction

/-!
# Production transferred from the flat witness — [WL] `prop:old-regions`(ii)

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) bounds the production of
the regular groups of a term with large-field regions by that of the term `ℓ₀` without them: the
regular groups are among the groups of `ℓ₀`, with the same data, and satisfy
`eq:production-clause` and `eq:species-production` with the constants of `ℓ₀`
(`prop:old-regions`(ii)).  This file states that bound for the new term of the inductive step
(`FullDressedLoopForm.RegularPartIn` has it for two forms), and splits the conclusion of
`thm:inductive-step` at one new term into the flat case and the case with large-field regions.

## Main statements

* `ChainRunSetting.HasEndpointFlatRegularPart.tsum_mul_madeWeight_le`: the production of the regular
  groups of a form with an endpoint flat witness is bounded as in the run.
* `InductiveStepData.exists_newForm_iff_flat_and_attached`: the conclusion of the inductive step
  at one new term is the existence of a new form on a flat term, and on the other terms that of a
  new form whose regular part lies in a new form at a flat term.
* `TubeSetting.newLoopFor_iff_flat_and_attached`: the same under the quantifiers of
  `thm:inductive-step`, with one family of constants and one stopping bound for both cases.

## Implementation notes

`HasEndpointFlatRegularPart.tsum_mul_madeWeight_le` bounds the multiplier by `e^{ν σ(W)/16}`, the
exponential of `sec:assembly`, and so reads nothing of the form on the term with large-field
regions but its regular part.

## References

* [WL] `prop:old-regions`(ii), `eq:production-clause`, `eq:species-production`,
  `thm:inductive-step`, `prop:interior-groups`, `sec:assembly`, `app:constants`.
-/

@[expose] public section

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The two cases of the inductive step -/

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Z : PC.ChainRunSetting G P eMc O Hc}
  {Λstar : ℝ} {γs : StoppingCouplingBound} {c : DressedRunConstants Λstar PC.A₁ PC.p₀} {q : ℕ}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {n : ℕ} {h : n + 1 ≤ Z.k}

section

variable {hq : Z.setting.K - q ≤ Z.setting.mT + Z.k} {hG : G.LieInput} {κ₀ : ℂ}
  {hn : n ≤ Z.k} {i : (Z.density n hn).Index}
  {F : FullDressedLoopForm ((Z.density n hn).term i) (Z.setting.loopPath hq E)
    (d := fun j ↦ (E.loops.get j).2.dim)}

/-- **The production of the regular groups at every step `j ≤ n`** ([WL]
`prop:old-regions`(ii), `eq:production-clause`): a form with an endpoint flat witness has
the bounds of the run for its regular groups, for a multiplier at most `e^{ν σ(W)/16}`, the
exponential which `sec:assembly` fixes at production.  The form itself need not be in the
strong class. -/
theorem HasEndpointFlatRegularPart.tsum_mul_madeWeight_le
    (hF : Z.HasEndpointFlatRegularPart c hq E hG κ₀ n hn i F)
    {w : TermGroup Z.setting.cubeSystem (Z.setting.loopPath hq E)
      ((Z.density n hn).term i).label.ord_le → ℝ≥0∞}
    (hw : ∀ W ∈ F.regularGroups, w W ≤ ENNReal.ofReal (Real.exp (c.ν * W.2.size / 16)))
    (j : ℕ) (hj : j ≤ n) (p) :
    ∑' W, (F.regularGroups ∩
        {W | W.IsMadeAtStep j (hj.trans ((Z.density n hn).term i).label.ord_le) p}).indicator
      (fun W ↦ w W * F.madeWeight c.toDressedLoopConstants W) W ≤
        ENNReal.ofReal (Z.setting.runBounds c Z.run.x E j).productionBound := by
  obtain ⟨i₀, hi, F₀, hF₀, hreg⟩ := hF
  have h₀ := hF₀.isFullyDressedAtEndpoint
  refine hreg.tsum_mul_madeWeight_le_productionBound h₀.toIsFullyDressed hi
    (fun W hW ↦ ?_) j hj p
  rw [h₀.hasProductionTheta W (hreg.regularGroups_subset hW).1]
  exact hw W hW

end

namespace InductiveStepData

variable [NeZero L] (D : Z.InductiveStepData Λstar γs c q E n h)

/-- **The two cases of the inductive step at one new term** ([WL] `thm:inductive-step`,
`prop:old-regions`(ii)).  On a flat term a new form is its own witness, so that only its existence
is left; on the other terms the flat term and its form have to be found with the new form. -/
theorem exists_newForm_iff_flat_and_attached :
    (∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F) ↔
      (D.newTerm.label.NoLargeFields → ∃ F, D.IsNewForm F) ∧
      (¬D.newTerm.label.NoLargeFields →
        ∃ p, (D.withNewIndex p).newTerm.label.NoLargeFields ∧
          ∃ F₀, (D.withNewIndex p).IsNewForm F₀ ∧
            ∃ F, D.IsNewForm F ∧ F.RegularPartIn F₀) := by
  refine ⟨fun ⟨F, hF, p, hp, F₀, hF₀, hreg⟩ ↦
    ⟨fun _ ↦ ⟨F, hF⟩, fun _ ↦ ⟨p, hp, F₀, hF₀, F, hF, hreg⟩⟩, fun ⟨hflat, hatt⟩ ↦ ?_⟩
  by_cases hD : D.newTerm.label.NoLargeFields
  · obtain ⟨F, hF⟩ := hflat hD
    exact ⟨F, hF, .of_noLargeFields D hD hF⟩
  · obtain ⟨p, hp, F₀, hF₀, F, hF, hreg⟩ := hatt hD
    exact ⟨F, hF, p, hp, F₀, hF₀, hreg⟩

end InductiveStepData

end ParameterConstants.ChainRunSetting

namespace ParameterConstants.TubeSetting

variable {L : ℕ} [NeZero L] {Λ : ℝ}

/-- A property of the inductive step passes to a weaker one at the same family, with the same
stopping bound and the same small `γ` ([WL] `app:constants`). -/
theorem InductiveStepAt.mono {C : PreCouplingConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
    {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
    {J : DensityConstructionConstants → Prop} {I : FixedNumbers G L → Prop}
    {c : ℝ → DressedRunConstants Λ C.A₁ C.p₀}
    {Φ Ψ : InductiveStepProperty C P eMc O Hc Λ} (hΦ : InductiveStepAt C P eMc O Hc Λ J I c Φ)
    (hΦΨ : ∀ {γ : ℝ} {hγ : C.IsSmallCoupling γ}
      {Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc} {q : ℕ}
      {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {n : ℕ} {h : n + 1 ≤ Z.k}
      {γs : StoppingCouplingBound} {c : DressedRunConstants Λ C.A₁ C.p₀}
      (D : Z.InductiveStepData Λ γs c q E n h), Φ D → Ψ D) :
    InductiveStepAt C P eMc O Hc Λ J I c Ψ :=
  let ⟨γs, hs⟩ := hΦ
  ⟨γs, hs.mono fun _ hs hγ Z hZ q E n h D ↦ hΦΨ D (hs hγ Z hZ q E n h D)⟩

/-- **The two cases of [WL] `thm:inductive-step` with common constants**: one nondecreasing
family `c`, and for it one stopping bound `γ_♯` and one range of small `γ`, serve the flat terms
and the terms with large-field regions, as in `app:constants`. -/
theorem newLoopFor_iff_flat_and_attached {C : PreCouplingConstants L}
    {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {J : DensityConstructionConstants → Prop}
    {I : FixedNumbers G L → Prop} :
    NewLoopFor C P eMc O Hc Λ J I ↔
      ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
        InductiveStepAt C P eMc O Hc Λ J I c fun D ↦
          (D.newTerm.label.NoLargeFields → ∃ F, D.IsNewForm F) ∧
          (¬D.newTerm.label.NoLargeFields →
            ∃ p, (D.withNewIndex p).newTerm.label.NoLargeFields ∧
              ∃ F₀, (D.withNewIndex p).IsNewForm F₀ ∧
                ∃ F, D.IsNewForm F ∧ F.RegularPartIn F₀) := by
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ⟨fun h ↦ h.mono fun D ↦ ?_,
    fun h ↦ h.mono fun D ↦ ?_⟩
  exacts [D.exists_newForm_iff_flat_and_attached.1, D.exists_newForm_iff_flat_and_attached.2]

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
