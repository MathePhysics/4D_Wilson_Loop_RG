module

public import CoreLean.WilsonLoop.Proof.InsertionTotalRate
public import CoreLean.WilsonLoop.Proof.LargeFieldTermBound
public import CoreLean.WilsonLoop.Proof.StoppingQuantitiesRate
public import CoreLean.WilsonLoop.Proof.SummedEndpointNumerator

/-!
# Uniform bounds for summed endpoint families at the stopping step

## Main statements

* `IsSummedEndpointFamily.norm_div_le_insertionTotal` keeps the insertion total in the exponent.
* `exists_norm_div_le_at_stopping` gives [WL] `eq:term-bound` on the support of every term
  of every summed endpoint family. The constants are chosen before the run and the family.
* `exists_numeratorBoundWith_at_stopping` gives the same bound times the mass for each
  integrated numerator of the carried loop, for arbitrary stopping data.

## Implementation notes

The class charges attached groups and local scalar terms to the volume read from the label.
Descent also counts the past of components of the second class, so the same coefficient works
with the history volume by descent. The summed identity is needed only for the numerator.

## References

[WL] `lem:term-bound`, `eq:attached-weight`, `eq:history-quantities`, `eq:uniform-bound-split`,
`lem:old-component`, Supplement `S-def:matched-terms`(iii).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting

open Finset

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants} {Λ : ℝ}

section History

variable (Z : PC.ChainRunSetting G P eMc O Hc) {q : ℕ}
  (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
  (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G)
  (n : ℕ) (hn : n ≤ Z.k) (κ₀ : ℂ)
  (D : Z.setting.StoppingTermsData Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
    (Z.setting.measurable_ensembleObservable hq E) n hn κ₀)

/-- The terms of the ensemble grouped by label and history ([WL] `lem:old-component`). -/
abbrev historyStoppingTerms :=
  Z.setting.historyStoppingTerms Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
    (Z.setting.measurable_ensembleObservable hq E) n hn κ₀
    (Z.setting.totalMass_historyDensity_ne_top _ _ _ Z.isRunData Z.isOperationNumbers
      Z.isHistory hn (fun j hj ↦ Z.isStepNumbers j (hj.trans_le hn)))
    ⟨1, Z.norm_ensembleLoop_le_one hq E n hn⟩ D

/-- Component histories of the ensemble by descent ([WL] `eq:history-quantities`). -/
abbrev descentHistory : (Z.historyStoppingTerms hq E n hn κ₀ D).ComponentHistory :=
  Z.setting.descentHistory Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
    (Z.setting.measurable_ensembleObservable hq E) n hn κ₀
    (Z.setting.totalMass_historyDensity_ne_top _ _ _ Z.isRunData Z.isOperationNumbers
      Z.isHistory hn (fun j hj ↦ Z.isStepNumbers j (hj.trans_le hn)))
    ⟨1, Z.norm_ensembleLoop_le_one hq E n hn⟩ D

end History

/-- [WL] `eq:term-bound` with any bounds `B_E` and `I_*` for the constant part and the regular
sum, assumed here (expected from `cor:remainder-sum` and `eq:insertion-total`). The local terms
cost one unit of history volume under `eq:attached-condition`. The estimate includes `κ₀ = 0`. -/
theorem IsSummedEndpointFamily.norm_div_le_of_regular
    {Z : PC.ChainRunSetting G P eMc O Hc} {c : DressedRunConstants Λ PC.A₁ PC.p₀}
    {q : ℕ} {hq : Z.setting.K - q ≤ Z.setting.mT + Z.k}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
    {n : ℕ} {hn : n ≤ Z.k} {hG : G.LieInput} {κ₀ : ℂ}
    {F} {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W')
    (hA : c.AttachedCondition Z.setting.cubeSystem
      (Z.setting.runBounds c Z.run.x E n).localBound 1 n)
    {B I : ℝ} (hB : (Z.setting.runBounds c Z.run.x E n).constBound ≤ B)
    (i : (Z.density n hn).Index) (y : ((Z.density n hn).term i).Field)
    (hy : ((Z.density n hn).term i).integrand y ≠ 0)
    (hI : ∑' W, (F i).regularWeight (Z.scales.spacing 0) hG y W ≤ I) :
    ‖W' i y / κ₀‖ ≤ Real.exp (B + I) *
      Real.exp ((c.Cfam + 1) *
        (Z.setting.descentRegions Z.runData Z.run.β Z.run.x n hn i).historyVolume univ) := by
  have hF := h.isEndpointFormOf i
  rw [hF.value_eq y hy, norm_div]
  refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) ?_
  rw [mul_comm _ ‖κ₀‖, ← mul_assoc]
  refine (hF.isFullyDressed.isDressed.norm_value_le_of_tsum_regularWeight_le hy κ₀ hI
    zero_le_one hA).trans ?_
  have hw : 0 ≤ c.Cfam + 1 := add_nonneg c.Cfam_nonneg zero_le_one
  gcongr
  exact RegionHistory.historyVolume_le_of_dominates
    (Z.setting.dominates_descentRegions Z.runData Z.run.β Z.run.x n hn i) univ

/-- [WL] `eq:term-bound` with the insertion total of `eq:insertion-total` before estimating its
rate. The remainder, amplitude and traversal deviation bounds are assumed here (expected from
`cor:remainder-sum`, `eq:sup-amplitudes` and `eq:deviation-scaling`). Thus the same estimate
applies at any choice of plaquette bound `e` in step units giving those deviations. -/
theorem IsSummedEndpointFamily.norm_div_le_insertionTotal
    {Z : PC.ChainRunSetting G P eMc O Hc} {c : DressedRunConstants Λ PC.A₁ PC.p₀}
    {q : ℕ} {hq : Z.setting.K - q ≤ Z.setting.mT + Z.k}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
    {n : ℕ} {hn : n ≤ Z.k} {hG : G.LieInput} {κ₀ : ℂ}
    {F} {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W')
    (hΛ : 0 < Λ) (hnq : n ≤ Z.setting.K - q)
    (hA : c.AttachedCondition Z.setting.cubeSystem
      (Z.setting.runBounds c Z.run.x E n).localBound 1 n)
    {B e rhobar abar SR : ℝ} (hB : (Z.setting.runBounds c Z.run.x E n).constBound ≤ B)
    (he : 0 ≤ e) (hρ : ∀ j ≤ n, c.params.rho ((Z.setting.parameterSystem Z.run.x).coupling j)
      ≤ rhobar) (habar : 0 ≤ abar) (hSR : 0 ≤ SR)
    (hα : ∀ j ∈ Icc 1 n, c.params.amplitude (Z.setting.parameterSystem Z.run.x).coupling j ≤ abar)
    (hα' : ∀ j ∈ Icc 1 n, rAmplitude c.remainder.cstar (2 * PC.p₁ - 14 * PC.r)
      ((Z.setting.parameterSystem Z.run.x).coupling j) ≤ SR)
    (h₁ : ∀ m : ℕ, E.loopDist = m →
      1 ≤ c.remainder.νx / Z.setting.cubeSystem.M * ((L : ℝ) ^ (Z.setting.K - q - n) * m))
    (h₂ : ∀ m : ℕ, E.loopDist = m →
      1 ≤ c.ν / (2 * unitConstant Λ * Z.setting.cubeSystem.M) *
        ((L : ℝ) ^ (Z.setting.K - q - n) * m))
    (i : (Z.density n hn).Index) (y : ((Z.density n hn).term i).Field)
    (hy : ((Z.density n hn).term i).integrand y ≠ 0)
    (hD : ∀ 𝔫 ∈ loopTraversals (Z.setting.loopPath hq E) (Z.setting.cubeSystem.L ^ n),
      deviationQuantity c.tailRate (((Z.density n hn).term i).label.Ω n)
        (traversalSites (Z.setting.loopPath hq E) (Z.setting.cubeSystem.L ^ n) 𝔫)
        (Z.setting.cubeSystem.L ^ n) (boxConstant * Z.setting.cubeSystem.M)
        (((Z.density n hn).term i).backgroundField y) ≤ tailSum c.tailRate 1 * e) :
    ‖W' i y / κ₀‖ ≤
      Real.exp (B + Z.setting.insertionTotal c Z.run.x E n e rhobar abar SR) *
      Real.exp ((c.Cfam + 1) *
        (Z.setting.descentRegions Z.runData Z.run.β Z.run.x n hn i).historyVolume univ) := by
  refine h.norm_div_le_of_regular hA hB i y hy ?_
  have hF := (h.isEndpointFormOf i).isFullyDressed.isDressed
  refine (hF.summable_and_tsum_regular_le_ordinary hΛ hy).2.trans ?_
  simp only [ordinaryInsertionBound_eq]
  exact TubeSetting.sum_traversals_add_sum_crossBound_le_insertionTotal hq hn hnq PC.three_le_L
    he hρ habar hSR hα hα' hD
    (fun j _ ↦ (Z.setting.runBounds_nonneg c Z.run.x E hn).crossGrowth j)
    (fun _ _ ↦ le_rfl) h₁ h₂

variable (hPC : PC.toConstructionExponents.IsStageZero) (hΛ : 0 < Λ)
  (c₀ : DressedRunConstants Λ PC.A₁ PC.p₀) (P eMc O Hc)

include hPC hΛ

/-- **[WL] `lem:term-bound` for every summed endpoint family** at `K' = K - j_q`, under the two
scale conditions of `lem:cross-total` and `eq:attached-condition`. The exponent is the sum of
the uniform remainder and insertion bounds of `eq:nonvanishing-quantities`, with the layer
plaquette estimate of `exists_regularInsertionTotal_stoppingIndex_le`. The family is assumed
here (expected from `cor:dressed-every-step` and Supplement `S-prop:ensemble-operation`(ii)). -/
theorem exists_norm_div_le_at_stopping :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ ∀ c : DressedRunConstants Λ PC.A₁ PC.p₀, c₀ ≤ c →
      ∀ (Z : PC.ChainRunSetting G P eMc O Hc) {q : ℕ}
        (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) {n : ℕ} (hn : n ≤ Z.k),
      (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.gbar q < Z.setting.K →
      n = Z.setting.K - (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.gbar q →
      1 ≤ c.remainder.νx / Z.setting.cubeSystem.M * (L : ℝ) ^
        ((PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.gbar q - q) →
      1 ≤ c.ν / (2 * unitConstant Λ) / Z.setting.cubeSystem.M * (L : ℝ) ^
        ((PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.gbar q - q) →
      c.AttachedCondition Z.setting.cubeSystem (Z.setting.runBounds c Z.run.x E n).localBound 1 n →
      ∀ {hG : G.LieInput} {κ₀ : ℂ} {F} {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ},
      Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W' →
      ∀ i y, ((Z.density n hn).term i).integrand y ≠ 0 →
        ‖W' i y / κ₀‖ ≤ Real.exp
          (c.remainderFactor * (B₁ * logPowerRate 2 (6 * PC.p₀) Z.gbar) * E.perimeterSum +
           c.insertionFactor * (B₂ * logPowerRate 2 PC.insertionExponent Z.gbar) * E.perimeterSum) *
          Real.exp ((c₀.Cfam + 1) *
            (Z.setting.descentRegions Z.runData Z.run.β Z.run.x n hn i).historyVolume univ) := by
  obtain ⟨B₁, hB₁, hE⟩ :=
    TubeSetting.exists_constBound_runBounds_le_sq_mul_log (G := G) hPC hΛ c₀
  obtain ⟨B₂, hB₂, hI⟩ :=
    exists_regularInsertionTotal_stoppingIndex_le hPC hΛ c₀ P eMc O Hc
  refine ⟨B₁, B₂, hB₁, hB₂, ?_⟩
  intro c hc Z q hq E n hn hK hstop h₁ h₂ hA hG κ₀ F W' h i y hy
  have hj := StoppingData.level_le_stoppingIndex (D := PC.stoppingDataOf Z.setting.tube)
    Z.setting.tube.gbar_pos Z.setting.gbar_lt_one.le q
  have hnj : n ≤ Z.setting.K - q := hstop.trans_le (Nat.sub_le_sub_left hj _)
  have hpos : 1 ≤ n := (Nat.sub_pos_of_lt hK).trans_eq hstop.symm
  have hF := (h.isEndpointFormOf i).isFullyDressed.isDressed
  have hreg := (hF.summable_and_tsum_regular_le_ordinary hΛ hy).2
  rw [logPowerRate_eq 2 _ Z.setting.tube.gbar_pos Z.setting.gbar_lt_one.le,
    logPowerRate_eq 2 _ Z.setting.tube.gbar_pos Z.setting.gbar_lt_one.le,
    congrArg DressedLoopConstants.Cfam hc.toDressedLoopConstants_eq]
  exact h.norm_div_le_of_regular hA (hE c hc Z.setting Z.isHistory hq hn hnj E) i y hy
    (hreg.trans (hI c hc Z (q := q) hK h₁ h₂ ⟨n, hn, hpos, i, y, hy⟩ hstop Z.isHistory hq))

/-- **The uniform numerator estimate of [WL] `lem:old-component`** for every summed endpoint
family under the stopping conditions of `exists_norm_div_le_at_stopping`. The family
is assumed here (expected from `cor:dressed-every-step` and Supplement
`S-prop:ensemble-operation`(ii)). The estimate holds for every choice of stopping data. -/
theorem exists_numeratorBoundWith_at_stopping :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ ∀ c : DressedRunConstants Λ PC.A₁ PC.p₀, c₀ ≤ c →
      ∀ (Z : PC.ChainRunSetting G P eMc O Hc) {q : ℕ}
        (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) {n : ℕ} (hn : n ≤ Z.k),
      (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.gbar q < Z.setting.K →
      n = Z.setting.K - (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.gbar q →
      1 ≤ c.remainder.νx / Z.setting.cubeSystem.M * (L : ℝ) ^
        ((PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.gbar q - q) →
      1 ≤ c.ν / (2 * unitConstant Λ) / Z.setting.cubeSystem.M * (L : ℝ) ^
        ((PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.gbar q - q) →
      c.AttachedCondition Z.setting.cubeSystem (Z.setting.runBounds c Z.run.x E n).localBound 1 n →
      ∀ {hG : G.LieInput} {κ₀ : ℂ} {F} {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ},
      Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W' →
      ∀ D, (Z.historyStoppingTerms hq E n hn κ₀ D).NumeratorBoundWith
        (Z.descentHistory hq E n hn κ₀ D).volume
        (c.remainderFactor * (B₁ * logPowerRate 2 (6 * PC.p₀) Z.gbar) * E.perimeterSum +
         c.insertionFactor * (B₂ * logPowerRate 2 PC.insertionExponent Z.gbar) * E.perimeterSum)
        (c₀.Cfam + 1) := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hs⟩ := exists_norm_div_le_at_stopping P eMc O Hc hPC hΛ c₀
  refine ⟨B₁, B₂, hB₁, hB₂, ?_⟩
  intro c hc Z q hq E n hn hK hstop h₁ h₂ hA hG κ₀ F W' h D
  exact h.numeratorBoundWith_historyStoppingTerms D (add_nonneg c₀.Cfam_nonneg zero_le_one)
    (hs c hc Z hq E hn hK hstop h₁ h₂ hA h)

end CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting
