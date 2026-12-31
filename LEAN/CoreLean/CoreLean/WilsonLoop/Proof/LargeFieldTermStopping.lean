module

public import CoreLean.WilsonLoop.Proof.DressedAtStoppingConstants
public import CoreLean.WilsonLoop.Proof.LargeFieldTermBound
public import CoreLean.WilsonLoop.Proof.TrivialTermBounds

/-!
# The bound of the terms with large fields at the stopping step

[WL] `lem:term-bound` on the terms `ℓ ≠ ℓ₀` (`eq:term-bound`, with the weights
`ω_A(X) = e^{C_w P(X)}`, `C_w = C_fam + 1`, of `eq:attached-weight`), for a construction of [WL]
whose ensembles are dressed at the stopping step
(`ZeroCouplingSetting.WLConstruction.IsDressedAtStopping`) and which satisfies
`eq:attached-condition` through it
(`ZeroCouplingSetting.WLConstruction.AttachedConditionAtStopping`).
With `K' = K - j_q` and the constants `c = c(c_𝒞)` of the class, on the support of every term
`ℓ ≠ ℓ₀`,

`|Ŵ_ℓ| ≤ e^{B_E(𝒞) + I(𝒞)} ∏_{X ∈ Z(ℓ)} e^{(C_fam + 1) P(X)}`,

with `B_E(𝒞) = F_E(c) B ḡ² (1 + log ḡ⁻²)^{6p₀} P_q(𝒞)` (`cor:remainder-sum`) and
`I(𝒞) = F_I(c) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)`, the bound of the regular groups.

## Main statements

* `ParameterConstants.TubeSetting.largeFieldTermBound_stoppingTerms`: the bound of the labelled
  terms from bounds of the carried loops on the terms of the density.
* `ZeroCouplingSetting.WLConstruction.IsDressedAtStopping.exists_largeFieldTermBound`,
  `ZeroCouplingSetting.WLConstruction.IsDressedAtStopping.hasLargeFieldTermBounds`: the bound with
  the quantities of the stopping step.
* `ZeroCouplingSetting.exists_forallWLConstructionsBelow_hasLargeFieldTermBounds`: the bound for
  every construction with small `γ_♯` and `γ`, with `C_w` chosen before them.

## Implementation notes

* **The regular groups.**  [WL] bounds the sum over the regular groups of a term `ℓ ≠ ℓ₀` "as on
  `ℓ₀`" by `prop:old-regions`(ii): they are groups of `ℓ₀` with the same insertions.  The class
  derives this as `eq:insertion-bound` with the constants of `ℓ₀` on its regular groups which are
  not cross groups (`ordinaryInsertionBound`,
  `DressedLoopForm.IsDressed.ordinaryInsertionWeight_le`), and
  `exists_regularInsertionTotal_stoppingIndex_le` sums it over the traversals of the stopping step,
  giving also `ParameterConstants.ChainRunSetting.exists_norm_familySum_stoppingIndex_le` on `ℓ₀`.
* **The order of the constants.**  `C_fam` is a constant of `DressedLoopConstants`, which the order
  of the constants of the class keeps fixed (`DressedRunConstants.AmplitudeLE`), so that
  `C_w = C_fam(c(0)) + 1` does not depend on `c_𝒞`.

## References

* [WL] `lem:term-bound`, `eq:term-bound`, `eq:attached-weight`, `eq:attached-condition`,
  `eq:carry-product`, `prop:old-regions`, `eq:nonvanishing-quantities`, `cor:remainder-sum`,
  `eq:insertion-total`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace ParameterConstants.TubeSetting

variable [CompactSpace G.carrier] [NeZero N] {L : ℕ}
  {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (W : GField G (S.cubeSystem.cellNum 0) → ℂ)
  (hW : Measurable W) {n : ℕ} {hn : n ≤ S.k}

/-- **The bound of the labelled terms with large fields from the terms of the density** ([WL]
`eq:term-bound` for `ℓ ≠ ℓ₀`, `eq:stopping-identity`): if on every term of `ϱ^h_n` with large
fields the carried loop is at most `|κ₀| e^{B + I} e^{C_w V}` on the support of the term, with
the total history volume `V` of its label (`e^{C_w V} = ∏_{X ∈ Z} e^{C_w P(X)}`,
`StoppingTerms.historyWeight_eq_exp_historyVolume_univ`), then the normalised loops of the labelled
terms (`stoppingTerms`) have the bound `StoppingTerms.LargeFieldTermBound B I C_w`: a labelled
term `ℓ ≠ ℓ₀` is the sum of the terms with the label `ℓ`, on which the normalised loop is the
carried loop divided by `κ₀`. -/
theorem largeFieldTermBound_stoppingTerms {κ₀ : ℂ} (hκ : κ₀ ≠ 0)
    (hfin : (S.historyDensity 𝔇 β x n hn).totalMass ≠ ⊤)
    (hB : ∃ B, ∀ i y, ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ B)
    (D : S.StoppingTermsData 𝔇 β x W hW n hn κ₀) {B I Cw : ℝ}
    (h : ∀ i, ¬((S.historyDensity 𝔇 β x n hn).term i).label.NoLargeFields →
      ∀ y, ((S.historyDensity 𝔇 β x n hn).term i).integrand y ≠ 0 →
        ‖S.carriedLoop 𝔇 β x W hW n hn i y‖ ≤ ‖κ₀‖ * (Real.exp (B + I) *
          Real.exp (Cw * ((S.historyDensity 𝔇 β x n hn).term i).label.historyVolume univ))) :
    (S.stoppingTerms 𝔇 β x W hW n hn κ₀ hfin hB D).LargeFieldTermBound B I Cw := by
  intro ℓ hℓ z hz
  rw [StoppingTerms.historyWeight_eq_exp_historyVolume_univ]
  obtain ⟨⟨i, rfl⟩, y⟩ := z
  have hi : ¬((S.historyDensity 𝔇 β x n hn).term i).label.NoLargeFields := fun h0 ↦
    hℓ (Subtype.ext (Label.noLargeFields_iff_eq_top.1 h0))
  exact (norm_div _ _).trans_le ((div_le_iff₀' (norm_pos_iff.2 hκ)).2 (h i hi y hz))

end ParameterConstants.TubeSetting

namespace ZeroCouplingSetting.WLConstruction

open Set

variable [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} {w : P.WLConstruction T}
  {Λstar : ℝ} {c : ℝ → DressedRunConstants Λstar w.PC.A₁ w.PC.p₀}

/-- **[WL] `lem:term-bound` on the terms with large fields** with `cor:remainder-sum` and the
bound of the regular groups: for a construction whose ensembles are dressed at the stopping step
with the nondecreasing constants `c(c_𝒞)`, which satisfy `eq:attached-condition` through it, there
are numbers `B₁, B₂ ≥ 0` such that at every level
`q ≥ q_♯(c_𝒞, ḡ)`, for every ensemble `𝒞` of admissible loops, every `K > j_q` and all data of the
form of the loop on `ℓ₀`, `StoppingTerms.LargeFieldTermBound` holds with
`B_E(𝒞) = F_E(c(c_𝒞)) B₁ ḡ² (1 + log ḡ⁻²)^{6p₀} P_q(𝒞)`,
`I = F_I(c(c_𝒞)) B₂ ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)` and `C_w = C_fam + 1`: the family sum splits
into the regular and the attached sums (`eq:carry-product`), and the local terms cost at most the
history volume (`eq:attached-condition`). -/
theorem IsDressedAtStopping.exists_largeFieldTermBound (h : w.IsDressedAtStopping c)
    (hA : w.AttachedConditionAtStopping c) (hPC : w.PC.toConstructionExponents.IsStageZero)
    (hΛ : 0 < Λstar)
    (hmono : MonotoneOn c (Ici 0)) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ ∀ {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
      {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex g q < K)
      (E : Ensemble (2 * L ^ (mT + q)) G), E.Admissible Λstar →
      w.rg.constants.qsharp E.repConst g ≤ q → ∀ D : w.StoppingTermsData hg hle hK.le E,
        (w.stoppingTerms hg hle hmq hK.le E D).LargeFieldTermBound
          ((c E.repConst).remainderFactor * (B₁ * logPowerRate 2 (6 * w.PC.p₀) g) * E.perimeterSum)
          ((c E.repConst).insertionFactor * (B₂ * logPowerRate 2 w.PC.insertionExponent g) *
            E.perimeterSum) ((c 0).Cfam + 1) := by
  obtain ⟨B₁, hB₁, hBE⟩ :=
    ParameterConstants.TubeSetting.exists_constBound_runBounds_le_sq_mul_log (G := G) hPC hΛ (c 0)
  obtain ⟨B₂, hB₂, hBI⟩ :=
    ParameterConstants.ChainRunSetting.exists_regularInsertionTotal_stoppingIndex_le hPC hΛ (c 0)
      P w.eMc w.O w.Hc
  refine ⟨B₁, B₂, hB₁, hB₂, fun {g} hg hle {mT q K} hmq hK E hE hq D ↦ ?_⟩
  set E' := w.stoppingEnsemble hg hle hK.le E with hE'
  set Z := w.stoppingChainRunSetting hg hle hK.le hmq with hZ
  have hEP : E'.perimeterSum = E.perimeterSum := E.perimeterSum_cast _
  have hc : c 0 ≤ c E.repConst := hmono self_mem_Ici E.repConst_nonneg E.repConst_nonneg
  have hu (p : ℝ) := logPowerRate_eq 2 p hg (ConstructionConstants.lt_one (w.le_γ₀ hle)).le
  have hidx : (w.PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.setting.tube.gbar q =
      w.rg.stoppingIndex g q :=
    stoppingIndex_stoppingTubeSetting (hg := hg) (hle := hle) hK.le
  have hcB : (Z.setting.runBounds (c E.repConst) Z.run.x E' Z.setting.k).constBound ≤
      (c E.repConst).remainderFactor * (B₁ * logPowerRate 2 (6 * w.PC.p₀) g) *
        E.perimeterSum := by
    rw [hu, ← hEP]
    exact hBE (c E.repConst) hc Z.setting Z.isHistory
      (sub_level_le_stoppingTubeSetting hg hle hmq hK.le) le_rfl
      (Nat.sub_le_sub_left (w.level_le_stoppingIndex hg hle q) K) E'
  have hCfam : (c E.repConst).Cfam = (c 0).Cfam :=
    congrArg DressedLoopConstants.Cfam hc.toDressedLoopConstants_eq.symm
  refine ParameterConstants.TubeSetting.largeFieldTermBound_stoppingTerms _ _ _ _ _ _
    (E.prod_normalisation_ne_zero w.rg K q g)
    ((w.stoppingTubeSetting hg hle mT q K hK.le).totalMass_historyDensity_ne_top _ _ _
      (w.runFamily.isRunData _) (isOperationNumbers_levelTubeSetting _ hmq)
      (isHistory_levelTubeSetting _) _ (isStepNumbers_levelTubeSetting _))
    (Exists.imp (fun _ hB ↦
      (w.stoppingTubeSetting hg hle mT q K hK.le).norm_carriedLoop_le _ _ _ _ _
        (w.runFamily.isRunData _) (isOperationNumbers_levelTubeSetting _ hmq)
        (isHistory_levelTubeSetting _) _ (isStepNumbers_levelTubeSetting _) hB)
      ⟨1, E.norm_castObservable_le_one _ _⟩)
    D fun i _ y hy ↦ ?_
  obtain ⟨F, hF, hval⟩ := h.isDressedAt hg hle hmq hK E hE hq i
  have hR : ∑' W, F.regularWeight
      ((w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.toScales.spacing 0 : ℂ)
      G.lieInput_of_compactSpace y W ≤ (c E.repConst).insertionFactor *
      (B₂ * logPowerRate 2 w.PC.insertionExponent g) * E.perimeterSum := by
    refine (hF.summable_and_tsum_regular_le_ordinary hΛ hy).2.trans ?_
    have := hBI (c E.repConst) hc Z (q := q) (by rwa [hidx])
      (by rw [hidx]; exact h.one_le_νx hg hle hK E.repConst_nonneg hq)
      (by rw [hidx]; exact h.one_le_ν hg hle hK E.repConst_nonneg hq)
      ⟨_, le_rfl, Nat.sub_pos_of_lt hK, i, y, hy⟩ (by rw [hidx]; rfl) Z.isHistory (E := E')
      (sub_level_le_stoppingTubeSetting hg hle hmq hK.le)
    rwa [hu, ← hEP]
  refine ((congrArg norm (hval y hy)).trans_le
    (hF.norm_value_le_of_tsum_regularWeight_le hy _ hR zero_le_one
      (hA hg hle hK E.repConst_nonneg hq))).trans ?_
  rw [hCfam, mul_assoc]
  gcongr
  exact hcB

/-- **The bound of the terms with large fields for a construction whose ensembles are dressed at
the stopping step, with `eq:attached-condition`** ([WL] `lem:term-bound`, `eq:term-bound` for
`ℓ ≠ ℓ₀`, `eq:attached-weight`, `eq:nonvanishing-quantities`), with `C_w = C_fam + 1` for the
constant `C_fam` of the constants `c(0)` of the class: the quantities of the stopping step
(`RGConstruction.StoppingQuantities.ofRates`) are formed with the factors `F_E(c(c_𝒞))`,
`F_I(c(c_𝒞))` and the rates `B ḡ² (1 + log ḡ⁻²)^{6p₀}`, `B ḡ² (1 + log ḡ⁻²)^{m'}`. -/
theorem IsDressedAtStopping.hasLargeFieldTermBounds (h : w.IsDressedAtStopping c)
    (hA : w.AttachedConditionAtStopping c) (hPC : w.PC.toConstructionExponents.IsStageZero)
    (hΛ : 0 < Λstar)
    (hmono : MonotoneOn c (Ici 0)) : w.HasLargeFieldTermBounds Λstar ((c 0).Cfam + 1) := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hB⟩ := h.exists_largeFieldTermBound hA hPC hΛ hmono
  have hp₀ : 0 ≤ 6 * w.PC.p₀ := by linarith [hPC.thirtySeven_div_two_lt_p₀]
  have hrE := isStoppingRate_logPowerRate (fun t ↦ (c t).remainderFactor_nonneg)
    (DressedRunConstants.monotone_remainderFactor.comp_monotoneOn hmono) hB₁ two_ne_zero hp₀
  have hrI := isStoppingRate_logPowerRate (fun t ↦ (c t).insertionFactor_nonneg)
    (DressedRunConstants.monotone_insertionFactor.comp_monotoneOn hmono) hB₂ two_ne_zero
    w.PC.insertionExponent_nonneg
  have hry := isStoppingRate_logPowerRate (F := 0) (fun _ ↦ le_rfl) monotoneOn_const le_rfl
    one_ne_zero w.PC.leadingWordExponent_nonneg
  refine fun mT q hmq ↦ ⟨.ofRates hrE hrI hry.rate_nonneg hry.tendsto_rate one_pos,
    fun g hg hle E hE hq K hK D ↦ ?_⟩
  refine (hB hg hle hmq hK E hE hq D).mono ?_ ?_
  · rw [RGConstruction.StoppingQuantities.ofRates_remainderSum, E.repConst_data,
      E.perimeterSum_data]
  · rw [RGConstruction.StoppingQuantities.ofRates_insertionTotal, E.repConst_data,
      E.perimeterSum_data]
    exact le_add_of_nonneg_right (mul_nonneg zero_le_two (mul_nonneg (mul_nonneg
      (c E.repConst).remainderFactor_nonneg (hrE.rate_nonneg g)) (Nat.cast_nonneg _)))

end ZeroCouplingSetting.WLConstruction

open ParameterConstants.TubeSetting

/-- [WL] `lem:term-bound` for large fields under the density assumptions of the step. -/
theorem ZeroCouplingSetting.exists_forallWLConstructionsBelow_hasLargeFieldTermBounds_of_step
    [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
    (P : ZeroCouplingSetting G L)
    (T : TermConstants) (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λstar : ℝ}
    (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L)
    (J : DensityConstructionConstants → Prop) (hs : NewLoopFor C P eMc O Hc Λstar J) :
    ∃ Cw : ℝ, 1 ≤ Cw ∧
      P.ForallWLConstructionsBelow T C eMc O Hc (fun w ↦ ∀ K, J K → w.HasDensities K)
        (·.HasLargeFieldTermBounds Λstar Cw) := by
  obtain ⟨Cfam, hCfam, γs, hγs⟩ :=
    exists_forallWLConstructionsBelow_isDressedAtStopping_of_step P T C hC eMc O Hc hΛ hL J hs
  refine ⟨Cfam + 1, by linarith, γs, hγs.mono fun γ h w hw hwγ hd ↦ ?_⟩
  obtain ⟨c, hmono, hc, hcf, hA⟩ := h w hw hwγ hd
  rw [← hcf 0 le_rfl]
  refine hc.hasLargeFieldTermBounds hA ?_ (zero_lt_two.trans_le hΛ) hmono
  obtain ⟨hγ, hPC⟩ := hw.exists_PC_eq
  rw [hPC]
  exact hC

/-- **[WL] `lem:term-bound` on the terms with large fields for every construction** with given
constants of stage 0, a small bound `γ_♯` and a small `γ`, for `Λ_* ≥ 2` and `L ≥ L₀(Λ_*)`: there
is `C_w ≥ 1`, chosen before `γ_♯` and `γ`, such that these constructions have
`ZeroCouplingSetting.WLConstruction.HasLargeFieldTermBounds` with `C_w`.  It is
`C_w = C_fam + 1` ([WL] `eq:attached-weight`), with the constant `C_fam` of the class, which does
not depend on `c_𝒞` (`exists_forallWLConstructionsBelow_isDressedAtStopping`). -/
theorem ZeroCouplingSetting.exists_forallWLConstructionsBelow_hasLargeFieldTermBounds
    [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ} [NeZero L]
    (P : ZeroCouplingSetting G L)
    (T : TermConstants) (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λstar : ℝ}
    (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L) :
    ∃ Cw : ℝ, 1 ≤ Cw ∧
      P.ForallWLConstructionsBelow T C eMc O Hc (fun _ ↦ True)
        (·.HasLargeFieldTermBounds Λstar Cw) :=
  (exists_forallWLConstructionsBelow_hasLargeFieldTermBounds_of_step P T C hC eMc O Hc hΛ hL _
    (newLoopFor_of_unrestricted C hC P eMc O Hc Λstar hΛ hL)).imp
    fun _ h ↦ ⟨h.1, h.2.mono_left fun _ _ _ hf ↦ hf.elim⟩

end CoreLean.WilsonLoop
