module

public import CoreLean.WilsonLoop.Proof.LargeFieldTermStopping
public import CoreLean.WilsonLoop.Proof.SummedEndpointFamily

/-!
# The term bounds at the stopping step from the summed loop

[WL] `lem:term-bound` for the labelled terms of the stopping step with a summed loop
(`ZeroCouplingSetting.WLConstruction.summedStoppingTerms`), from the dressed forms of the summed
loop along the runs (`ParameterConstants.TubeSetting.SummedLoopFor`; [WL] `thm:inductive-step`,
Supplement `S-prop:ensemble-operation`(ii)).

The family of the last step gives a loop `W'` with the sums of the carried loop over the terms with
one label and one set of retained marks, and a form of `W'` on every term, whose attached groups may
be bound to relic regions ([WL] `sec:old-regions`).  The sums over a label are sums of these, so
`W'` is a summed loop on the labelled terms.  The bounds are those of one form
(`Proof/DressedFormStopping.lean`): on `ℓ₀` with one constant for its terms
(`Density.exists_constant_familySum_of_isDressed`), and on a term with large fields pointwise, at
the pending values of the field.

## Main definitions

* `ZeroCouplingSetting.WLConstruction.HasSummedTermBounds`: the bounds of `lem:term-bound` and of
  the leading words on `ℓ₀`, for some summed loop.
* `ZeroCouplingSetting.summedFamilyProperty`: the existence of a summed family, as a property of an
  ensemble at a step of a chain run.

## Main statements

* `ZeroCouplingSetting.WLConstruction.hasSummedTermBounds_of_holdsAtStopping`: the bounds from the
  summed families at the stopping step.
* `ZeroCouplingSetting.exists_forallWLConstructionsBelow_hasSummedTermBounds_of_step`: the bounds
  for every construction with small `γ_♯` and `γ` and the densities of the step, with `C_w` chosen
  before them.

## Implementation notes

* **One loop for both parts.**  The loop is part of the data of the summed terms, so the bounds on
  `ℓ₀` and on the other terms are proved for the same loop, and not separately as for the carried
  loop (`HasTrivialTermBounds`, `HasLargeFieldTermBounds`).
* **What the bounds say.**  `SummedStoppingTermsData` ties the loop to the carried loop only by its
  integrals over each label, and `HasSummedTermBounds` asks for the bounds of one such loop.  On
  every label, `ℓ₀` included, this bounds in effect the expectation `⟨Ŵ_ℓ⟩_ℓ`, which is weaker than
  the pointwise bound of `lem:term-bound` for the quotient `Ξ^𝒞 / Ξ`.  The constant, the leading
  words and the family sum on `ℓ₀` are supplied data too: the statement does not say that they are
  those of [WL], though the proof here takes the leading words of the terms
  (`CoreTerm.leadingWord`).  The estimates at the stopping step read the masses and the numerators
  of the terms only.
* **The quantity `I`** is `I_*(𝒞) + 2 B_E(𝒞)`, as for the carried loop (`HasTrivialTermBounds`).

## References

* [WL] `lem:term-bound`, `eq:term-bound`, `eq:nonvanishing-quantities`, `eq:flat-loop-constant`,
  `thm:inductive-step`, `cor:dressed-every-step`, `thm:stopping-identity`, `app:constants`.
* Supplement `S-prop:ensemble-operation`.
-/

@[expose] public section

noncomputable section

open Set

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ}

/-- To have the sums of the carried loop depends on the observable only, not on the proof that it is
measurable. -/
theorem ParameterConstants.TubeSetting.isSummedLoop_carriedLoop_of_eq {PC : ParameterConstants L}
    {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ}
    {W W₁ : GField G (S.cubeSystem.cellNum 0) → ℂ} {hW : Measurable W} {hW₁ : Measurable W₁}
    {n : ℕ} {hn : n ≤ S.k} {κ Ω : Type*} [MeasurableSpace Ω]
    {k : (S.historyDensity 𝔇 β x n hn).Index → κ}
    {obs : ∀ i, ((S.historyDensity 𝔇 β x n hn).term i).Field → Ω}
    {ℒ : ∀ i, ((S.historyDensity 𝔇 β x n hn).term i).Field → ℂ}
    (h : (S.historyDensity 𝔇 β x n hn).toDensityExpansion.toTermExpansion.IsSummedLoop k obs
      (S.carriedLoop 𝔇 β x W hW n hn) ℒ) (e : W₁ = W) :
    (S.historyDensity 𝔇 β x n hn).toDensityExpansion.toTermExpansion.IsSummedLoop k obs
      (S.carriedLoop 𝔇 β x W₁ hW₁ n hn) ℒ := by
  subst e
  exact h

variable [NeZero L]

namespace ZeroCouplingSetting

/-- **A summed family exists** ([WL] `cor:dressed-every-step` for the summed loops), as a property
of an ensemble at a step of a chain run: there are forms, whose attached groups may be bound to
relic regions, of a loop with the sums of the
carried loop over the terms with one label and one set of retained marks
(`ParameterConstants.ChainRunSetting.IsSummedEndpointFamily`), with the normalisation of the
construction. -/
def summedFamilyProperty (P : ZeroCouplingSetting G L) (Λ : ℝ) : P.ChainRunProperty Λ :=
  fun _ _ _ _ Z c rg q hq E n hn ↦ ∃ F W', Z.IsSummedEndpointFamily c hq E
    G.lieInput_of_compactSpace (rg.ensembleStepFactor Z.setting.K q Z.gbar E n) n hn F W'

/-- The hypothesis `SummedLoopFor` is that summed families exist along the runs
([WL] `cor:dressed-every-step`). -/
theorem holdsAlongRuns_summedFamilyProperty {P : ZeroCouplingSetting G L}
    {C : PreCouplingConstants L} {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {Λ : ℝ} {J : DensityConstructionConstants → Prop}
    {I : FixedNumbers G L → Prop}
    (hs : ParameterConstants.TubeSetting.SummedLoopFor C P eMc O Hc Λ J I) :
    P.HoldsAlongRuns C eMc O Hc J I (P.summedFamilyProperty Λ) := by
  obtain ⟨c, hmono, γs, h⟩ := hs
  exact ⟨c, hmono, γs, h.mono fun γ h hγ Z hd q E rg hZ hκ n hn ↦
    h hγ Z hd q E rg hZ hκ _ n hn⟩

end ZeroCouplingSetting

namespace ParameterConstants.TubeSetting

/-- Transfer a consequence of summed families at stopping to all constructions with the
specified densities and fixed numbers ([WL] `lem:term-bound`, `eq:attached-weight`).
Assume summed families along the runs as in `cor:dressed-every-step`. The conditions of
`lem:cross-total` and `eq:attached-condition` hold at stopping after reducing the coupling
bounds. The common coefficient `C_w = C_fam + 1` is chosen before both bounds. -/
theorem SummedLoopFor.exists_forallWLConstructionsBelow_of_holdsAtStopping
    {P : ZeroCouplingSetting G L} (T : TermConstants) {C : PreCouplingConstants L}
    (hC : C.toConstructionExponents.IsStageZero) {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {Λ : ℝ} (hΛ : 2 ≤ Λ) (hL : blockingThreshold Λ ≤ L)
    {J : DensityConstructionConstants → Prop} {I : FixedNumbers G L → Prop}
    (hs : SummedLoopFor C P eMc O Hc Λ J I)
    (Q : P.WLConstruction T → ℝ → Prop)
    (hQ : ∀ {w : P.WLConstruction T} {c : ℝ → DressedRunConstants Λ w.PC.A₁ w.PC.p₀},
      w.HoldsAtStopping (P.summedFamilyProperty Λ) c → w.HasCrossRatesAtStopping c →
      w.AttachedConditionAtStopping c → w.PC.toConstructionExponents.IsStageZero →
      0 < Λ → MonotoneOn c (Ici 0) → Q w ((c 0).Cfam + 1)) :
    ∃ Cw : ℝ, 1 ≤ Cw ∧ P.ForallWLConstructionsBelow T C eMc O Hc
      (fun w ↦ (∀ K, J K → ∀ p, I p → w.HasDensities K p.core) ∧
        ∀ p, I p → w.HasFixedNumbers p)
      (fun w ↦ Q w Cw) := by
  have hrun := ZeroCouplingSetting.holdsAlongRuns_summedFamilyProperty hs
  obtain ⟨Cfam, hCfam, γs, hγs⟩ :=
    hrun.exists_forallWLConstructionsBelow_holdsAtStopping_and T hC hΛ hL
      (fun w _ _ c ↦ w.AttachedConditionAtStopping c)
      ZeroCouplingSetting.WLConstruction.exists_attachedConditionAtStopping
  refine ⟨Cfam + 1, le_add_of_nonneg_left hCfam, γs, hγs.mono fun _ h w hw hwγ hd ↦ ?_⟩
  obtain ⟨c, hmono, hΦ, hr, hcf, hA⟩ := h w hw hwγ hd
  rw [← hcf 0 le_rfl]
  exact hQ hΦ hr hA (hw.isStageZero hC) (zero_lt_two.trans_le hΛ) hmono

end ParameterConstants.TubeSetting

namespace ZeroCouplingSetting
namespace WLConstruction

variable {P : ZeroCouplingSetting G L} {T : TermConstants}

/-- **The bounds of the terms at the stopping step with a summed loop** ([WL] `lem:term-bound` with
the quantities of `eq:nonvanishing-quantities`, and the bound of the leading words of
`prop:nonvanishing`), with the constant `C_w` of the attached weights: at every torus size and level
with `m_T + q ≥ 1` there are quantities of the stopping step
(`RGConstruction.StoppingQuantities`) such that for every ensemble `𝒞` at a level
`q ≥ q_♯(c_𝒞, ḡ)` with admissible loops and every `K > j_q` there are a loop with the integrals of
the carried loop over each label and its form on `ℓ₀` (`SummedStoppingTermsData`) for which the
labelled terms have the bounds `StoppingTerms.TermBound` and, for loops of small diameter with
`h_y(ḡ) P_q(Cᵢ)² ≤ m_G`, the bound of the leading words (`StoppingTerms.LeadingWordBound`).

It is `HasStoppingTermBounds` with the summed loop in the place of the carried loop. The loop is
existential and is not identified with `Ξ^𝒞 / Ξ`: on every label, `ℓ₀` included, this is in effect
a bound of the expectation of the loop on the term. The constant, the leading words and the family
sum on `ℓ₀` are supplied data, not tied to those of [WL], so that `LeadingWordBound` is about the
supplied leading words. -/
def HasSummedTermBounds (w : P.WLConstruction T) (Λstar Cw : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∃ Q : w.rg.StoppingQuantities Λstar mT q,
    ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (E : Ensemble (2 * L ^ (mT + q)) G),
      E.Admissible Λstar → w.rg.constants.qsharp E.repConst g ≤ q →
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K), ∃ D : w.SummedStoppingTermsData hg hle hK.le E,
        (w.summedStoppingTerms hg hle hmq hK.le E D).TermBound (Q.remainderSum g E.data)
            (Q.insertionTotal g E.data) Cw ∧
          (E.SmallDiameter →
            (∀ p ∈ E.loops, Q.flatRate g * (p.1.perimeter : ℝ) ^ 2 ≤ Q.flatThreshold) →
            (w.summedStoppingTerms hg hle hmq hK.le E D).LeadingWordBound
              (E.loops.map fun p ↦ p.2.repConst * Q.flatRate g * (p.1.perimeter : ℝ) ^ 2).sum)

variable {w : P.WLConstruction T} {Λstar : ℝ} {c : ℝ → DressedRunConstants Λstar w.PC.A₁ w.PC.p₀}

/-- **A summed loop on the labels with forms on the terms of the stopping step**
([WL] `cor:dressed-every-step` at the step `K' = K - j_q` for the summed loops), for an ensemble `𝒞`
on `𝕋_q`: from the summed families at the stopping step there is a loop `W'` with the sums of the
loop carried from the observable `W_𝒞` over the terms of each label, and on every term a form
with the constants `c(c_𝒞)` and the normalisation `∏ᵢ κ^{(q)}_K(Cᵢ, χᵢ)`, whose value is `W'` on
the support. The form reads the outer fields, and its attached groups may be bound to relic
regions (`sec:old-regions`). The finer sums, over the retained marks and against the block field
and the background, are forgotten here (`IsSummedEndpointFamily.isSummedLoop_label`). -/
theorem exists_isSummedLoop_isBoundFormOf_of_holdsAtStopping
    (h : w.HoldsAtStopping (P.summedFamilyProperty Λstar) c) {gbar : ℝ} (hg : 0 < gbar)
    (hle : gbar ≤ w.rg.constants.γ₀) {mT q K : ℕ} (hmq : 1 ≤ mT + q)
    (hK : w.rg.stoppingIndex gbar q < K) (E : Ensemble (2 * L ^ (mT + q)) G)
    (hE : E.Admissible Λstar) (hq : w.rg.constants.qsharp E.repConst gbar ≤ q) :
    ∃ W' : ∀ i, (((w.stoppingChainRunSetting hg hle hK.le hmq).density
        (K - w.rg.stoppingIndex gbar q) le_rfl).term i).Field → ℂ,
      ((w.stoppingChainRunSetting hg hle hK.le hmq).density
        (K - w.rg.stoppingIndex gbar q) le_rfl).toDensityExpansion.toTermExpansion.IsSummedLoop
          (DensityExpansion.labelOf _) (fun _ _ ↦ ())
          ((w.stoppingTubeSetting hg hle mT q K hK.le).carriedLoop
            (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK.le)) (w.flowCoeff hg hle K)
            (w.rg.invSq K gbar) (w.stoppingObservable hg hle hK.le E)
            (measurable_stoppingObservable hK.le E) (K - w.rg.stoppingIndex gbar q) le_rfl) W' ∧
      ∀ i, ∃ F : BoundLoopForm ((w.stoppingChainRunSetting hg hle hK.le hmq).readingTerm
            (K - w.rg.stoppingIndex gbar q) le_rfl i)
          ((w.stoppingTubeSetting hg hle mT q K hK.le).loopPath
            (sub_level_le_stoppingTubeSetting hg hle hmq hK.le) (w.stoppingEnsemble hg hle hK.le E))
          (d := fun j ↦ (w.stoppingEnsemble hg hle hK.le E).loops[j].2.dim)
          (PendingValue G (w.stoppingChainRunSetting hg hle hK.le hmq).setting.cubeSystem),
        F.IsBoundFormOf (fun j ↦ (w.stoppingEnsemble hg hle hK.le E).loops[j].2.toUnitaryRep)
          ((w.stoppingChainRunSetting hg hle hK.le hmq).pendingReading _ le_rfl i)
          ((w.stoppingChainRunSetting hg hle hK.le hmq).measurable_pendingReading _ le_rfl i)
          (c E.repConst).toDressedLoopConstants
          ((w.stoppingTubeSetting hg hle mT q K hK.le).runBounds (c E.repConst) (w.rg.invSq K gbar)
            (w.stoppingEnsemble hg hle hK.le E))
          ((w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.toScales.spacing 0 : ℂ)
          G.lieInput_of_compactSpace
          (E.loops.map fun p ↦ w.rg.normalisation K q gbar p.1 p.2).prod (W' i) := by
  have hcell := cellNum_sub_stoppingTubeSetting (hg := hg) (hle := hle) (mT := mT) hK.le
  obtain ⟨F, W', hF⟩ := h hg hle hmq hK (E.cast hcell) ((E.admissible_cast hcell).2 hE)
    ((E.repConst_cast hcell).symm ▸ hq)
  rw [E.repConst_cast hcell] at hF
  refine ⟨W', ?_, fun i ↦ ⟨F i, ?_⟩⟩
  · exact ParameterConstants.TubeSetting.isSummedLoop_carriedLoop_of_eq hF.isSummedLoop_label
      (E.castObservable_cast hcell _).symm
  · rw [← E.ensembleStepFactor_stop_cast hcell]
    exact hF.isBoundFormOf i

@[deprecated (since := "2027-01-02")]
alias exists_isSummedLoop_isDressed_of_holdsAtStopping :=
  exists_isSummedLoop_isBoundFormOf_of_holdsAtStopping

/-- **[WL] `lem:term-bound` for the summed loop** with `eq:nonvanishing-quantities` and
`eq:flat-loop-constant`, for a construction whose ensembles have summed families at the stopping
step with nondecreasing constants `c(c_𝒞)` which satisfy the conditions of `lem:cross-total` and
`eq:attached-condition` there, with `C_w = C_fam + 1` for the constant `C_fam` of `c(0)`
(`eq:attached-weight`). The quantities are `classQuantities`. -/
theorem hasSummedTermBounds_of_holdsAtStopping
    (h : w.HoldsAtStopping (P.summedFamilyProperty Λstar) c) (hr : w.HasCrossRatesAtStopping c)
    (hA : w.AttachedConditionAtStopping c) (hPC : w.PC.toConstructionExponents.IsStageZero)
    (hΛ : 0 < Λstar) (hmono : MonotoneOn c (Ici 0)) :
    w.HasSummedTermBounds Λstar ((c 0).Cfam + 1) := by
  obtain ⟨B₁, hB₁, hBE⟩ := exists_constBound_stoppingEnsemble_le hPC hΛ hmono
  obtain ⟨B₂, hB₂, hBI⟩ := hr.exists_norm_familySum_le hPC hΛ hmono
  obtain ⟨B₂', hB₂', hBv⟩ := hr.exists_norm_le_of_isBoundFormOf hA hPC hΛ hmono
  obtain ⟨By, hBy, hy⟩ := exists_norm_leadingWord_stoppingEnsemble_sub_one_le w
  refine fun mT q hmq ↦ ⟨classQuantities hPC hmono hB₁ (add_nonneg hB₂ hB₂') hBy mT q,
    fun g hg hle E hE hq K hK ↦ ?_⟩
  obtain ⟨W', hW', hF⟩ :=
    exists_isSummedLoop_isBoundFormOf_of_holdsAtStopping h hg hle hmq hK E hE hq
  have hcB := hBE hg hle hmq hK E
  have hrate := logPowerRate_nonneg 2 w.PC.insertionExponent g
  have hFI := (c E.repConst).insertionFactor_nonneg
  have hκ := E.prod_normalisation_ne_zero w.rg K q g
  -- one constant for the forms of the terms of `ℓ₀`, which have no bound groups
  obtain ⟨Ec, s, hEc, hs, hsI⟩ := Density.exists_constant_familySum_of_isDressed _ le_rfl W' hκ
    ((w.stoppingTubeSetting hg hle mT q K hK.le).runBounds_nonneg (c E.repConst) (w.rg.invSq K g)
      (w.stoppingEnsemble hg hle hK.le E) le_rfl).constBound fun i hi ↦
    have ⟨F, hF⟩ := hF i
    have hFi := ParameterConstants.ChainRunSetting.isEndpointFormOf_onTerm_of_isBoundFormOf hi hF
    have hFd := hFi.isFullyDressed.isDressed
    ⟨_, hFd, fun y hy ↦ ⟨hFi.value_eq y hy, hBI hg hle hmq hK E hq
      ⟨_, le_rfl, Nat.sub_pos_of_lt hK, i, y, hy⟩ rfl hi hFd⟩⟩
  let D : w.SummedStoppingTermsData hg hle hK.le E := {
    loop := W'
    isSummedLoop := hW'
    loopConstant := Ec
    leadingWord p := CoreTerm.leadingWord _ _ _ p.2
    familySum := s
    loop_trivialTerm p _ := hs p }
  have htriv : (w.summedStoppingTerms hg hle hmq hK.le E D).TrivialTermBound
      ((c E.repConst).remainderFactor * (B₁ * logPowerRate 2 (6 * w.PC.p₀) g) * E.perimeterSum)
      ((c E.repConst).insertionFactor * ((B₂ + B₂') * logPowerRate 2 w.PC.insertionExponent g) *
        E.perimeterSum + 2 * ((c E.repConst).remainderFactor *
          (B₁ * logPowerRate 2 (6 * w.PC.p₀) g) * E.perimeterSum)) := by
    refine ⟨hEc.trans hcB, fun p _ ↦ ?_, fun p hp ↦
      (hsI p hp).trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)⟩
    · exact CoreTerm.norm_leadingWord_le_one _
        (fun j : Fin (w.stoppingEnsemble hg hle hK.le E).loops.length ↦
          (w.stoppingEnsemble hg hle hK.le E).loops[j].2.toUnitaryRep) _ p.2
    · gcongr
      · exact le_add_of_nonneg_right hB₂'
      · exact hcB
  have hlarge : (w.summedStoppingTerms hg hle hmq hK.le E D).LargeFieldTermBound
      ((c E.repConst).remainderFactor * (B₁ * logPowerRate 2 (6 * w.PC.p₀) g) * E.perimeterSum)
      ((c E.repConst).insertionFactor * ((B₂ + B₂') * logPowerRate 2 w.PC.insertionExponent g) *
        E.perimeterSum) ((c 0).Cfam + 1) := by
    refine ParameterConstants.TubeSetting.largeFieldTermBound_summedStoppingTerms _ _ _ _ _ _ hκ _ _
      D fun i _ y hy ↦ ?_
    obtain ⟨F, hFb⟩ := hF i
    refine (hBv hg hle hmq hK E hq
      ⟨_, le_rfl, Nat.sub_pos_of_lt hK, i, y, hy⟩ rfl
        (R := PendingValue G (w.stoppingChainRunSetting hg hle hK.le hmq).setting.cubeSystem)
        hFb).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (add_le_add hcB ?_)) (Real.exp_pos _).le) (norm_nonneg _))
    gcongr
    exact le_add_of_nonneg_left hB₂
  refine ⟨D, ?_, fun hsmall hflat p hp ↦ hy hg hle hmq hK E hsmall hflat
    ⟨_, le_rfl, Nat.sub_pos_of_lt hK, p.1.1, p.2, hp⟩ rfl
    (Label.noLargeFields_iff_eq_top.2 (congrArg Subtype.val p.1.2))⟩
  rw [classQuantities_remainderSum, classQuantities_insertionTotal, E.repConst_data,
    E.perimeterSum_data]
  refine htriv.termBound (hlarge.mono le_rfl (le_add_of_nonneg_right ?_))
    (add_nonneg (c 0).Cfam_nonneg zero_le_one)
  have := (c E.repConst).remainderFactor_nonneg
  have := logPowerRate_nonneg 2 (6 * w.PC.p₀) g
  positivity

end WLConstruction

open ParameterConstants.TubeSetting

/-- **[WL] `lem:term-bound` with the summed loop for every construction** with given constants of
stage 0, a small bound `γ_♯`, a small `γ`, the densities of the step and the numbers `K_m`, `a_⋆`,
`s`, `M₀` of the run data, for `Λ_* ≥ 2` and `L ≥ L₀(Λ_*)`: if the summed loops are dressed along
the runs (`SummedLoopFor`, assumed here, expected from `thm:inductive-step`), there is `C_w ≥ 1`,
chosen before `γ_♯` and `γ`, such that these constructions have
`ZeroCouplingSetting.WLConstruction.HasSummedTermBounds` with `C_w`. It is `C_w = C_fam + 1`
(`eq:attached-weight`), with the constant `C_fam` of the class, which does not depend on `c_𝒞`. -/
theorem exists_forallWLConstructionsBelow_hasSummedTermBounds_of_step
    (P : ZeroCouplingSetting G L) (T : TermConstants) (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) {Λstar : ℝ} (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) (J : DensityConstructionConstants → Prop)
    (I : FixedNumbers G L → Prop) (hs : SummedLoopFor C P eMc O Hc Λstar J I) :
    ∃ Cw : ℝ, 1 ≤ Cw ∧ P.ForallWLConstructionsBelow T C eMc O Hc
      (fun w ↦ (∀ K, J K → ∀ p, I p → w.HasDensities K p.core) ∧
        ∀ p, I p → w.HasFixedNumbers p)
      (·.HasSummedTermBounds Λstar Cw) :=
  hs.exists_forallWLConstructionsBelow_of_holdsAtStopping T hC hΛ hL
    (fun w ↦ w.HasSummedTermBounds Λstar) WLConstruction.hasSummedTermBounds_of_holdsAtStopping

end ZeroCouplingSetting

end CoreLean.WilsonLoop
