module

public import CoreLean.WilsonLoop.Proof.DressedAtStopping
public import CoreLean.WilsonLoop.Proof.EnsembleCast
public import CoreLean.WilsonLoop.Proof.InsertionTotalRate
public import CoreLean.WilsonLoop.Proof.LeadingWordStopping
public import CoreLean.WilsonLoop.Proof.RemainderSum
public import CoreLean.WilsonLoop.Proof.StoppingQuantitiesRate
public import CoreLean.WilsonLoop.Proof.StoppingTermSplit
public import CoreLean.WilsonLoop.Proof.StoppingTermsDataDressed

/-!
# The bounds of the term `ℓ₀` at the stopping step

[WL] `lem:term-bound` on the term `ℓ₀` without large fields, with the quantities of
`eq:nonvanishing-quantities`, and the bound of the leading words in the proof of `prop:nonvanishing`
(`eq:flat-loop-constant`), for a construction of [WL] whose ensembles are dressed at the stopping
step (`ZeroCouplingSetting.WLConstruction.IsDressedAtStopping`).  With `K' = K - j_q`, the exponents
`m' = r + 7p₀ + r_F + 1`, `m = 2r + p₀ + r_F + 1` and the constants `c = c(c_𝒞)` of the class,

* `|E_const| ≤ B_E(𝒞) = F_E(c) B ḡ² (1 + log ḡ⁻²)^{6p₀} P_q(𝒞)` (`cor:remainder-sum`);
* the sum over the nonempty families is at most `e^I - 1` with
  `I = F_I(c) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞) + 2 B_E(𝒞)` (`eq:insertion-total`);
* the leading words are within `∑ᵢ c_{πᵢ} B ḡ (1 + log ḡ⁻²)^m P_q(Cᵢ)²` of `1` for loops of small
  diameter (`lem:flat-holonomy` at the background).

## Main statements

* `ZeroCouplingSetting.WLConstruction.IsDressedAtStopping.exists_trivialTermBound`: the first two.
* `ZeroCouplingSetting.WLConstruction.exists_norm_leadingWord_stoppingEnsemble_sub_one_le`: the
  third, for every construction.
* `ZeroCouplingSetting.WLConstruction.IsDressedAtStopping.hasTrivialTermBounds`: the bounds with
  the quantities of the stopping step.

## Implementation notes

* **`I_*(𝒞) + 2 B_E(𝒞)`.**  Several terms of the density carry the label of `ℓ₀`, each with a
  constant `|E_i| ≤ B_E(𝒞)` of its own, where the data have one.  The differences of the constants,
  at most `2 B_E(𝒞)`, go into the sum over the families
  (`ParameterConstants.TubeSetting.exists_stoppingTermsData_of_isDressed`).  Both parts have a
  nondecreasing factor and a rate which tends to zero, as `eq:nonvanishing-quantities` asks.
* **No attached groups.**  The class of the dressed loops does not contain yet the bounds of the
  attached groups (`eq:carry-product`).  They do not enter: the class is read only on the terms with
  the label of `ℓ₀`, which have no large-field regions (`Label.NoLargeFields`), so that the set of
  the attached groups is empty (`Proof/DressedLoopClass.lean`, "The gate").
* **The order of the constants.**  The numbers `B` depend on the constants at `γ` and on the
  constants `c(0)` of the class, and not on `ḡ`, `K`, `q`, `m_T` and `𝒞`; `c_𝒞` enters through the
  factors only.  The bound `γ_♯` is chosen before.

## References

* [WL] `lem:term-bound`, `eq:nonvanishing-quantities`, `cor:remainder-sum`, `eq:insertion-total`,
  `eq:flat-loop-constant`, `lem:flat-holonomy`, `prop:nonvanishing`, `cor:dressed-every-step`,
  `app:constants`.
-/

@[expose] public section

noncomputable section

open Filter Set

open scoped Topology

namespace CoreLean.WilsonLoop.ZeroCouplingSetting.WLConstruction

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]

variable {P : ZeroCouplingSetting G L} {T : TermConstants} {w : P.WLConstruction T}

variable {Λstar : ℝ} {c : ℝ → DressedRunConstants Λstar w.PC.A₁ w.PC.p₀}

/-- **[WL] `lem:term-bound` on `ℓ₀`** with `cor:remainder-sum` and `eq:insertion-total`: for a
construction whose ensembles are dressed at the stopping step with the nondecreasing constants
`c(c_𝒞)` there are numbers `B₁, B₂ ≥ 0` such that at every level `q ≥ q_♯(c_𝒞, ḡ)`, for every
ensemble `𝒞` of admissible loops, every `K > j_q` and every coefficient `C ≥ 0` there are data of
the form of the loop on `ℓ₀`, with the costs `C L⁴ (M R_n)⁴` and the leading words of the terms, for
which `StoppingTerms.TrivialTermBound` holds with
`B_E(𝒞) = F_E(c(c_𝒞)) B₁ ḡ² (1 + log ḡ⁻²)^{6p₀} P_q(𝒞)` and
`I = F_I(c(c_𝒞)) B₂ ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞) + 2 B_E(𝒞)`.  The class of the dressed loops is
read on terms without large-field regions only, which have no attached groups. -/
theorem IsDressedAtStopping.exists_trivialTermBound (h : w.IsDressedAtStopping c)
    (hPC : w.PC.toConstructionExponents.IsStageZero) (hΛ : 0 < Λstar)
    (hmono : MonotoneOn c (Ici 0)) :
    ∃ B₁ B₂ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ ∀ {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) {mT q K : ℕ}
      (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex g q < K) (E : Ensemble (2 * L ^ (mT + q)) G),
      E.Admissible Λstar → w.rg.constants.qsharp E.repConst g ≤ q → ∀ {C : ℝ}, 0 ≤ C →
      ∃ D : w.StoppingTermsData hg hle hK.le E,
        (∀ n, D.attachedConst n =
          C * ((w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.L ^ 4 *
            ((w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.M *
              (w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.R n) ^ 4)) ∧
        (w.stoppingTerms hg hle hmq hK.le E D).TrivialTermBound
          ((c E.repConst).remainderFactor * (B₁ * logPowerRate 2 (6 * w.PC.p₀) g) * E.perimeterSum)
          ((c E.repConst).insertionFactor * (B₂ * logPowerRate 2 w.PC.insertionExponent g) *
              E.perimeterSum + 2 * ((c E.repConst).remainderFactor *
                (B₁ * logPowerRate 2 (6 * w.PC.p₀) g) * E.perimeterSum)) ∧
        ∀ p, D.leadingWord p = CoreTerm.leadingWord _
          (fun i : Fin (w.stoppingEnsemble hg hle hK.le E).loops.length ↦
            (w.stoppingEnsemble hg hle hK.le E).loops[i].2.toUnitaryRep)
          ((w.stoppingTubeSetting hg hle mT q K hK.le).loopPath
            (sub_level_le_stoppingTubeSetting hg hle hmq hK.le) (w.stoppingEnsemble hg hle hK.le E))
          p.2 := by
  obtain ⟨B₁, hB₁, hBE⟩ :=
    ParameterConstants.TubeSetting.exists_constBound_runBounds_le_sq_mul_log (G := G) hPC hΛ (c 0)
  obtain ⟨B₂, hB₂, hBI⟩ :=
    ParameterConstants.ChainRunSetting.exists_norm_familySum_stoppingIndex_le hPC hΛ (c 0) P
      w.eMc w.O w.Hc
  refine ⟨B₁, B₂, hB₁, hB₂, fun {g} hg hle {mT q K} hmq hK E hE hq {C} hC ↦ ?_⟩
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
  obtain ⟨D, hDA, hDc, hDs, hDw⟩ := Z.setting.exists_stoppingTermsData_of_isDressed Z.runData
    Z.run.β Z.run.x _ (measurable_stoppingObservable hK.le E)
    (E.prod_normalisation_ne_zero w.rg K q g)
    (I := (c E.repConst).insertionFactor * (B₂ * logPowerRate 2 w.PC.insertionExponent g) *
      E.perimeterSum)
    (Z.setting.runBounds_nonneg (c E.repConst) Z.run.x E' le_rfl).constBound hC fun i hi ↦ by
      obtain ⟨F, hF, hval⟩ := h.isDressedAt hg hle hmq hK E hE hq i
      refine ⟨F, hF, fun y hy ↦ ⟨hval y hy, ?_⟩⟩
      have := hBI (c E.repConst) hc Z (q := q) (by rwa [hidx])
        (by rw [hidx]; exact h.one_le_νx hg hle hK E.repConst_nonneg hq)
        (by rw [hidx]; exact h.one_le_ν hg hle hK E.repConst_nonneg hq)
        ⟨_, le_rfl, Nat.sub_pos_of_lt hK, i, y, hy⟩ (by rw [hidx]; rfl) hi Z.isHistory hF
      rwa [hu, ← hEP]
  refine ⟨D, hDA, ⟨hDc.trans hcB, fun p _ ↦ ?_, fun p hp ↦ ?_⟩, hDw⟩
  · exact (congrArg norm (hDw p)).trans_le (CoreTerm.norm_leadingWord_le_one _ _ _ _)
  · refine (hDs p hp).trans (sub_le_sub_right (Real.exp_le_exp.2 ?_) 1)
    gcongr

/-- **The leading words on `ℓ₀` for loops of small diameter** ([WL] `eq:flat-loop-constant`, with
the rate `h_y` of `eq:nonvanishing-quantities`): for every construction there is `B ≥ 0` such that
on the support of `ℓ₀` at the stopping step the leading words of an ensemble of loops of small
diameter with `B ḡ (1 + log ḡ⁻²)^m P_q(Cᵢ)² ≤ min(1/10, r_G)` are within
`∑ᵢ c_{πᵢ} B ḡ (1 + log ḡ⁻²)^m P_q(Cᵢ)²` of `1`. -/
theorem exists_norm_leadingWord_stoppingEnsemble_sub_one_le (w : P.WLConstruction T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) {mT q K : ℕ}
      (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex g q < K) (E : Ensemble (2 * L ^ (mT + q)) G),
      E.SmallDiameter → (∀ p ∈ E.loops, B * logPowerRate 1 w.PC.leadingWordExponent g *
        (p.1.perimeter : ℝ) ^ 2 ≤ min (1 / 10) P.r) →
      ∀ z : (w.stoppingChainRunSetting hg hle hK.le hmq).TermField,
        z.n = K - w.rg.stoppingIndex g q → z.term.label.NoLargeFields →
        ‖z.term.leadingWord
          (fun i : Fin (w.stoppingEnsemble hg hle hK.le E).loops.length ↦
            (w.stoppingEnsemble hg hle hK.le E).loops[i].2.toUnitaryRep)
          ((w.stoppingChainRunSetting hg hle hK.le hmq).setting.loopPath
            (sub_level_le_stoppingTubeSetting hg hle hmq hK.le) (w.stoppingEnsemble hg hle hK.le E))
          z.y - 1‖ ≤ (E.loops.map fun p ↦ p.2.repConst *
            (B * logPowerRate 1 w.PC.leadingWordExponent g) * (p.1.perimeter : ℝ) ^ 2).sum := by
  obtain ⟨B, hB0, hB⟩ :=
    ParameterConstants.ChainRunSetting.exists_norm_leadingWord_sub_one_stoppingIndex_le P
      w.eMc w.O w.Hc
  refine ⟨B, hB0, fun {g} hg hle {mT q K} hmq hK E hsmall hflat z hz hZ ↦ ?_⟩
  have hcell := cellNum_sub_stoppingTubeSetting (hg := hg) (hle := hle) (mT := mT) hK.le
  have hidx := stoppingIndex_stoppingTubeSetting (hg := hg) (hle := hle) (mT := mT) hK.le
  rw [logPowerRate_eq 1 _ hg (ConstructionConstants.lt_one (w.le_γ₀ hle)).le, pow_one] at hflat ⊢
  refine (hB (w.stoppingChainRunSetting hg hle hK.le hmq) (q := q) (hidx.trans_lt hK) z
    (hz.trans (congrArg (K - ·) hidx.symm)) hZ (sub_level_le_stoppingTubeSetting hg hle hmq hK.le)
    ((E.smallDiameter_cast hcell).2 hsmall)
    ((E.forall_perimeter_cast hcell fun m ↦ B * (g * (1 + Real.log (g ^ (-2 : ℤ))) ^
      w.PC.leadingWordExponent) * (m : ℝ) ^ 2 ≤ min (1 / 10) P.r).2 hflat)).trans_eq ?_
  exact E.sum_loops_cast hcell fun t m ↦ t * (B * (g *
    (1 + Real.log (g ^ (-2 : ℤ))) ^ w.PC.leadingWordExponent)) * (m : ℝ) ^ 2

/-- **The bounds on the term `ℓ₀` for a construction whose ensembles are dressed at the stopping
step** ([WL] `lem:term-bound` on `ℓ₀`, `eq:nonvanishing-quantities`, `eq:flat-loop-constant`): the
quantities of the stopping step (`RGConstruction.StoppingQuantities.ofRates`) are formed with the
factors `F_E(c(c_𝒞))`, `F_I(c(c_𝒞))` and the rates `B ḡ² (1 + log ḡ⁻²)^{6p₀}`,
`B ḡ² (1 + log ḡ⁻²)^{m'}`, `B ḡ (1 + log ḡ⁻²)^m`. -/
theorem IsDressedAtStopping.hasTrivialTermBounds (h : w.IsDressedAtStopping c)
    (hPC : w.PC.toConstructionExponents.IsStageZero) (hΛ : 0 < Λstar)
    (hmono : MonotoneOn c (Ici 0)) : w.HasTrivialTermBounds Λstar := by
  obtain ⟨B₁, B₂, hB₁, hB₂, hB⟩ := h.exists_trivialTermBound hPC hΛ hmono
  obtain ⟨By, hBy, hy⟩ := exists_norm_leadingWord_stoppingEnsemble_sub_one_le w
  have hp₀ : 0 ≤ 6 * w.PC.p₀ := by linarith [hPC.thirtySeven_div_two_lt_p₀]
  have hrE := isStoppingRate_logPowerRate (fun t ↦ (c t).remainderFactor_nonneg)
    (DressedRunConstants.monotone_remainderFactor.comp_monotoneOn hmono) hB₁ two_ne_zero hp₀
  have hrI := isStoppingRate_logPowerRate (fun t ↦ (c t).insertionFactor_nonneg)
    (DressedRunConstants.monotone_insertionFactor.comp_monotoneOn hmono) hB₂ two_ne_zero
    w.PC.insertionExponent_nonneg
  have hry := isStoppingRate_logPowerRate (F := 0) (fun _ ↦ le_rfl) monotoneOn_const hBy
    one_ne_zero w.PC.leadingWordExponent_nonneg
  refine fun mT q hmq ↦ ⟨.ofRates hrE hrI hry.rate_nonneg hry.tendsto_rate
    (mG := min (1 / 10) P.r) (lt_min (by norm_num) P.isLogRadius.pos),
    fun g hg hle E hE hq K hK C hC ↦ ?_⟩
  obtain ⟨D, hDA, hD, hDw⟩ := hB hg hle hmq hK E hE hq hC
  refine ⟨D, hDA, ?_, fun hsmall hflat p hp ↦ ?_⟩
  · simpa only [RGConstruction.StoppingQuantities.ofRates, E.repConst_data, E.perimeterSum_data]
      using hD
  · refine (congrArg (‖· - 1‖) (hDw p)).trans_le ?_
    exact hy hg hle hmq hK E hsmall hflat ⟨_, le_rfl, Nat.sub_pos_of_lt hK, p.1.1, p.2, hp⟩ rfl
      (Label.noLargeFields_iff_eq_top.2 (congrArg Subtype.val p.1.2))

end CoreLean.WilsonLoop.ZeroCouplingSetting.WLConstruction
