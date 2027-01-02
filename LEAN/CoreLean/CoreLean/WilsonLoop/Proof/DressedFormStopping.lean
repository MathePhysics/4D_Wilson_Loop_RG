module

public import CoreLean.WilsonLoop.Proof.BoundLoopForm
public import CoreLean.WilsonLoop.Proof.DressedAtStoppingConstants
public import CoreLean.WilsonLoop.Proof.InsertionTotalRate
public import CoreLean.WilsonLoop.Proof.LargeFieldTermBound
public import CoreLean.WilsonLoop.Proof.LeadingWordStopping
public import CoreLean.WilsonLoop.Proof.RemainderSum
public import CoreLean.WilsonLoop.Proof.StoppingQuantitiesRate

/-!
# The bounds of one dressed form at the stopping step

[WL] `lem:term-bound` bounds the dressed loop of a term of the stopping step `K' = K - j_q`.  Its
proof reads the form of the loop on the term, and not how the loop was obtained.  This file states
the three bounds for any form of the class (`DressedLoopForm.IsDressed`) on a term of the run of
the target of a construction of [WL], with the constants `c = c(c_𝒞)` and the bounds of the run:

* `E_const` is bounded by `F_E(c) B ḡ² (1 + log ḡ⁻²)^{6p₀} P_q(𝒞)` (`cor:remainder-sum`);
* on a term without large fields the sum over the nonempty families is at most `e^I - 1`, with
  `I = F_I(c) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)` (`eq:insertion-total`);
* on every term the value is at most `|κ₀| e^{B_E + I} e^{(C_fam + 1) V}`, with the total history
  volume `V` of the label (`eq:carry-product`, `eq:attached-condition`).

They serve the carried loops of the terms of the run (`Proof/TrivialTermBounds.lean`,
`Proof/LargeFieldTermStopping.lean`) and the summed loops (`Proof/SummedTermBounds.lean`).

## Main definitions

* `ZeroCouplingSetting.WLConstruction.classQuantities`: the quantities of the stopping step formed
  with the factors of the class.

## Main statements

* `ZeroCouplingSetting.WLConstruction.exists_constBound_stoppingEnsemble_le`,
  `ZeroCouplingSetting.WLConstruction.HasCrossRatesAtStopping.exists_norm_familySum_le`,
  `ZeroCouplingSetting.WLConstruction.HasCrossRatesAtStopping.exists_norm_value_le`: the three
  bounds.
* `ZeroCouplingSetting.WLConstruction.HasCrossRatesAtStopping.exists_norm_le_of_isBoundFormOf`:
  the last bound for forms whose groups may be bound to relic regions (`sec:old-regions`).

## References

* [WL] `lem:term-bound`, `cor:remainder-sum`, `eq:insertion-total`, `eq:carry-product`,
  `eq:attached-condition`, `lem:cross-total`, `eq:nonvanishing-quantities`.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace CoreLean.WilsonLoop.ZeroCouplingSetting.WLConstruction

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} {w : P.WLConstruction T}
  {Λstar : ℝ} {c : ℝ → DressedRunConstants Λstar w.PC.A₁ w.PC.p₀}

/-! ### The three bounds -/

/-- **[WL] `cor:remainder-sum` at the stopping step of a construction**: for constants `c(t)` of the
class which are nondecreasing in `t` there is `B ≥ 0` such that the bound of `|E_const|` in the
class at the step `K'` is at most `F_E(c(c_𝒞)) B ḡ² (1 + log ḡ⁻²)^{6p₀} P_q(𝒞)`, for every
ensemble `𝒞` and every target. -/
theorem exists_constBound_stoppingEnsemble_le
    (hPC : w.PC.toConstructionExponents.IsStageZero) (hΛ : 0 < Λstar)
    (hmono : MonotoneOn c (Ici 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) {mT q K : ℕ}
      (_ : 1 ≤ mT + q) (hK : w.rg.stoppingIndex g q < K) (E : Ensemble (2 * L ^ (mT + q)) G),
      ((w.stoppingTubeSetting hg hle mT q K hK.le).runBounds (c E.repConst) (w.rg.invSq K g)
        (w.stoppingEnsemble hg hle hK.le E) (K - w.rg.stoppingIndex g q)).constBound ≤
      (c E.repConst).remainderFactor * (B * logPowerRate 2 (6 * w.PC.p₀) g) *
        E.perimeterSum := by
  obtain ⟨B, hB, hBE⟩ :=
    ParameterConstants.TubeSetting.exists_constBound_runBounds_le_sq_mul_log (G := G) hPC hΛ (c 0)
  refine ⟨B, hB, fun {g} hg hle {mT q K} hmq hK E ↦ ?_⟩
  have hEP : (w.stoppingEnsemble hg hle hK.le E).perimeterSum = E.perimeterSum :=
    E.perimeterSum_cast _
  rw [logPowerRate_eq 2 _ hg (ConstructionConstants.lt_one (w.le_γ₀ hle)).le, ← hEP]
  exact hBE (c E.repConst) (hmono self_mem_Ici E.repConst_nonneg E.repConst_nonneg)
    (w.stoppingTubeSetting hg hle mT q K hK.le)
    (w.stoppingChainRunSetting hg hle hK.le hmq).isHistory
    (sub_level_le_stoppingTubeSetting hg hle hmq hK.le) le_rfl
    (Nat.sub_le_sub_left (w.level_le_stoppingIndex hg hle q) K) _

/-- **[WL] `lem:term-bound`, the sum over the families on a term without large fields**, with
`eq:insertion-total` and `eq:nonvanishing-quantities`: for constants `c(t)` of the class which are
nondecreasing in `t` and have the conditions of `lem:cross-total` there is `B ≥ 0` such that at
every level `q ≥ q_♯(c_𝒞, ḡ)` and every `K > j_q`, for every form of the class with the constants
`c(c_𝒞)` on a term of the step `K'` without large fields, at every field of its support the sum
over the nonempty families is at most `e^I - 1` with
`I = F_I(c(c_𝒞)) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)`. -/
theorem HasCrossRatesAtStopping.exists_norm_familySum_le (h : w.HasCrossRatesAtStopping c)
    (hPC : w.PC.toConstructionExponents.IsStageZero) (hΛ : 0 < Λstar)
    (hmono : MonotoneOn c (Ici 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) {mT q K : ℕ}
      (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex g q < K) (E : Ensemble (2 * L ^ (mT + q)) G),
      w.rg.constants.qsharp E.repConst g ≤ q →
      ∀ z : (w.stoppingChainRunSetting hg hle hK.le hmq).TermField,
        z.n = K - w.rg.stoppingIndex g q → z.term.label.NoLargeFields →
      ∀ {d : Fin (w.stoppingEnsemble hg hle hK.le E).loops.length → ℕ}
        {π : ∀ i, UnitaryRep G (d i)}
        {F : DressedLoopForm z.term ((w.stoppingTubeSetting hg hle mT q K hK.le).loopPath
          (sub_level_le_stoppingTubeSetting hg hle hmq hK.le) (w.stoppingEnsemble hg hle hK.le E))
          (d := d)} {a : ℂ} {hG : G.LieInput},
        F.IsDressed π (c E.repConst).toDressedLoopConstants
          ((w.stoppingTubeSetting hg hle mT q K hK.le).runBounds (c E.repConst) (w.rg.invSq K g)
            (w.stoppingEnsemble hg hle hK.le E) z.n) a hG →
        ‖F.familySum π a hG z.y‖ ≤ Real.exp ((c E.repConst).insertionFactor *
          (B * logPowerRate 2 w.PC.insertionExponent g) * E.perimeterSum) - 1 := by
  obtain ⟨B, hB, hBI⟩ :=
    ParameterConstants.ChainRunSetting.exists_norm_familySum_stoppingIndex_le hPC hΛ (c 0) P
      w.eMc w.O w.Hc
  refine ⟨B, hB, fun {g} hg hle {mT q K} hmq hK E hq z hz hℓ d π F a hG hF ↦ ?_⟩
  have hidx := stoppingIndex_stoppingTubeSetting (hg := hg) (hle := hle) (mT := mT) hK.le
  have hEP : (w.stoppingEnsemble hg hle hK.le E).perimeterSum = E.perimeterSum :=
    E.perimeterSum_cast _
  rw [logPowerRate_eq 2 _ hg (ConstructionConstants.lt_one (w.le_γ₀ hle)).le, ← hEP]
  exact hBI (c E.repConst) (hmono self_mem_Ici E.repConst_nonneg E.repConst_nonneg)
    (w.stoppingChainRunSetting hg hle hK.le hmq) (q := q) (hidx.trans_lt hK)
    (hidx.symm ▸ h.one_le_νx hg hle hK E.repConst_nonneg hq)
    (hidx.symm ▸ h.one_le_ν hg hle hK E.repConst_nonneg hq) z
    (hz.trans (congrArg (K - ·) hidx.symm)) hℓ
    (w.stoppingChainRunSetting hg hle hK.le hmq).isHistory hF

/-- **[WL] `eq:insertion-total` at the stopping step for the ordinary insertion bounds**: for
constants `c(t)` of the class which are nondecreasing in `t` and have the conditions of
`lem:cross-total` there is `B ≥ 0` such that at every level `q ≥ q_♯(c_𝒞, ḡ)` and every `K > j_q`,
at every field of the support of every term of the step `K'`, the right sides of
`eq:insertion-bound` with the constants of `ℓ₀` and of `eq:cross-bound` add up to at most
`F_I(c(c_𝒞)) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)`. No form enters. -/
theorem HasCrossRatesAtStopping.exists_sum_ordinaryInsertionBound_le
    (h : w.HasCrossRatesAtStopping c) (hPC : w.PC.toConstructionExponents.IsStageZero)
    (hΛ : 0 < Λstar) (hmono : MonotoneOn c (Ici 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) {mT q K : ℕ}
      (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex g q < K) (E : Ensemble (2 * L ^ (mT + q)) G),
      w.rg.constants.qsharp E.repConst g ≤ q →
      ∀ z : (w.stoppingChainRunSetting hg hle hK.le hmq).TermField,
        z.n = K - w.rg.stoppingIndex g q →
        ∑ 𝔫 ∈ loopTraversals ((w.stoppingTubeSetting hg hle mT q K hK.le).loopPath
              (sub_level_le_stoppingTubeSetting hg hle hmq hK.le)
              (w.stoppingEnsemble hg hle hK.le E))
            ((w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.L ^ z.n),
            ordinaryInsertionBound (c E.repConst).toDressedLoopConstants
              ((w.stoppingTubeSetting hg hle mT q K hK.le).runBounds (c E.repConst)
                (w.rg.invSq K g) (w.stoppingEnsemble hg hle hK.le E) z.n) z.term.label
              ((w.stoppingTubeSetting hg hle mT q K hK.le).loopPath
                (sub_level_le_stoppingTubeSetting hg hle hmq hK.le)
                (w.stoppingEnsemble hg hle hK.le E)) (z.term.backgroundField z.y) 𝔫 +
          ∑ j ∈ Finset.Icc 1 z.n,
            ((w.stoppingTubeSetting hg hle mT q K hK.le).runBounds (c E.repConst)
              (w.rg.invSq K g) (w.stoppingEnsemble hg hle hK.le E) z.n).crossGrowth j *
            ((w.stoppingTubeSetting hg hle mT q K hK.le).runBounds (c E.repConst)
              (w.rg.invSq K g) (w.stoppingEnsemble hg hle hK.le E) z.n).crossBound j ≤
        (c E.repConst).insertionFactor * (B * logPowerRate 2 w.PC.insertionExponent g) *
          E.perimeterSum := by
  obtain ⟨B, hB, hBI⟩ :=
    ParameterConstants.ChainRunSetting.exists_regularInsertionTotal_stoppingIndex_le hPC hΛ (c 0)
      P w.eMc w.O w.Hc
  refine ⟨B, hB, fun {g} hg hle {mT q K} hmq hK E hq z hz ↦ ?_⟩
  have hidx := stoppingIndex_stoppingTubeSetting (hg := hg) (hle := hle) (mT := mT) hK.le
  have hEP : (w.stoppingEnsemble hg hle hK.le E).perimeterSum = E.perimeterSum :=
    E.perimeterSum_cast _
  rw [logPowerRate_eq 2 _ hg (ConstructionConstants.lt_one (w.le_γ₀ hle)).le, ← hEP]
  exact hBI (c E.repConst) (hmono self_mem_Ici E.repConst_nonneg E.repConst_nonneg)
    (w.stoppingChainRunSetting hg hle hK.le hmq) (q := q)
    (hidx.trans_lt hK) (hidx.symm ▸ h.one_le_νx hg hle hK E.repConst_nonneg hq)
    (hidx.symm ▸ h.one_le_ν hg hle hK E.repConst_nonneg hq) z
    (hz.trans (congrArg (K - ·) hidx.symm))
    (w.stoppingChainRunSetting hg hle hK.le hmq).isHistory
    (sub_level_le_stoppingTubeSetting hg hle hmq hK.le)

/-- **[WL] `lem:term-bound` for the value of a form on any term of the stopping step**
(`eq:term-bound`, with `eq:carry-product` and `eq:attached-condition`): for constants `c(t)` of the
class which are nondecreasing in `t`, have the conditions of `lem:cross-total` and satisfy
`eq:attached-condition` through the stopping step there is `B ≥ 0` such that at every level
`q ≥ q_♯(c_𝒞, ḡ)` and every `K > j_q`, every form of the class with the constants `c(c_𝒞)` on a
term of the step `K'` is at most `|κ₀| e^{B_E + I} e^{(C_fam + 1) V}` at every field of the support,
where `B_E` is the bound of `|E_const|` in the class,
`I = F_I(c(c_𝒞)) B ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞)`, `C_fam` is the constant of `c(0)` and `V` the
total history volume of the label. -/
theorem HasCrossRatesAtStopping.exists_norm_value_le (h : w.HasCrossRatesAtStopping c)
    (hA : w.AttachedConditionAtStopping c) (hPC : w.PC.toConstructionExponents.IsStageZero)
    (hΛ : 0 < Λstar) (hmono : MonotoneOn c (Ici 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) {mT q K : ℕ}
      (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex g q < K) (E : Ensemble (2 * L ^ (mT + q)) G),
      w.rg.constants.qsharp E.repConst g ≤ q →
      ∀ z : (w.stoppingChainRunSetting hg hle hK.le hmq).TermField,
        z.n = K - w.rg.stoppingIndex g q →
      ∀ {d : Fin (w.stoppingEnsemble hg hle hK.le E).loops.length → ℕ}
        {π : ∀ i, UnitaryRep G (d i)}
        {F : DressedLoopForm z.term ((w.stoppingTubeSetting hg hle mT q K hK.le).loopPath
          (sub_level_le_stoppingTubeSetting hg hle hmq hK.le) (w.stoppingEnsemble hg hle hK.le E))
          (d := d)} {a : ℂ} {hG : G.LieInput} (κ₀ : ℂ),
        F.IsDressed π (c E.repConst).toDressedLoopConstants
          ((w.stoppingTubeSetting hg hle mT q K hK.le).runBounds (c E.repConst) (w.rg.invSq K g)
            (w.stoppingEnsemble hg hle hK.le E) z.n) a hG →
        ‖F.value π a hG κ₀ z.y‖ ≤ ‖κ₀‖ * (Real.exp
          (((w.stoppingTubeSetting hg hle mT q K hK.le).runBounds (c E.repConst) (w.rg.invSq K g)
            (w.stoppingEnsemble hg hle hK.le E) z.n).constBound +
            (c E.repConst).insertionFactor * (B * logPowerRate 2 w.PC.insertionExponent g) *
              E.perimeterSum) *
          Real.exp (((c 0).Cfam + 1) * z.term.label.historyVolume univ)) := by
  obtain ⟨B, hB, hBI⟩ := h.exists_sum_ordinaryInsertionBound_le hPC hΛ hmono
  refine ⟨B, hB, fun {g} hg hle {mT q K} hmq hK E hq z hz d π F a hG κ₀ hF ↦ ?_⟩
  have hc : c 0 ≤ c E.repConst := hmono self_mem_Ici E.repConst_nonneg E.repConst_nonneg
  rw [congrArg DressedLoopConstants.Cfam hc.toDressedLoopConstants_eq, ← mul_assoc]
  exact hF.norm_value_le_of_tsum_regularWeight_le z.integrand_ne_zero κ₀
    ((hF.summable_and_tsum_regular_le_ordinary hΛ z.integrand_ne_zero).2.trans
      (hBI hg hle hmq hK E hq z hz)) zero_le_one (hz ▸ hA hg hle hK E.repConst_nonneg hq)

/-- **[WL] `lem:term-bound` at the stopping step for a function with a form whose groups may be
bound to relic regions** (`sec:old-regions`), with the constants of `exists_norm_value_le`. The
form is on the term with any recorded outer fields `A`, and reads the values of any measurable
map `pend`. Only the core of the class at the pending values of the given field is used. -/
theorem HasCrossRatesAtStopping.exists_norm_le_of_isBoundFormOf (h : w.HasCrossRatesAtStopping c)
    (hA : w.AttachedConditionAtStopping c) (hPC : w.PC.toConstructionExponents.IsStageZero)
    (hΛ : 0 < Λstar) (hmono : MonotoneOn c (Ici 0)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) {mT q K : ℕ}
      (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex g q < K) (E : Ensemble (2 * L ^ (mT + q)) G),
      w.rg.constants.qsharp E.repConst g ≤ q →
      ∀ z : (w.stoppingChainRunSetting hg hle hK.le hmq).TermField,
        z.n = K - w.rg.stoppingIndex g q →
      ∀ {R : Type*} [MeasurableSpace R] [MeasurableSingletonClass
          (RelicRegion (w.stoppingChainRunSetting hg hle hK.le hmq).setting.cubeSystem → R)]
        {A hA'} {d : Fin (w.stoppingEnsemble hg hle hK.le E).loops.length → ℕ}
        {π : ∀ i, UnitaryRep G (d i)}
        {F : BoundLoopForm (z.term.withFluct A hA')
          ((w.stoppingTubeSetting hg hle mT q K hK.le).loopPath
          (sub_level_le_stoppingTubeSetting hg hle hmq hK.le) (w.stoppingEnsemble hg hle hK.le E))
          (d := d) R}
        {pend hp} {a : ℂ} {hG : G.LieInput} {κ₀ : ℂ} {W : z.term.Field → ℂ},
        F.IsBoundFormOf π pend hp (c E.repConst).toDressedLoopConstants
          ((w.stoppingTubeSetting hg hle mT q K hK.le).runBounds (c E.repConst) (w.rg.invSq K g)
            (w.stoppingEnsemble hg hle hK.le E)) a hG κ₀ W →
        ‖W z.y‖ ≤ ‖κ₀‖ * (Real.exp
          (((w.stoppingTubeSetting hg hle mT q K hK.le).runBounds (c E.repConst) (w.rg.invSq K g)
            (w.stoppingEnsemble hg hle hK.le E) z.n).constBound +
            (c E.repConst).insertionFactor * (B * logPowerRate 2 w.PC.insertionExponent g) *
              E.perimeterSum) *
          Real.exp (((c 0).Cfam + 1) * z.term.label.historyVolume univ)) := by
  obtain ⟨B, hB, hBI⟩ := h.exists_sum_ordinaryInsertionBound_le hPC hΛ hmono
  refine ⟨B, hB, fun {g} hg hle {mT q K} hmq hK E hq z hz ↦ ?_⟩
  intro R _ _ A hA' d π F pend hp a hG κ₀ W hF
  have hc : c 0 ≤ c E.repConst := hmono self_mem_Ici E.repConst_nonneg E.repConst_nonneg
  rw [congrArg DressedLoopConstants.Cfam hc.toDressedLoopConstants_eq, ← mul_assoc]
  exact hF.norm_le (x := z.y) (hz ▸ hA hg hle hK E.repConst_nonneg hq) z.integrand_ne_zero
    ((hF.isBoundDressed.summable_and_tsum_regular_le_ordinary hΛ (x := z.y)
      z.integrand_ne_zero).2.trans (hBI hg hle hmq hK E hq z hz))

/-! ### The quantities of the stopping step -/

/-- **The quantities of the stopping step formed with the factors of the class** ([WL]
`eq:nonvanishing-quantities`): `B_E(𝒞) = F_E(c(c_𝒞)) B₁ ḡ² (1 + log ḡ⁻²)^{6p₀} P_q(𝒞)`,
`I(𝒞) = F_I(c(c_𝒞)) B₂ ḡ² (1 + log ḡ⁻²)^{m'} P_q(𝒞) + 2 B_E(𝒞)`
(`RGConstruction.StoppingQuantities.ofRates`), the rate `B₃ ḡ (1 + log ḡ⁻²)^m` of the leading words
and its threshold `min(1/10, r_G)` (`eq:flat-loop-constant`). -/
@[simps! remainderSum insertionTotal flatRate flatThreshold]
def classQuantities (hPC : w.PC.toConstructionExponents.IsStageZero) (hmono : MonotoneOn c (Ici 0))
    {B₁ B₂ B₃ : ℝ} (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃) (mT q : ℕ) :
    w.rg.StoppingQuantities Λstar mT q :=
  have hry := isStoppingRate_logPowerRate (F := 0) (fun _ ↦ le_rfl) monotoneOn_const hB₃
    one_ne_zero w.PC.leadingWordExponent_nonneg
  .ofRates
    (isStoppingRate_logPowerRate (fun t ↦ (c t).remainderFactor_nonneg)
      (DressedRunConstants.monotone_remainderFactor.comp_monotoneOn hmono) hB₁ two_ne_zero
      (by linarith [hPC.thirtySeven_div_two_lt_p₀] : 0 ≤ 6 * w.PC.p₀))
    (isStoppingRate_logPowerRate (fun t ↦ (c t).insertionFactor_nonneg)
      (DressedRunConstants.monotone_insertionFactor.comp_monotoneOn hmono) hB₂ two_ne_zero
      w.PC.insertionExponent_nonneg)
    hry.rate_nonneg hry.tendsto_rate (lt_min (by norm_num) P.isLogRadius.pos :
      0 < min (1 / 10) P.r)

end CoreLean.WilsonLoop.ZeroCouplingSetting.WLConstruction
