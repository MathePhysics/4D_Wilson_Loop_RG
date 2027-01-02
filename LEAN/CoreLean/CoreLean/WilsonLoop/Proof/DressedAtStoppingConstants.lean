module

public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.CrossTotalRun
public import CoreLean.WilsonLoop.Proof.DressedAtStopping

/-!
# The choice of the constants for the dressed loops at the stopping step

Every construction of [WL] with given constants of stage 0, a small bound `γ_♯` and a small `γ` has
dressed loops at the stopping step (`ZeroCouplingSetting.WLConstruction.IsDressedAtStopping`).

**The order of the constants** is that of [WL]: the constants `c(c_𝒞)` of the class are chosen after
the constants `C` of the construction; their rates do not depend on `c_𝒞`
(`DressedRunConstants.νx_eq_of_le`, `DressedRunConstants.ν_eq_of_le`), so that the conditions of
`lem:cross-total` on `γ_q` are met by one number, which depends on these rates and on `Λ_*`;
`γ_♯` is the minimum of this number, of the bound of `cor:dressed-every-step` and of the bound of
`eq:attached-condition` (which depends on `c_𝒞`); `γ` is chosen last.

## Main statements

* `ZeroCouplingSetting.WLConstruction.exists_one_le_div_M_mul_pow_sub`: a condition
  `r a_{K'}/M ≥ 1` holds below a bound `γ_♯` which depends on `r` alone.
* `ZeroCouplingSetting.WLConstruction.coupling_mem_Ioc_of_le`: the couplings of the run of a
  target are at most `γ_♯(c)` through the stopping step.
* `ZeroCouplingSetting.WLConstruction.exists_attachedConditionAtStopping`: `eq:attached-condition`
  through the stopping step below a bound `γ_♯(c_𝒞)`, since `M R_n ≥ 1` and `τ̂²(g) → 0` as
  `g → 0⁺`.
* `ZeroCouplingSetting.HoldsAlongRuns.exists_forallWLConstructionsBelow_holdsAtStopping_and`: a
  property which holds along the runs (`ZeroCouplingSetting.HoldsAlongRuns`) holds at the stopping
  step of every construction with small `γ_♯` and `γ`.
* `ZeroCouplingSetting.exists_forallWLConstructionsBelow_isDressedAtStopping`,
  `ZeroCouplingSetting.forallWLConstructionsBelow_isDressedAtStopping`: every construction with
  small `γ_♯` and `γ` has dressed loops at the stopping step, with a constant `C_fam` of
  `eq:carry-product` chosen before `γ_♯`. Their `_of_step` versions use the densities of the
  construction through `exists_isFullyDressedLoop_newLoop_beyond`.

## References

* [WL] `cor:dressed-every-step`, `thm:inductive-step`, `lem:cross-total`, `lem:term-bound`,
  `eq:attached-condition`,
  `eq:level-threshold-consequence`, `eq:stopping-coupling`, `sec:cauchy-proof`, `app:constants`.
-/

@[expose] public section

noncomputable section

open Filter

open scoped NNReal Topology

namespace CoreLean.WilsonLoop

variable {N : ℕ}

namespace DressedRunConstants

variable {Λ A₁ p₀ : ℝ} {c c' : DressedRunConstants Λ A₁ p₀}

/-- **The rate `ν_×` does not depend on the amplitudes** ([WL] `app:constants`): constants of the
class which are comparable have the same rate `ν_×`. -/
theorem νx_eq_of_le (h : c ≤ c') : c'.remainder.νx = c.remainder.νx :=
  h.remainder_le.νx_eq.symm

/-- **The reserve `ν` does not depend on the amplitudes** ([WL] `app:constants`): constants of the
class which are comparable have the same reserve `ν`. -/
theorem ν_eq_of_le (h : c ≤ c') : c'.ν = c.ν := by
  rw [← h.toDressedLoopConstants_eq]

/-- Comparable constants have the same factor `Cblock` in the cost per cube
([WL] `eq:attached-condition`). The traversal bound includes the varying factor `C_lt`. -/
theorem Cblock_eq_of_le (h : c ≤ c') : c'.Cblock = c.Cblock := by
  rw [← h.toDressedLoopConstants_eq]

/-- **The bound `C_lt τ̂²(g)` of the local terms grows with the constants** ([WL]
`eq:scalar-bounds`, `def:dressed-loop`(v)), at couplings `g ≥ 0` with `1 + r(g) ≥ 0`. -/
theorem Clt_mul_tauHatSq_le_of_le (h : c ≤ c') {g : ℝ} (hg : 0 ≤ g)
    (hr : 0 ≤ 1 + cutoffRadius A₁ p₀ g) :
    c.Clt * c.params.tauHatSq g ≤ c'.Clt * c'.params.tauHatSq g :=
  mul_le_mul h.Clt_le (ClassParameterConstants.tauHatSq_le_tauHatSq h.params_le hg hr)
    (c.params.tauHatSq_nonneg g) c'.Clt_nonneg

variable (c) in
/-- **The bound `C_lt τ̂²(g)` of the local terms tends to zero with the coupling** ([WL], the end
of the proof of `lem:term-bound`), for a cutoff radius with `A₁, p₀ > 0`. -/
theorem tendsto_Clt_mul_tauHatSq (hA₁ : 0 < A₁) (hp₀ : 0 < p₀) :
    Tendsto (fun g ↦ c.Clt * c.params.tauHatSq g) (𝓝[>] 0) (𝓝 0) := by
  have h := (c.params.tendsto_tauHatSq hA₁ hp₀).const_mul c.Clt
  rw [mul_zero] at h
  exact h

end DressedRunConstants

namespace ZeroCouplingSetting

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants}

namespace WLConstruction

variable (w : P.WLConstruction T) {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀)

/-- **`γ_q ≤ γ_♯¹(c)` at every level `q ≥ q_♯(c, ḡ)`** ([WL] `eq:level-threshold-consequence`), for
a construction whose bound `γ_♯` is at most `γ_♯¹`. -/
theorem zpow_le_stoppingCouplingInvSq_of_le {γs : StoppingCouplingBound} (hγ : w.γsharp ≤ γs)
    {t : ℝ} (ht : 0 ≤ t) {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K)
    (hq : w.rg.constants.qsharp t gbar ≤ q) :
    γs t ^ (-2 : ℤ) ≤ (w.stoppingTubeSetting hg hle mT q K hK).tube.stoppingCouplingInvSq
      (w.rg.stoppingIndex gbar q) := by
  rw [w.constants_eq] at hq
  have h := ConstructionConstants.zpow_γsharp_le_stoppingCouplingInvSq_tube hg (w.le_γ₀ hle)
    w.γsharp hq
  rw [w.stoppingIndex_eq]
  refine le_trans ?_ h
  have h0 := w.γsharp.pos ht
  rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
  gcongr
  exact hγ t

/-- **The couplings of the run of a target are at most `γ_♯¹(t)` through the stopping step**
([WL], after `eq:stopping-coupling`): for a construction whose bound `γ_♯` is at most `γ_♯¹`, at
every level `q ≥ q_♯(t, ḡ)`, the couplings `g_n` of the history of the run of the target `(K, ḡ)`
satisfy `0 < g_n ≤ γ_q ≤ γ_♯¹(t)` at the steps `n ≤ K - j_q`. -/
theorem coupling_mem_Ioc_of_le {γs : StoppingCouplingBound} (hγ : w.γsharp ≤ γs) {t : ℝ}
    (ht : 0 ≤ t) {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K)
    (hq : w.rg.constants.qsharp t gbar ≤ q) {n : ℕ} (hn : n ≤ K - w.rg.stoppingIndex gbar q) :
    ((w.stoppingTubeSetting hg hle mT q K hK).parameterSystem (w.rg.invSq K gbar)).coupling n ∈
      Set.Ioc 0 (γs t) :=
  have h := isHistory_levelTubeSetting (w := w) (hg := hg) (hle := hle) (mT := mT)
    (show K - w.rg.stoppingIndex gbar q + w.rg.stoppingIndex gbar q ≤ K by omega)
  ⟨h.coupling_pos hn, h.coupling_le_of_zpow_le_stoppingCouplingInvSq hn (by omega)
    (γs.pos ht) (w.zpow_le_stoppingCouplingInvSq_of_le hg hle hγ ht hK hq)⟩

/-- **`r a_{K'}/M ≥ 1` below a bound `γ_♯`** ([WL], proof of `lem:cross-total`: "for `γ_q` small,
because `d_× ≥ a_{K'} ≥ L³ M R_{K'}` and `R_{K'} ≥ (log γ_q⁻²)²`"): for every rate `r > 0` there
is a bound such that, for every construction of [WL] whose `γ_♯` is at most this bound, every level
`q ≥ q_♯(t, ḡ)` and every target `(K, ḡ)` with `K > j_q`, `r a_{K'}/M ≥ 1` with `K' = K - j_q`.  The
bound depends on `r` alone. -/
theorem exists_one_le_div_M_mul_pow_sub {r : ℝ} (hr : 0 < r) :
    ∃ γs : StoppingCouplingBound, ∀ w : P.WLConstruction T, w.γsharp ≤ γs →
      ∀ {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀) {mT q K : ℕ}
        (hK : w.rg.stoppingIndex gbar q < K) {t : ℝ}, 0 ≤ t → w.rg.constants.qsharp t gbar ≤ q →
        1 ≤ r / (w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.M *
          (L : ℝ) ^ (w.rg.stoppingIndex gbar q - q) := by
  obtain ⟨γ₀, h₀, h⟩ :=
    ParameterConstants.TubeSetting.exists_one_le_div_M_mul_pow_stoppingIndex_sub hr
  refine ⟨.const γ₀ h₀, fun w hw {gbar} hg hle {mT q K} hK {t} ht hq ↦ ?_⟩
  have h1 := h (w.stoppingTubeSetting hg hle mT q K hK.le) q
  rw [stoppingIndex_stoppingTubeSetting] at h1
  exact h1 hK (w.zpow_le_stoppingCouplingInvSq_of_le hg hle hw ht hK.le hq)

/-- **[WL] `eq:attached-condition` through the stopping step**, for constants `c(t)` of the class:
at every level `q ≥ q_♯(t, ḡ)` and every target `(K, ḡ)` with `K > j_q`, at the steps
`n ≤ K' = K - j_q` of the run, `C_□ Λ_* M R_n τ̂_n² ≤ L⁴ (M R_n)⁴`
(`DressedLoopConstants.AttachedCondition` with `w = 1`). Here `C_□` is a fixed multiple of
`C_lt`, so `Cblock * Clt` accounts for `C_□ Λ_*` and `τ̂_n² = τ̂²(g_n)` uses the coupling
of the history (`eq:scalar-bounds`). The proof of `lem:term-bound` gives the condition for
`γ_q` small depending on `c_𝒞`. -/
def AttachedConditionAtStopping {Λ A₁ p₀ : ℝ} (c : ℝ → DressedRunConstants Λ A₁ p₀) : Prop :=
  ∀ {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀) {mT q K : ℕ}
    (hK : w.rg.stoppingIndex gbar q < K) {t : ℝ}, 0 ≤ t → w.rg.constants.qsharp t gbar ≤ q →
    let S := w.stoppingTubeSetting hg hle mT q K hK.le
    (c t).AttachedCondition S.cubeSystem
      (fun n ↦ (c t).Clt *
        (c t).params.tauHatSq ((S.parameterSystem (w.rg.invSq K gbar)).coupling n))
      1 (K - w.rg.stoppingIndex gbar q)

/-- **[WL] `eq:attached-condition` below a bound `γ_♯`**. The proof of `lem:term-bound` uses
`M R_n ≥ 1` to reduce the condition to `C_□ Λ_* τ̂_n² ≤ 1` through the stopping step.
Suppose the constants `c(t)` are nondecreasing in `t` and the cutoff radius
`r(g) = A₁ (log g⁻²)^{p₀}` has `A₁, p₀ > 0`. There is a bound `γ_♯(t)` such that every
construction of [WL] with `γ_♯` at most this bound satisfies `eq:attached-condition` through
the stopping step at every level `q ≥ q_♯(t, ḡ)`. -/
theorem exists_attachedConditionAtStopping {Λ A₁ p₀ : ℝ} (hA₁ : 0 < A₁) (hp₀ : 0 < p₀)
    (c : ℝ → DressedRunConstants Λ A₁ p₀) (hmono : MonotoneOn c (Set.Ici 0)) :
    ∃ γs : StoppingCouplingBound, ∀ w : P.WLConstruction T, w.γsharp ≤ γs →
      w.AttachedConditionAtStopping c := by
  -- Below `γ_♯(t)`, `Cblock C_lt(t) τ̂²_t(g) ≤ 1`. The condition weakens as `t` decreases.
  have hanti (t t' : ℝ) (ht : 0 ≤ t) (htt' : t ≤ t') (g : ℝ) (hg : 0 < g) (hg1 : g ≤ 1)
      (h : (c t').Cblock * ((c t').Clt * (c t').params.tauHatSq g) ≤ 1) :
      (c t).Cblock * ((c t).Clt * (c t).params.tauHatSq g) ≤ 1 := by
    have hcc' : c t ≤ c t' := hmono ht (ht.trans htt') htt'
    have hr : 0 ≤ 1 + cutoffRadius A₁ p₀ g := by
      linarith [cutoffRadius_nonneg p₀ hA₁.le (abs_le.2 ⟨by linarith, hg1⟩)]
    rw [DressedRunConstants.Cblock_eq_of_le hcc'] at h
    exact (mul_le_mul_of_nonneg_left (DressedRunConstants.Clt_mul_tauHatSq_le_of_le hcc' hg.le hr)
      (c t).Cblock_nonneg).trans h
  have hev (t : ℝ) : ∀ᶠ g in 𝓝[>] 0,
      g ≤ 1 ∧ (c t).Cblock * ((c t).Clt * (c t).params.tauHatSq g) ≤ 1 := by
    have h := ((c t).tendsto_Clt_mul_tauHatSq hA₁ hp₀).const_mul (c t).Cblock
    rw [mul_zero] at h
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, h.eventually_le_const zero_lt_one] with g hg h1
    exact ⟨hg.2.le, h1⟩
  obtain ⟨γs, hγs⟩ := StoppingCouplingBound.exists_forall_of_eventually_nhdsGT
    (p := fun t g ↦ g ≤ 1 ∧ (c t).Cblock * ((c t).Clt * (c t).params.tauHatSq g) ≤ 1)
    (fun t t' ht htt' g hg h ↦ ⟨h.1, hanti t t' ht htt' g hg h.1 h.2⟩) fun t _ ↦ hev t
  refine ⟨γs, fun w hw {gbar} hg hle {mT q K} hK {t} ht hq ↦ ?_⟩
  refine DressedLoopConstants.attachedCondition_of_le_one _ le_rfl fun n hn ↦ ?_
  obtain ⟨hn0, hnγ⟩ := w.coupling_mem_Ioc_of_le hg hle hw ht hK.le hq hn
  exact (hγs t ht _ hn0 hnγ).2

end WLConstruction

open ParameterConstants.TubeSetting

/-- **A property along the runs of the constructions** ([WL] `cor:dressed-every-step`, for the
property `Φ`): there are constants of the class, nondecreasing in `c_𝒞`, and a bound on the coupling
of the stopping scale, such that for all small `γ` every ensemble in the setting of the inductive
step on a chain run with the data of a construction at the constants in `J` and the fixed numbers in
`I`, on all the tori which the recovery of the step factors reads (`ChainRunSetting.HasDataOnTori`),
with the step factors recovered from the run, has `Φ` at every step of the run. With
`I = fun _ ↦ False` nothing is assumed of the data. -/
def HoldsAlongRuns (P : ZeroCouplingSetting G L) (C : PreCouplingConstants L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λ : ℝ}
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop)
    (Φ : P.ChainRunProperty Λ) : Prop :=
  ∃ c : ℝ → DressedRunConstants Λ C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
    ∃ γs : StoppingCouplingBound, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc),
      (∀ K, J K → ∀ p, I p → Z.HasDataOnTori K p) → ∀ (q : ℕ)
      (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (rg : RGConstruction G L)
      (hZ : Z.IsInductiveStepSetting Λ γs rg q E),
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (n : ℕ) (hn : n ≤ Z.k), Φ _ _ _ _ Z (c E.repConst) rg q hZ.isLevel.le E n hn

/-- **A property along the runs holds at the stopping step of every construction, with a condition
on the constants which holds below a bound `γ_♯`** ([WL] `cor:dressed-every-step`,
`lem:cross-total`), for constructions with the required densities and numbers `K_m`, `a_⋆`, `s`,
`M₀`, given constants of stage 0, a small bound `γ_♯` and a small `γ`, for `Λ_* ≥ 2` and
`L ≥ L₀(Λ_*)`: if the property `Φ` of an ensemble at a step holds along the runs (`HoldsAlongRuns`),
there are constants `c(c_𝒞)` of the class, nondecreasing in `c_𝒞`, with which the construction has
`Φ` and the conditions of `lem:cross-total` at the stopping step, whose constant `C_fam` of
`eq:carry-product` is a number `C_fam ≥ 0` chosen before `γ_♯` and `γ` (the constants of
`DressedLoopConstants` do not depend on `c_𝒞`), and which satisfy a condition `R` that holds for all
nondecreasing constants of the class below a bound `γ_♯` depending on them (such as
`eq:attached-condition`, `exists_attachedConditionAtStopping`).

The predicate `R` is a device for the order of the choices: the constants `c` are chosen before
`γ_♯`, and a condition which needs them (and holds below a bound `γ_♯` depending on them, hypothesis
`hR`) can only be imposed before `γ_♯` is chosen by passing it in.  The bound `γ_♯` of the
conclusion is the least of the bounds of `Φ`, of `lem:cross-total` and of `R`. -/
theorem HoldsAlongRuns.exists_forallWLConstructionsBelow_holdsAtStopping_and
    {P : ZeroCouplingSetting G L} (T : TermConstants) {C : PreCouplingConstants L}
    (hC : C.toConstructionExponents.IsStageZero) {eMc : ℕ} {O : OldTestsConstants}
    {Hc : HistoryPlaquetteConstants} {Λstar : ℝ} (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L)
    {J : DensityConstructionConstants → Prop} {I : FixedNumbers G L → Prop}
    {Φ : P.ChainRunProperty Λstar} (hs : P.HoldsAlongRuns C eMc O Hc J I Φ)
    (R : ∀ (_ : P.WLConstruction T) {A₁ p₀ : ℝ}, (ℝ → DressedRunConstants Λstar A₁ p₀) → Prop)
    (hR : ∀ {A₁ p₀ : ℝ}, 0 < A₁ → 0 < p₀ → ∀ c : ℝ → DressedRunConstants Λstar A₁ p₀,
      MonotoneOn c (Set.Ici 0) →
        ∃ γs : StoppingCouplingBound, ∀ w : P.WLConstruction T, w.γsharp ≤ γs → R w c) :
    ∃ Cfam : ℝ, 0 ≤ Cfam ∧ P.ForallWLConstructionsBelow T C eMc O Hc
      (fun w ↦ (∀ K, J K → ∀ p, I p → w.HasDensities K p.core) ∧
        ∀ p, I p → w.HasFixedNumbers p) fun w ↦
      ∃ c : ℝ → DressedRunConstants Λstar w.PC.A₁ w.PC.p₀, MonotoneOn c (Set.Ici 0) ∧
        w.HoldsAtStopping Φ c ∧ w.HasCrossRatesAtStopping c ∧
          (∀ t, 0 ≤ t → (c t).Cfam = Cfam) ∧ R w c := by
  obtain ⟨c, hmono, γs, hev⟩ := hs
  obtain ⟨γ₃, hγ₃⟩ := hR C.A₁_pos (by linarith [hC.thirtySeven_div_two_lt_p₀]) c hmono
  have hu := unitConstant_pos (zero_lt_two.trans_le hΛ)
  have hν := (c 0).ν_pos
  obtain ⟨γ₁, hγ₁⟩ := WLConstruction.exists_one_le_div_M_mul_pow_sub (P := P) (T := T)
    (c 0).remainder.νx_pos
  obtain ⟨γ₂, hγ₂⟩ := WLConstruction.exists_one_le_div_M_mul_pow_sub (P := P) (T := T)
    (r := (c 0).ν / (2 * unitConstant Λstar)) (by positivity)
  refine ⟨(c 0).Cfam, (c 0).Cfam_nonneg, (γs ⊓ γ₃) ⊓ (γ₁ ⊓ γ₂), ?_⟩
  filter_upwards [hev] with γ hev w hw hwγ ⟨hd, hI⟩
  obtain ⟨⟨hγ, hPC⟩, he, hO, hHc⟩ := hw
  obtain ⟨PC, βc, 𝔇, rg, h, γs', hγs', eMc', O', hO', Hc', hHc'⟩ := w
  subst hPC he hO hHc
  set w : P.WLConstruction T := ⟨_, βc, 𝔇, rg, h, γs', hγs', eMc', O', hO', Hc', hHc'⟩ with hw
  have hle₀ {t : ℝ} (ht : 0 ≤ t) : c 0 ≤ c t := hmono Set.self_mem_Ici ht ht
  refine ⟨c, hmono, fun {gbar} hg hle {mT q K} hmq hK E hE hq ↦ ?_,
    ⟨fun {gbar} hg hle {mT q K} hK {t} ht hq ↦ ?_, fun {gbar} hg hle {mT q K} hK {t} ht hq ↦ ?_⟩,
    fun t ht ↦ congrArg DressedLoopConstants.Cfam (hle₀ ht).toDressedLoopConstants_eq.symm,
    hγ₃ w (hwγ.trans (inf_le_left.trans inf_le_right))⟩
  · refine hev hγ (w.stoppingChainRunSetting hg hle hK.le hmq)
      (fun B hB p hp ↦ WLConstruction.hasDataOnTori_levelChainRunSetting (hd B hB p hp) (hI p hp)
        hg hle (by omega) hmq) q E rg
      { isFlow := WLConstruction.isFlow_levelChainRunSetting
        isLevel := WLConstruction.isLevel_levelChainRunSetting
        stoppingIndex_eq := WLConstruction.stoppingIndex_levelChainRunSetting (w := w) (hg := hg)
          (hle := hle) (hk := by omega) (hmq := hmq)
        k_le := WLConstruction.levelChainRunSetting_k_le_sub_stoppingIndex
        admissible := hE
        coupling_le := w.zpow_le_stoppingCouplingInvSq_of_le hg hle
          (hwγ.trans (inf_le_left.trans inf_le_left)) E.repConst_nonneg hK.le hq
        isChainLoopAt := Eq.subst (motive := fun n ↦ rg.IsChainLoopAt
          (w.stoppingTubeSetting hg hle mT q K hK.le).tube K q n)
          (w.cellNum_sub_stoppingTubeSetting (hg := hg) (hle := hle) hK.le)
          (h.isChainLoopAt hg (w.le_γ₀ hle) K q mT) } (fun p hp ↦ ?_) _ le_rfl
    have : NeZero ((w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.cellNum (K - q)) :=
      inferInstance
    exact h.hasRunRecoveredStepFactorsAt gbar hg (w.le_γ₀ hle) Λstar hΛ hL K q _ p.1 p.2 (hE p hp)
      ((rg.constants.qsharp_mono_left _ _ _ p.2.repConst_nonneg (E.repConst_le hp) hg hle).trans
        hq)
  · rw [DressedRunConstants.νx_eq_of_le (hle₀ ht)]
    exact hγ₁ w (hwγ.trans (inf_le_right.trans inf_le_left)) hg hle hK ht hq
  · rw [DressedRunConstants.ν_eq_of_le (hle₀ ht)]
    exact hγ₂ w (hwγ.trans (inf_le_right.trans inf_le_right)) hg hle hK ht hq

/-- **Dressing at the stopping step for constructions with the required densities, with a
condition on the constants which holds below a bound `γ_♯`** ([WL] `cor:dressed-every-step`,
`lem:cross-total`), with given constants of stage 0, a small bound `γ_♯` and a small `γ`, for
`Λ_* ≥ 2` and `L ≥ L₀(Λ_*)`: there are constants `c(c_𝒞)` of the class, nondecreasing in `c_𝒞`,
with which the construction has `ZeroCouplingSetting.WLConstruction.IsDressedAtStopping`, whose
constant `C_fam` of `eq:carry-product` is a number `C_fam ≥ 0` chosen before `γ_♯` and `γ` (the
constants of `DressedLoopConstants` do not depend on `c_𝒞`), and which satisfy a condition `R`
that holds for all nondecreasing constants of the class below a bound `γ_♯` depending on them
(such as `eq:attached-condition`, `exists_attachedConditionAtStopping`).

The predicate `R` is a device for the order of the choices: the constants `c` are chosen here,
inside the proof, and a condition which needs them (and holds below a bound `γ_♯` depending on
them, hypothesis `hR`) can only be imposed before `γ_♯` is chosen by passing it in.  The bound
`γ_♯` of the conclusion is the least of the bounds of the class and of `R`.
The two specialisations take `R = True` and `R` given by `eq:attached-condition`. -/
theorem exists_forallWLConstructionsBelow_isDressedAtStopping_and_of_step
    (P : ZeroCouplingSetting G L)
    (T : TermConstants) (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λstar : ℝ}
    (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop)
    (hs : NewLoopFor C P eMc O Hc Λstar J I)
    (R : ∀ (_ : P.WLConstruction T) {A₁ p₀ : ℝ}, (ℝ → DressedRunConstants Λstar A₁ p₀) → Prop)
    (hR : ∀ {A₁ p₀ : ℝ}, 0 < A₁ → 0 < p₀ → ∀ c : ℝ → DressedRunConstants Λstar A₁ p₀,
      MonotoneOn c (Set.Ici 0) →
        ∃ γs : StoppingCouplingBound, ∀ w : P.WLConstruction T, w.γsharp ≤ γs → R w c) :
    ∃ Cfam : ℝ, 0 ≤ Cfam ∧ P.ForallWLConstructionsBelow T C eMc O Hc
      (fun w ↦ (∀ K, J K → ∀ p, I p → w.HasDensities K p.core) ∧
        ∀ p, I p → w.HasFixedNumbers p) fun w ↦
      ∃ c : ℝ → DressedRunConstants Λstar w.PC.A₁ w.PC.p₀, MonotoneOn c (Set.Ici 0) ∧
        w.IsDressedAtStopping c ∧ (∀ t, 0 ≤ t → (c t).Cfam = Cfam) ∧ R w c := by
  obtain ⟨γs, c, hmono, hev⟩ := exists_isEnsembleDressedAt_of_step C P eMc O Hc Λstar J I hs
  have hs' : P.HoldsAlongRuns C eMc O Hc J I fun _ _ _ _ Z c rg q hq E n hn ↦
      Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq c q hq E G.lieInput_of_compactSpace
        n hn :=
    ⟨c, hmono, γs, hev.mono fun γ hev hγ Z hd q E rg hZ hκ n hn ↦
      hev hγ rg Z hd q E hZ hκ _ n hn⟩
  refine (hs'.exists_forallWLConstructionsBelow_holdsAtStopping_and T hC hΛ hL R hR).imp
    fun _ h ↦ ⟨h.1, h.2.mono ?_⟩
  rintro w - ⟨c, hmono, hΦ, hr, hCfam, hRw⟩
  exact ⟨c, hmono, ⟨hΦ, hr.one_le_νx, hr.one_le_ν⟩, hCfam, hRw⟩

/-- The unrestricted step gives the same conclusion for all constructions
([WL] `cor:dressed-every-step`, `lem:cross-total`). -/
theorem exists_forallWLConstructionsBelow_isDressedAtStopping_and [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L)
    (T : TermConstants) (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λstar : ℝ}
    (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L)
    (R : ∀ (_ : P.WLConstruction T) {A₁ p₀ : ℝ}, (ℝ → DressedRunConstants Λstar A₁ p₀) → Prop)
    (hR : ∀ {A₁ p₀ : ℝ}, 0 < A₁ → 0 < p₀ → ∀ c : ℝ → DressedRunConstants Λstar A₁ p₀,
      MonotoneOn c (Set.Ici 0) →
        ∃ γs : StoppingCouplingBound, ∀ w : P.WLConstruction T, w.γsharp ≤ γs → R w c) :
    ∃ Cfam : ℝ, 0 ≤ Cfam ∧ P.ForallWLConstructionsBelow T C eMc O Hc (fun _ ↦ True) fun w ↦
      ∃ c : ℝ → DressedRunConstants Λstar w.PC.A₁ w.PC.p₀, MonotoneOn c (Set.Ici 0) ∧
        w.IsDressedAtStopping c ∧ (∀ t, 0 ≤ t → (c t).Cfam = Cfam) ∧ R w c :=
  (exists_forallWLConstructionsBelow_isDressedAtStopping_and_of_step P T C hC eMc O Hc hΛ hL _ _
    (newLoopFor_of_unrestricted C hC P eMc O Hc Λstar hΛ hL) R hR).imp
    fun _ h ↦ ⟨h.1, h.2.mono_left fun _ _ ↦ ⟨fun _ hf ↦ hf.elim, fun _ hf ↦ hf.elim⟩⟩

/-- [WL] `cor:dressed-every-step` at stopping for constructions with the required densities. -/
theorem forallWLConstructionsBelow_isDressedAtStopping_of_step
    (P : ZeroCouplingSetting G L)
    (T : TermConstants) (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λstar : ℝ}
    (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop)
    (hs : NewLoopFor C P eMc O Hc Λstar J I) :
    P.ForallWLConstructionsBelow T C eMc O Hc
      (fun w ↦ (∀ K, J K → ∀ p, I p → w.HasDensities K p.core) ∧
        ∀ p, I p → w.HasFixedNumbers p) fun w ↦
      ∃ c : ℝ → DressedRunConstants Λstar w.PC.A₁ w.PC.p₀,
        MonotoneOn c (Set.Ici 0) ∧ w.IsDressedAtStopping c :=
  (exists_forallWLConstructionsBelow_isDressedAtStopping_and_of_step P T C hC eMc O Hc hΛ hL J I hs
      (fun _ _ _ _ ↦ True) fun _ _ _ _ ↦ ⟨.const 1 one_pos, fun _ _ ↦ trivial⟩).choose_spec.2.mono
    fun _ _ ⟨c, hmono, h, _⟩ ↦ ⟨c, hmono, h⟩

/-- The same choice with `eq:attached-condition` and a common `C_fam`. -/
theorem exists_forallWLConstructionsBelow_isDressedAtStopping_of_step
    (P : ZeroCouplingSetting G L)
    (T : TermConstants) (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λstar : ℝ}
    (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop)
    (hs : NewLoopFor C P eMc O Hc Λstar J I) :
    ∃ Cfam : ℝ, 0 ≤ Cfam ∧ P.ForallWLConstructionsBelow T C eMc O Hc
      (fun w ↦ (∀ K, J K → ∀ p, I p → w.HasDensities K p.core) ∧
        ∀ p, I p → w.HasFixedNumbers p) fun w ↦
      ∃ c : ℝ → DressedRunConstants Λstar w.PC.A₁ w.PC.p₀, MonotoneOn c (Set.Ici 0) ∧
        w.IsDressedAtStopping c ∧ (∀ t, 0 ≤ t → (c t).Cfam = Cfam) ∧
          w.AttachedConditionAtStopping c :=
  exists_forallWLConstructionsBelow_isDressedAtStopping_and_of_step P T C hC eMc O Hc hΛ hL J I hs
    (fun w _ _ c ↦ w.AttachedConditionAtStopping c)
    fun hA₁ hp₀ c hmono ↦ WLConstruction.exists_attachedConditionAtStopping hA₁ hp₀ c hmono

/-- **The ensembles are dressed at the stopping step of every construction** ([WL]
`cor:dressed-every-step`, `lem:cross-total`), with given constants of stage 0, a small bound `γ_♯`
and a small `γ`, for `Λ_* ≥ 2` and `L ≥ L₀(Λ_*)`: there are constants `c(c_𝒞)` of the class,
nondecreasing in `c_𝒞`, with which the construction has
`ZeroCouplingSetting.WLConstruction.IsDressedAtStopping`. -/
theorem forallWLConstructionsBelow_isDressedAtStopping [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L)
    (T : TermConstants) (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λstar : ℝ}
    (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L) :
    P.ForallWLConstructionsBelow T C eMc O Hc (fun _ ↦ True) fun w ↦
      ∃ c : ℝ → DressedRunConstants Λstar w.PC.A₁ w.PC.p₀,
        MonotoneOn c (Set.Ici 0) ∧ w.IsDressedAtStopping c :=
  (exists_forallWLConstructionsBelow_isDressedAtStopping_and P T C hC eMc O Hc hΛ hL
      (fun _ _ _ _ ↦ True) fun _ _ _ _ ↦ ⟨.const 1 one_pos, fun _ _ ↦ trivial⟩).choose_spec.2.mono
    fun _ _ ⟨c, hmono, h, _⟩ ↦ ⟨c, hmono, h⟩

/-- **The ensembles are dressed at the stopping step of every construction, with
`eq:attached-condition`** ([WL] `cor:dressed-every-step`, `lem:cross-total`, the end of the proof
of `lem:term-bound`), with given constants of stage 0, a small bound `γ_♯` and a small `γ`, for
`Λ_* ≥ 2` and `L ≥ L₀(Λ_*)`: there are constants `c(c_𝒞)` of the class, nondecreasing in `c_𝒞`,
with which the construction has `ZeroCouplingSetting.WLConstruction.IsDressedAtStopping` and
`ZeroCouplingSetting.WLConstruction.AttachedConditionAtStopping`, and whose constant `C_fam` of
`eq:carry-product` is a number `C_fam ≥ 0` chosen before `γ_♯` and `γ`. -/
theorem exists_forallWLConstructionsBelow_isDressedAtStopping [ConnectedSpace G.carrier]
    (P : ZeroCouplingSetting G L)
    (T : TermConstants) (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Λstar : ℝ}
    (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L) :
    ∃ Cfam : ℝ, 0 ≤ Cfam ∧ P.ForallWLConstructionsBelow T C eMc O Hc (fun _ ↦ True) fun w ↦
      ∃ c : ℝ → DressedRunConstants Λstar w.PC.A₁ w.PC.p₀, MonotoneOn c (Set.Ici 0) ∧
        w.IsDressedAtStopping c ∧ (∀ t, 0 ≤ t → (c t).Cfam = Cfam) ∧
          w.AttachedConditionAtStopping c :=
  exists_forallWLConstructionsBelow_isDressedAtStopping_and P T C hC eMc O Hc hΛ hL
    (fun w _ _ c ↦ w.AttachedConditionAtStopping c)
    fun hA₁ hp₀ c hmono ↦ WLConstruction.exists_attachedConditionAtStopping hA₁ hp₀ c hmono

end ZeroCouplingSetting

end CoreLean.WilsonLoop
