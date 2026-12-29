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
`γ_♯` is the minimum of this number and of the bound of `cor:dressed-every-step`; `γ` is chosen
last.

## Main statements

* `ZeroCouplingSetting.WLConstruction.exists_one_le_div_M_mul_pow_sub`: a condition
  `r a_{K'}/M ≥ 1` holds below a bound `γ_♯` which depends on `r` alone.
* `ZeroCouplingSetting.forallWLConstructionsBelow_isDressedAtStopping`: every construction with
  small `γ_♯` and `γ` has dressed loops at the stopping step.  It rests on `thm:inductive-step`,
  whose statement term by term is not yet proved
  (`ParameterConstants.TubeSetting.exists_isEnsembleDressedNext_recoveredStepFactor`).

## References

* [WL] `cor:dressed-every-step`, `thm:inductive-step`, `lem:cross-total`,
  `eq:level-threshold-consequence`, `eq:stopping-coupling`, `sec:cauchy-proof`, `app:constants`.
-/

@[expose] public section

noncomputable section

open Filter

open scoped Topology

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

end WLConstruction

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
        MonotoneOn c (Set.Ici 0) ∧ w.IsDressedAtStopping c := by
  obtain ⟨γs, c, hmono, hev⟩ :=
    WLConstruction.exists_isEnsembleDressedAt_levelChainRunSetting (P := P) C hC eMc O Hc Λstar
      hΛ hL
  have hu := unitConstant_pos (zero_lt_two.trans_le hΛ)
  have hν := (c 0).ν_pos
  obtain ⟨γ₁, hγ₁⟩ := WLConstruction.exists_one_le_div_M_mul_pow_sub (P := P) (T := T)
    (c 0).remainder.νx_pos
  obtain ⟨γ₂, hγ₂⟩ := WLConstruction.exists_one_le_div_M_mul_pow_sub (P := P) (T := T)
    (r := (c 0).ν / (2 * unitConstant Λstar)) (by positivity)
  refine ⟨γs ⊓ (γ₁ ⊓ γ₂), ?_⟩
  filter_upwards [hev] with γ hev w hw hwγ _
  obtain ⟨⟨hγ, hPC⟩, he, hO, hHc⟩ := hw
  obtain ⟨PC, βc, 𝔇, rg, h, γs', hγs', eMc', O', hO', Hc', hHc'⟩ := w
  subst hPC he hO hHc
  set w : P.WLConstruction T := ⟨_, βc, 𝔇, rg, h, γs', hγs', eMc', O', hO', Hc', hHc'⟩ with hw
  have hle₀ {t : ℝ} (ht : 0 ≤ t) : c 0 ≤ c t := hmono Set.self_mem_Ici ht ht
  refine ⟨c, hmono, fun {gbar} hg hle {mT q K} hmq hK E hE hq ↦ ?_,
    fun {gbar} hg hle {mT q K} hK {t} ht hq ↦ ?_, fun {gbar} hg hle {mT q K} hK {t} ht hq ↦ ?_⟩
  · have hK' : rg.stoppingIndex gbar q < K := hK
    refine hev hγ T βc 𝔇 rg h γs' hγs' hO' hHc' hg hle K q mT (K - rg.stoppingIndex gbar q)
      (by omega) hmq E hE
      (w.zpow_le_stoppingCouplingInvSq_of_le hg hle (hwγ.trans inf_le_left) E.repConst_nonneg
        hK.le hq) ?_ (fun p hp ↦ ?_) _ _ le_rfl
    · exact Eq.subst (motive := fun n ↦ rg.IsChainLoopAt
        (w.stoppingTubeSetting hg hle mT q K hK.le).tube K q n)
        (w.cellNum_sub_stoppingTubeSetting (hg := hg) (hle := hle) hK.le)
        (h.isChainLoopAt hg (w.le_γ₀ hle) K q mT)
    · have : NeZero ((w.stoppingTubeSetting hg hle mT q K hK.le).cubeSystem.cellNum (K - q)) :=
        inferInstance
      exact h.hasRunRecoveredStepFactorsAt gbar hg (w.le_γ₀ hle) Λstar hΛ hL K q _ p.1 p.2 (hE p hp)
        ((rg.constants.qsharp_mono_left _ _ _ p.2.repConst_nonneg (E.repConst_le hp) hg hle).trans
          hq)
  · rw [DressedRunConstants.νx_eq_of_le (hle₀ ht)]
    exact hγ₁ w (hwγ.trans (inf_le_right.trans inf_le_left)) hg hle hK ht hq
  · rw [DressedRunConstants.ν_eq_of_le (hle₀ ht)]
    exact hγ₂ w (hwγ.trans (inf_le_right.trans inf_le_right)) hg hle hK ht hq

end ZeroCouplingSetting

end CoreLean.WilsonLoop
