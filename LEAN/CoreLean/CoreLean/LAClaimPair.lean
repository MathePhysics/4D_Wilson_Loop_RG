module

public import CoreLean.LAClaimBg
public import CoreLean.LAClaimAux
public import CoreLean.LAPairStepBg
public import CoreLean.LAPairStepHolo
public import CoreLean.LAPairStepCont

@[expose] public section

/-! # The clauses of the pairs

BALABAN_CORE.tex, `prop:localised-action`(ii), (iii), (iv) at the representatives `StepRep` with the radii `αp₀`, `αp₁`, for
the potentials `StepPot.Vp`, with the numbers chosen in the order of the core.
* `pairClause`, `pair_claim`: (iii), the dependence on `A`, and the invariance.
* `pairHoloClause`, `pair_holo_claim`: the holomorphy.
* `pairBgClause`, `pair_bg_claim`: the value at the background.
* `pairContClause`, `pair_cont_claim`: (iv). -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀

variable (ρ : RefNumbers) (βd : ℝ) (mB RB : ℕ)

/-- **(iii), the dependence on `A` in `Y`, and the invariance, at the pairs of (ii).** -/
def pairClause (aV0 aV1 B₃ εBF : ℝ) :
    StepClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB aV0 aV1 B₃ εBF :=
  fun _ q C₁₀ εf E₀ _ _ _ _ _ _ _ 𝒢 _ _ _ _ _ αp₀ αp₁ α₀ α₁ D =>
    ∀ (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) (Z : Set 𝒢.Tr), 𝒢.ZCond Z → ∀ Y, 𝒢.YIn Y Z →
    ∀ q' U A' K ψ p, 𝒢.StepRep 𝒢.Q.Br 𝒢.Q.one_le_Br Z αp₀ αp₁ q' U A' K ψ p → 𝒞.args Y Z q' U → ∀ A, 𝒢.IsField 𝒞.g εf A →
      (D.Vp 𝒞 hE₀ Y (restrictPairTo 𝒢.S Z Y q')).Bounds Y C₁₀ E₀ εf q A ∧
      (∀ A₁, 𝒢.IsField 𝒞.g εf A₁ → 𝒢.AgreeOn Y A A₁ →
        (D.Vp 𝒞 hE₀ Y (restrictPairTo 𝒢.S Z Y q')).Each fun f => f A = f A₁) ∧
      ((∀ j, (𝒞.T j).IsInvariant) ∨ 𝒢.PairReal q' → ∀ w : Site (SequenceAverages.N0 𝒢.S) → GLN, (∀ x, w x ∈ G.carrier) →
        (D.Vp 𝒞 hE₀ Y (restrictPairTo 𝒢.S Z Y (gaugePair 𝒢.S w q'))).V (𝒢.adField w A) =
            (D.Vp 𝒞 hE₀ Y (restrictPairTo 𝒢.S Z Y q')).V A ∧
          (D.Vp 𝒞 hE₀ Y (restrictPairTo 𝒢.S Z Y (gaugePair 𝒢.S w q'))).V'' (𝒢.adField w A) =
            (D.Vp 𝒞 hE₀ Y (restrictPairTo 𝒢.S Z Y q')).V'' A)

/-- **The holomorphy at the pairs of (ii).** -/
def pairHoloClause (aV0 aV1 B₃ εBF : ℝ) :
    StepClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB aV0 aV1 B₃ εBF :=
  fun _ _ _ εf E₀ _ _ _ _ _ _ _ 𝒢 _ _ _ _ _ αp₀ αp₁ α₀ α₁ D =>
    ∀ (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) (Z : Set 𝒢.Tr), 𝒢.ZCond Z → ∀ Y, 𝒢.YIn Y Z →
    ∀ (m : ℕ) (Ω : Set (Fin m → ℂ)), IsOpen Ω → ∀ (U : SupportedConfig 𝒢.S (fineSet 𝒢.S Z) N)
      (q' : (Fin m → ℂ) → PairOn (N := N) 𝒢.S Z) (A' : (Fin m → ℂ) → XBonds 𝒢.S Z → Mat)
      (K : (Fin m → ℂ) → Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : (Fin m → ℂ) → Form0 N (SequenceAverages.N0 𝒢.S))
      (p : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S)) (A : (Fin m → ℂ) → 𝒢.Fld),
      AnalyticOnNhd ℂ A' Ω → AnalyticOnNhd ℂ K Ω → AnalyticOnNhd ℂ ψ Ω → AnalyticOnNhd ℂ p Ω → AnalyticOnNhd ℂ A Ω →
      (∀ z ∈ Ω, 𝒞.args Y Z (q' z) U) →
      (∀ z ∈ Ω, 𝒢.StepRep 𝒢.Q.Br 𝒢.Q.one_le_Br Z αp₀ αp₁ (q' z) U (A' z) (K z) (ψ z) (p z) ∧ 𝒢.IsField 𝒞.g εf (A z)) →
      AnalyticOnNhd ℂ (fun z => (D.Vp 𝒞 hE₀ Y (restrictPairTo 𝒢.S Z Y (q' z))).V (A z)) Ω ∧
      AnalyticOnNhd ℂ (fun z => (D.Vp 𝒞 hE₀ Y (restrictPairTo 𝒢.S Z Y (q' z))).V'' (A z)) Ω

/-- **The value at the background.** -/
def pairBgClause (aV0 aV1 B₃ εBF : ℝ) :
    StepClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB aV0 aV1 B₃ εBF :=
  fun _ _ _ εf E₀ _ _ _ _ _ _ _ 𝒢 _ _ _ _ _ αp₀ αp₁ α₀ α₁ D =>
    ∀ (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) (Z : Set 𝒢.Tr), 𝒢.ZCond Z → ∀ Y, 𝒢.YIn Y Z →
    ∀ U K ψ p, 𝒢.StepRep 𝒢.Q.Br 𝒢.Q.one_le_Br Z αp₀ αp₁ (𝒢.bg Z) U 0 K ψ p → 𝒞.args Y Z (𝒢.bg Z) U → ∀ A, 𝒢.IsRealField 𝒞.g εf A →
      (D.Vp 𝒞 hE₀ Y (𝒢.bg Y)).V A = (D.Vb 𝒞 hE₀ Y).V A

/-- **(iv) at the real pairs of (ii)**, and the linearity in the old terms at all pairs. -/
def pairContClause (aV0 aV1 B₃ εBF : ℝ) :
    StepClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB aV0 aV1 B₃ εBF :=
  fun _ _ _ εf E₀ _ _ _ _ _ n _ 𝒢 _ _ _ _ _ αp₀ αp₁ α₀ α₁ D =>
    ∀ {Pm : Type} [TopologicalSpace Pm] (𝒞 : Pm → StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀), Couplings.Cont 𝒢 𝒞 →
    ∀ (h₀ : Pm) (A : 𝒢.Fld), 𝒢.IsField (𝒞 h₀).g εf A → ∀ (Z : Set 𝒢.Tr), 𝒢.ZCond Z → ∀ Y, 𝒢.YIn Y Z →
    ∀ q' U A' K ψ p, 𝒢.StepRep 𝒢.Q.Br 𝒢.Q.one_le_Br Z αp₀ αp₁ q' U A' K ψ p → (∀ x, (𝒞 x).args Y Z q' U) →
      ((∀ b, q'.1 b ∈ G.carrier) → (∀ b, q'.2 b ∈ G.lie) →
      ContinuousAt (fun h => (D.Vp (𝒞 h) hE₀ Y (restrictPairTo 𝒢.S Z Y q')).V A) h₀) ∧
      ∀ (s : Finset Pm) (c : Pm → ℂ), (∀ x ∈ s, (𝒞 x).g = (𝒞 h₀).g) → ∑ x ∈ s, c x = 0 →
        (∀ j, 1 ≤ j → j ≤ n → ∀ X, ∀ q, ∀ z ∈ 𝒢.S.TL j ∩ X, ∑ x ∈ s, c x * ((𝒞 x).T j).E X q z = 0) →
        (∀ j, 1 ≤ j → j ≤ n → ∑ x ∈ s, c x * ((𝒞 x).β j : ℂ) = 0) →
        ∑ x ∈ s, c x * (D.Vp (𝒞 x) hE₀ Y (restrictPairTo 𝒢.S Z Y q')).V A = 0

/-- The zero potential has the bounds. -/
theorem Potential.zero_bounds {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers}
    {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)
    (Y : Set 𝒢.Tr) {C E₀ εf : ℝ} (q : ℕ) (A : 𝒢.Fld) (hC : 0 ≤ C) (hE : 0 ≤ E₀) (hε : 0 ≤ εf) :
    (⟨0, 0, 0⟩ : Potential 𝒢).Bounds Y C E₀ εf q A := by
  have hM : (0 : ℝ) ≤ (R₀.L : ℝ) ^ mM := by positivity
  refine ⟨?_, fun _ _ _ _ => rfl, fun b b' => ?_, ?_⟩
  · show (0 : ℂ) = 1 / 2 * ∑ b, ∑ b', (0 : Mat →L[ℂ] Mat →L[ℂ] ℂ) (A b.1 b.2) (A b'.1 b'.2) + 0
    simp
  · exact le_trans (le_of_eq (norm_zero (E := Mat →L[ℂ] Mat →L[ℂ] ℂ))) (by positivity)
  · show ‖(0 : ℂ)‖ ≤ _
    rw [norm_zero]; positivity

/-- The size `6x ≤ ρ₁` of a field. -/
theorem _root_.CoreLean.RetainedUnit.StepGeometry.IsField.nonneg {hG : G.LieInput} {R₀ : SeqDom}
    {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
    {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ}
    (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (A : 𝒢.Fld) : 0 ≤ 𝒞.g * ‖A‖ := mul_nonneg 𝒞.g_pos.le (norm_nonneg _)

variable {ρ βd}

theorem pair_claim (hsimple : SimpleLie hG) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀) (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct)
    (hρs : 1 ≤ ρ.Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct) (hβ0 : 0 < βd)
    (hβb : βd ≤ P₀.βb) (hβ1 : βd ≤ 1) (aV0 aV1 B₃ εBF : ℝ) :
    StepClaim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM βd mB RB aV0 aV1 B₃ εBF
      (pairClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM ρ mB RB aV0 aV1 B₃ εBF) := by
  obtain ⟨cub, ab, CSb, CEb, δEb, qb, hcub, hab, -, hCEb, hδEb, HB⟩ :=
    pair_bounds G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM hsimple ρ hρ₆ hρC hρδ hρt hρs hPol hβ0 hβb hβ1
  obtain ⟨cQg, Kf, cmf, amg, c₁₅, Cbc, Cb, cdpg, hcQg, hKf, hcmf, hamg, hc₁₅, -, -, hcdpg, HR⟩ :=
    pair_gauge G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  obtain ⟨cdc, hcdc, HC⟩ := exists_stepChoice G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  refine ⟨min ab amg, CEb, δEb, qb, 0, lt_min hab hamg, hCEb, hδEb, fun RW _ => ⟨min cub cQg, 0, lt_min hcub hcQg,
    fun F _ hFβ _ _ _ _ _ => ⟨0, fun mw _ c₁₂ C₁₉ C₁₇ h12 h19 h17 => ?_⟩⟩⟩
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  obtain ⟨crlb, c₁₁b, hcrlb, hc₁₁b, HB⟩ := HB F hFβ c₁₂ C₁₉ C₁₇ h12 h19 h17
  have hcrg : 0 < crl₀ Kf cmf hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 :=
    crl₀_pos (zero_le_one.trans hKf) hcmf hG hrM R₀ h12 h19 hθ one_pos le_rfl
  refine ⟨CSb, min crlb (crl₀ Kf cmf hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0), c₁₁b, min cdc cdpg, 1, 1, 0, lt_min hcrlb hcrg,
    hc₁₁b, lt_min hcdc hcdpg, one_pos, one_pos, ?_⟩
  intro K e1 e2 e3 e4 e5 hcQ ham0 ham hCS hcrl0 hcrl hc₁₁ hcdp _ _ κ hκ mm hmm hmma
  subst e1 e2 e3 e4 e5
  have hexp := Real.exp_pos (-(128 * (2 ^ (10 : ℕ) * κ)))
  obtain ⟨C₁₀b, εb, hC₁₀b, hεb, HB⟩ := HB κ hκ mm hmm (hmma.trans (ham.trans (min_le_left _ _)))
  obtain ⟨η, hη, hη1, -, hη2⟩ := exists_eta (LAc.Cct G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) 0 (mul_pos hc₁₅ hmm)
  refine ⟨C₁₀b, fun q hq C₁₀ hC mM hE _ a₃ a₅ γ _ _ _ _ => ?_⟩
  obtain ⟨εg, hεg, HF⟩ := exists_stepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (K.F.δ / 4) K.C₁₉
    (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc Cb h12 hη (mul_pos hcrl0 hexp)
  refine ⟨min εb εg, lt_min hεb hεg, ?_⟩
  intro εf hεf hεfl E₀ hE₀ ν cloc k n 𝒢 cΓ c αp₀ αp₁ α₀ α₁ D 𝒞 hE₀' Z hZ Y hY q' U A' Kq ψ p hr hargs A hA
  by_cases hYn : Y.Nonempty
  · simp only [D.Vp_eq 𝒞 hE₀' hYn]
    have hF : ∀ x : ℝ, 0 ≤ x → x ≤ εf → _ := fun x h0 hx => HF x h0 (hx.trans (hεfl.trans (min_le_right _ _)))
    obtain ⟨cs, hcU, -, -, -, -, hl⟩ := HC (PairStep.mono G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM D.step le_rfl
      (hcdp.trans (min_le_left _ _)) le_rfl) D.hmc D.hRS D.hmn hZ hY hr
    obtain ⟨b1, b2⟩ := HB εf hεf (hεfl.trans (min_le_left _ _)) mM hE α₀ α₁ E₀ hE₀ D.step hCS (hcQ.trans (min_le_left _ _))
      (hcrl.trans (min_le_left _ _)) hc₁₁ ham0 (ham.trans (min_le_left _ _)) 𝒞 hE₀' η Cbc Cb _ hη hη1 hF D.hmc D.hRS D.hmn
      Y hYn (restrictPairTo 𝒢.S Z Y q') ⟨⟨Z, ⟨hZ, hY⟩, q', fun _ => 1, fun _ => G.carrier.one_mem, by rw [gaugePair_one], cs, hl, hcU.symm ▸ hargs⟩⟩
      A hA
    exact ⟨b1.mono G hC₁₀b.le hC hq hE₀' hεf.le, b2, HR
      (PairStep.mono G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM D.step (hcQ.trans (min_le_right _ _))
      (hcdp.trans (min_le_right _ _)) (ham.trans (min_le_right _ _))) (hcrl.trans (min_le_right _ _)) 𝒞 hE₀' η hη hη2 hη1 A
      hA.lieC (hF _ (StepGeometry.IsField.nonneg G 𝒞 A) hA.small.le) D.hmc D.hRS D.hmn Y Z hZ hY q' U A' Kq ψ p hr hargs⟩
  · simp only [D.Vp_empty 𝒞 hE₀' hYn]
    exact ⟨Potential.zero_bounds G 𝒢 Y q A (hC₁₀b.le.trans hC) hE₀' hεf.le, fun A₁ _ _ => ⟨rfl, by
      show (1 / 2 : ℂ) * ∑ b, ∑ b', (0 : Mat →L[ℂ] Mat →L[ℂ] ℂ) (A b.1 b.2) (A b'.1 b'.2) =
        1 / 2 * ∑ b, ∑ b', (0 : Mat →L[ℂ] Mat →L[ℂ] ℂ) (A₁ b.1 b.2) (A₁ b'.1 b'.2)
      simp, rfl⟩, fun _ w _ => ⟨rfl, rfl⟩⟩

theorem pair_holo_claim (aV0 aV1 B₃ εBF : ℝ) :
    StepClaim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM βd mB RB aV0 aV1 B₃ εBF
      (pairHoloClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM ρ mB RB aV0 aV1 B₃ εBF) := by
  obtain ⟨cu, a₀, cdp', c₁₅, Cbc, Cct', Cbs, hcu, ha₀, hcdp', hc₁₅, -, -, -, HH⟩ :=
    pair_holo G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  refine ⟨a₀, 1, 1, 0, 0, ha₀, one_pos, one_pos, fun RW _ => ⟨cu, 0, hcu,
    fun F _ _ _ _ _ _ _ => ⟨0, fun mw _ c₁₂ C₁₉ C₁₇ h12 h19 h17 => ?_⟩⟩⟩
  obtain ⟨crl', c₁₁', hcrl', hc₁₁', HH⟩ := HH F c₁₂ C₁₉ C₁₇ h12 h19 h17
  refine ⟨0, crl', c₁₁', cdp', 1, 1, 0, hcrl', hc₁₁', hcdp', one_pos, one_pos, ?_⟩
  intro K e1 e2 e3 e4 e5 hcQ ham0 ham _ hcrl0 hcrl hc₁₁ hcdp _ _ κ hκ mm hmm _
  subst e1 e2 e3 e4 e5
  have hexp := Real.exp_pos (-(128 * (2 ^ (10 : ℕ) * κ)))
  obtain ⟨η, hη, hη1, hη3, hη2⟩ := exists_eta (LAc.Cct G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) Cct' (mul_pos hc₁₅ hmm)
  refine ⟨0, fun q _ C₁₀ _ mM _ _ a₃ a₅ γ _ _ _ _ => ?_⟩
  obtain ⟨ρ₁, hρ₁, HF⟩ := exists_stepField_finset G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (K.F.δ / 4) K.C₁₉
    (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc h12 hη (mul_pos hcrl0 hexp) Cbs
  refine ⟨ρ₁ / 6, by positivity, ?_⟩
  intro εf hεf hεfl E₀ hE₀ ν cloc k n 𝒢 cΓ c αp₀ αp₁ α₀ α₁ D 𝒞 hE₀' Z hZ Y hY m Ω hΩ U q' A' Kq ψ p A h1 h2 h3 h4 h5 hargs h6
  by_cases hYn : Y.Nonempty
  · simp only [D.Vp_eq 𝒞 hE₀' hYn]
    exact HH D.step hcQ ham ham0 hcdp hcrl hc₁₁ 𝒞 hE₀' η hη hη2 hη1 hη3 ρ₁ hρ₁ HF D.hmc D.hRS D.hmn Y Z hZ hY m Ω hΩ U q' A' Kq
      ψ p A h1 h2 h3 h4 h5 hargs fun z hz => ⟨(h6 z hz).1, (h6 z hz).2.lieC, by
        have := (h6 z hz).2.small
        linarith only [this, hεfl]⟩
  · simp only [D.Vp_empty 𝒞 hE₀' hYn]
    exact ⟨analyticOnNhd_const, analyticOnNhd_const⟩

theorem pair_bg_claim (aV0 aV1 B₃ εBF : ℝ) :
    StepClaim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM βd mB RB aV0 aV1 B₃ εBF
      (pairBgClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM ρ mB RB aV0 aV1 B₃ εBF) := by
  obtain ⟨cu, a₀, cdp', c₁₅, Cbc, Cb, Cb', hcu, ha₀, hcdp', hc₁₅, -, -, -, HH⟩ :=
    pair_bg G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  refine ⟨a₀, 1, 1, 0, 0, ha₀, one_pos, one_pos, fun RW _ => ⟨cu, 0, hcu,
    fun F _ _ _ _ _ _ _ => ⟨0, fun mw _ c₁₂ C₁₉ C₁₇ h12 h19 h17 => ?_⟩⟩⟩
  obtain ⟨crl', hcrl', HH⟩ := HH F c₁₂ C₁₉ h12 h19
  refine ⟨0, crl', 1, cdp', 1, 1, 0, hcrl', one_pos, hcdp', one_pos, one_pos, ?_⟩
  intro K e1 e2 e3 e4 e5 hcQ ham0 ham _ hcrl0 hcrl _ hcdp _ _ κ hκ mm hmm _
  subst e1 e2 e3 e4 e5
  have hexp := Real.exp_pos (-(128 * (2 ^ (10 : ℕ) * κ)))
  obtain ⟨η, hη, hη1, -, hη2⟩ := exists_eta (LAc.Cct G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) 0 (mul_pos hc₁₅ hmm)
  refine ⟨0, fun q _ C₁₀ _ mM _ _ a₃ a₅ γ _ _ _ _ => ?_⟩
  obtain ⟨ρ₁, hρ₁, HF⟩ := exists_stepField_finset G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (K.F.δ / 4) K.C₁₉
    (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc h12 hη (mul_pos hcrl0 hexp) {Cb, Cb'}
  refine ⟨ρ₁ / 3, by positivity, ?_⟩
  intro εf hεf hεfl E₀ hE₀ ν cloc k n 𝒢 cΓ c αp₀ αp₁ α₀ α₁ D 𝒞 hE₀' Z hZ Y hY U Kq ψ p hr hargs A hA
  by_cases hYn : Y.Nonempty
  · rw [D.Vp_eq 𝒞 hE₀' hYn, D.Vb_eq 𝒞 hE₀' hYn]
    refine HH D.step hcQ ham ham0 hcdp hcrl D.reg0 D.gJ D.gb 𝒞 hE₀' η hη hη2 hη1 A hA.1.lieC (fun x h0 hx C hC => HF x h0 ?_ C ?_)
      D.hmc D.hRS D.hmn Y Z hZ hY U Kq ψ p hr hargs
    · have := hA.1.small
      linarith only [this, hεfl, hx]
    · simpa using hC
  · rw [D.Vp_empty 𝒞 hE₀' hYn, D.Vb_empty 𝒞 hE₀' hYn]

theorem pair_cont_claim (hsimple : SimpleLie hG) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀) (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct)
    (hρs : 1 ≤ ρ.Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct) (hβ0 : 0 < βd)
    (hβb : βd ≤ P₀.βb) (hβ1 : βd ≤ 1) (aV0 aV1 B₃ εBF : ℝ) :
    StepClaim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM βd mB RB aV0 aV1 B₃ εBF
      (pairContClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM ρ mB RB aV0 aV1 B₃ εBF) := by
  obtain ⟨cub, ab, CSb, CEb, δEb, cdp', c₁₅, Cbc, Cb, hcub, hab, -, hCEb, hδEb, hcdp', hc₁₅, -, -, HB⟩ :=
    pair_cont G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM hsimple ρ hρ₆ hρC hρδ hρt hρs hPol hβ0 hβb hβ1
  refine ⟨ab, CEb, δEb, 0, 0, hab, hCEb, hδEb, fun RW _ => ⟨cub, 0, hcub,
    fun F _ hFβ _ _ _ _ _ => ⟨0, fun mw _ c₁₂ C₁₉ C₁₇ h12 h19 h17 => ?_⟩⟩⟩
  obtain ⟨crlb, c₁₁b, hcrlb, hc₁₁b, HB⟩ := HB F hFβ c₁₂ C₁₉ C₁₇ h12 h19 h17
  refine ⟨CSb, crlb, c₁₁b, cdp', 1, 1, 0, hcrlb, hc₁₁b, hcdp', one_pos, one_pos, ?_⟩
  intro K e1 e2 e3 e4 e5 hcQ ham0 ham hCS hcrl0 hcrl hc₁₁ hcdp _ _ κ hκ mm hmm hmma
  subst e1 e2 e3 e4 e5
  have hexp := Real.exp_pos (-(128 * (2 ^ (10 : ℕ) * κ)))
  obtain ⟨εb, hεb, HB⟩ := HB κ hκ mm hmm (hmma.trans ham)
  obtain ⟨η, hη, hη1, -, hη2⟩ := exists_eta (LAc.Cct G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) 0 (mul_pos hc₁₅ hmm)
  refine ⟨0, fun q _ C₁₀ _ mM hE _ a₃ a₅ γ _ _ _ _ => ?_⟩
  obtain ⟨εg, hεg, HF⟩ := exists_stepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (K.F.δ / 4) K.C₁₉
    (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc Cb h12 hη (mul_pos hcrl0 hexp)
  refine ⟨min εb εg, lt_min hεb hεg, ?_⟩
  intro εf hεf hεfl E₀ hE₀ ν cloc k n 𝒢 cΓ c αp₀ αp₁ α₀ α₁ D Pm _ 𝒞 hE₀' hCc h₀ A hA Z hZ Y hY q' U A' Kq ψ p hr hargs
  by_cases hYn : Y.Nonempty
  · simp only [D.Vp_eq _ hE₀' hYn]
    exact HB εf hεf (hεfl.trans (min_le_left _ _)) mM hE α₀ α₁ E₀ hE₀ D.step hCS hcQ hcrl hc₁₁ hcdp ham0 ham 𝒞 hE₀' hCc h₀ η
      hη hη2 hη1 (fun x h0 hx => HF x h0 (hx.trans (hεfl.trans (min_le_right _ _)))) D.hmc D.hRS D.hmn Y hYn Z hZ hY q' U A' Kq
      ψ p hr hargs A hA.lieC hA.small
  · simp only [D.Vp_empty _ hE₀' hYn]
    exact ⟨fun _ _ => continuousAt_const, fun s c _ _ _ _ => Finset.sum_eq_zero fun x _ => mul_zero _⟩

end RetainedUnit
end CoreLean

end
