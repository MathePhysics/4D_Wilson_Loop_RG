module

public import CoreLean.LAClaimAux
public import CoreLean.LALayerCont
public import CoreLean.LALayerGauge
public import CoreLean.LALayerBg

@[expose] public section

/-! # The clauses of the layers

BALABAN_CORE.tex, `prop:localised-action`(vi) at the pairs `LayerRep`, for the potentials `StepPot.Vl`, with the numbers chosen
in the order of the core.
* `layerClause`, `layer_claim`: (iii), the invariance, the holomorphy, and the value at the background.
* `layerContClause`, `layer_cont_claim`: (iv). -/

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

/-- **(vi)**: the bounds, the invariance, the holomorphy, and the value at the background. -/
def layerClause (aV0 aV1 B₃ εBF : ℝ) :
    StepClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB aV0 aV1 B₃ εBF :=
  fun _ q C₁₀ εf E₀ _ _ _ _ _ _ _ 𝒢 _ _ _ _ c _ _ α₀ α₁ D =>
    ∀ (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) (Y : Set 𝒢.Tr), 𝒢.YMeets Y →
      (∀ t n' γ₀', 0 < t → 0 < n' → 0 < γ₀' → t + n' + γ₀' ≤ c →
        (∀ q' U A' K ψ p, 𝒢.LayerRep Y t n' γ₀' q' U A' K ψ p → ∀ A, 𝒢.IsField 𝒞.g εf A →
          (D.Vl 𝒞 hE₀ Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q')).Bounds Y C₁₀ E₀ εf q A ∧
          ∀ w : Site (SequenceAverages.N0 𝒢.S) → GLN, (∀ x, w x ∈ G.carrier) →
            (D.Vl 𝒞 hE₀ Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (gaugePair 𝒢.S w q'))).V (𝒢.adField w A) =
              (D.Vl 𝒞 hE₀ Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q')).V A) ∧
        ∀ (m : ℕ) (Ω : Set (Fin m → ℂ)), IsOpen Ω →
          ∀ (U : SupportedConfig 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) N)
          (q' : (Fin m → ℂ) → PairOn (N := N) 𝒢.S (tilde 𝒢.S 𝒢.side Y))
          (A' : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S))
          (K : (Fin m → ℂ) → Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : (Fin m → ℂ) → Form0 N (SequenceAverages.N0 𝒢.S))
          (p : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S)) (A : (Fin m → ℂ) → 𝒢.Fld),
          AnalyticOnNhd ℂ A' Ω → AnalyticOnNhd ℂ K Ω → AnalyticOnNhd ℂ ψ Ω → AnalyticOnNhd ℂ p Ω → AnalyticOnNhd ℂ A Ω →
          (∀ z ∈ Ω, 𝒢.LayerRep Y t n' γ₀' (q' z) U (A' z) (K z) (ψ z) (p z) ∧ 𝒢.IsField 𝒞.g εf (A z)) →
          AnalyticOnNhd ℂ (fun z => (D.Vl 𝒞 hE₀ Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' z))).V (A z)) Ω) ∧
      ((1 + (𝒢.S.L : ℝ) ^ (3 : ℕ)) * (B₃ * 𝒢.D.ε₁) < c → ∀ A, 𝒢.IsRealField 𝒞.g εf A →
        (D.Vl 𝒞 hE₀ Y (𝒢.bg Y)).V A = (D.Vb 𝒞 hE₀ Y).V A)

/-- **(iv) at the real pairs of (vi).** -/
def layerContClause (aV0 aV1 B₃ εBF : ℝ) :
    StepClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB aV0 aV1 B₃ εBF :=
  fun _ _ _ εf E₀ _ _ _ _ _ _ _ 𝒢 _ _ _ _ c _ _ α₀ α₁ D =>
    ∀ {Pm : Type} [TopologicalSpace Pm] (𝒞 : Pm → StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀), Couplings.Cont 𝒢 𝒞 →
    ∀ (h₀ : Pm) (A : 𝒢.Fld), 𝒢.IsField (𝒞 h₀).g εf A → ∀ t n' γ₀', 0 < t → 0 < n' → 0 < γ₀' → t + n' + γ₀' ≤ c →
    ∀ Y, 𝒢.YMeets Y → ∀ q' U A' K ψ p, 𝒢.LayerRep Y t n' γ₀' q' U A' K ψ p →
      (∀ b, q'.1 b ∈ G.carrier) → (∀ b, q'.2 b ∈ G.lie) →
      ContinuousAt (fun h => (D.Vl (𝒞 h) hE₀ Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q')).V A) h₀

variable {ρ βd}

include hN h28 hrM in
/-- The data of a pair of (vi) at the objects of the step. -/
theorem exists_layerData : ∃ cs' : ℝ, 0 < cs' ∧ ∀ {K : StepNums} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ}
    {k n mM : ℕ} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {a₃ a₅ γ cΓ c αp₀ αp₁ α₀ α₁ : ℝ}
    (D : StepPot G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB K 𝒢 a₃ a₅ γ cΓ c αp₀ αp₁ α₀ α₁), K.cs ≤ cs' → mm ≤ 1 →
    ∀ (Y : Set 𝒢.Tr), IsLocDomain 𝒢.S n Y → ∀ {t n' γ₀' : ℝ}, 0 < t → 0 < n' → 0 < γ₀' → t + n' + γ₀' ≤ c →
    ∀ {q' : PairOn (N := N) 𝒢.S (tilde 𝒢.S 𝒢.side Y)} {U : SupportedConfig 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) N}
      {A' : Form1 N (SequenceAverages.N0 𝒢.S)} {K' : Form2 N (SequenceAverages.N0 𝒢.S)}
      {ψ : Form0 N (SequenceAverages.N0 𝒢.S)} {p : Form1 N (SequenceAverages.N0 𝒢.S)},
      𝒢.LayerRep Y t n' γ₀' q' U A' K' ψ p →
    Nonempty (LayerChoice 𝒢.S n K.mw D.hmw' D.hC hG 𝒢.Q D.hj D.hmc D.hRS c (cellsOf 𝒢.S n D.hmn Y)
      (restrictPairTo 𝒢.S Y (centreYc 𝒢.S n K.mw D.hmw' D.hC (cellsOf 𝒢.S n D.hmn Y))
        (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y q'))) := by
  obtain ⟨cs', hcs', HC⟩ := layerChoice_of_rep G hG hGc hconn R₀ hR₀ P₀ hP₀
  refine ⟨cs' / 2, half_pos hcs', ?_⟩
  intro K ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 a₃ a₅ γ cΓ c αp₀ αp₁ α₀ α₁ D hcs hmm1 Y hY t n' γ₀' ht hn' hγ hsum q' U A' K' ψ p hr
  have hcc : (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (c + c) ≤ cs' := by
    have h1 := D.layer.sm.trans (mul_le_mul_of_nonneg_right hcs D.mm_pos.le)
    have h2 := mul_le_of_le_one_right (half_pos hcs').le hmm1
    linarith only [h1, h2]
  exact ⟨(HC 𝒢 K.mw D.hmw' D.hC D.hj D.step.ϱ_le D.step.M_ge D.step.sizes.mM1 D.hmc D.hRS D.hmn c hcc Y hY ht hn' hγ hsum
    hr).choose⟩

theorem layer_claim (hsimple : SimpleLie hG) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀) (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct)
    (hρs : 1 ≤ ρ.Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct) (hβ0 : 0 < βd)
    (hβb : βd ≤ P₀.βb) (hβ1 : βd ≤ 1) (hSize : 2 ≤ RB * R₀.L ^ mB) (hBox : RetainedBoxGaugeTheorem hG R₀.L mB RB)
    (aV0 aV1 B₃ εBF : ℝ) (hB₃ : 0 ≤ B₃) :
    StepClaim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM βd mB RB aV0 aV1 B₃ εBF
      (layerClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM ρ mB RB aV0 aV1 B₃ εBF) := by
  obtain ⟨cub, ab, csb, CSb, CEb, δEb, qb, hcub, hab, -, hcsb, hCEb, hδEb, HB⟩ :=
    layer_bounds G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM hsimple ρ hρ₆ hρC hρδ hρt hρs hPol hβ0 hβb hβ1 hSize hBox
  obtain ⟨cQg, Kf, cmf, amg, c₁₅, Cbc, Cb, csg, hcQg, hKf, hcmf, hamg, hc₁₅, -, -, hcsg, HR⟩ :=
    layer_gauge G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM hSize hBox
  obtain ⟨csh, cuh, ah, c₁₅h, Cct', Cbs, hcsh, hcuh, hah, hc₁₅h, -, -, HH⟩ :=
    layer_holo G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM hSize hBox
  obtain ⟨csv, cuv, av, Cbv, hcsv, hcuv, hav, -, HV⟩ := layer_bg G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  obtain ⟨csd, hcsd, HC⟩ := exists_layerData G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB
  refine ⟨min (min ab amg) (min (min ah av) 1), CEb, δEb, qb, 0,
    lt_min (lt_min hab hamg) (lt_min (lt_min hah hav) one_pos), hCEb, hδEb, fun RW _ =>
    ⟨min (min cub cQg) (min cuh cuv), 0, lt_min (lt_min hcub hcQg) (lt_min hcuh hcuv),
    fun F _ hFβ _ _ _ _ _ => ⟨0, fun mw _ c₁₂ C₁₉ C₁₇ h12 h19 h17 => ?_⟩⟩⟩
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  obtain ⟨crlb, c₁₁b, hcrlb, hc₁₁b, HB⟩ := HB F hFβ c₁₂ C₁₉ C₁₇ h12 h19 h17
  obtain ⟨crlh, c₁₁h, hcrlh, hc₁₁h, HH⟩ := HH F c₁₂ C₁₉ C₁₇ h12 h19 h17
  obtain ⟨crlv, hcrlv, HV⟩ := HV F c₁₂ C₁₉ h12 h19
  have hcrg : 0 < crl₀ Kf cmf hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 :=
    crl₀_pos (zero_le_one.trans hKf) hcmf hG hrM R₀ h12 h19 hθ one_pos le_rfl
  refine ⟨CSb, min (min crlb (crl₀ Kf cmf hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0)) (min crlh crlv), min c₁₁b c₁₁h, 1,
    min (min csb csg) (min (min csh csv) csd), 1, 0, lt_min (lt_min hcrlb hcrg) (lt_min hcrlh hcrlv), lt_min hc₁₁b hc₁₁h,
    one_pos, lt_min (lt_min hcsb hcsg) (lt_min (lt_min hcsh hcsv) hcsd), one_pos, ?_⟩
  intro K e1 e2 e3 e4 e5 hcQ ham0 ham hCS hcrl0 hcrl hc₁₁ hcdp hcs _ κ hκ mm hmm hmma
  subst e1 e2 e3 e4 e5
  have hexp := Real.exp_pos (-(128 * (2 ^ (10 : ℕ) * κ)))
  have hmm1 : mm ≤ 1 := hmma.trans (ham.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨C₁₀b, εb, hC₁₀b, hεb, HB⟩ := HB κ hκ mm hmm (hmma.trans (ham.trans ((min_le_left _ _).trans (min_le_left _ _))))
  obtain ⟨η, hη, hη1, hη3, hη2⟩ := exists_eta (LAc.Cct G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) Cct' (mul_pos (lt_min hc₁₅ hc₁₅h) hmm)
  have hηg : 6 * η < c₁₅ * mm := hη2.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hmm.le)
  have hηh : 6 * η ≤ c₁₅h * mm := hη2.le.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmm.le)
  refine ⟨C₁₀b, fun q hq C₁₀ hC mM hE _ a₃ a₅ γ _ _ _ _ => ?_⟩
  obtain ⟨ρ₁, hρ₁, HF⟩ := exists_stepField_finset G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (K.F.δ / 4) K.C₁₉
    (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc h12 hη (mul_pos hcrl0 hexp) (insert Cb (insert Cbv Cbs))
  refine ⟨min εb (ρ₁ / 6), lt_min hεb (by positivity), ?_⟩
  intro εf hεf hεfl E₀ hE₀ ν cloc k n 𝒢 cΓ c αp₀ αp₁ α₀ α₁ D 𝒞 hE₀' Y hY
  have hε6 : 6 * εf ≤ ρ₁ := by have := hεfl.trans (min_le_right _ _); linarith only [this]
  have hYt : Y ⊆ tilde 𝒢.S 𝒢.side Y := Set.subset_union_left
  have hcsd := hcs.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨fun t n' γ₀' ht hn' hγ hsum => ⟨fun q' U A' Kq ψ p hr A hA => ⟨?_, fun w hw => ?_⟩, ?_⟩, fun hBε A hA => ?_⟩
  · have h := HB εf hεf (hεfl.trans (min_le_left _ _)) mM hE α₀ α₁ E₀ hE₀ D.step D.layer hCS
      (hcQ.trans ((min_le_left _ _).trans (min_le_left _ _))) (hcrl.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hc₁₁.trans (min_le_left _ _)) ham0 (ham.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hcs.trans ((min_le_left _ _).trans (min_le_left _ _))) 𝒞 hE₀' η Cbc Cb _ hη hη1
      (fun x h0 hx => HF x h0 (by linarith only [hx, hε6, hεf]) Cb (Finset.mem_insert_self _ _)) D.hmc D.hRS D.hmn Y hY _
      (HC D hcsd hmm1 Y hY.1 ht hn' hγ hsum hr) (restrictPairTo_snd_mem (G.lie_subset_lieC G.zero_mem_lie) hr.second_mem) A hA
    exact h.mono G hC₁₀b.le hC hq hE₀' hεf.le
  · rw [restrictPairTo_gaugePair hYt]
    refine HR (PairStep.mono G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM D.step
      (hcQ.trans ((min_le_left _ _).trans (min_le_right _ _))) le_rfl
      (ham.trans ((min_le_left _ _).trans (min_le_right _ _)))) D.layer hmm1
      (hcs.trans ((min_le_left _ _).trans (min_le_right _ _))) (hcrl.trans ((min_le_left _ _).trans (min_le_right _ _))) 𝒞 hE₀'
      η hη hηg hη1 A hA.lieC (HF _ (mul_nonneg 𝒞.g_pos.le (norm_nonneg _)) ?_ Cb (Finset.mem_insert_self _ _)) D.hmc D.hRS D.hmn
      hY.1 _ (HC D hcsd hmm1 Y hY.1 ht hn' hγ hsum hr) (restrictPairTo_snd_mem (G.lie_subset_lieC G.zero_mem_lie) hr.second_mem) w hw
    have := hA.small
    linarith only [this, hε6, hεf]
  · intro m Ω hΩ U q' A' Kq ψ p A h1 h2 h3 h4 h5 h6
    exact HH D.step D.layer (hcs.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))))
      (hcQ.trans ((min_le_right _ _).trans (min_le_left _ _)))
      (ham.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) ham0
      (hcrl.trans ((min_le_right _ _).trans (min_le_left _ _))) (hc₁₁.trans (min_le_right _ _)) hmm1 𝒞 hE₀' η hη hηh hη1 hη3 ρ₁
      Cbc hρ₁ (fun x h0 hx C hC => HF x h0 hx C (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hC))) D.hmc D.hRS D.hmn Y
      hY.1 t n' γ₀' ht hn' hγ hsum m Ω hΩ U q' A' Kq ψ p A h1 h2 h3 h4 h5 fun z hz => ⟨(h6 z hz).1, (h6 z hz).2.lieC, by
        have := (h6 z hz).2.small
        linarith only [this, hε6]⟩
  · rw [D.Vb_eq 𝒞 hE₀' (hY.2.mono inter_subset_left)]
    refine HV D.step D.layer (hcs.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) hmm hmm1
      (hcQ.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (ham.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) ham0
      (hcrl.trans ((min_le_right _ _).trans (min_le_right _ _))) hB₃ D.reg0 D.gJ D.gb 𝒞 hE₀' η hη hη1 A hA.1.lieC Cbc
      (fun x h0 hx => HF x h0 ?_ Cbv (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) D.hmc D.hRS D.hmn Y hY.1 hBε
    have := hA.1.small
    linarith only [this, hε6, hx, hεf]

theorem layer_cont_claim (hsimple : SimpleLie hG) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀) (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct)
    (hρs : 1 ≤ ρ.Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct) (hβ0 : 0 < βd)
    (hβb : βd ≤ P₀.βb) (hβ1 : βd ≤ 1) (hSize : 2 ≤ RB * R₀.L ^ mB) (hBox : RetainedBoxGaugeTheorem hG R₀.L mB RB)
    (aV0 aV1 B₃ εBF : ℝ) :
    StepClaim G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM βd mB RB aV0 aV1 B₃ εBF
      (layerContClause G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM ρ mB RB aV0 aV1 B₃ εBF) := by
  obtain ⟨cub, ab, csb, CSb, CEb, δEb, hcub, hab, hab1, hcsb, hCEb, hδEb, HB⟩ :=
    layer_cont G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM hsimple ρ hρ₆ hρC hρδ hρt hρs hPol hβ0 hβb hβ1 hSize hBox
  obtain ⟨csd, hcsd, HC⟩ := exists_layerData G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM mB RB
  refine ⟨ab, CEb, δEb, 0, 0, hab, hCEb, hδEb, fun RW _ => ⟨cub, 0, hcub,
    fun F _ hFβ _ _ _ _ _ => ⟨0, fun mw _ c₁₂ C₁₉ C₁₇ h12 h19 h17 => ?_⟩⟩⟩
  obtain ⟨crlb, c₁₁b, hcrlb, hc₁₁b, HB⟩ := HB F hFβ c₁₂ C₁₉ C₁₇ h12 h19 h17
  refine ⟨CSb, crlb, c₁₁b, 1, min csb csd, 1, 0, hcrlb, hc₁₁b, one_pos, lt_min hcsb hcsd, one_pos, ?_⟩
  intro K e1 e2 e3 e4 e5 hcQ ham0 ham hCS hcrl0 hcrl hc₁₁ hcdp hcs _ κ hκ mm hmm hmma
  subst e1 e2 e3 e4 e5
  have hmm1 : mm ≤ 1 := hmma.trans (ham.trans hab1)
  obtain ⟨εb, hεb, HB⟩ := HB κ hκ mm hmm (hmma.trans ham)
  obtain ⟨η, hη, hη1, -, -⟩ := exists_eta (LAc.Cct G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) 0 one_pos
  refine ⟨0, fun q _ C₁₀ _ mM hE _ a₃ a₅ γ _ _ _ _ => ?_⟩
  obtain ⟨εg, hεg, HF⟩ := exists_stepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (K.F.δ / 4) K.C₁₉
    (2 ^ (10 : ℕ) * κ + 1 / 2) 0 0 h12 hη one_pos
  refine ⟨min εb εg, lt_min hεb hεg, ?_⟩
  intro εf hεf hεfl E₀ hE₀ ν cloc k n 𝒢 cΓ c αp₀ αp₁ α₀ α₁ D Pm _ 𝒞 hE₀' hCc h₀ A hA t n' γ₀' ht hn' hγ hsum Y hY q' U A' Kq ψ p
    hr hq1 hq2
  exact HB εf hεf (hεfl.trans (min_le_left _ _)) mM hE α₀ α₁ E₀ hE₀ D.step D.layer hCS hcQ hcrl hc₁₁ ham0 ham
    (hcs.trans (min_le_left _ _)) 𝒞 hE₀' hCc h₀ η 0 0 _ hη hη1
    (fun x h0 hx => HF x h0 (hx.trans (hεfl.trans (min_le_right _ _)))) D.hmc D.hRS D.hmn Y hY _
    (HC D (hcs.trans (min_le_right _ _)) hmm1 Y hY.1 ht hn' hγ hsum hr) (restrictPairTo_fst_mem hq1)
    (restrictPairTo_snd_mem G.zero_mem_lie hq2) A hA.lieC hA.small

end RetainedUnit
end CoreLean

end
