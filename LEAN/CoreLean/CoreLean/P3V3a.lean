module

public import CoreLean.US15f7
public import CoreLean.P3Y
public import CoreLean.P3V0
public import CoreLean.P3V2b

@[expose] public section

/-! # `thm:unit-lattice`(v), P3V3a: the assembly on one sequence

`ulv_perS`: the body of `thm:unit-lattice`(v) after `m_M` (`ULVBody`), from the bodies of `thm:walk-structure` (`WSBody`,
`R_W = 2`), `lem:local-units` (`LUBody`), `lem:unit-form-walks` (`UFW2Body`), `lem:unit-inverse-walks` (`UIW3Body`) and
`lem:unit-second-entry` after `m_M` (`USE2mBody`) at the numbers chosen in `unit_lattice_v_T'`: the family of `Y`
(`y_family_perS`), UFW2 at it, its family moved to `𝔔_Γ(c_E, c_Γ)`, UIW3 and its (iv), `lem:unit-second-entry` with the
family of (iv) moved to `𝔔'_Γ(c'_Γ)`, and `ulv_combine`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`thm:unit-lattice`(v) on one sequence** (see the module documentation). -/
theorem ulv_perS {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) {β rM rMax : ℝ} (hrM : 0 < rM)
    (hrMmax : rM ≤ rMax) {m₁ m₃ m₀F m₀I m₀U e₁ e₃ e₀F e₀I e₀U mw₁ mw₃ mwF mwI mwU n0 nBs nBp nI1 nI2 M₁ R₁ : ℕ}
    {MstF MstI MstU Mst₃ ϱb γbU : ℝ} {aw₁ cw₁ Bsf Bw δsf δ₁ cL cwL Clf Cu : ℝ} {mM : ℕ}
    {ccube cE cGam cGam' cEF cGamF cGam'U aw δ₀ γb θΓ Cent CU δU Ch CI γU δD : ℝ}
    {γf γr κU θU CΓU CinvU AU CY K1 A KI AI : ℝ}
    (hWS : WSBody hG R₀ β 2 two_le_two_nat m₁ e₁ mw₁ aw₁ cw₁ Bsf Bw δsf)
    (hLUS : LUBody hG R₀ β δ₁ m₃ e₃ mw₃ Mst₃ cL cwL Clf mM Cu)
    (hF : UFW2Body hG R₀ β ccube rM aw δ₀ m₀F e₀F mwF MstF cEF γb θΓ Cent cGamF CU δU)
    (hI : UIW3Body hG R₀ rMax β ccube cE cGam CU δU aw m₀I e₀I mwI M₁ R₁ MstI ϱb Ch cGam'U)
    (hUm : USE2mBody hG R₀ β CinvU θU γr m₀U e₀U mwU MstU γbU (50 * R₀.L) (200 * R₀.L)
      (two_le_200L R₀) (by omega) ccube cE cGam cGam' aw
      (min δD θU / 2 ^ 24) mM CI γU)
    (hClf : 0 ≤ Clf) (hBw : 0 ≤ Bw) (hδ₀ : 0 < δ₀) (hcc2 : ccube ≤ cw₁) (hcc3 : ccube ≤ cL)
    (hcc4 : ccube ≤ 1 / 256) (ha2 : aw ≤ aw₁) (hδ₀1 : δ₀ ≤ δ₁) (hδG : δ₀ / 4 ≤ δsf / 2 ^ 17)
    (hcE1 : cE ≤ cEF) (hcE3 : cE ≤ ccube) (hcG1 : cGam ≤ cGamF) (hcG3 : cGam ≤ cE) (hcG'1 : cGam' ≤ cGam'U)
    (hCU : 0 ≤ CU) (hδU : 0 < δU) (hγb : 0 < γb) (hCI : 0 ≤ CI) (hγU : 0 < γU) (hγf : 0 < γf)
    (hCinvU : 0 ≤ CinvU)
    (hγfdef : γf = ((120 : ℝ) * 2 ^ 17 * (R₀.L : ℝ) ^ 16)⁻¹)
    (hγrdef : γr = max (4 * Real.sqrt N * countND (200 * R₀.L) * CU * (R₀.toContSeq).c1 (1 / 2) (2 * δU) + 1)
      (2 * (R₀.toContSeq).c1 (1 / 2) (δU / 2) * countN2 R₀.L (200 * R₀.L) * CU))
    (hκUdef : κU = Real.sqrt N * countND (200 * R₀.L) * CU + 2 * γr + 1)
    (hθUdef : θU = min (δU / 4) (γf * δU / (24 * κU * (R₀.toContSeq).c1 (1 / 2) (δU / 2))))
    (hCΓUdef : CΓU = 16 * Real.sqrt N / γf)
    (hCinvUdef : CinvU = CΓU * (1 + (R₀.toContSeq).c1 (1 / 4) (θU / 4)))
    (hAUdef : AU = N * CU + (1 + Real.sqrt N))
    (hCYdef : CY = (R₀.toContSeq).c1 (1 / 4) (δ₀ / 8) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 4) *
      R₀.L * countN2 R₀.L (200 * R₀.L) ^ 2 * Clf ^ 2 * (2 * Bw))
    (hK1 : 0 ≤ K1) (hK1def : K1 = 4 * (R₀.toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N *
      ((R₀.L : ℝ) ^ 7 * (countND (200 * R₀.L) * CY))))
    (hA : 0 ≤ A) (hAdef : A = (R₀.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 R₀.L (200 * R₀.L) *
      (8 * (R₀.toContSeq).c1 (1 / 4) θΓ * (R₀.L : ℝ) ^ (2 : ℤ).natAbs * countN2 R₀.L (200 * R₀.L) * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (R₀.L : ℝ) ^ 2) * (Cpu R₀.L * (R₀.L : ℝ) ^ 2) * R₀.L))
    (hKI : 0 ≤ KI) (hKIdef : KI = 4 * Real.sqrt N * countND (200 * R₀.L) * CU * (R₀.toContSeq).c1 (1 / 2) (δU / 2))
    (hAI : 0 ≤ AI) (hAIdef : AI = (R₀.toContSeq).c1 (1 / 2) (θU / 4) * countN2 R₀.L (200 * R₀.L) *
      (8 * (R₀.toContSeq).c1 (1 / 4) θU * countN2 R₀.L (200 * R₀.L) * CΓU * AU * Ch * R₀.L))
    (hn0 : ∀ S : SeqDom, S.L = R₀.L → n0 ≤ S.mM → 21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      LargeFor (S := S) δ₀)
    (hnBs : ∀ S : SeqDom, S.L = R₀.L → nBs ≤ S.mM → 16 * K1 / (δ₀ * γb) ≤ (S.L : ℝ) ^ S.mM)
    (hnBp : ∀ S : SeqDom, S.L = R₀.L → nBp ≤ S.mM → 36 * A / δ₀ ≤ (S.L : ℝ) ^ S.mM)
    (hnI1 : ∀ S : SeqDom, S.L = R₀.L → nI1 ≤ S.mM → 8 * KI / (11 * δU * γf) ≤ (S.L : ℝ) ^ S.mM)
    (hnI2 : ∀ S : SeqDom, S.L = R₀.L → nI2 ≤ S.mM → 4 * AI / δU ≤ (S.L : ℝ) ^ S.mM) :
    ULVBody hG R₀ β rM (m₁ + m₃ + m₀F + m₀I + m₀U) (e₁ + e₃ + e₀F + e₀I + e₀U)
      (mw₁ + mw₃ + mwF + mwI + mwU + n0 + nBs + nBp + nI1 + nI2) M₁ R₁ (max (max MstF MstI) (max MstU Mst₃)) ϱb
      ccube cE cGam cGam' aw γr (50 * R₀.L) (200 * R₀.L) mM (two_le_200L R₀) (by omega)
      (CU + CI * γU + 2 * CinvU) (min δU (min δD θU / 2 ^ 24)) γU γb γbU cGam'U := by
  intro γ hγ hγU' S n hSL hn hR12 hM1 hR1 hϱ h10 hΩ2 hWide mw' hmw hC hTm hM hR e m' hme heM hWSv hsep ΩD hD _ Sb hSb
  dsimp only
  obtain ⟨B₀, hB₀⟩ : ∃ b : ℝ, b = CU + CI * γU + 2 * CinvU := ⟨_, rfl⟩
  have hB₀2 : 2 * CinvU ≤ B₀ := by rw [hB₀]; have := mul_nonneg hCI hγU.le; linarith
  subst hCinvUdef hCΓUdef hθUdef hκUdef hγrdef hAUdef hγfdef
  have hWS0 := hWSv
  obtain ⟨hTL, hT10, he2, hm0, he0, hmwT, h21, hnn, hRM, hMstT⟩ := hWSv
  replace hmwT : mw₁ + mw₃ + mwF + mwI + mwU + n0 + nBs + nBp + nI1 + nI2 ≤ (walkSeq S n mw' hmw hC).mM := hmwT
  have hmwW : mw₁ + mw₃ + mwF + mwI + mwU + n0 + nBs + nBp + nI1 + nI2 ≤ (walkSeq S n mw' hmw hC).mM := hmwT
  have hWSF : WalkSetting R₀ m₀F e₀F mwF MstF (walkSeq S n mw' hmw hC) e m' :=
    WalkSetting.mono (by omega) (by omega) (by omega) ((le_max_left _ _).trans (le_max_left _ _)) hWS0
  have hWSI : WalkSetting R₀ m₀I e₀I mwI MstI (walkSeq S n mw' hmw hC) e m' :=
    WalkSetting.mono (by omega) (by omega) (by omega) ((le_max_right _ _).trans (le_max_left _ _)) hWS0
  have hWSU : WalkSetting R₀ m₀U e₀U mwU MstU (walkSeq S n mw' hmw hC) e m' :=
    WalkSetting.mono (by omega) (by omega) (by omega) ((le_max_left _ _).trans (le_max_right _ _)) hWS0
  have hWS3 : WalkSetting R₀ m₃ e₃ mw₃ Mst₃ (walkSeq S n mw' hmw hC) e m' :=
    WalkSetting.mono (by omega) (by omega) (by omega) ((le_max_right _ _).trans (le_max_right _ _)) hWS0
  have hRW2 : 2 ≤ (200 * R₀.L) := by omega
  have hRW0 : (200 * R₀.L) ≠ 0 := by omega
  have hRWX : (200 * R₀.L) ≠ (50 * R₀.L) := by omega
  have hsep2 : 27 * ((20 + 2 * 2) * (walkSeq S n mw' hmw hC).L) ≤ (walkSeq S n mw' hmw hC).R :=
    le_trans (Nat.mul_le_mul_left 27 (Nat.mul_le_mul_right _ (by omega))) hsep
  -- `thm:walk-structure` and `lem:local-units` on the sequence
  obtain ⟨-, -, -, bG, hGf, hGx⟩ :=
    hWS (walkSeq S n mw' hmw hC) hTL hM hR hme heM hT10 he2 (by omega) (by omega) (by omega) h21 hnn hRM hsep2 hD
  have h120 : 120 ≤ (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mT := le_trans (Nat.mul_le_mul_left 10 hM) hT10.le
  have h16 : (16 : ℝ) ≤ ellT (walkSeq S n mw' hmw hC).L (walkSeq S n mw' hmw hC).mT := by
    have h : (120 : ℝ) ≤ ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mT := by exact_mod_cast h120
    show (16 : ℝ) ≤ 2 * ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mT
    linarith only [h]
  obtain ⟨-, hii, -⟩ := hLUS (walkSeq S n mw' hmw hC) hTm hM hR hme heM hWS3 h16 (200 * R₀.L) hD (isWide_oldSeq (S := S) n Fact.out)
  -- the expansions of `Q` and `Q^*` cut to `Ω_D`
  have hxQ' := fun Φ : Quad (walkSeq S n mw' hmw hC) N => exp_sigF1
    (E := LBond (walkSeq S n mw' hmw hC) → Matrix (Fin N) (Fin N) ℂ) hD
    (fun Φ => Qseq (walkSeq S n mw' hmw hC) (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U) Φ
  have hxQs' := fun Φ : Quad (walkSeq S n mw' hmw hC) N => exp_sigDat
    (E := Form1 N (SequenceAverages.N0 (walkSeq S n mw' hmw hC))) hD
    (fun Φ => QseqStar (walkSeq S n mw' hmw hC) (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U) Φ
  obtain ⟨-, -, -, ⟨bQ, hQf, hxQ⟩, -, ⟨bQs, hQsf, hxQs⟩⟩ := hii (walkZ hD (200 * R₀.L)) (fun _ => rfl)
  -- `M` large for `δ₀`
  have hL0T : LargeFor (S := (walkSeq S n mw' hmw hC)) δ₀ := hn0 (walkSeq S n mw' hmw hC) hTL (by omega) hRM
  have hL1T : (1 : ℝ) ≤ (walkSeq S n mw' hmw hC).L := by exact_mod_cast (walkSeq S n mw' hmw hC).Lpos
  have hlogT : 0 ≤ Real.log (walkSeq S n mw' hmw hC).L := Real.log_nonneg hL1T
  have hBr4 : ((walkSeq S n mw' hmw hC).toContSeq).r1 (1 / 4) (δ₀ / 4) ≤ (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    have h := (hL0T 2 (by norm_num)).1
    rwa [show δ₀ / 2 ^ 2 = δ₀ / 4 by ring] at h
  have hBr8 : ((walkSeq S n mw' hmw hC).toContSeq).r1 (1 / 4) (δ₀ / 8) ≤ (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    have h := (hL0T 3 (by norm_num)).1
    rwa [show δ₀ / 2 ^ 3 = δ₀ / 8 by ring] at h
  have hBlog : 4 * Real.log (walkSeq S n mw' hmw hC).L ≤ δ₀ / 8 * (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    have h := (hL0T 3 (by norm_num)).2.2
    rw [show δ₀ / 8 = δ₀ / 2 ^ 3 by ring]
    linarith
  -- the family of `Y`
  obtain ⟨bY, hYf, hradY, hindY, hexpY⟩ := y_family_perS hG (RW := 200 * R₀.L) (KQ := uaKQ hD) (KQs := uaKQs hD) (ωG := gwsW hD 2 two_le_two_nat)
    (KG := gwsK hme heM hD G hG 2 two_le_two_nat) (two_le_200L R₀) hsep hD hClf hBw hδ₀
    hcc2 hcc3 ha2 hδ₀1 hδG hBr4 hBr8 hBlog hQf (fun q Φ Φ' h => by simp only [uaKQ, h])
    (fun Φ _ => hxQ' Φ) hQsf (fun q Φ Φ' h => by simp only [uaKQs, h])
    (fun Φ _ => hxQs' Φ) hGf (fun Φ h1 h2 => hGx Φ ⟨h1, h2⟩)
  have hMwT : ∀ {k : ℕ} {x : ℝ}, (∀ S : SeqDom, S.L = R₀.L → k ≤ S.mM → x ≤ (S.L : ℝ) ^ S.mM) → k ≤ (walkSeq S n mw' hmw hC).mM →
      x ≤ ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM := fun h hk => h (walkSeq S n mw' hmw hC) hTL hk
  have hsmE := mw_bs (S := (walkSeq S n mw' hmw hC)) (N := N) R₀ hTL (200 * R₀.L) hδ₀ hγb hCYdef hK1 hK1def (hMwT hnBs (by omega))
  have hsmP := mw_bp (S := (walkSeq S n mw' hmw hC)) (N := N) R₀ hTL (200 * R₀.L) hδ₀ hCYdef hA hAdef (hMwT hnBp (by omega))
  have hCYT : 0 ≤ ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 4) (δ₀ / 8) * ((walkSeq S n mw' hmw hC).toContSeq).c1 (1 / 4) (δ₀ / 4) * (walkSeq S n mw' hmw hC).L *
      countN2 (walkSeq S n mw' hmw hC).L (200 * R₀.L) ^ 2 * Clf ^ 2 * (2 * Bw) := by
    have := c1_nonnegS (walkSeq S n mw' hmw hC) (1 / 4) (δ₀ / 8)
    have := c1_nonnegS (walkSeq S n mw' hmw hC) (1 / 4) (δ₀ / 4)
    have : (0 : ℝ) ≤ countN2 (walkSeq S n mw' hmw hC).L (200 * R₀.L) := by unfold countN2; positivity
    positivity
  -- `lem:unit-form-walks` on the sequence, moved to `𝔔_Γ(c_E, c_Γ)`
  obtain ⟨bF, -, hfamF, hindF, hradF, hRF, hπF, hexpF, hentF, hiiF⟩ :=
    hF S n hSL hn hR12 mw' hmw hC hM hR hme heM hWSF hsep hD _ (ulvωY hD (200 * R₀.L) (two_le_200L R₀)) bY
      (ulvKY hG hD hme heM (200 * R₀.L) (two_le_200L R₀)) hCYT hYf hradY hindY hexpY hsmE hsmP Sb hSb
  have hsubQ : ∀ q r Φ, Φ ∈ QGam (hM := hM) (hR := hR) (N := N) G ccube cE (50 * R₀.L) cGam q r →
      Φ ∈ QGam (hM := hM) (hR := hR) (N := N) G ccube cEF (50 * R₀.L) cGamF q r := fun q r Φ h => qGam_mono G hcE1 hcG1 q r h
  have hloc' := qGam_local (hM := hM) (hR := hR) (N := N) G hG hcE3 (hcE3.trans hcc4) (hcG3.trans (hcE3.trans hcc4)) (50 * R₀.L)
  -- `lem:unit-inverse-walks` on the sequence
  have hMw0 : (0 : ℝ) < ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM := by positivity
  have hsmI := uiw_small1 hKI hδU hγf hMw0 (hMwT hnI1 (by omega))
  have hsmA := uiw_small2 hAI hδU hMw0 (hMwT hnI2 (by omega))
  rw [hKIdef] at hsmI
  obtain ⟨-, hiv⟩ := hI rM hrM hrMmax S n hSL hn hR12 hM1 hR1 hϱ h10 hΩ2 hWide mw' hmw hC hM hR hme heM hWSI hsep hD
    hsmI Sb hSb _ bF _ hloc' (hfamF.mono_dom hsubQ) hindF hradF hRF hπF
    (fun Φ hΦ hWC => hexpF Φ ⟨hΦ.of_sub hsubQ, hWC⟩) (fun ι Φ hΦ => hentF ι Φ (hΦ.of_sub hsubQ))
    (fun q hq hqn hne ι hι Φ hΦ c hc c' hc' Z =>
      (hiiF q hq hqn 0 le_rfl).2.2.2.2.1 hne ι hι Φ (hΦ.of_sub hsubQ) c hc c' hc' Z)
  obtain ⟨b', hfamK, hcontK, -, hInvK⟩ := hiv (by
    dsimp only
    refine le_trans (le_of_eq ?_) hsmA
    rw [hAIdef]
    ring)
  -- `lem:unit-second-entry` on the sequence
  have hsub' : ∀ q r Φ, Φ ∈ QGam' (hM := hM) (hR := hR) (N := N) G ccube cE (50 * R₀.L) cGam (200 * R₀.L) n cGam' q r →
      Φ ∈ QGam' (hM := hM) (hR := hR) (N := N) G ccube cE (50 * R₀.L) cGam (200 * R₀.L) n cGam'U q r :=
    fun q r Φ h => qGam'_mono G le_rfl le_rfl hcG'1 q r h
  obtain ⟨-, ⟨bD, hfamD, -, -, hexpD⟩, ⟨bK, hfamK2, hcontK2, -, hInvK2⟩⟩ :=
    hUm γ hγ hγU' (rM := rM) S n hSL hn hR12 mw' hmw hC hTm hM hR hme heM hWSU hsep hD Sb hSb _ _ b' _
      (fun x hx => (hfamK x hx).mono_dom hsub') hcontK
      (fun Φ hΦ hWC σ hσ x hx => (hInvK Φ (hΦ.of_sub hsub') hWC σ hσ).2 x hx)
  have hCIγ : CI * γ ≤ CI * γU := mul_le_mul_of_nonneg_left hγU' hCI
  have hCIγ0 : 0 ≤ CI * γ := mul_nonneg hCI hγ.le
  have hCIγU0 : 0 ≤ CI * γU := mul_nonneg hCI hγU.le
  have hc := ulv_combine hG S n mw' hmw hC hD (200 * R₀.L) rM aw Sb (QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE (50 * R₀.L) cGam (200 * R₀.L) n cGam' γ β)
    (B := B₀) (QGam (hM := hM) (hR := hR) (N := N) G ccube cEF (50 * R₀.L) cGamF)
    (fun q r Φ h => hsubQ q r Φ (qGam'_sub_qGam G hRW0 hRWX q r (qGamXT_sub_qGam' q r h)))
    hCU hCIγ0 (by rw [hB₀]; linarith) hB₀2 (min_le_left _ _) (min_le_right _ _)
    hfamF (fun Φ h1 h2 => hexpF Φ ⟨h1, h2⟩) hfamD (fun Φ hg σ hσ => (hexpD Φ hg σ hσ).1) hfamK2 hcontK2 hInvK2
  rw [hB₀] at hc
  obtain ⟨⟨bA, hA1⟩, hB⟩ := hc
  -- the two sides agree up to the unfolding of `useAtFams`, `useAtIn` and of reducible definitions
  delta useAtFams useAtIn
  with_reducible exact ⟨⟨bA, hA1⟩, ⟨_, hB⟩⟩

end WalkFamilies
end CoreLean

end
