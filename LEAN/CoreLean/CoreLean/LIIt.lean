module

public import CoreLean.LP5p
public import CoreLean.LIIl
public import CoreLean.LIIs

@[expose] public section

/-! # `lem:layer-pair`(ii) repaired, LIIt: the statement in the setting

**`lem:layer-pair`(ii)**, repaired (FINDINGS, 10 Dec 2026, 04:21), in the setting of `LayerPairItoVStatementT`, for
every `c_dl ≤ c_dl²` and `C_dl ≥ C_dl²` with `C_dlc_dl ≤ 1/128`: for `k` with values in `G`, a chart `d` at `(U, 𝐔)` and
a chart `dk` at `(U^k, 𝐔^k)`, the transformation `u = w_{B_k}⁻¹k̄w_B` carries the critical pair and the transports of
`d` to those of `dk` (`dk.transport = u·d.transport·k⁻¹`), `u = k̄e^{iμ}` with `μ ∈ 𝔤^c`, `‖μ‖ ≤ 6C_dlα₁`, and `u ∈ G`
for a gauge field `𝐔`.

Proof. `𝐔^k = e^{ia₀Ad_kA'}U^k` (`supportGauge_supportMove`) satisfies the hypotheses of the setting with the same
`α₀`, `α₁` (`supportGauge_plaq_hs`, `opNorm_Ad`), so (i) and `layerPair_v_pairV` apply to both pairs: the bounds of `w_B`,
`w_{B_k}`, their logarithms, the wide charts and their orbits. The deviation of the transformed pair is `B_k = β(B)`
(`supportDeviation_gauge`), `‖β(z)‖ = ‖z‖`; on the polydisc of radius
`r = min(C_dε₁(d), C_dε₁(dk), ε₁(d_w), ε₁(d_{w,k})) > ‖B‖`, `U_k(β(z)) = U(z)^{k̄}` (`chart_gauge_extend`, with the
orbits of the wide charts), and `W(𝐔^k) = k̄W(𝐔)k⁻¹` (`W_supportGauge_complex`); `chart_ii_clauses` gives the clauses.
* `norm_devGauge`, `layerPair_ii_R`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

theorem norm_devGauge {G : GaugeGroup N} (T : SeqDom) (k : Site (SequenceAverages.N0 T) → Matˣ)
    (hk : ∀ x, k x ∈ G.carrier) (z : LBond T → Mat) : ‖devGauge T k z‖ = ‖z‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun c => ?_
    show ‖Ad _ (z c)‖ ≤ _
    rw [GaugeGroup.opNorm_Ad (hk _)]
    exact norm_le_pi_norm z c
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => ?_
    have h := norm_le_pi_norm (devGauge T k z) c
    change ‖Ad _ (z c)‖ ≤ _ at h
    rwa [GaugeGroup.opNorm_Ad (hk _)] at h

/-- **`lem:layer-pair`(ii)**, repaired (see the module documentation). -/
theorem layerPair_ii_R (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cdl₂ Cdl₂ : ℝ, 0 < cdl₂ ∧ 0 < Cdl₂ ∧ ∀ cdl Cdl : ℝ, 0 < cdl → cdl ≤ cdl₂ → Cdl₂ ≤ Cdl →
      Cdl * cdl ≤ 1 / 128 →
  ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
    (hn : n < S.k) → S.Ω (n + 2) = ∅ →
    (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
  ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
  ∀ Ys : Set (Tor (ellT S.L S.mT)), LayerSupport S Y Ys →
  let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
  let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
  let Yf := SeqDom.ef TY ⁻¹' Ys
  ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdl →
  ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
    (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) → V = supportMove U A' →
    (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
    (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
      sp S.L S.k i * ‖A' b‖ ≤ α₁) →
    (∀ k : Site (SequenceAverages.N0 TY) → Matˣ, (∀ x, k x ∈ G.carrier) →
      ∀ (d : SupportChart hG SY Q.P Q.m₁_le Ys U V)
        (dk : SupportChart hG SY Q.P Q.m₁_le Ys (supportGauge U k) (supportGauge V k)),
        let u : Site (SequenceAverages.N0 TY) → Matˣ := fun x => (dk.wB x)⁻¹ * blockConst TY k x * d.wB x
        (∀ b : supportBondSet TY Yf, dk.critical b.val.1 b.val.2 = (d.critical.gauge u) b.val.1 b.val.2) ∧
        (∀ μ x, IsInteriorBond TY Yf μ x →
          current (aC TY) hG dk.critical μ x = Ad (u x) (current (aC TY) hG d.critical μ x)) ∧
        (∀ x, dk.transport x = u x * d.transport x * (k x)⁻¹) ∧
        (∀ A : Form1 N (SequenceAverages.N0 TY), transportForm dk.transport (fun μ x => Ad (k x) (A μ x)) =
          fun μ x => Ad (u x) (transportForm d.transport A μ x)) ∧
        (∃ μk : Site (SequenceAverages.N0 TY) → Mat,
          ∀ x, μk x ∈ G.lieC ∧ ‖μk x‖ ≤ 6 * Cdl * α₁ ∧ u x = blockConst TY k x * expU (Complex.I • μk x)) ∧
        ((∀ b, V b ∈ G.carrier) → ∀ x, u x ∈ G.carrier)) := by
  classical
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨cdl₀, Cdl₀, hcdl₀, hCdl₀, hI⟩ := layerPair_i G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cax, hcax, hAxC⟩ := retained_support_axial_chart G hG hGc (hS R₀) hh
  obtain ⟨cA, K, hcA, hK, hPair⟩ := layerPair_v_pairV G hG hGc hconn R₀ P₀ hP₀ hcax
  obtain ⟨cWg, hcWg, hWg⟩ := W_supportGauge_complex G hG hGc hComplex (hS R₀) hh
  obtain ⟨rlie, hrlie, hlieExp⟩ := lie_of_exp_mem G hGc
  refine ⟨min (min cdl₀ cA) (min cWg rlie), Cdl₀, lt_min (lt_min hcdl₀ hcA) (lt_min hcWg hrlie), hCdl₀, ?_⟩
  intro cdl Cdl hcdl hcdl5 hCdl hCc S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs SY TY Yf α₀ α₁ hα₀ hα₁ hsmall
    U V A' hUG hA'l hV hPl hA'b k hk d dk u
  have hc0 : cdl ≤ cdl₀ := hcdl5.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcA' : cdl ≤ cA := hcdl5.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcW : cdl ≤ cWg := hcdl5.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcl : cdl ≤ rlie := hcdl5.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCdl0 : 0 < Cdl := lt_of_lt_of_le hCdl₀ hCdl
  have hC8 : Cdl * cdl ≤ 1 / 8 := hCc.trans (by norm_num)
  -- the setting
  obtain ⟨hcol, hRM, hTh, -, hmM2, -⟩ := setting_facts G hG R₀ P₀ hP₀ S n Q hSL hSame hϱ hn h27 hmc hM Y Ys hY hYs
  have hmT : 2 ≤ TY.mT := by change 2 ≤ S.mT; exact hmM2.trans S.mM_le
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  obtain ⟨hα₀s, hα₁c⟩ := chart_small hL1 hmM2 hα₀.le hα₁.le hsmall
  have hα₁s2 : (S.L : ℝ) ^ 2 * α₁ ≤ cdl := by
    have h2 : (S.L : ℝ) ^ 2 ≤ (S.L : ℝ) ^ S.mM := pow_le_pow_right₀ hL1 hmM2
    calc (S.L : ℝ) ^ 2 * α₁ ≤ (S.L : ℝ) ^ S.mM * α₁ := mul_le_mul_of_nonneg_right h2 hα₁.le
      _ ≤ (S.L : ℝ) ^ S.mM * (α₀ + α₁) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ cdl := hsmall
  have hα₁cdl : α₁ ≤ cdl := (le_mul_of_one_le_left hα₁.le hL1).trans hα₁c
  -- the transformed pair
  have hVk : supportGauge V k = supportMove (supportGauge U k) (adK TY k A') := by
    rw [hV, supportGauge_supportMove]
  have hUkG : ∀ b, supportGauge U k b ∈ G.carrier := fun b => by
    rw [supportGauge_apply]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hk _) (hUG b)) (G.carrier.inv_mem (hk _))
  have hAkl : ∀ b, adK TY k A' b ∈ G.lieC := fun b => GaugeGroup.Ad_mem_lieC hG (hComplex (hk _)) (hA'l b)
  have hPlk : ∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf (supportGauge U k)) μ ν x : Mat) - 1) ≤
        α₀ * (a0 S / sp S.L S.k i) ^ 2 := fun i hi μ ν x hμν hP => by
    have hsub : SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i) ⊆ Yf := fun z hz => hz.1
    rw [supportGauge_plaq_hs TY hsub U k hP (hk x)]
    exact hPl i hi μ ν x hμν hP
  have hAkb : ∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf,
      b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) → sp S.L S.k i * ‖adK TY k A' b‖ ≤ α₁ :=
    fun i hi b hb => by
      rw [adK, GaugeGroup.opNorm_Ad (hk _)]
      exact hA'b i hi b hb
  -- (i) for the two charts
  obtain ⟨-, hall⟩ := hI cdl Cdl hcdl hc0 hCdl hC8 S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ hsmall
    U V A' hUG hA'l hV hPl hA'b
  obtain ⟨-, -, -, hwB, -⟩ := hall d
  obtain ⟨-, hallk⟩ := hI cdl Cdl hcdl hc0 hCdl hC8 S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ hsmall
    (supportGauge U k) (supportGauge V k) (adK TY k A') hUkG hAkl hVk hPlk hAkb
  obtain ⟨-, -, -, hwBk, -⟩ := hallk dk
  -- the facts of the two pairs
  obtain ⟨hch, dw, hdw, hBn, hBl, hOrb⟩ := hPair S n Q hSL hSame hϱ hn h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁
    (hsmall.trans hcA') U V A' hUG hA'l hV hPl hA'b
  obtain ⟨hchk, dwk, hdwk, -, -, hOrbk⟩ := hPair S n Q hSL hSame hϱ hn h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁
    (hsmall.trans hcA') (supportGauge U k) (supportGauge V k) (adK TY k A') hUkG hAkl hVk hPlk hAkb
  obtain ⟨hl, hwc, hwr⟩ := hch d
  obtain ⟨hlk, hwck, hwrk⟩ := hchk dk
  -- the transports
  obtain ⟨hPlT, hAT⟩ := layerPair_hyps S n Q hn h27 hmc Y Ys U A' α₀ α₁ hPl hA'b
  have hW0 := hWg TY hTh hmT Yf hcol hRM U hUG k hk A' hA'l α₀ α₁ hα₀.le hα₁ (hα₀s.trans hcW)
    (hα₁s2.trans hcW) hPlT hAT
  have hW : ∀ x, blockChainTransport TY (supportedConfigValue TY Yf (supportGauge V k)) x =
      blockConst TY k x * blockChainTransport TY (supportedConfigValue TY Yf V) x * (k x)⁻¹ := by
    rw [hV]; exact hW0
  -- the identity on the support
  set B := supportDeviation hG SY Q.P Q.m₁_le Ys U V with hBdef
  have hBk : supportDeviation hG SY Q.P Q.m₁_le Ys (supportGauge U k) (supportGauge V k) = devGauge TY k B :=
    supportDeviation_gauge hcol hRM U V k
  have hnk : ∀ z, ‖devGauge TY k z‖ = ‖z‖ := norm_devGauge TY k hk
  have hLa : 0 < (S.L : ℝ) * α₁ := mul_pos (by linarith) hα₁
  have hKx : 0 ≤ K * ((S.L : ℝ) * α₁) := mul_nonneg hK hLa.le
  have h2a : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * α₀) := by positivity
  have hBdw : ‖B‖ < dw.ε₁ := by rw [hdw]; linarith only [hBn, hLa, hKx, h2a]
  have hBdwk : ‖B‖ < dwk.ε₁ := by rw [hdwk]; linarith only [hBn, hLa, hKx, h2a]
  have hBd : ‖B‖ < Q.P.C_d * d.ε₁ := d.small
  have hBdk : ‖B‖ < Q.P.C_d * dk.ε₁ := by
    have := dk.small
    rw [hBk, hnk] at this
    exact this
  set r := min (min (Q.P.C_d * d.ε₁) (Q.P.C_d * dk.ε₁)) (min dw.ε₁ dwk.ε₁) with hrdef
  have hBr : ‖B‖ < r := lt_min (lt_min hBd hBdk) (lt_min hBdw hBdwk)
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hBr
  have hEq0 := chart_gauge_extend hGc hComplex d dk k hk hcol hRM (cax := cax)
    (fun X α hα hαc hX => hAxC TY hTh hRM Yf hcol X α hα hαc hX) (supportData_gauge hcol hRM U k) hr
    ((min_le_left _ _).trans (min_le_left _ _))
    (fun z hz => by rw [hnk]; exact lt_of_lt_of_le hz ((min_le_left _ _).trans (min_le_right _ _)))
    (fun z hz hzr => by
      obtain ⟨α, hα, hαc, hO⟩ := hOrb z (hz.le.trans ((min_le_right _ _).trans (min_le_left _ _))) hzr
      obtain ⟨α', hα', hα'c, hO'⟩ := hOrbk (devGauge TY k z)
        (by rw [hnk]; exact hz.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
        (fun c => GaugeGroup.Ad_mem_lie (hk _) (hzr c))
      exact ⟨α, α', hα, hα', hαc, hα'c, hO, hO'⟩)
    B hBr hBl
  have hEq : restrictSupport TY Yf (dk.moved (supportDeviation hG SY Q.P Q.m₁_le Ys (supportGauge U k)
      (supportGauge V k))) = gaugeSupportedConfig TY Yf (blockConst TY k) (restrictSupport TY Yf (d.moved B)) := by
    rw [hBk]; exact hEq0
  -- the clauses
  have ht : Cdl * α₁ ≤ 1 / 128 := (mul_le_mul_of_nonneg_left hα₁cdl hCdl0.le).trans hCc
  have hsp0 : sp S.L S.k 0 = a0 TY := by simp only [sp, a0, pow_zero, one_mul]; rfl
  have hbond : ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω 0)) := by
    intro b
    have hb := b.property
    refine ⟨⟨hb.1, ?_⟩, ⟨hb.2, ?_⟩⟩ <;> (change _ ∈ S.Ω 0; rw [S.Ω_zero]; trivial)
  have hreal : (∀ b, V b ∈ G.carrier) → (∀ x, d.wB x ∈ G.carrier) ∧ ∀ x, dk.wB x ∈ G.carrier := by
    intro hVG
    have hb : ∀ b, a0 TY * ‖A' b‖ ≤ α₁ := fun b => by
      have := hA'b 0 (Nat.zero_le _) b (hbond b); rwa [hsp0] at this
    have hA'r := move_lie_of_real G hG hlieExp U A' hUG (hV ▸ hVG) fun b => (hb b).trans (hα₁cdl.trans hcl)
    exact ⟨hwr hA'r, hwrk fun b => GaugeGroup.Ad_mem_lie (hk _) (hA'r b)⟩
  obtain ⟨c1, c2, c3, c4, ⟨μk, hμk⟩, c6⟩ :=
    chart_ii_clauses hComplex k hk d dk hEq hW ht hwB hwBk hl hlk hwc hwck hreal
  refine ⟨c1, c2, c3, c4, ⟨μk, fun x => ?_⟩, c6⟩
  obtain ⟨h1, h2, h3⟩ := hμk x
  exact ⟨h1, by rwa [← mul_assoc] at h2, h3⟩

end CoreLean.RetainedSmallField

end
