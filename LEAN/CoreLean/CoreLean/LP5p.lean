module

public import CoreLean.LP5l
public import CoreLean.LP5o

@[expose] public section

/-! # `lem:layer-pair`(v), LP5p: the statement

**`lem:layer-pair`(v)** in the setting of `LayerPairItoVStatementT`, for every `c_dl ≤ c_dl⁵` and `C_dl ≥ C_dl⁵` with
`C_dl c_dl ≤ 1/128` (the condition `C_dlα₁ ≤ 1/128` of the core's proof): for `𝐔 = e^{ia₀A'}U = e^{ia₀A''}U'` and charts
`d`, `d'` at `(U, 𝐔)`, `(U', 𝐔)`, the transformation `v = w'⁻¹w_B` has the seven properties of (v).

Proof (core l. 9510, through the wide charts): `U'(B') = U(B)` on the support (`v_compare`, with the wide charts and
orbits of `layerPair_v_pair`, `R` from `derived_R`, `β` real by `derivedBeta_lie_of`); then `chart_v_clauses` with
`t = C_dlα₁`, the bounds of `w_B`, `w'` from `layerPair_i`, and `−i log w ∈ 𝔤^c`, `w ∈ G^c` from `layerPair_v_pair`;
for a gauge field `𝐔`, `A'` and `A''` are real (`move_lie_of_real`), so that `w_B, w' ∈ G`.
* `layerPair_v_pairV`, `layerPair_v`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `layerPair_v_pair` at a configuration `V = e^{ia₀A'}U`. -/
theorem layerPair_v_pairV (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {cax : ℝ} (hcax : 0 < cax) :
    ∃ cA K : ℝ, 0 < cA ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → (hn : n < S.k) → (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
  ∀ Ys : Set (Tor (ellT S.L S.mT)), LayerSupport S Y Ys →
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cA →
    ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
      (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) → V = supportMove U A' →
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
        sp S.L S.k i * ‖A' b‖ ≤ α₁) →
      (∀ d : SupportChart hG SY Q.P Q.m₁_le Ys U V,
        (∀ x, (-Complex.I) • LogM ((d.wB x : Matˣ) : Mat) ∈ G.lieC) ∧ (∀ x, d.wB x ∈ G.complexified) ∧
        ((∀ b, A' b ∈ G.lie) → ∀ x, d.wB x ∈ G.carrier)) ∧
      ∃ dw : SupportChart hG SY Q.P Q.m₁_le Ys U V,
        dw.ε₁ = 2 * ((S.L : ℝ) ^ 2 * α₀) + 16 * (K + 1) * ((S.L : ℝ) * α₁) ∧
        ‖supportDeviation hG SY Q.P Q.m₁_le Ys U V‖ ≤ K * ((S.L : ℝ) * α₁) ∧
        (∀ c, supportDeviation hG SY Q.P Q.m₁_le Ys U V c ∈ G.lieC) ∧
        ∀ B : LBond TY → Mat, ‖B‖ ≤ dw.ε₁ → (∀ c, B c ∈ G.lie) → ∃ α : ℝ, 0 ≤ α ∧
          ((TY.L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧ RetainedSupportedMinimalOrbitAt hG TY Yf
            (retainedBackgroundMovedData (supportData hG SY Q.P Q.m₁_le Ys U) B) Q.P.aV0 α := by
  obtain ⟨cA, K, hcA, hK, hPair⟩ := layerPair_v_pair G hG hGc hconn R₀ P₀ hP₀ hcax
  refine ⟨cA, K, hcA, hK, ?_⟩
  intro S n Q hSL hSame hϱ hn h27 hmc hM Y hY Ys hYs SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'l hV hPl hA'b
  subst hV
  exact hPair S n Q hSL hSame hϱ hn h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ hsmall U A' hUG hA'l hPl hA'b

/-- **`lem:layer-pair`(v)** (see the module documentation). -/
theorem layerPair_v (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cdl₅ Cdl₅ : ℝ, 0 < cdl₅ ∧ 0 < Cdl₅ ∧ ∀ cdl Cdl : ℝ, 0 < cdl → cdl ≤ cdl₅ → Cdl₅ ≤ Cdl →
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
    (∀ (U' : SupportedConfig TY Yf N) (A'' : supportBondSet TY Yf → Mat),
      (∀ b, U' b ∈ G.carrier) → (∀ b, A'' b ∈ G.lieC) → V = supportMove U' A'' →
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf U') μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
        sp S.L S.k i * ‖A'' b‖ ≤ α₁) →
      ∀ (d : SupportChart hG SY Q.P Q.m₁_le Ys U V) (d' : SupportChart hG SY Q.P Q.m₁_le Ys U' V),
        let v : Site (SequenceAverages.N0 TY) → Matˣ := fun x => (d'.wB x)⁻¹ * d.wB x
        (∀ b : supportBondSet TY Yf, d'.critical b.val.1 b.val.2 = (d.critical.gauge v) b.val.1 b.val.2) ∧
        (∀ μ x, IsInteriorBond TY Yf μ x →
          current (aC TY) hG d'.critical μ x = Ad (v x) (current (aC TY) hG d.critical μ x)) ∧
        (∀ x, d'.transport x = v x * d.transport x) ∧
        (∀ A : Form1 N (SequenceAverages.N0 TY),
          transportForm d'.transport A = fun μ x => Ad (v x) (transportForm d.transport A μ x)) ∧
        (∀ x, ‖((v x : Matˣ) : Mat) - 1‖ ≤ 3 * Cdl * α₁) ∧
        (∃ μv : Site (SequenceAverages.N0 TY) → Mat,
          ∀ x, μv x ∈ G.lieC ∧ ‖μv x‖ ≤ 6 * Cdl * α₁ ∧ v x = expU (Complex.I • μv x)) ∧
        ((∀ b, V b ∈ G.carrier) → ∀ x, v x ∈ G.carrier)) := by
  classical
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cdl₀, Cdl₀, hcdl₀, hCdl₀, hI⟩ := layerPair_i G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cax, hcax, hAxC⟩ := retained_support_axial_chart G hG hGc (hS R₀) hh
  obtain ⟨cA, K, hcA, hK, hPair⟩ := layerPair_v_pairV G hG hGc hconn R₀ P₀ hP₀ hcax
  obtain ⟨cR, hcR0, hcR64, hcR⟩ := derived_R G hGc
  obtain ⟨cψ, hcψ, hψ⟩ := GroupMean.psi_mem_lie G hGc
  obtain ⟨rlie, hrlie, hlieExp⟩ := lie_of_exp_mem G hGc
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hK1 : (0 : ℝ) < K + 1 := by linarith
  refine ⟨min (min cdl₀ cA) (min (min cR (cψ / 3) / (K + 1)) rlie), Cdl₀,
    lt_min (lt_min hcdl₀ hcA) (lt_min (div_pos (lt_min hcR0 (by positivity)) hK1) hrlie), hCdl₀, ?_⟩
  intro cdl Cdl hcdl hcdl5 hCdl hCc S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs SY TY Yf α₀ α₁ hα₀ hα₁ hsmall
    U V A' hUG hA'l hV hPl hA'b U' A'' hU'G hA''l hV' hPl' hA''b d d' v
  have hc0 : cdl ≤ cdl₀ := hcdl5.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcA' : cdl ≤ cA := hcdl5.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcρ : cdl ≤ min cR (cψ / 3) / (K + 1) := hcdl5.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcl : cdl ≤ rlie := hcdl5.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCdl0 : 0 < Cdl := lt_of_lt_of_le hCdl₀ hCdl
  have hC8 : Cdl * cdl ≤ 1 / 8 := hCc.trans (by norm_num)
  -- the setting
  obtain ⟨hcol, hRM, hTh, -, hmM2, -⟩ := setting_facts G hG R₀ P₀ hP₀ S n Q hSL hSame hϱ hn h27 hmc hM Y Ys hY hYs
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  obtain ⟨-, hα₁c⟩ := chart_small hL1 hmM2 hα₀.le hα₁.le hsmall
  have hα₁cdl : α₁ ≤ cdl := by
    have : α₁ ≤ (S.L : ℝ) * α₁ := le_mul_of_one_le_left hα₁.le hL1
    linarith
  -- (i) for the two charts
  obtain ⟨-, hall⟩ := hI cdl Cdl hcdl hc0 hCdl hC8 S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ hsmall
    U V A' hUG hA'l hV hPl hA'b
  obtain ⟨-, -, -, hwB, -⟩ := hall d
  obtain ⟨-, hall'⟩ := hI cdl Cdl hcdl hc0 hCdl hC8 S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ hsmall
    U' V A'' hU'G hA''l hV' hPl' hA''b
  obtain ⟨-, -, -, hwB', -⟩ := hall' d'
  -- the facts of the two pairs
  have hP1 := hPair S n Q hSL hSame hϱ hn h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ (hsmall.trans hcA') U V A' hUG hA'l hV hPl
    hA'b
  have hP2 := hPair S n Q hSL hSame hϱ hn h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ (hsmall.trans hcA') U' V A'' hU'G hA''l hV'
    hPl' hA''b
  obtain ⟨hch, dw, hdw, hBn, hBl, hOrb⟩ := hP1
  obtain ⟨hch', dw', hdw', hB'n, hB'l, hOrb'⟩ := hP2
  obtain ⟨hl, hwc, hwr⟩ := hch d
  obtain ⟨hl', hwc', hwr'⟩ := hch' d'
  -- the comparison
  set ρ : ℝ := (K + 1) * ((S.L : ℝ) * α₁) with hρdef
  have hLa : 0 < (S.L : ℝ) * α₁ := mul_pos (by linarith) hα₁
  have hρ0 : 0 < ρ := mul_pos hK1 hLa
  have hρmin : ρ ≤ min cR (cψ / 3) := by
    have h1 : ρ ≤ (K + 1) * cdl := mul_le_mul_of_nonneg_left hα₁c hK1.le
    have h2 := mul_le_mul_of_nonneg_left hcρ hK1.le
    rw [mul_div_cancel₀ _ hK1.ne'] at h2
    linarith
  have hKx : 0 ≤ K * ((S.L : ℝ) * α₁) := mul_nonneg hK hLa.le
  have hBρ : ‖supportDeviation hG SY Q.P Q.m₁_le Ys U V‖ ≤ ρ := by
    rw [hρdef]; linarith only [hBn, hLa]
  have hB'ρ : ‖supportDeviation hG SY Q.P Q.m₁_le Ys U' V‖ ≤ ρ := by
    rw [hρdef]; linarith only [hB'n, hLa]
  have hρ16 : 16 * ρ ≤ dw.ε₁ := by
    rw [hdw, hρdef]
    have : 0 ≤ 2 * ((S.L : ℝ) ^ 2 * α₀) := by positivity
    linarith only [this]
  have hEq := v_compare hGc d dw d' dw' hcol hRM hComplex
    (fun X α hα hαc hX => hAxC TY hTh hRM Yf hcol X α hα hαc hX) hcR
    (fun L _ _ _ hρ' hR hRl hB hBl' => derivedBeta_lie_of hG hψ L hρ' hR hRl hB hBl') rfl
    (by rw [hdw', hdw]) hρ0 hρ16 (hρmin.trans ((min_le_left _ _).trans hcR64)) (hρmin.trans (min_le_left _ _))
    (hρmin.trans (min_le_right _ _)) hBρ hB'ρ hBl hB'l hOrb (fun B hB hr => hOrb' B (hB.trans (le_of_eq (hdw.trans hdw'.symm))) hr)
  -- the clauses
  have ht : Cdl * α₁ ≤ 1 / 128 := (mul_le_mul_of_nonneg_left hα₁cdl hCdl0.le).trans hCc
  have hsp0 : sp S.L S.k 0 = a0 TY := by simp only [sp, a0, pow_zero, one_mul]; rfl
  have hbond : ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω 0)) := by
    intro b
    have hb := b.property
    refine ⟨⟨hb.1, ?_⟩, ⟨hb.2, ?_⟩⟩ <;> (change _ ∈ S.Ω 0; rw [S.Ω_zero]; trivial)
  have hreal : (∀ b, V b ∈ G.carrier) → (∀ x, d.wB x ∈ G.carrier) ∧ ∀ x, d'.wB x ∈ G.carrier := by
    intro hVG
    have hb : ∀ b, a0 TY * ‖A' b‖ ≤ α₁ := fun b => by
      have := hA'b 0 (Nat.zero_le _) b (hbond b); rwa [hsp0] at this
    have hb' : ∀ b, a0 TY * ‖A'' b‖ ≤ α₁ := fun b => by
      have := hA''b 0 (Nat.zero_le _) b (hbond b); rwa [hsp0] at this
    have hA'r := move_lie_of_real G hG hlieExp U A' hUG (hV ▸ hVG) fun b => (hb b).trans (hα₁cdl.trans hcl)
    have hA''r := move_lie_of_real G hG hlieExp U' A'' hU'G (hV' ▸ hVG) fun b => (hb' b).trans (hα₁cdl.trans hcl)
    exact ⟨hwr hA'r, hwr' hA''r⟩
  obtain ⟨c1, c2, c3, c4, c5, ⟨μv, hμv⟩, c7⟩ := chart_v_clauses d d' hEq ht hwB hwB' hl hl' hwc hwc' hreal
  refine ⟨c1, c2, c3, c4, fun x => ?_, ⟨μv, fun x => ?_⟩, c7⟩
  · have := c5 x
    rwa [← mul_assoc] at this
  · obtain ⟨h1, h2, h3⟩ := hμv x
    exact ⟨h1, by rwa [← mul_assoc] at h2, h3⟩

end CoreLean.RetainedSmallField

end
