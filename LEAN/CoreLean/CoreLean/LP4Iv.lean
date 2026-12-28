module

public import CoreLean.LP4d
public import CoreLean.LP4x
public import CoreLean.LP4z
public import CoreLean.LP4Rep

@[expose] public section

/-! # `lem:layer-pair`(iv)

For constants `c_dl ≤ c⁰_dl`, `C_dl ≥ C⁰_dl` with `C_dlc_dl ≤ κ`: (i) with the constant `C_dl/√N`
(`layerPair_i`) gives the bounds of `U₀`, `𝐔^Y` and `𝓗` on `Y^{∼−1} ⊃ □₀`; `cube_derived_def` the hypotheses of the
derived minimiser of `□₀`; `layerPair_iv_identity` the identity `U_{l,□₀}(𝐔^Y; U₀) = (𝐔^Y)^{W}` on the bonds of `□₀`;
`cube_W_facts` the bounds and the group of `W`; `cube_pair_rep` the representative; `blockChainTransport_det_one` that
`W = id` at the determining points; and the last assertion follows from the identity.
* `layerPair_iv`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
open SupportCont (Six)

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`lem:layer-pair`(iv)** (see the module documentation). -/
theorem layerPair_iv (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cdl₀ Cdl₀ κ : ℝ, 0 < cdl₀ ∧ 0 < Cdl₀ ∧ 0 < κ ∧ ∀ cdl Cdl : ℝ, 0 < cdl → cdl ≤ cdl₀ → Cdl₀ ≤ Cdl →
      Cdl * cdl ≤ κ →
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
    (∀ l : ℕ, 1 ≤ l → l ≤ n + 1 → ∀ (hl : l ≤ S.k) (Qc : Set (Tor (ellT S.L S.mT))), IsScaleCube S (l - 1) Qc →
      tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 8 Qc ⊆ S.Ω l →
      tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc ⊆ tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y →
      let Q0 := tildeIter S (gridSide S (S.L ^ S.mM) (l - 1)) 5 Qc
      ∀ d : SupportChart hG SY Q.P Q.m₁_le Ys U V,
        let U₀ : Config N (SequenceAverages.N0 S) := supportedConfigValue TY Yf d.U₀
        let UY : Config N (SequenceAverages.N0 S) := d.critical
        let W₀ := derivedMinimiser S hG Q.P Q.mc l hl Q.mc_le Q.m₁_le Q0 U₀ UY
        CubePairRep Q l hl Q0 (2 * Cdl * (α₀ + α₁)) (Cdl * α₁)
          (restrictPair S Q0 UY (current (aC S) hG UY)) (restrictSupport S (fineSet S Q0) U₀)
          (restrictForm S Q0 d.field) ∧
        (∃ g : Site (SequenceAverages.N0 S) → Matˣ,
          (∀ y : BPt (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0), g (crd S 0 y.val.2) = 1) ∧
          ∀ μ x, x ∈ bondsOf (fineSet S Q0) μ → W₀ μ x = (UY.gauge g) μ x) ∧
        ∀ (w : Site (SequenceAverages.N0 S) → Matˣ) (𝔥 : Form1 N (SequenceAverages.N0 S)),
          (∀ μ x, x ∈ bondsOf (fineSet S Q0) μ →
            (W₀.gauge w) μ x = expU (Complex.I • (((a0 S : ℝ) : ℂ) • 𝔥 μ x))) →
          ∀ μ x, x ∈ bondsOf (fineSet S Q0) μ →
            (UY.gauge fun z => w z * blockChainTransport (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0) UY z) μ x =
              expU (Complex.I • (((a0 S : ℝ) : ℂ) • 𝔥 μ x))) := by
  obtain ⟨cdlI, CdlI, hcdlI, hCdlI, hI⟩ := layerPair_i G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cdlX, cF, hcdlX, hcF, hX⟩ := layerPair_iv_identity G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cW, hcW, hWF⟩ := cube_W_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cD, hcD, hDD⟩ := cube_derived_def G hG hGc R₀ P₀
  obtain ⟨cA, K, hcA, -, hPair⟩ := layerPair_v_pairV G hG hGc hconn R₀ P₀ hP₀ (cax := 1) one_pos
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hN1 : (1 : ℝ) ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have hsN : 0 < Real.sqrt N := lt_of_lt_of_le one_pos hN1
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, -, -, -⟩ := hP₀'
  refine ⟨min (min cdlI cdlX) cA, Real.sqrt N * CdlI, min (1 / 8) (min cF (min cW cD)),
    lt_min (lt_min hcdlI hcdlX) hcA, by positivity, lt_min (by norm_num) (lt_min hcF (lt_min hcW hcD)), ?_⟩
  intro cdl Cdl hcdl hcdl0 hCdl hκ S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U V A'
    hUG hA'l hV hPl hA'b l hl1 hln hl Qc hQc h8 h5 Q0 d U₀ UY W₀
  -- the constants
  set C : ℝ := Cdl / Real.sqrt N with hCdef
  have hCdl0 : 0 < Cdl := lt_of_lt_of_le (by positivity) hCdl
  have hC0 : 0 < C := div_pos hCdl0 hsN
  have hCI : CdlI ≤ C := by rw [hCdef, le_div_iff₀ hsN, mul_comm]; exact hCdl
  have hCC : C ≤ Cdl := div_le_self hCdl0.le hN1
  have hsC : Real.sqrt N * C = Cdl := by rw [hCdef]; field_simp
  have hCc : C * cdl ≤ min (1 / 8) (min cF (min cW cD)) := (mul_le_mul_of_nonneg_right hCC hcdl.le).trans hκ
  have k8 : C * cdl ≤ 1 / 8 := hCc.trans (min_le_left _ _)
  have kF : C * cdl ≤ cF := hCc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have kW : C * cdl ≤ cW := hCc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have kD : C * cdl ≤ cD := hCc.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hcol, hRM, hTh, -, hmM2, -⟩ := setting_facts G hG R₀ P₀ hP₀ S n Q hSL hSame hϱ hn h27 hmc hM Y Ys hY hYs
  have hL1 : (1 : ℝ) ≤ (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hLmM : (S.L : ℝ) ^ 2 * (α₀ + α₁) ≤ cdl :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hmM2) (by positivity)).trans hsmall
  have hLα₁ : (S.L : ℝ) * α₁ ≤ cdl := (chart_small hL1 hmM2 hα₀.le hα₁.le hsmall).2
  set c₀ : ℝ := C * (α₀ + α₁) with hc₀def
  set c₁ : ℝ := C * α₁ with hc₁def
  have hc₀ : 0 ≤ c₀ := by positivity
  have hc₁ : 0 < c₁ := by positivity
  have hL2c₀ : (S.L : ℝ) ^ 2 * c₀ ≤ C * cdl := by
    rw [hc₀def, show (S.L : ℝ) ^ 2 * (C * (α₀ + α₁)) = C * ((S.L : ℝ) ^ 2 * (α₀ + α₁)) by ring]
    exact mul_le_mul_of_nonneg_left hLmM hC0.le
  have hLc₁ : (S.L : ℝ) * c₁ ≤ C * cdl := by
    rw [hc₁def, show (S.L : ℝ) * (C * α₁) = C * ((S.L : ℝ) * α₁) by ring]
    exact mul_le_mul_of_nonneg_left hLα₁ hC0.le
  -- (i) with the constant `C`
  obtain ⟨-, hIall⟩ := hI cdl C hcdl (hcdl0.trans ((min_le_left _ _).trans (min_le_left _ _))) hCI k8 S n Q hSL
    hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'l hV hPl hA'b
  obtain ⟨-, -, -, -, -, -, hfield, hplaqI, hcurI⟩ := hIall d
  -- the geometry of `□₀`
  have hgs : 0 < gridSide S (S.L ^ S.mM) n := gridSide_pos S S.mM n
  have hMpos : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by have := S.Lpos; positivity
  have hp := ellT_eq_gridSide S (m := S.mM) (j := n) (by have := S.mM_le; omega)
  have hXl : ∀ x ∈ fineSet S Q0, S.ef x ∈ S.Ω l := fun x hx =>
    (cube_localised S n Q hn hmc hM Y hl1 hln h8 h5 _ hx).1
  -- the part of `Y^{∼−1}` in `Ω₁`, which lies in the support
  let Yo : Set (Site (SequenceAverages.N0 S)) :=
    S.ef ⁻¹' (tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y ∩ S.Ω 1)
  have hYo : ∀ x ∈ Yo, x ∈ SeqDom.ef TY ⁻¹' (tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y ∩ Ys) := fun x hx =>
    ⟨hx.1, hYs.mem_of_omega le_rfl (tildeNeg_subset S hgs hMpos hp Y hx.1) hx.2⟩
  have hXW : fineSet S Q0 ⊆ Yo := fun x hx =>
    ⟨tilde_tildeNeg_two S hgs hMpos hp Y (Or.inl (h5 hx)), S.Ω_anti hl1 (hXl x hx)⟩
  replace hfield := fun x (hx : x ∈ Yo) => hfield x (hYo x hx)
  replace hplaqI := fun μ ν x hμν (hx : PlaqIn Yo μ ν x) =>
    hplaqI μ ν x hμν ⟨hYo _ hx.1, hYo _ hx.2.1, hYo _ hx.2.2.1, hYo _ hx.2.2.2⟩
  replace hcurI := fun μ x (hx : x ∈ bondsOf Yo μ) => hcurI μ x ⟨hYo _ hx.1, hYo _ hx.2⟩
    (hYs.six hn.le (one_le_two.trans hmM2) hx.1.1 hx.2.1 hx.1.2 hx.2.2)
  have hU₀G : LatticeKappa.IsGField G U₀ := supportedConfigValue_isGField TY G Yf d.U₀ d.minimal.2.1.1
  -- the field
  obtain ⟨-, dw, -, -, hBl, -⟩ := hPair S n Q hSL hSame hϱ hn h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁
    (hsmall.trans (hcdl0.trans (min_le_right _ _))) U V A' hUG hA'l hV hPl hA'b
  have hHl : ∀ μ x, d.field μ x ∈ G.lieC := by
    obtain ⟨-, -, hAll⟩ := d.move
    exact (hAll _ d.small hBl).2.1
  -- the bounds on `□₀` in the units `a_l`
  have hPlU : ∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S Q0) μ ν x →
      hs ((plaq U₀ μ ν x : Mat) - 1) ≤ c₀ * (a0 S / sp S.L S.k l) ^ 2 := fun μ ν x hμν hP => by
    have hPW : PlaqIn Yo μ ν x :=
      ⟨hXW hP.1, hXW hP.2.1, hXW hP.2.2.1, hXW hP.2.2.2⟩
    have hunit : sp S.L S.k l ≤ plaqUnit S μ ν x := plaqUnit_ge_sp S fun y hy => by
      rcases hy with rfl | rfl | rfl | rfl
      · exact hXl _ hP.1
      · exact hXl _ hP.2.1
      · exact hXl _ hP.2.2.1
      · exact hXl _ hP.2.2.2
    exact ((hplaqI μ ν x hμν hPW).1).trans (sq_ratio_mono S hc₀ hunit)
  have hHb : ∀ μ x, x ∈ bondsOf (fineSet S Q0) μ → d.field μ x ∈ G.lieC ∧ sp S.L S.k l * ‖d.field μ x‖ ≤ c₁ :=
    fun μ x hx => by
      refine ⟨hHl μ x, ?_⟩
      have hsp : sp S.L S.k l ≤ vectorBlockSpacing S x := WalkFamilies.sp_le_vectorBlockSpacing S (hXl x hx.1)
      have h1 := hfield x (hXW hx.1) μ μ
      have h2 : 0 ≤ vectorBlockSpacing S x ^ 2 *
          ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U₀ μ x) (d.field μ (x + unit _ μ)) - d.field μ x)‖ :=
        mul_nonneg (pow_nonneg (vectorBlockSpacing_pos S x).le 2) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans ((le_add_of_nonneg_right h2).trans h1)
  -- the identity, the transports, the derived hypotheses
  have hWeq := hX S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁
    (hsmall.trans (hcdl0.trans ((min_le_left _ _).trans (min_le_right _ _)))) U V A' hUG hA'l hV hPl hA'b l hl1 hln
    hl Qc hQc h8 h5 d c₀ hc₀ (hL2c₀.trans kF) hPlU
  obtain ⟨hAd2, hgc⟩ := hWF S Q hSL hSame hϱ hM l hl1 hl Qc hQc U₀ hU₀G c₀ c₁ hc₀ hc₁ (hL2c₀.trans kW)
    (hLc₁.trans kW) hPlU d.field hHb
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [hSame.2.2.1]; have := R₀.three_le_L; nlinarith
  have hDef := hDD S Q hSL hSame hR₂2 hM hϱ l hl1 hl Qc hQc U₀ d.field c₀ c₁ hc₀ hc₁ (hL2c₀.trans kD)
    (hLc₁.trans kD) hU₀G hPlU (fun μ x hx => (hHb μ x hx).2)
  set g := blockChainTransport (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0) UY with hgdef
  refine ⟨cube_pair_rep hG hComplex S Q hl (by omega) Q0 hXW hXl U₀ hU₀G d.field hHl hC0.le hα₀.le hα₁.le hsC.le
    (fun μ ν x hμν hP => hplaqI μ ν x hμν hP) (fun μ x hx => (hcurI μ x hx).2) hfield hDef g hgc
    (fun x Z => (hAd2 x Z).1) hWeq, ⟨g, fun y => blockChainTransport_det_one (derivedSeq S hG Q.P Q.mc l hl Q.mc_le Q0) UY y, hWeq⟩, ?_⟩
  intro w 𝔥 hw μ x hx
  have h1 := hw μ x hx
  have e : (W₀.gauge w) μ x = w x * W₀ μ x * (w (x + unit _ μ))⁻¹ := rfl
  have h2 : W₀ μ x = (UY.gauge g) μ x := hWeq μ x hx
  rw [e, h2] at h1
  rw [← h1]
  show w x * g x * UY μ x * (w (x + unit _ μ) * g (x + unit _ μ))⁻¹ =
    w x * (g x * UY μ x * (g (x + unit _ μ))⁻¹) * (w (x + unit _ μ))⁻¹
  group

end RetainedSmallField
end CoreLean

end
