module

public import CoreLean.LIIt
public import CoreLean.LP4Iv
public import CoreLean.LP3g

@[expose] public section

/-! # `lem:layer-pair`(i)–(v), LIIu: the statement with (ii) repaired, and its proof

`LayerPairItoVStatementR` is `LayerPairItoVStatementT` with the clause (ii) repaired (FINDINGS, 10 Dec 2026, 04:21): for
`k` with values in `G`, charts `d` at `(U, 𝐔)` and `dk` at `(U^k, 𝐔^k)` are related by `u = w_{B_k}⁻¹k̄w_B` (the critical
pair, its current at the interior bonds, the transports `dk.transport = u·d.transport·k⁻¹` and the transported
forms), with `u = k̄e^{iμ}`, `μ ∈ 𝔤^c`, `‖μ‖ ≤ 6C_dlα₁`, and `u ∈ G` for a gauge field `𝐔`. The rest is unchanged.

`layerPair_ItoV_R` proves it from `layerPair_i`, `layerPair_ii_R`, `layerPair_iii`, `layerPair_iv` and `layerPair_v`
with the common constants `C_dl = max` of theirs and `c_dl = min(` theirs`, min(1/128, κ)/C_dl)`.
* `LayerPairItoVStatementR`, `layerPair_ItoV_R`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
open SupportCont (Six)

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)
local notation "Cfg[" T "]" => Config N (SequenceAverages.N0 T)
local notation "Forms[" T "]" => Form1 N (SequenceAverages.N0 T)
local notation "Torus[" T "]" => Tor (ellT (SeqDom.L T) (SeqDom.mT T))

open Classical in
/-- **`lem:layer-pair`(i)–(v)**, with (ii) repaired (see the module documentation). -/
def LayerPairItoVStatementR (hG : G.LieInput) : Prop :=
  ∀ R₀ : SeqDom, 28 ≤ R₀.L → ∀ P₀ : DerivedConstants hG R₀.L, P₀.Good → ∃ (cdl Cdl : ℝ), 0 < cdl ∧ 0 < Cdl ∧
  ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
    (hn : n < S.k) → S.Ω (n + 2) = ∅ →
    (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
  ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
  ∀ Ys : Set (Tor (ellT S.L S.mT)), LayerSupport S Y Ys →
  let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
  let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
  let Yf := SeqDom.ef TY ⁻¹' Ys
  let Ym1 := SeqDom.ef TY ⁻¹' (tildeNeg S (gridSide S (S.L ^ S.mM) n) 1 Y ∩ Ys)
  let Ym2 := SeqDom.ef TY ⁻¹' (tildeNeg S (gridSide S (S.L ^ S.mM) n) 2 Y ∩ Ys)
  ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cdl →
  ∀ (U V : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
    (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) → V = supportMove U A' →
    (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
      hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
    (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
      sp S.L S.k i * ‖A' b‖ ≤ α₁) →
    -- (i)
    (Nonempty (SupportChart hG SY Q.P Q.m₁_le Ys U V) ∧
      ∀ d : SupportChart hG SY Q.P Q.m₁_le Ys U V,
        let U₀ : Config N (SequenceAverages.N0 TY) := supportedConfigValue TY Yf d.U₀
        (∀ μ x, AnalyticAt ℂ (fun A'' : supportBondSet TY Yf → Mat =>
          ((d.criticalAt (supportMove U A'') μ x : Matˣ) : Mat)) A') ∧
        (∀ x, AnalyticAt ℂ (fun A'' : supportBondSet TY Yf → Mat =>
          ((d.transportAt (supportMove U A'') x : Matˣ) : Mat)) A') ∧
        ((∀ b, A' b ∈ G.lie) →
          (∀ b : supportBondSet TY Yf, d.critical b.val.1 b.val.2 ∈ G.carrier) ∧ ∀ x, d.transport x ∈ G.carrier) ∧
        (∀ x, ‖((d.wB x : Matˣ) : Mat) - 1‖ ≤ Cdl * α₁) ∧ Cdl * α₁ ≤ 1 / 8 ∧
        (∀ x (Z : Mat), ‖Ad (d.transport x) Z‖ ≤ 3 * ‖Z‖ ∧ ‖Ad (d.transport x)⁻¹ Z‖ ≤ 3 * ‖Z‖) ∧
        (∀ x ∈ Ym1, ∀ μ ν, vectorBlockSpacing S x * ‖d.field μ x‖ + vectorBlockSpacing S x ^ 2 *
          ‖(((SequenceAverages.a0 S : ℝ) : ℂ))⁻¹ • (Ad (U₀ ν x) (d.field μ (x + unit _ ν)) - d.field μ x)‖ ≤
            Cdl * α₁) ∧
        (∀ μ ν x, μ ≠ ν → PlaqIn Ym1 μ ν x →
          hs ((plaq U₀ μ ν x : Mat) - 1) ≤ Cdl * (α₀ + α₁) * (a0 S / plaqUnit S μ ν x) ^ 2 ∧
          hs ((plaq d.critical μ ν x : Mat) - 1) ≤ Cdl * (α₀ + α₁) * (a0 S / plaqUnit S μ ν x) ^ 2) ∧
        (∀ μ x, x ∈ bondsOf Ym1 μ → Six (PlaqIn Yf) μ x →
          bondUnit S μ x ^ 3 * ‖current (aC TY) hG U₀ μ x‖ ≤ Cdl * (α₀ + α₁) ∧
          bondUnit S μ x ^ 3 * ‖current (aC TY) hG d.critical μ x‖ ≤ Cdl * (α₀ + α₁))) ∧
    -- (ii), repaired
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
        ((∀ b, V b ∈ G.carrier) → ∀ x, u x ∈ G.carrier)) ∧
    -- (iii)
    (∀ (U' : Config N (SequenceAverages.N0 S)) (W : Set (Site (SequenceAverages.N0 S))), SupportNear S W →
      Yf ⊆ W → RegularOn S hG W U' Q.P.aV0 →
      CriticalField S hG U' → IsAxialGauge S U' → U = restrictSupport TY Yf U' → (∀ b, A' b = 0) →
      ∀ d : SupportChart hG SY Q.P Q.m₁_le Ys U V,
        (∀ μ x, x ∈ bondsOf Ym2 μ → d.critical μ x = U' μ x) ∧ ∀ x ∈ Ym2, d.transport x = 1) ∧
    -- (iv)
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
              expU (Complex.I • (((a0 S : ℝ) : ℂ) • 𝔥 μ x))) ∧
    -- (v)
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
        ((∀ b, V b ∈ G.carrier) → ∀ x, v x ∈ G.carrier))


/-- **`lem:layer-pair`(i)–(v)**, with (ii) repaired. -/
theorem layerPair_ItoV_R (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) : LayerPairItoVStatementR hG := by
  intro R₀ _ P₀ hP₀
  obtain ⟨cdl₁, Cdl₁, hcdl₁, hCdl₁, hI⟩ := layerPair_i G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cdl₂, Cdl₂, hcdl₂, hCdl₂, hII⟩ := layerPair_ii_R G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₃, hc₃, hIII⟩ := layerPair_iii G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cdl₄, Cdl₄, κ, hcdl₄, hCdl₄, hκ, hIV⟩ := layerPair_iv G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cdl₅, Cdl₅, hcdl₅, hCdl₅, hV⟩ := layerPair_v G hG hGc hconn R₀ P₀ hP₀
  set Cdl : ℝ := max (max Cdl₁ Cdl₂) (max Cdl₄ Cdl₅) with hCdldef
  have hC : 0 < Cdl := lt_of_lt_of_le hCdl₁ ((le_max_left _ _).trans (le_max_left _ _))
  have hm : 0 < min (1 / 128 : ℝ) κ := lt_min (by norm_num) hκ
  set cdl : ℝ := min (min (min cdl₁ cdl₂) (min c₃ cdl₄)) (min cdl₅ (min (1 / 128) κ / Cdl)) with hcdldef
  have hc : 0 < cdl := lt_min (lt_min (lt_min hcdl₁ hcdl₂) (lt_min hc₃ hcdl₄)) (lt_min hcdl₅ (div_pos hm hC))
  have h1 : cdl ≤ cdl₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have h2 : cdl ≤ cdl₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have h3 : cdl ≤ c₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : cdl ≤ cdl₄ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h5 : cdl ≤ cdl₅ := (min_le_right _ _).trans (min_le_left _ _)
  have hCc : Cdl * cdl ≤ min (1 / 128) κ := by
    have : cdl ≤ min (1 / 128) κ / Cdl := (min_le_right _ _).trans (min_le_right _ _)
    rwa [le_div_iff₀' hC] at this
  have hC128 : Cdl * cdl ≤ 1 / 128 := hCc.trans (min_le_left _ _)
  have hC8 : Cdl * cdl ≤ 1 / 8 := hC128.trans (by norm_num)
  have hCκ : Cdl * cdl ≤ κ := hCc.trans (min_le_right _ _)
  have g1 : Cdl₁ ≤ Cdl := (le_max_left _ _).trans (le_max_left _ _)
  have g2 : Cdl₂ ≤ Cdl := (le_max_right _ _).trans (le_max_left _ _)
  have g4 : Cdl₄ ≤ Cdl := (le_max_left _ _).trans (le_max_right _ _)
  have g5 : Cdl₅ ≤ Cdl := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨cdl, Cdl, hc, hC, ?_⟩
  intro S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs SY TY Yf Ym1 Ym2 α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'l hV' hPl hA'b
  exact ⟨hI cdl Cdl hc h1 g1 hC8 S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'l hV'
      hPl hA'b,
    hII cdl Cdl hc h2 g2 hC128 S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'l hV'
      hPl hA'b,
    hIII cdl h3 S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'l hV' hPl hA'b,
    hIV cdl Cdl hc h4 g4 hCκ S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'l hV'
      hPl hA'b,
    hV cdl Cdl hc h5 g5 hC128 S n Q hSL hSame hϱ hn hS2 h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ hsmall U V A' hUG hA'l hV'
      hPl hA'b⟩

end RetainedSmallField
end CoreLean

end
