module

public import CoreLean.RegularOn
public import CoreLean.LayerSupport
public import CoreLean.LayerPairMainStatement
public import CoreLean.P3B12

@[expose] public section

/-! # `lem:layer-pair`(i)–(v): the repaired statement `LayerPairItoVStatementT`

`LayerPairItoVStatement` with the constants `P₀` of `def:derived-minimiser` fixed before `c_dl` and `C_dl`: the
setting `Q` has the numerical constants of `P₀` (`DerivedConstants.SameNumbers`), `P₀` has the orbit clause and the
bounds of `retained_support_moved_minimiser` (`DerivedConstants.Good`), and the number `ϱ` of `P₀` is at most the
number `ϱ_b` of the layer conditions of `Q` (FINDINGS, 9 Dec 2026, 19:58 and 20:01). The rest of the statement is
unchanged.
* `DerivedConstants.SameNumbers`, `LayerPairItoVStatementT`. -/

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

/-- Two sets of constants of `def:derived-minimiser` with the same numbers (for possibly different `L`). -/
def DerivedConstants.SameNumbers {hG : G.LieInput} {L L₀ : ℕ} (P : DerivedConstants hG L)
    (P₀ : DerivedConstants hG L₀) : Prop :=
  P.m₁ = P₀.m₁ ∧ P.R₁ = P₀.R₁ ∧ P.R₂ = P₀.R₂ ∧ P.aV0 = P₀.aV0 ∧ P.aV1 = P₀.aV1 ∧ P.B₃ = P₀.B₃ ∧
    P.C_d = P₀.C_d ∧ P.C_d' = P₀.C_d' ∧ P.δMax = P₀.δMax ∧ P.aV1' = P₀.aV1' ∧ P.Cmm = P₀.Cmm ∧
    P.B₆ = P₀.B₆ ∧ P.B₆' = P₀.B₆' ∧ P.δ = P₀.δ ∧ P.ϱ = P₀.ϱ ∧ P.βb = P₀.βb

open Classical in
/-- **`lem:layer-pair`(i)–(v)**, repaired (see the module documentation and `LayerPairItoVStatement`). -/
def LayerPairItoVStatementT (hG : G.LieInput) : Prop :=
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
    -- (ii)
    (∀ k : Site (SequenceAverages.N0 TY) → Matˣ, (∀ x ∈ Yf, k x ∈ G.carrier) →
      ∀ (d : SupportChart hG SY Q.P Q.m₁_le Ys U V)
        (dk : SupportChart hG SY Q.P Q.m₁_le Ys (supportGauge U k) (supportGauge V k)),
        (∀ b : supportBondSet TY Yf,
          dk.critical b.val.1 b.val.2 = (d.critical.gauge (blockConst TY k)) b.val.1 b.val.2) ∧
        (∀ μ x, IsInteriorBond TY Yf μ x →
          current (aC TY) hG dk.critical μ x = Ad (blockConst TY k x) (current (aC TY) hG d.critical μ x)) ∧
        (∀ x, dk.transport x = blockConst TY k x * d.transport x * (k x)⁻¹) ∧
        ∀ A : Form1 N (SequenceAverages.N0 TY), transportForm dk.transport (fun μ x => Ad (k x) (A μ x)) =
          fun μ x => Ad (blockConst TY k x) (transportForm d.transport A μ x)) ∧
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

end RetainedSmallField
end CoreLean
