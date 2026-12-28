module

public import CoreLean.CubeGaugeChartStatement
public import CoreLean.CovariantGaugeStatement

@[expose] public section

/-! # `def:near-data`, `prop:near-pairs`: the statement

BALABAN_CORE.tex (`7b1bc7ee4571`), `def:near-data` and `prop:near-pairs` (l. 8318–8352).

*The objects of the order `j`.* On the support `□₀` the minimal sequence of the order `j ⩽ n` (`derivedSeq`, reblocked
to `T_j`, `nearT`) has the inner domain `nearΩ`, the trivial configuration `nearOne` and its data `nearV0`. A chart of
Theorem `thm:background-field`(iii) for this sequence at the trivial pair (`NearChart`, the fields of `CubeChart` at
the order `j`, with the constant `ε = a^v_1'/C'_d` of the cube's chart) gives, for data `B''` on the layer bonds of
`T_j`, the field `𝓗(B'')` (`nearH`), the configuration `e^{ia₀𝓗(B'')}` (`nearE`), and `W_j(B'') = (e^{ia₀𝓗(B'')})^{w_{B''}}`
(`nearW`, `supportMovedConfig`), which is `def:near-data`(ii).

*The data* (`def:near-data`(i)): `A(𝐀) = (ia₀)^{−1}log(e^{ia₀𝐀}e^{ia₀𝔥})` on the bonds of `□₀` (`nearA`), and
`B(𝐀)(c) = (1/i)log M^i(e^{ia₀A(𝐀)})(c)` on the layer bonds of `□₀` (`nearB`, the deviation `supportDeviation` of
`e^{ia₀A(𝐀)}` from the trivial configuration, whose data are `id`).

*The statement* (`NearPairsStatement`, for the number `C₁₇` of Proposition `prop:cube-gauge`): there are
`b ∈ (0, 1/16]` and `C₁₈` such that, under `eq:near-conditions`, for a gauge `(w, 𝔥)` of the cube with the bounds of
Proposition `prop:cube-gauge` at the radii `(1 + 2b)α'`, which is the gauge of a chart of the cube (the gauge built in
the proof of `prop:cube-gauge`, `CubeGaugeChartStatement`; FINDINGS F568), a representative `(𝐔, 𝐉)` of
`𝔘^c_{n+1}(□₀; (1 + 2b)α'₀, (1 + 2b)α'₁)`, a form `𝐀` with values in `𝔤^c` and `eq:near-field`, data `B'` with values in
`𝔤^c` and `‖B'‖_∞ ⩽ α₃`, and
`τ ∈ [0, 1]`, the data `B'' = τB(𝐀) + B'` lie in the polydisc `‖B''‖_∞ < C_dε` of the chart (`W_j(B'')` is defined), and
for every `X ∈ 𝐃_j` with `X ⊂ □^{∼2}` the pair of `W` on `X`, the restriction of `(e^{ia₀𝓗}, J(e^{ia₀𝓗}))`, lies in
`𝔘^c_j(X; α₀, α₁)`; and the configuration `e^{ia₀𝓗(B'')}` and its current are, at each bond, holomorphic functions
of `(A', 𝐀, B')` (with the real part and the current of the representative fixed).
* `nearT`, `nearΩ`, `nearOne`, `nearV0`, `NearChart`, `nearH`, `nearE`, `nearW`, `cube2`, `nearA`, `nearB`,
  `NearPairsStatement`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge MultiscaleAverages BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) {hG : G.LieInput}

/-- The minimal sequence of `□₀` of the order `j`, reblocked to `M₁`. -/
abbrev nearT (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k) : SeqDom :=
  derivedReblock S hG Q.P Q.mc j hj Q.mc_le Q.m₁_le (cube0 S n k)

/-- Its inner domain. -/
abbrev nearΩ (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k) :
    Set (Tor (ellT S.L S.mT)) :=
  retainedSupportInner (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P.m₁ Q.P.R₁ (cube0 S n k)

/-- The trivial configuration on the bonds of `□₀`, in the units of `T_j`. -/
def nearOne (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k) :
    SupportedConfig (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) N :=
  restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (fun _ _ => 1)

/-- The data of the trivial configuration. -/
abbrev nearV0 (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k) :
    LBond (nearT S Q n k j hj) → Matˣ :=
  supportData hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
    (nearOne S Q n k j hj)

/-- **A chart of `thm:background-field`(iii)** for the minimal sequence of `□₀` of the order `j`, at the trivial
pair, with the constant `ε = a^v_1'/C'_d` (`cubeEps`). -/
structure NearChart (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k) where
  hΩ : (nearT S Q n k j hj).IsWide (nearΩ S Q n k j hj)
  D : Form1 N (SequenceAverages.N0 (nearT S Q n k j hj)) →
    retainedLayerBonds (nearT S Q n k j hj) (nearΩ S Q n k j hj) → Mat
  F₀ : lieForms (n := SequenceAverages.N0 (nearT S Q n k j hj)) hG → Form1 N (SequenceAverages.N0 (nearT S Q n k j hj))
  move : RetainedSupportMovedMinimiserAt (S := nearT S Q n k j hj) hG
    (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearΩ S Q n k j hj) hΩ
    (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj))
    (nearV0 S Q n k j hj) D F₀ (Q.P.C_d * cubeEps S Q) Q.P.aV0 Q.P.Cmm
  inner : RetainedSupportedInnerBackgroundAt (S := nearT S Q n k j hj) hG (nearΩ S Q n k j hj)
    (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj))
    (nearV0 S Q n k j hj) D F₀ (Q.P.C_d * cubeEps S Q) Q.P.δ Q.P.βb Q.P.B₆ Q.P.B₆'
  cont : RetainedSupportMovedBackgroundContinuationAt (S := nearT S Q n k j hj) hG
    (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearΩ S Q n k j hj) hΩ
    (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj))
    (nearV0 S Q n k j hj) D F₀ (cubeEps S Q) Q.P.aV0 Q.P.C_d Q.P.C_d'
  cov : RetainedSupportInnerCovariance hG (nearT S Q n k j hj) (nearΩ S Q n k j hj)
    (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj))
    (nearV0 S Q n k j hj) D F₀ (Q.P.C_d * cubeEps S Q)

variable {S}

/-- **`𝓗(B'')`**, the field of the chart at the data `B''`. -/
def nearH {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k}
    (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat) :
    Form1 N (SequenceAverages.N0 (nearT S Q n k j hj)) :=
  retainedSupportMovedForm hG (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearΩ S Q n k j hj) c.hΩ
    (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj))
    (nearV0 S Q n k j hj) c.D c.F₀ B

/-- **`e^{ia₀𝓗(B'')}`.** -/
def nearE {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k}
    (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat) : Config N (SequenceAverages.N0 S) :=
  AverageHolo.moveC (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
    (nearOne S Q n k j hj)) (aC (nearT S Q n k j hj) • nearH c B)

/-- **`W_j(B'') = (e^{ia₀𝓗(B'')})^{w_{B''}}`** (`def:near-data`(ii)). -/
def nearW {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k}
    (c : NearChart S Q n k j hj) (B : LBond (nearT S Q n k j hj) → Mat) : Config N (SequenceAverages.N0 S) :=
  supportMovedConfig (T := nearT S Q n k j hj) hG (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
    (nearΩ S Q n k j hj) c.hΩ
    (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj))
    (nearV0 S Q n k j hj) c.D c.F₀ B

variable (S)

/-- `□^{∼2}`. -/
def cube2 (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) : Set (Tor (ellT S.L S.mT)) :=
  tildeIter S (gridSide S (S.L ^ S.mM) n) 2 (stepCube S n k)

variable {S}

/-- **`A(𝐀) = (ia₀)^{−1}log(e^{ia₀𝐀}e^{ia₀𝔥})`** (`def:near-data`(i)). -/
def nearA (h A : Form1 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  fun μ x => (Complex.I * aC S)⁻¹ •
    LogM (((expU ((Complex.I * aC S) • A μ x) * expU ((Complex.I * aC S) • h μ x) : Matˣ)) : Mat)

/-- **`B(𝐀)(c) = (1/i)log M^i(e^{ia₀A(𝐀)})(c)`** on the layer bonds of `□₀` (`def:near-data`(i)): the deviation of
`e^{ia₀A(𝐀)}` from the trivial configuration. -/
def nearB (Q : PairSetting hG S) (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (j : ℕ) (hj : j ≤ S.k)
    (h A : Form1 N (SequenceAverages.N0 S)) : LBond (nearT S Q n k j hj) → Mat :=
  supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
    (nearOne S Q n k j hj)
    (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A)))

variable (S)

/-- **`prop:near-pairs`** (see the module documentation), for the number `C₁₇` of `prop:cube-gauge`. -/
def NearPairsStatement (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (C₁₇ : ℝ) : Prop :=
  ∃ b C₁₈ : ℝ, 0 < b ∧ b ≤ 1 / 16 ∧ 0 < C₁₈ ∧
  ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
    Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
  ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (j : ℕ), 1 ≤ j → j ≤ n →
  ∀ {α₀ α₁ α₀' α₁' α₂ α₃ : ℝ}, 0 < α₀ → 0 < α₁ → 0 < α₀' → 0 < α₁' → 0 < α₂ → 0 < α₃ →
    -- `eq:near-conditions`, with `M = L^{m_M}`
    C₁₈ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')) ≤ b → C₁₈ * (((S.L : ℝ) ^ S.mM) ^ 2 * α₀') ≤ b → C₁₈ * α₁ ≤ b →
    C₁₈ * ((S.L : ℝ) ^ S.mM * α₀' + α₂ + α₃) ≤ α₁ →
    (1 + 8 * b) * (sp S.L S.k j / sp S.L S.k (n + 1)) ^ 2 * α₀' + C₁₈ * (α₂ + α₃) ≤ α₀ →
  ∀ (k : Fin 4 → Fin (stepQ S n)) {xb : Site (SequenceAverages.N0 S)}
    (g : CubeGauge Q n hn k ((1 + 2 * b) * α₀') ((1 + 2 * b) * α₁') xb),
    -- the bounds of `prop:cube-gauge` at the radii `(1 + 2b)α'`
    (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) ((1 + 2 * b) * α₀') ((1 + 2 * b) * α₁') q U A' →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (g.h q U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * ((1 + 2 * b) * α₀') ∧
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) (g.h q U A') ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * ((1 + 2 * b) * α₀') ∧
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) (g.h q U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * ((1 + 2 * b) * α₀') ∧
      ∃ wr wc : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, wr x ∈ G.carrier) ∧
        ∀ x ∈ fineSet S (cube0 S n k), g.w q U A' x = wr x * wc x ∧
          ‖((wc x : Matˣ) : Mat) - 1‖ ≤ C₁₇ * (S.L : ℝ) ^ S.mM * ((1 + 2 * b) * (α₀' + α₁'))) →
  -- the gauge is that of a cube chart (`CubeGaugeChartStatement`, FINDINGS F568)
  ∀ c₀ : CubeChart Q n hn k, (∀ q U A', g.w q U A' = c₀.w q U ∧ g.h q U A' = c₀.h q) →
  ∀ (hj : j ≤ S.k) (c : NearChart S Q n k j hj)
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J A' : XBonds S (cube0 S n k) → Mat),
    CubePairRep Q (n + 1) hn (cube0 S n k) ((1 + 2 * b) * α₀') ((1 + 2 * b) * α₁') (cubeMkPair n k A' U J) U A' →
  ∀ (A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) →
    -- `eq:near-field`
    sp S.L S.k n * sup1On S (cube0 S n k) A ≤ α₂ →
    sp S.L S.k n ^ 2 * supGradOn S (cube0 S n k) (fun _ _ => 1) A ≤ α₂ →
    sp S.L S.k n ^ 2 * holderGradOn S (cube0 S n k) n (fun _ _ => 1) Q.βd A ≤ α₂ →
  ∀ (B' : LBond (nearT S Q n k j hj) → Mat), (∀ c, B' c ∈ G.lieC) → ‖B'‖ ≤ α₃ →
  ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
    -- `W_j(B'')` is defined: `B''` lies in the polydisc of the chart
    ‖(τ : ℂ) • nearB Q n k j hj (g.h (cubeMkPair n k A' U J) U A') A + B'‖ < Q.P.C_d * cubeEps S Q ∧
    -- the pair of `W` on `X` belongs to `𝔘^c_j(X; α₀, α₁)`
    (∀ X : Set (Tor (ellT S.L S.mT)), IsLocDomain S j X → X ⊆ cube2 S n k →
      restrictPair S X (nearE c ((τ : ℂ) • nearB Q n k j hj (g.h (cubeMkPair n k A' U J) U A') A + B'))
        (current (aC S) hG (nearE c ((τ : ℂ) • nearB Q n k j hj (g.h (cubeMkPair n k A' U J) U A') A + B'))) ∈
        pairSpace₂ Q j X α₀ α₁) ∧
    -- holomorphy of the configuration and of its current in `(A', 𝐀, B')`
    ∀ μ x, DifferentiableAt ℂ
      (fun p : (XBonds S (cube0 S n k) → Mat) × Form1 N (SequenceAverages.N0 S) ×
          (LBond (nearT S Q n k j hj) → Mat) =>
        ((nearE c ((τ : ℂ) • nearB Q n k j hj (g.h (cubeMkPair n k p.1 U J) U p.1) p.2.1 + p.2.2) μ x : Matˣ) :
          Mat))
      (A', A, B') ∧
    DifferentiableAt ℂ
      (fun p : (XBonds S (cube0 S n k) → Mat) × Form1 N (SequenceAverages.N0 S) ×
          (LBond (nearT S Q n k j hj) → Mat) =>
        current (aC S) hG
          (nearE c ((τ : ℂ) • nearB Q n k j hj (g.h (cubeMkPair n k p.1 U J) U p.1) p.2.1 + p.2.2)) μ x)
      (A', A, B')

end RetainedSmallField
end CoreLean

end
