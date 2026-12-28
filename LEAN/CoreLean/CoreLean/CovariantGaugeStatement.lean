module

public import CoreLean.CubeGaugeStatement
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import CoreLean.P3B8
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `def:covariant-gauge`, `lem:covariant-gauge`: the statement

BALABAN_CORE.tex, `def:covariant-gauge` and `lem:covariant-gauge` (l. 8297–8312). For a gauge `(w, 𝔥)` of the cube
(`CubeGauge`) and a representative `q`, `Θ(x) ≔ w(x)T_𝐔(x)` with `T_𝐔(x) = W(y, x)` the matrix of
`lem:block-average-transports` for the configuration of `q`, the minimal sequence of `□₀` of the order `n + 1`, and the
block `Δ(y)` of `x` (`blockChainTransport`, which is `id` at the sites of a block of the layer `0`) (`cubeTheta`).

The statement (`CovariantGaugeStatement`) holds for every gauge of the cube with the factorisation of
`prop:cube-gauge`, `w = w_r w_c` on `□₀` with `w_r` in `G` and `‖w_c − id‖ ⩽ C₁₇M(α'₀ + α'₁) ⩽ ½`:
* (i) `Θ` is holomorphic in `A'` at the representatives, has its values in `G` when `A'` has its values in `𝔤`, and
  `‖Ad_{Θ(x)}^{±1}X‖ ⩽ 2e^{3C₁₇M(α'₀+α'₁)}‖X‖` at the sites of `□₀` (the factor `e^{3·}` in the place of the core's
  `e^{2·}`, FINDINGS F567);
* (ii) for a gauge transformation `k` with values in `G` such that `q` and `q^k` are representatives,
  `Θ(q^k)(x) = k(x_□)Θ(q)(x)k(x)^{−1}` at the sites of `□₀`;
* (iii) if the derived minimiser is the transform of the configuration of `q` by a transformation which is `id` at the
  points of the determining set, on the bonds of `□₀`, then `𝐔^Θ = e^{ia₀𝔥}` there; this is the case if the
  representative and its real part are, on the bonds of `□₀`, a gauge field `U` as in `lem:critical-membership` for a
  domain `X ⊃ □₀` at the scale `n + 1` (with the hypotheses of that lemma, its number being the `c` of the statement).
* `cubeTheta`, `CovariantGaugeStatement`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hG : G.LieInput}

/-- **`Θ = wT_𝐔`** (`def:covariant-gauge`). -/
def cubeTheta {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)} {α₀ α₁ : ℝ}
    {xb : Site (SequenceAverages.N0 S)} (g : CubeGauge Q n hn k α₀ α₁ xb) (q : PairOn (N := N) S (cube0 S n k))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (A' : XBonds S (cube0 S n k) → Mat)
    (x : Site (SequenceAverages.N0 S)) : Matˣ :=
  g.w q U A' x * blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (pairConfig S q) x

variable (S)

/-- **`lem:covariant-gauge`** (see the module documentation). -/
def CovariantGaugeStatement (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) : Prop :=
  ∃ c : ℝ, 0 < c ∧
  ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
    Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
  ∀ (n : ℕ) (hn : n + 1 ≤ S.k) {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c →
  ∀ (k : Fin 4 → Fin (stepQ S n)) (C₁₇ : ℝ) (g : CubeGauge Q n hn k α₀ α₁ (baseSite S n k)),
    0 ≤ C₁₇ → C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)) ≤ 1 / 2 →
    (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      ∃ wr wc : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, wr x ∈ G.carrier) ∧
        ∀ x ∈ fineSet S (cube0 S n k), g.w q U A' x = wr x * wc x ∧
          ‖((wc x : Matˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁))) →
    -- (i) holomorphy, values in `G`, and the bound of `Ad_Θ`
    (∀ (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J A' : XBonds S (cube0 S n k) → Mat),
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ (cubeMkPair n k A' U J) U A' → ∀ x,
        DifferentiableAt ℂ (fun A'' => ((cubeTheta g (cubeMkPair n k A'' U J) U A'' x : Matˣ) : Mat)) A') ∧
    (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' → (∀ b, A' b ∈ G.lie) →
      ∀ x, cubeTheta g q U A' x ∈ G.carrier) ∧
    (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' → ∀ x ∈ fineSet S (cube0 S n k), ∀ X : Mat,
      ‖Ad (cubeTheta g q U A' x) X‖ ≤ 2 * Real.exp (3 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)))) * ‖X‖ ∧
      ‖Ad (cubeTheta g q U A' x)⁻¹ X‖ ≤ 2 * Real.exp (3 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)))) * ‖X‖) ∧
    -- (ii) the covariance
    (∀ q U A' (v : Site (SequenceAverages.N0 S) → Matˣ) U' A'', (∀ x, v x ∈ G.carrier) →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ (gaugePair S v q) U' A'' →
      ∀ x ∈ fineSet S (cube0 S n k),
        cubeTheta g (gaugePair S v q) U' A'' x = v (baseSite S n k) * cubeTheta g q U A' x * (v x)⁻¹) ∧
    -- (iii) `𝐔^Θ = e^{ia₀𝔥}` when the derived minimiser is a transform fixing the determining set
    (∀ q U A' (g' : Site (SequenceAverages.N0 S) → Matˣ),
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      (∀ y : BPt (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)), g' (crd S 0 y.val.2) = 1) →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        cubeDerived Q n hn k q U μ x = (pairConfig S q).gauge g' μ x) →
      ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S q).gauge (cubeTheta g q U A') μ x = expU ((Complex.I * aC S) • g.h q U A' μ x)) ∧
    -- (iii), second sentence: a gauge field as in `lem:critical-membership` for a domain `X ⊃ □₀` at the scale `n + 1`
    (2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportCollar S W →
    ∀ (Uf : Config N (SequenceAverages.N0 S)), RegularOn S hG W Uf Q.P.aV0 → CriticalField S hG Uf →
    ∀ (X : Set (Tor (ellT S.L S.mT))), cube0 S n k ⊆ X → X ⊆ S.Ω (n + 1) →
    ∀ α : ℝ, 0 < α → α ≤ c → (S.L : ℝ) ^ 2 * α ≤ c → (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * α)) ≤ c →
      Q.P.C_d' * (2 * α) ≤ Q.P.aV1' → 2 * α ≤ Q.P.aV1 →
      (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet S X) μ ν x →
        hs ((plaq Uf μ ν x : Mat) - 1) ≤ α * (a0 S / sp S.L S.k (n + 1)) ^ 2) →
      (∀ B : CoverGridBox, PairBox S X (n + 1) B →
        BoxGauge (G := G) S (supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) Uf)) (n + 1) B
          (boxSide S (n + 1) B / sp S.L S.k (n + 1) * Q.Br * α)) →
      (∀ μ x, x ∈ bondsOf (fineSet S X) μ → sp S.L S.k (n + 1) ^ 3 * ‖current (aC S) hG Uf μ x‖ ≤ α) →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ → pairConfig S q μ x = Uf μ x) →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        supportedConfigValue S (fineSet S (cube0 S n k)) U μ x = Uf μ x) →
      ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S q).gauge (cubeTheta g q U A') μ x = expU ((Complex.I * aC S) • g.h q U A' μ x))

end RetainedSmallField
end CoreLean

end
