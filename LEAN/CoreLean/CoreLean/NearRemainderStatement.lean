module

public import CoreLean.NearPairsStatement
public import CoreLean.RetainedRegularTerms

@[expose] public section

/-! # `prop:near-remainder`: the statement

BALABAN_CORE.tex (`7b1bc7ee4571`), `prop:near-remainder` (l. 8415–8428). In the setting of `prop:near-pairs`
(`NearPairsStatement`, the same hypotheses up to the field `𝐀`), let `𝐄(X, ·, z)` be a term of a family of regular terms
at scale `j` with the constants `(α₀, α₁, E₀, κ)` (`RegularTerms`), `X ⊂ □^{∼2}` a localisation domain, `z` a site of
`T^{(j)}` in `X`, `B = B(𝐀)`, and `f(τ)` the term at the pair of `W_j(τB)` on `X`. As in `NearPairsStatement`, the pair
of `W_j(B'')` is taken in its representative `(e^{ia₀𝓗(B'')}, J(e^{ia₀𝓗(B'')}))` (the core's proof of
`prop:near-pairs`, "The representative"); `f` is defined for complex `τ` by the same formula. Then `f` is holomorphic on
a neighbourhood of `[0, 1]`, `eq:near-taylor` holds, and `f^{(m)}(0)` is the derivative of the order `m` at `0` of the
term as a function `F` of data `B''` with values in `𝔤^c`, at `m` copies of `B`.
* `NearRemainderStatement`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge MultiscaleAverages BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- **`prop:near-remainder`** (see the module documentation). -/
def NearRemainderStatement (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (C₁₇ : ℝ) : Prop :=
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
  -- a family of regular terms at scale `j` and a set `X ⊂ □^{∼2}`
  ∀ {E₀ κ : ℝ} (T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (X : Set (Tor (ellT S.L S.mT))), IsLocDomain S j X →
    X ⊆ cube2 S n k → ∀ z ∈ S.TL j ∩ X,
    -- the term at the pair of `e^{ia₀𝓗(B'')}` on `X`, as a function of data `B''` in `𝔤^c`
    let F : (LBond (nearT S Q n k j hj) → G.lieCSubmodule hG) → ℂ := fun V =>
      T.E X (restrictPair S X (nearE c (fun cb => (V cb : Mat)))
        (current (aC S) hG (nearE c (fun cb => (V cb : Mat))))) z
    let B := nearB Q n k j hj (g.h (cubeMkPair n k A' U J) U A') A
    let f : ℂ → ℂ := fun σ => T.E X (restrictPair S X (nearE c (σ • B))
      (current (aC S) hG (nearE c (σ • B)))) z
    -- `f` is holomorphic on a neighbourhood of `[0, 1]`
    (∃ O : Set ℂ, IsOpen O ∧ (∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 → (τ : ℂ) ∈ O) ∧ DifferentiableOn ℂ f O) ∧
    -- `eq:near-taylor`
    f 1 = ∑ m ∈ Finset.range 5, iteratedDeriv m f 0 / (m.factorial : ℂ) +
        ∫ τ in (0 : ℝ)..1, ((1 - τ) ^ 4 / 24 : ℝ) • iteratedDeriv 5 f τ ∧
    ‖∫ τ in (0 : ℝ)..1, ((1 - τ) ^ 4 / 24 : ℝ) • iteratedDeriv 5 f τ‖ ≤
        E₀ * Real.exp (-κ * linearSize S j X) * (‖B‖ / α₃) ^ 5 ∧
    -- `f^{(m)}(0)` is the derivative of the order `m` of the term as a function of `B''` at `0`, at `m` copies of `B`
    ∀ Bl : LBond (nearT S Q n k j hj) → G.lieCSubmodule hG, (∀ cb, (Bl cb : Mat) = B cb) →
      ∀ m : ℕ, iteratedDeriv m f 0 = iteratedFDeriv ℂ m F 0 (fun _ => Bl)

end RetainedSmallField
end CoreLean

end
