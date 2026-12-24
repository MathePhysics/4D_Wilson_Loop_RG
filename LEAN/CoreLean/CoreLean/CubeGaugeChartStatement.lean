module

public import CoreLean.CubeGaugeStatement
public import CoreLean.CubeObjects
public import CoreLean.RetainedLandauDivergenceStatement
public import CoreLean.P3S1

@[expose] public section

/-! # `prop:cube-gauge`: the statement with the gauge of a cube chart

`CubeGaugeChartStatement`: `CubeGaugeStatement`, with the gauge given by a chart of the cube (`CubeChart`): its
transformation and form are `c.w q U` and `c.h q`. This is the gauge built in the proof of `prop:cube-gauge`; its
identity (i) holds on the whole ball `𝒜` of that proof (`cube_identity`), which `prop:near-pairs` uses for the extension
by holomorphy (FINDINGS F568). `CubeGaugeChartStatement.toStatement` forgets the chart.
* `CubeGaugeChartStatement`, `CubeGaugeChartStatement.toStatement`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- **`prop:cube-gauge`, with the gauge of a cube chart.** -/
def CubeGaugeChartStatement (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (βb : ℝ) : Prop :=
  ∃ c₁₁ C₁₇ : ℝ, 0 < c₁₁ ∧ 0 < C₁₇ ∧
  ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
    Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
  ∀ (n : ℕ) (hn : n + 1 ≤ S.k) {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
  ∀ k : Fin 4 → Fin (stepQ S n), ∃ (c : CubeChart Q n hn k) (g : CubeGauge Q n hn k α₀ α₁ (baseSite S n k)),
    (∀ q U A', g.w q U A' = c.w q U ∧ g.h q U A' = c.h q) ∧
    (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      -- eq:cube-gauge on `□^{∼4}`
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (g.h q U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) (g.h q U A') ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
      (∀ β, 0 ≤ β → β ≤ βb → sp S.L S.k (n + 1) ^ 2 * holderGradOn S (cube4 S n k) (n + 1) (fun _ _ => 1) β
        (g.h q U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀) ∧
      -- `‖𝔥‖_{∞,*}` in the units of the minimal sequence of `□₀` of the order `n + 1`
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) (g.h q U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀ ∧
      -- `w = w_r w_c` on `□₀`
      ∃ wr wc : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, wr x ∈ G.carrier) ∧
        ∀ x ∈ fineSet S (cube0 S n k), g.w q U A' x = wr x * wc x ∧
          ‖((wc x : Matˣ) : Mat) - 1‖ ≤ C₁₇ * (S.L : ℝ) ^ S.mM * (α₀ + α₁)) ∧
    -- `ū(x) = u(y)` on the blocks of the determining set
    ∀ q U A' (u : Site (SequenceAverages.N0 S) → Matˣ) U' A'' (ub : Site (SequenceAverages.N0 S) → Matˣ),
      (∀ x, u x ∈ G.complexified) → CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ (gaugePair S u q) U' A'' →
      (∀ y : BPt (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)),
        ub (crd S 0 y.val.2) = u (crd S 0 y.val.2)) →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        cubeDerived Q n hn k (gaugePair S u q) U' μ x = (cubeDerived Q n hn k q U).gauge ub μ x) →
      ∀ y : BPt (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)), ∀ x,
        S.ef x ∈ (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)).Δy y.val →
        x ∈ fineSet S (cube0 S n k) → ub x = u (crd S 0 y.val.2)

/-- Forgetting the chart. -/
theorem CubeGaugeChartStatement.toStatement {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {βb : ℝ}
    (h : CubeGaugeChartStatement hG R₀ P₀ βb) : CubeGaugeStatement hG R₀ P₀ βb := by
  obtain ⟨c₁₁, C₁₇, h1, h2, h⟩ := h
  refine ⟨c₁₁, C₁₇, h1, h2, fun S Q a b c d e n hn α₀ α₁ f g' hh k => ?_⟩
  obtain ⟨-, g, -, hg⟩ := h S Q a b c d e n hn f g' hh k
  exact ⟨g, hg⟩

end RetainedSmallField
end CoreLean

end
