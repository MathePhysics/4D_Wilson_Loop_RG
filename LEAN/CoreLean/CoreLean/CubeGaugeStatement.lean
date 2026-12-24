module

public import CoreLean.CubeGaugeDef
public import CoreLean.RetainedLandauDivergenceStatement
public import CoreLean.P3S1

@[expose] public section

/-! # `prop:cube-gauge`: the statement

"There are numbers `c₁₁ > 0` and `C₁₇`, which depend on `L`, `G`, and `β_d` only, such that for
`M(α'₀ + α'₁) ≤ c₁₁` and every cube of the step there is a gauge of the cube which satisfies, at every representative
`(𝐔, 𝐉)` of `𝔘^c_{n+1}(□₀; α'₀, α'₁)`, `a_{n+1}‖𝔥‖_∞, a_{n+1}²‖∇_id𝔥‖_∞, a_{n+1}²‖∇_id𝔥‖^{(n+1)}_β ≤ C₁₇Mα'₀` on
`□^{∼4}`, for `0 ≤ β ≤ β_b`, and `‖𝔥‖_{∞,*} ≤ C₁₇Mα'₀` on `□₀` in the units of the minimal sequence of `□₀` of the
order `n + 1`; and `w = w_r w_c` on `□₀` with a gauge transformation `w_r` with values in `G` and
`‖w_c − id‖_∞ ≤ C₁₇M(α'₀ + α'₁)` [...]. In Definition `def:cube-gauge`(iii) the transformation `ū` is `ū(x) = u(y)` at
the sites `x` of the block `Δ(y)` of a point `y` of the determining set of the minimal sequence of `□₀` of the order
`n + 1`."

The base site `x_□ = y_□ + ½a₀(e₀ + e₁ + e₂ + e₃)` (`baseSite`; the corner is an odd multiple of `½a₀` since `L` is
odd), the cube `□^{∼4}` (`cube4`), and the statement (`CubeGaugeStatement`), with the setting of
`prop:far-terms` and the number `β_b` of `lem:background-direction` as a parameter.
* `baseSite`, `cube4`, `CubeGaugeStatement`. -/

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

/-- **The base site** `x_□ = y_□ + ½a₀(1, 1, 1, 1)`: in units of `a₀`, `L^{m_M+n}k_ν + (L^{m_M+n} + 1)/2`. -/
def baseSite (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) : Site (SequenceAverages.N0 S) :=
  fun ν => ((S.L ^ (S.mM + n) * (k ν : ℕ) + (S.L ^ (S.mM + n) + 1) / 2 : ℕ) : ZMod (SequenceAverages.N0 S))

/-- `□^{∼4}` (the operation `∼` of `π_n`). -/
def cube4 (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) : Set (Tor (ellT S.L S.mT)) :=
  tildeIter S (gridSide S (S.L ^ S.mM) n) 4 (stepCube S n k)

/-- **`prop:cube-gauge`.** -/
def CubeGaugeStatement (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (βb : ℝ) : Prop :=
  ∃ c₁₁ C₁₇ : ℝ, 0 < c₁₁ ∧ 0 < C₁₇ ∧
  ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
    Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
  ∀ (n : ℕ) (hn : n + 1 ≤ S.k) {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
  ∀ k : Fin 4 → Fin (stepQ S n), ∃ g : CubeGauge Q n hn k α₀ α₁ (baseSite S n k),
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

end RetainedSmallField
end CoreLean

end
