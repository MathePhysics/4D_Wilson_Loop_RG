module

public import CoreLean.RemVgIII
public import CoreLean.RemSupport
public import CoreLean.RemUnions
public import CoreLean.RemLocalIBall
public import CoreLean.RemRStar
public import CoreLean.RemVJIII
public import CoreLean.RemVgGauge
public import CoreLean.RemVJGauge

@[expose] public section

/-! # `lem:remainder-local` in the form of the core

The radius `r_* = c_rl e^{-128κ₁}` (`crlOf`, with the parameter `κ_p = κ₁ + ½` of `prop:parameter-field` and
`γ ≤ r_*`), the unions `Y_y`, `Y_c`, `Y_b` of the cells of `π_n` carrying the `½Ma_n`-balls (`yUnion`, `rUnion`), and
the statements (i)–(iv) at `g‖A‖ < r_*`: every condition on the radius of the lemmata of the steps holds at `r_*`
(`rstar_conditions`). The number `c_rl` depends on the numbers `c₁₂`, `C₁₉`, `θ` of `prop:parameter-field`, on `L`, `β`,
`a₄`, `B_H`, and on constants of `G`, `h`, `r_M`.

The statements (ii)–(iv) hold for every frame `(𝖼', 𝖻')` with `𝖼' ⊆ 𝖼(𝒪)` and `𝖻' ⊆ 𝖻(𝒪)`; this is (v), the frame
`𝖻^*(𝒪)` being the case `Λ = 𝒪`. The support statement is that the functions vanish when no bond of `𝖻'` has its point
in a cell of `Y`, which holds when `Y` does not meet the points within `4La_n` of `Λ`, the bonds of `𝖻^*(Λ)` lying
within `a_n` of `Λ`. The invariance is proved for the gauge transformations with values in a connected `G`, which are
those the consumers use (F601).
* `crlRL`, `rStarRL`, `YSet`, `analyticAt_zero_slice`, `remainder_local`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal

/-- **The function `𝖶` of the chart `d` is holomorphic near `0`**, and it vanishes there to the third order. -/
def ChartActionCubic {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := S) hG U α₀ a₄ B_H C₆ ΩD) : Prop :=
  AnalyticAt ℂ (Wfun hG d) 0 ∧ RetainedPotentialCubic (Wfun hG d)

/-- **The critical solution of the chart `d` is holomorphic near `0`.** -/
def ChartSolutionAnalytic {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
    {ΩD : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := S) hG U α₀ a₄ B_H C₆ ΩD) : Prop :=
  AnalyticAt ℂ (retainedCriticalSolution d) 0

/-- **The number `c_rl`** of the step (`crlOf` at the numbers of the step). -/
def crlRL (K cm : ℝ) {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (rM : ℝ) (S : SeqDom) (n mw : ℕ)
    (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (c₁₂ C₁₉ θ β a₄ B_H : ℝ) : ℝ :=
  crlOf K (2 * Lr (hS S) ^ 3) (Cul (hS S) rM) (a7 (hS S) rM)
    ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ c₁₂ cm (detK hG) C₁₉
    ((walkSeq S n mw hmw hC).toContSeq.c1 (1 / 4) θ) (30 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β)) a₄ B_H

/-- **The radius `r_* = c_rl e^{-128κ₁}`.** -/
def rStarRL (K cm : ℝ) {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (rM : ℝ) (S : SeqDom) (n mw : ℕ)
    (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (c₁₂ C₁₉ θ β a₄ B_H κ₁ : ℝ) : ℝ :=
  crlRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H * Real.exp (-(128 * κ₁))

/-- **The sites `Y_s` of the cells of a union `Y`.** -/
abbrev YSet (S : SeqDom) (n mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) :
    Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC))) :=
  (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))),
    cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c)

/-- The slice at `0` of a function holomorphic on `W × E` at `(0, A₀)`. -/
lemma analyticAt_zero_slice {W E : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (f : W × E → ℂ) (A₀ : E) (h : AnalyticAt ℂ f (0, A₀)) :
    AnalyticAt ℂ (fun A => f (0, A)) A₀ :=
  AnalyticAt.comp (g := f) (f := fun A : E => ((0 : W), A)) h (analyticAt_const.prod analyticAt_id)

/-- **`lem:remainder-local`**, at the radius `r_* = c_rl e^{-128κ₁}`. -/
theorem remainder_local {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c₀ K cm cQ CJ₁ CJ₂ CdJ : ℝ, 0 < c₀ ∧ 0 < cm ∧ 0 < cQ ∧ 0 ≤ CJ₁ ∧ 0 ≤ CJ₂ ∧ 0 ≤ CdJ ∧
      (∀ S : SeqDom, hS S = h → 1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM ≤ K) ∧ 1 ≤ K ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
      (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      22 * S.L ^ mw < S.L ^ S.mM →
      ∀ {RW : ℕ} {ccube cE γ β : ℝ} {RX : ℕ},
      (∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₀ 9 q) →
      IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) →
      ∀ {κp B δ θ : ℝ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
        {KH : IH → Quad (walkSeq S n mw hmw hC) N →
          (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {ω0 : I0 → RWalk hD RW}
        {K0 : I0 → Quad (walkSeq S n mw hmw hC) N →
          (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {ωT : IT → RWalk hD RW}
        {KT : IT → Quad (walkSeq S n mw hmw hC) N →
          (Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
            Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {c₁₂ C₁₉ a₃ a₅ : ℝ},
      (∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅) → 0 < κp →
      2 ≤ S.L → 2 * S.L ≤ S.R * S.L ^ S.mM → (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM → 0 < θ →
      (walkSeq S n mw hmw hC).toContSeq.r1 (1 / 4) θ ≤ ((((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ)) → 0 ≤ C₁₉ → 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM →
      66 * S.L ^ mw ≤ S.L ^ S.mM → 1 ≤ (oldSeq S n).mM →
      ((oldSeq S n).L : ℝ) < (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) →
      1 ≤ (oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM →
      Real.exp (-(θ / 4 * ((((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ)))) * ((S.L : ℝ) ^ 8) ≤ 1 →
      ∀ {κ₁ : ℝ}, 2 ≤ κ₁ → κp = κ₁ + 1 / 2 → 0 < c₁₂ → ∀ {a₄ B_H : ℝ}, 0 < a₄ → 0 ≤ B_H →
      γ ≤ (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) →
      ∀ (hmn : S.mM + n ≤ (walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k) (g : ℝ), 0 < g →
      -- (ii) holomorphy in the quadruple and in `A`
      (∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
        (∀ w, LieCQuad G (v + φ w)) → (∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x) →
        ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)), (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
        ∀ (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) (w₀ : W), Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSet S n mw hmw hC Y) (Quad.move U (v + φ w₀)) →
        ∀ A₀ : Form1 N (nn (hS S) S.mT S.k n), ‖(g : ℂ) • A₀‖ < (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) →
        AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (Quad.move U (v + φ p.1)) Y p.2) (w₀, A₀) ∧
        AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => VJQ S n mw hmw hC hG cset bset rM g (rUnion S n) (Quad.move U (v + φ p.1)) Y p.2) (w₀, A₀)) ∧
      -- (iii) the bounds
      (∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))), LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
        ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)), (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
        ∀ Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)), Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSet S n mw hmw hC Y) (Quad.move U v) →
        (∀ A : Form1 N (nn (hS S) S.mT S.k n), ‖A‖ ≤ (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) / ‖(g : ℂ)‖ / 2 → ∀ b b',
          ‖VgQForm S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (Quad.move U v) Y A b b'‖ ≤
            243 * ((crlRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H))⁻¹ ^ 3 * (16 * (252 * 16 * (Real.sqrt N * (10 * cQ) + 10 * (1 / 512)) * (1 / 512 / 5) *
            (S.L : ℝ) ^ 12) * Real.exp 256 + 1 * (3 * (2 * (hS S : ℝ) + 1) ^ 4) * Real.exp 32) *
            Real.exp (640 * κ₁) * ((S.L : ℝ) ^ S.mM) ^ 4 * (g * ‖A‖) * Real.exp (-(κ₁ - 2) * Y.card)) ∧
        (∀ A : Form1 N (nn (hS S) S.mT S.k n), ‖(g : ℂ) • A‖ < (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) →
          ‖VJQ S n mw hmw hC hG cset bset rM g (rUnion S n) (Quad.move U v) Y A‖ ≤
            128 * ((S.L : ℝ) ^ S.mM) ^ 4 * (3 / 2 * detK hG * 2 * Lr (hS S) ^ 3 * 4 * Cul (hS S) rM *
              (1 + 2 * Lr (hS S) ^ 3 * CJ₁) + CdJ * ((1 + 2 * Lr (hS S) ^ 3 * CJ₂) +
              2 * Lr (hS S) ^ 3 * Cul (hS S) rM * (1 + 2 * Lr (hS S) ^ 3 * CJ₂) ^ 2)) * ‖(g : ℂ) • A‖) ∧
        (16 < Y.card → ∀ A : Form1 N (nn (hS S) S.mT S.k n), VJQ S n mw hmw hC hG cset bset rM g (rUnion S n) (Quad.move U v) Y A = 0)) ∧
      -- (iii) the quadratic form
      (∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))), LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
        ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)), (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
        ∀ Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)), Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSet S n mw hmw hC Y) (Quad.move U v) →
        (∀ A ∈ Metric.ball (0 : Form1 N (nn (hS S) S.mT S.k n)) ((rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) / ‖(g : ℂ)‖),
          VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (Quad.move U v) Y A =
            1 / 2 * ∑ b, ∑ b', VgQForm S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n)
              (Quad.move U v) Y A b b' (A b) (A b')) ∧
        (∀ A ∈ Metric.ball (0 : Form1 N (nn (hS S) S.mT S.k n)) ((rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) / ‖(g : ℂ)‖), ∀ b b' X Z,
          VgQForm S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (Quad.move U v) Y A b b' X Z =
            VgQForm S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (Quad.move U v) Y A b' b Z X) ∧
        (∀ b b', VgQForm S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (Quad.move U v) Y 0 b b' = 0)) ∧
      -- (ii) the locality
      (∀ (U₁ U₂ : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (v₁ v₂ : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))), LieCQuad G v₁ → LieCQuad G v₂ →
        (∀ μ ν x, v₁.2.1 μ ν x = -v₁.2.1 ν μ x) → (∀ μ ν x, v₂.2.1 μ ν x = -v₂.2.1 ν μ x) →
        ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)), (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
        ∀ Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)), Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSet S n mw hmw hC Y) (Quad.move U₁ v₁) →
        Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSet S n mw hmw hC Y) (Quad.move U₂ v₂) → (Quad.move U₁ v₁).EqOn (Quad.move U₂ v₂) (YSet S n mw hmw hC Y ∩ walkZone hD RW) →
        ∀ A₁ A₂ : Form1 N (nn (hS S) S.mT S.k n), ‖(g : ℂ) • A₁‖ < (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) → ‖(g : ℂ) • A₂‖ < (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) →
        (∀ μ z, levelPoint S n z ∈ (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c) →
          levelPoint S n (z + unit _ μ) ∈ (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c) → A₁ μ z = A₂ μ z) →
        VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (Quad.move U₁ v₁) Y A₁ = VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (Quad.move U₂ v₂) Y A₂ ∧
        VJQ S n mw hmw hC hG cset bset rM g (rUnion S n) (Quad.move U₁ v₁) Y A₁ = VJQ S n mw hmw hC hG cset bset rM g (rUnion S n) (Quad.move U₂ v₂) Y A₂) ∧
      -- (ii) the support
      (∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))), LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
        ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)), (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
        ∀ Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)), Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSet S n mw hmw hC Y) (Quad.move U v) →
        ∀ A : Form1 N (nn (hS S) S.mT S.k n), ‖(g : ℂ) • A‖ < (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) →
        (∀ μ z, levelPoint S n z ∈ (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c) → (μ, z) ∉ bset) →
        VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (Quad.move U v) Y A = 0 ∧ VJQ S n mw hmw hC hG cset bset rM g (rUnion S n) (Quad.move U v) Y A = 0) ∧
      -- (ii) the invariance under the gauge transformations with values in `G`
      (∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))), LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
        ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)), (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
        ∀ Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)), Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSet S n mw hmw hC Y) (Quad.move U v) →
        ∀ (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.carrier) →
        Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSet S n mw hmw hC Y) ((Quad.move U v).gauge u) →
        ∀ A : Form1 N (nn (hS S) S.mT S.k n), (∀ μ z, A μ z ∈ G.lieC) → ‖(g : ℂ) • A‖ < (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) →
        VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) ((Quad.move U v).gauge u) Y (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) = VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (Quad.move U v) Y A ∧
        VJQ S n mw hmw hC hG cset bset rM g (rUnion S n) ((Quad.move U v).gauge u) Y (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) = VJQ S n mw hmw hC hG cset bset rM g (rUnion S n) (Quad.move U v) Y A) ∧
      -- (iv) the scaling
      (∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))), LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
        ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)), (∀ c ∈ cset, c ∈ cO S n) →
        ∀ Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)), Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSet S n mw hmw hC Y) (Quad.move U v) → ∀ A : Form1 N (nn (hS S) S.mT S.k n),
        (g : ℂ) ^ 2 * VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (Quad.move U v) Y A =
          VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM 1 (yUnion S n) (Quad.move U v) Y ((g : ℂ) • A) ∧
        VJQ S n mw hmw hC hG cset bset rM g (rUnion S n) (Quad.move U v) Y A =
          VJQ S n mw hmw hC hG cset bset rM 1 (rUnion S n) (Quad.move U v) Y ((g : ℂ) • A)) ∧
      -- (i) the identity at the background
      (∀ {md : ℕ} (hmwS : md ≤ S.mM)
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S md hmwS) n) hG U α₀ a₄ B_H C₆ ΩD)
    [NeZero (SequenceAverages.N0 (oldSeq S n))]
    (hnk : n ≤ (oldSeq S n).k) (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT)
    (hW : ChartActionCubic hG d) (hcritA : ChartSolutionAnalytic d)
    (hgood : ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
      GoodAt σ.Vref (up (hS S) S.mT S.k n y) (hS S))
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hreal : ∀ A : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, A μ x ∈ G.lie) → ‖A‖ < r₀ →
      EfF hG S n md hmwS σ U d g A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n ΩD σ U (σ.Cmap ((g : ℂ) • A)) +
        ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n md hmwS σ U d (σ.Cmap ((g : ℂ) • A)))
    (hLoc : ∀ Yc, PFLocalisation hG S.mM n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (U' : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
    (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
      Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
    (hUe : (Quad.move U' v).U = U) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ (Quad.move U' v))
    (hexpH : IsWalkExpansion KH (Quad.move U' v)
      (LinearMap.toContinuousLinearMap (hpiD hG ((walkSeq S n mw hmw hC).ef ⁻¹' ΩD) (Quad.move U' v))))
    (hHid : hpiD hG ((walkSeq S n mw hmw hC).ef ⁻¹' ΩD) (Quad.move U' v) =
      dirichletHpi hG ΩD (Quad.move U' v).U (Quad.move U' v).J)
    (Inv : (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ))
    (hexp0 : IsWalkExpansion K0 (Quad.move U' v)
      ((LinearMap.toContinuousLinearMap (SFBounds.GsD (walkSeq S n mw hmw hC) hG (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U 1
        ((walkSeq S n mw hmw hC).ef ⁻¹' ΩD) (PairConcrete.aC_ne (walkSeq S n mw hmw hC)))).comp
        ((LinearMap.toContinuousLinearMap (QseqStar (walkSeq S n mw hmw hC) (fun _ => True)
          (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U)).comp
          Inv)))
    (hH0id : ∀ ν, dirichletH0 hG ΩD (Quad.move U' v).U ν = SFBounds.GsD (walkSeq S n mw hmw hC) hG (fun _ => True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U 1
      ((walkSeq S n mw hmw hC).ef ⁻¹' ΩD) (PairConcrete.aC_ne (walkSeq S n mw hmw hC)) (QseqStar (walkSeq S n mw hmw hC) (fun _ => True)
        (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (Quad.move U' v).U
        (Inv (projD hG (walkSeq S n mw hmw hC) ν))))
    (hexpT : IsWalkExpansion KT (Quad.move U' v)
      ((LinearMap.toContinuousLinearMap (gtD hG ((walkSeq S n mw hmw hC).ef ⁻¹' ΩD) (Quad.move U' v))).comp
        (LinearMap.toContinuousLinearMap (fSource (Quad.move U' v).U))))
    (hTid : gtD hG ((walkSeq S n mw hmw hC).ef ⁻¹' ΩD) (Quad.move U' v) =
      retainedSecondProjectedGreen hG ΩD (Quad.move U' v).U (Quad.move U' v).J)
    (hJ : (Quad.move U' v).J = current (PairConcrete.aC (walkSeq S n mw hmw hC)) hG (Quad.move U' v).U)
    (hsrc : retainedTripleSource (Quad.move U' v).U v.2 = current (PairConcrete.aC (walkSeq S n mw hmw hC)) hG (Quad.move U' v).U)
    (hcrit : retainedSecondProjectedGreen hG ΩD (Quad.move U' v).U
      (current (PairConcrete.aC (walkSeq S n mw hmw hC)) hG (Quad.move U' v).U) (current (PairConcrete.aC (walkSeq S n mw hmw hC)) hG (Quad.move U' v).U) = 0)
    (ha₃ : 0 < a₃) (ha₅ : 0 < a₅) (hγ0 : 0 ≤ γ)
    (F : ∀ k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n), Form1 N (nn (hS S) S.mT S.k n) →
      (stepSigma0 S n mw hmw hC hmn k → ℂ) → ℂ)
    (hF : ∀ k A p, F k A p =
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n))
        (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (paramField hG S.mM n (stepYc S n mw hmw hC k) (stepSigma0 S n mw hmw hC hmn k) ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (stepSigma0 S n mw hmw hC hmn k) p) (Quad.move U' v)
            (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw hC k) (stepSigma0 S n mw hmw hC hmn k))
              (rowsAll (S := (walkSeq S n mw hmw hC)) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
                (constraintRowL S n (Bprime σ ((g : ℂ) • A))))))).val) -
      DirectAction.phiBox (StepCubes.stepZeta (oldSeq S n) n k) U (a0 (oldSeq S n))
        (formP (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (paramField hG S.mM n (stepYc S n mw hmw hC k) (stepSigma0 S n mw hmw hC hmn k) ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam (stepSigma0 S n mw hmw hC hmn k) p) (Quad.move U' v)
            (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw hC k) (stepSigma0 S n mw hmw hC hmn k))
              (0 : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ))).val))
    -- the unions of the gauge-fixing terms and of the Jacobian terms
    (hMono : ∀ Yc, PFMono hG S.mM n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (hVref : σ.Vref = Vq (hS S) S.mT S.k (Quad.move U' v).U n)
    (hσc : ∀ c ∈ σ.cset, c ∈ cO S n) (hσb : ∀ b ∈ σ.bset, b ∈ bO S n)
    (hσreal : σ.IsReal) {rL : ℝ}
    (hLog : ∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ rL →
      (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie)
    (hrMG : rM ≤ rL / (16 * Lr (hS S)))
    (hFA : RetainedFixedOneAnalytic d)
    (hPot : RetainedPotentialProperties (S := (oldSeq (reblockOf S md hmwS) n)) hG
      (retainedLinearisingRadius (oldSeq (reblockOf S md hmwS) n).L d.c₄ d.κ d.κ' d.B)
      (fun A : lieForms (n := SequenceAverages.N0 (oldSeq (reblockOf S md hmwS) n)) hG =>
        retainedPotentialPi (S := (oldSeq (reblockOf S md hmwS) n)) hG ΩD U (current (PairConcrete.aC (oldSeq (reblockOf S md hmwS) n)) hG U) d.D A.val)),
        ∀ A : Form1 N (nn (hS S) S.mT S.k n), A ∈ lieForms hG → ‖(g : ℂ) • A‖ < (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) →
          fluctRemainder hG S n md hmwS σ U d g A =
            ∑ Y ∈ (lat_piSide_finite (S := (walkSeq S n mw hmw hC)) hmn).toFinset.powerset,
              (VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (yUnion S n) (Quad.move U' v) Y A +
                VJQ S n mw hmw hC hG σ.cset σ.bset rM g (rUnion S n) (Quad.move U' v) Y A)) := by
  obtain ⟨c₁, Cg₁, Cg₂, cg', hc₁, hCg₁, hCg₂, hcg', HY⟩ := VgQ_Y G hGc hN h h28 rM hrM
  obtain ⟨c₂, Cj₁, Cj₂, rd, Cd, hc₂, hCj₁, hCj₂, hrd, hCd, HJY⟩ := VJQ_Y G hG hGc hN h h28 rM hrM
  obtain ⟨c₃, Cq₁, Cq₂, Cq₃, cq', hc₃, hCq₁, hCq₂, hCq₃, hcq', HQ⟩ := VgQ_iii_bound G hGc hN h h28 rM hrM
  obtain ⟨c₄, Ci₁, Ci₂, rd', Cd', hc₄, hCi₁, hCi₂, hrd', hCd', HJ3⟩ := VJQ_iii G hG hGc hN h h28 rM hrM
  obtain ⟨c₅, Cr₁, Cr₂, Cr₃, cr', hc₅, hCr₁, hCr₂, hCr₃, hcr', HQ3⟩ := VgQ_iii G hGc hN h h28 rM hrM
  obtain ⟨c₆, Cl₁, Cl₃, hc₆, hCl₁, hCl₃, HL⟩ := VgQ_local G hGc hN h h28 rM hrM
  obtain ⟨c₇, Cu₁, Cu₃, Cut, Cu₂, cu', hc₇, hCu₁, hCu₃, hCut, hCu₂, hcu', HSu⟩ := VgQ_support G hGc hN h h28 rM hrM
  obtain ⟨c₈, hc₈, HJSu⟩ := VJQ_support G hG hGc hN h h28 rM hrM
  obtain ⟨c₉, Cv₁, Cv₂, cv', Cv₃, Cvg, Cvg1, Cvg2, cv'', hc₉, hCv₁, hCv₂, hcv', hCv₃, hCvg, hCvg1, hCvg2, hcv'', HG⟩ :=
    VgQ_gauge G hGc hconn hN h h28 rM hrM
  obtain ⟨c₁₀, Cw₁, Cw₂, hc₁₀, hCw₁, hCw₂, HJG⟩ := VJQ_gauge G hG hGc hconn hN h h28 rM hrM
  obtain ⟨c₁₁, Csc, hc₁₁, hCsc, HSc⟩ := VgQ_scaling G hGc hN h h28 rM hrM
  obtain ⟨cY, Cy, cy', hcY, hCy, hcy', HGY⟩ := gaugeY_Y G hGc hN h h28 rM hrM
  have hCul : 0 ≤ Cul h rM := by unfold Cul; positivity
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = ([Cg₁, Cg₂, Cj₁, Cj₂, Cq₁, Cq₂, Cq₃, Ci₁, Ci₂, Cr₁, Cr₂, Cr₃, Cl₁, Cl₃, Cu₁, Cu₃, Cut, Cu₂, Cv₁, Cv₂, Cv₃, Cvg, Cvg1, Cvg2, Cw₁, Cw₂, Csc, Cy, Cul h rM] : List ℝ).sum := ⟨_, rfl⟩
  have hnn : ∀ x ∈ ([Cg₁, Cg₂, Cj₁, Cj₂, Cq₁, Cq₂, Cq₃, Ci₁, Ci₂, Cr₁, Cr₂, Cr₃, Cl₁, Cl₃, Cu₁, Cu₃, Cut, Cu₂, Cv₁, Cv₂, Cv₃, Cvg, Cvg1, Cvg2, Cw₁, Cw₂, Csc, Cy, Cul h rM] : List ℝ), 0 ≤ x := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hCs0 : 0 ≤ Cs := by rw [hCs]; exact List.sum_nonneg hnn
  have hle_Cg₁ : Cg₁ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_self)
  have hle_Cg₂ : Cg₂ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_self))
  have hle_Cj₁ : Cj₁ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))
  have hle_Cj₂ : Cj₂ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))
  have hle_Cq₁ : Cq₁ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))
  have hle_Cq₂ : Cq₂ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))
  have hle_Cq₃ : Cq₃ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))
  have hle_Ci₁ : Ci₁ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))
  have hle_Ci₂ : Ci₂ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))
  have hle_Cr₁ : Cr₁ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))
  have hle_Cr₂ : Cr₂ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))
  have hle_Cr₃ : Cr₃ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))
  have hle_Cl₁ : Cl₁ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))
  have hle_Cl₃ : Cl₃ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))
  have hle_Cu₁ : Cu₁ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))
  have hle_Cu₃ : Cu₃ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))
  have hle_Cut : Cut ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))
  have hle_Cu₂ : Cu₂ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))
  have hle_Cv₁ : Cv₁ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))
  have hle_Cv₂ : Cv₂ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))
  have hle_Cv₃ : Cv₃ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))
  have hle_Cvg : Cvg ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))))
  have hle_Cvg1 : Cvg1 ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))))
  have hle_Cvg2 : Cvg2 ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))))))
  have hle_Cw₁ : Cw₁ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))))))
  have hle_Cw₂ : Cw₂ ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))))))))
  have hle_Csc : Csc ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))))))))
  have hle_Cy : Cy ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self))))))))))))))))))))))))))))
  have hle_Cul : Cul h rM ≤ Cs := by rw [hCs]; exact List.single_le_sum hnn _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self)))))))))))))))))))))))))))))
  have hL0h : 0 ≤ Lr h := (Lr_pos h).le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 1 + 2 * Lr h ^ 3 * Cs := ⟨_, rfl⟩
  obtain ⟨cm, hcmd⟩ : ∃ cm : ℝ, cm = min (min (min (min cg' rd) (min cq' rd')) (min (min cr' cu') (min cv' cv''))) cy' :=
    ⟨_, rfl⟩
  obtain ⟨c₀, hc₀d⟩ : ∃ c₀ : ℝ, c₀ = min (min (min (min c₁ c₂) (min c₃ c₄)) (min (min (min c₅ c₆) (min c₇ c₈))
      (min (min c₉ c₁₀) c₁₁))) cY := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by
    rw [hc₀d]
    exact lt_min (lt_min (lt_min (lt_min hc₁ hc₂) (lt_min hc₃ hc₄)) (lt_min (lt_min (lt_min hc₅ hc₆) (lt_min hc₇ hc₈))
      (lt_min (lt_min hc₉ hc₁₀) hc₁₁))) hcY
  have hc₀le : c₀ ≤ c₁ ∧ c₀ ≤ c₂ ∧ c₀ ≤ c₃ ∧ c₀ ≤ c₄ ∧ c₀ ≤ c₅ ∧ c₀ ≤ c₆ ∧ c₀ ≤ c₇ ∧ c₀ ≤ c₈ ∧ c₀ ≤ c₉ ∧
      c₀ ≤ c₁₀ ∧ c₀ ≤ c₁₁ ∧ c₀ ≤ cY := by
    rw [hc₀d]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [min_le_iff, le_refl, true_or, or_true]
  have hcm : 0 < cm := by
    rw [hcmd]
    exact lt_min (lt_min (lt_min (lt_min hcg' hrd) (lt_min hcq' hrd')) (lt_min (lt_min hcr' hcu') (lt_min hcv' hcv''))) hcy'
  have hcmle : cm ≤ cg' ∧ cm ≤ rd ∧ cm ≤ cq' ∧ cm ≤ rd' ∧ cm ≤ cr' ∧ cm ≤ cu' ∧ cm ≤ cv' ∧ cm ≤ cv'' ∧ cm ≤ cy' := by
    rw [hcmd]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [min_le_iff, le_refl, true_or, or_true]
  have hK1' : 1 ≤ K := by
    rw [hK]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two (pow_nonneg hL0h 3)) hCs0)
  refine ⟨c₀, K, cm, c₃, Ci₁, Ci₂, Cd', ?_⟩
  refine ⟨hc₀, hcm, hc₃, hCi₁, hCi₂, hCd', ?_, hK1', ?_⟩
  · intro S hSh
    rw [hSh]
    have hle := hle_Cul
    have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * Lr h ^ 3 by positivity)
    rw [hK]
    linarith only [this]
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW ccube cE γ β RX h𝔔 hloc κp B δ θ IH I0
    IT ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκ hL2 hRMs hRMT hθ hr hC₁₉ hM6 h66 hmM1 hRMo hRM1o hωL κ₁ hκ₁2 hκp hc₁₂
    a₄ B_H ha₄ hBH hγ hmn g hg
  have hLh : Lr (hS S) = Lr h := by rw [hSh]
  have hCh : Cul (hS S) rM = Cul h rM := by rw [hSh]
  have hCul' : 0 ≤ Cul (hS S) rM := hCh ▸ hCul
  -- the families of domains are small for every lemma
  have hQS : ∀ c', c₀ ≤ c' → ∀ q, (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) q 0 ⊆ QSmall G c' 9 q := fun c' hc' q _ hx =>
    qSmall_mono_c hc' (h𝔔 q hx)
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩ := hc₀le
  -- the conditions on the radius
  have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  have hK1 : 1 ≤ K := by
    have : 0 ≤ 2 * Lr (hS S) ^ 3 * Cs := by positivity
    rw [hK, ← hLh]; linarith only [this]
  have hKC : ∀ C, 0 ≤ C → C ≤ Cs → 1 ≤ 1 + 2 * Lr (hS S) ^ 3 * C ∧ 1 + 2 * Lr (hS S) ^ 3 * C ≤ K :=
    fun C h0 hle => ⟨by have : 0 ≤ 2 * Lr (hS S) ^ 3 * C := by positivity
                        linarith only [this],
      by have := mul_le_mul_of_nonneg_left hle (show 0 ≤ 2 * Lr (hS S) ^ 3 by positivity); rw [hK, ← hLh]; linarith only [this]⟩
  have hCK := (hKC (Cul (hS S) rM) hCul' (by rw [hCh]; exact hle_Cul)).2
  have hc1 : 0 ≤ (walkSeq S n mw hmw hC).toContSeq.c1 (1 / 4) θ := by unfold Summation.ContSeq.c1; positivity
  have hLβ : 0 ≤ 30 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) := by positivity
  have hcrl : 0 < (crlRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H) := crlOf_pos (by linarith only [hK1]) (by positivity) hCul' (a7_pos hrM) (norm_nonneg _) hc₁₂
    hcm (detK_pos hG).le hC₁₉ hc1 hLβ ha₄ hBH
  obtain ⟨hr0, hr1, h2K, h2C, hX, hγc⟩ := rstar_conditions hK1 (by positivity) hCul' (a7_pos hrM) (norm_nonneg _) hc₁₂
    hcm (detK_pos hG).le hC₁₉ hc1 hLβ ha₄ hBH hCK (by linarith only [hκ₁2]) hκp (r := (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁)) rfl hγ
  -- the forms of the conditions
  have hKr0 : 0 ≤ K * (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) := mul_nonneg (by linarith only [hK1]) hr0.le
  have hKx : ∀ C, 0 ≤ C → C ≤ Cs → ∀ x, 0 ≤ x → x ≤ (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) → (1 + 2 * Lr (hS S) ^ 3 * C) * x < a7 (hS S) rM := by
    intro C h0 hle x hx hxr
    have h1 := mul_le_mul (hKC C h0 hle).2 hxr hx (by linarith only [hK1])
    linarith only [h1, h2K, hKr0]
  have hKx2 : ∀ C, 0 ≤ C → C ≤ Cs → ∀ x, 0 ≤ x → x ≤ (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) → 2 * ((1 + 2 * Lr (hS S) ^ 3 * C) * x) < a7 (hS S) rM := by
    intro C h0 hle x hx hxr
    have h1 := mul_le_mul (hKC C h0 hle).2 hxr hx (by linarith only [hK1])
    linarith only [h1, h2K]
  have hcond : ∀ C, 0 ≤ C → C ≤ Cs → ∀ x, 0 ≤ x → x ≤ (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) → _ := fun C h0 hle x hx hxr =>
    hX _ (hKC C h0 hle).1 (hKC C h0 hle).2 x hx hxr
  have hPle : ∀ C, 0 ≤ C → C ≤ Cs → Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * ((1 + 2 * Lr (hS S) ^ 3 * C) * (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) +
      2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * C) * (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁)) ^ 2))) ≤ c₁₂ := by
    intro C h0 hle
    have h1 := (hcond C h0 hle _ hr0.le le_rfl).2.1
    have h2 : 0 ≤ Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * ((1 + 2 * Lr (hS S) ^ 3 * C) * (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) +
        2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * C) * (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁)) ^ 2))) := by
      have := (hKC C h0 hle).1
      positivity
    linarith only [h1, h2]
  have hXc : ∀ C, 0 ≤ C → C ≤ Cs → ∀ c', cm ≤ c' → ∀ x, 0 ≤ x → x ≤ (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) →
      (1 + 2 * Lr (hS S) ^ 3 * C) * x + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * C) * x) ^ 2) < c' :=
    fun C h0 hle c' hc' x hx hxr => (hcond C h0 hle x hx hxr).2.2.1.trans_le hc'
  have hmM : 1 ≤ S.mM := by
    by_contra hcon
    have h0 : S.mM = 0 := by omega
    rw [h0, pow_zero] at h22
    have : 1 ≤ S.L ^ mw := Nat.one_le_pow _ _ S.Lpos
    omega
  have h3L : 3 * S.L ≤ S.L ^ mw := by
    have hLL : 3 ≤ S.L * S.L := le_trans (by norm_num) (Nat.mul_le_mul hL2 hL2)
    have h1 : 3 * S.L ≤ S.L ^ 3 :=
      calc 3 * S.L ≤ S.L * S.L * S.L := Nat.mul_le_mul_right _ hLL
        _ = S.L ^ 3 := by ring
    exact h1.trans hML
  have hγs : C₁₉ * Real.exp (112 * κp) *
      (6 * C₁₉ * Real.exp (16 * κp) * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ)) ≤ 1 / 1024 := by
    have e : 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ = 30 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) / 30 * 5 * γ := by
      ring
    rw [e]; exact hγc
  have hng : ‖(g : ℂ)‖ = g := by rw [Complex.norm_real, Real.norm_of_nonneg hg.le]
  have hball : ∀ A : Form1 N (nn (hS S) S.mT S.k n), ‖(g : ℂ) • A‖ < (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) →
      A ∈ Metric.ball (0 : Form1 N (nn (hS S) S.mT S.k n)) ((rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) / ‖(g : ℂ)‖) := by
    intro A hA
    rw [mem_ball_zero_iff, hng, lt_div_iff₀ hg]
    rw [norm_smul, hng] at hA
    linarith only [hA]
  have hYy : ∀ Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)), ∀ y : Site (nn (hS S) S.mT S.k (n + 1)),
      levelPoint S (n + 1) y ∈ S.Γ (n + 1) → yUnion S n y = Y → ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
      dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S (n + 1) y) < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 →
      z ∈ (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c) :=
    fun Y y _ hyY z hz => yUnion_ball S n mw hmw hC y Y hyY z hz
  have hHol : ∀ (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
      {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))),
      (∀ w, LieCQuad G (v + φ w)) → (∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
      ∀ (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) (w₀ : W), Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSet S n mw hmw hC Y) (Quad.move U (v + φ w₀)) →
      ∀ A₀ : Form1 N (nn (hS S) S.mT S.k n), ‖(g : ℂ) • A₀‖ < (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) →
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n) (Quad.move U (v + φ p.1)) Y p.2) (w₀, A₀) ∧
      AnalyticAt ℂ (fun p : W × Form1 N (nn (hS S) S.mT S.k n) => VJQ S n mw hmw hC hG cset bset rM g (rUnion S n) (Quad.move U (v + φ p.1)) Y p.2) (w₀, A₀) := by
    intro U v W _ _ _ φ hφ hφs cset bset hcO hbO Y w₀ hadm A₀ hA₀
    have hx0 := norm_nonneg ((g : ℂ) • A₀)
    refine ⟨HY S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 hG (hQS _ l1) hloc hPF hκ hmn U v φ hφ hφs cset bset hcO g
      (yUnion S n) Y (hYy Y) w₀ hadm A₀
      (hKx Cg₁ hCg₁ hle_Cg₁ _ hr0.le le_rfl) (hPle Cg₁ hCg₁ hle_Cg₁) hA₀
      (hKx Cg₂ hCg₂ hle_Cg₂ _ hx0 hA₀.le)
      (hXc Cg₂ hCg₂ hle_Cg₂ _ hcmle.1 _ hx0 hA₀.le).le, ?_⟩
    exact (HJY S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (hQS _ l2) U v φ cset bset hcO hbO g (rUnion S n) Y
      _ (fun c _ hcY z hz => rUnion_ballC S n mw hmw hC c Y hcY z hz)
      (fun b _ hbY z hz => rUnion_ballB S n mw hmw hC b Y hbY z hz) w₀ hadm A₀
      (hKx2 Cj₁ hCj₁ hle_Cj₁ _ hx0 hA₀.le) (hcond Cj₁ hCj₁ hle_Cj₁ _ hx0 hA₀.le).2.2.2.1
      (hKx Cj₂ hCj₂ hle_Cj₂ _ hx0 hA₀.le) (hXc Cj₂ hCj₂ hle_Cj₂ _ hcmle.2.1 _ hx0 hA₀.le)).1
  refine ⟨hHol, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (iii) the bounds
    intro U v hv hs cset bset hcO hbO Y hadm
    refine ⟨fun A hA b b' => ?_, fun A hA => ?_, fun hY A => ?_⟩
    · have c3 := hcond Cq₃ hCq₃ hle_Cq₃ _ hr0.le le_rfl
      exact HQ S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 hG (hQS _ l3) hloc hPF hκ hL2 hRMs hRMT hθ hr hC₁₉ hM6
        h66 hmM1 hRMo hRM1o hωL hγs (by linarith only [hκ₁2]) (by linarith only [hκp]) hmn U v hv hs cset bset hcO hbO g
        hg.ne' (yUnion S n) Y (hYy Y) hadm hr0
        (hKx Cq₁ hCq₁ hle_Cq₁ _ hr0.le le_rfl) (hPle Cq₁ hCq₁ hle_Cq₁)
        (hKx Cq₂ hCq₂ hle_Cq₂ _ hr0.le le_rfl)
        (hXc Cq₂ hCq₂ hle_Cq₂ _ hcmle.2.2.1 _ hr0.le le_rfl).le
        (hKx Cq₃ hCq₃ hle_Cq₃ _ hr0.le le_rfl).le (hPle Cq₃ hCq₃ hle_Cq₃) c3.2.2.2.2.1 hg
        (by linarith only [hκ₁2]) hcrl rfl (card_yUnion_le S n) (card_yUnion_filter_le' S n hn hmM hmn Y) A hA b b'
    · have hx0 := norm_nonneg ((g : ℂ) • A)
      exact HJ3 S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (hQS _ l4) U v cset bset hcO hbO g (rUnion S n) Y _
        (fun c _ hcY z hz => rUnion_ballC S n mw hmw hC c Y hcY z hz)
        (fun b _ hbY z hz => rUnion_ballB S n mw hmw hC b Y hbY z hz) hadm A
        (hKx2 Ci₁ hCi₁ hle_Ci₁ _ hx0 hA.le) (hcond Ci₁ hCi₁ hle_Ci₁ _ hx0 hA.le).2.2.2.1
        (hKx Ci₂ hCi₂ hle_Ci₂ _ hx0 hA.le) (hXc Ci₂ hCi₂ hle_Ci₂ _ hcmle.2.2.2.1 _ hx0 hA.le)
        (hA.le.trans hr1) (card_rUnion_filter_le' S n hn hmn cset bset Y)
    · unfold VJQ
      exact VJ_eq_zero_of_card _ _ _ Y A (fun r _ => card_rUnion_le S n r) hY
  · -- (iii) the quadratic form
    intro U v hv hs cset bset hcO hbO Y hadm
    have c3 := hcond Cr₃ hCr₃ hle_Cr₃ _ hr0.le le_rfl
    have H := HQ3 S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 hG (hQS _ l5) hloc hPF hκ hL2 hRMs hRMT hθ hr hC₁₉ hM6
      h66 hmM1 hRMo hRM1o hωL hγs (by linarith only [hκ₁2]) (by linarith only [hκp]) hmn U v hv hs cset bset hcO hbO g
      hg.ne' (yUnion S n) Y (hYy Y) hadm hr0
      (hKx Cr₁ hCr₁ hle_Cr₁ _ hr0.le le_rfl) (hPle Cr₁ hCr₁ hle_Cr₁)
      (hKx Cr₂ hCr₂ hle_Cr₂ _ hr0.le le_rfl)
      (hXc Cr₂ hCr₂ hle_Cr₂ _ hcmle.2.2.2.2.1 _ hr0.le le_rfl).le
      (hKx Cr₃ hCr₃ hle_Cr₃ _ hr0.le le_rfl).le (hPle Cr₃ hCr₃ hle_Cr₃) c3.2.2.2.2.1
    exact ⟨H.1, H.2.1, H.2.2.1⟩
  · -- (ii) the locality
    intro U₁ U₂ v₁ v₂ hv₁ hv₂ hs₁ hs₂ cset bset hcO hbO Y hadm₁ hadm₂ hEq A₁ A₂ hA₁ hA₂ hA
    refine ⟨HL S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 hM6 hG (hQS _ l6) hloc hPF hκ hmn U₁ U₂ v₁ v₂ hv₁ hv₂ hs₁
      hs₂ cset bset hcO g (yUnion S n) Y (hYy Y) hadm₁ hadm₂ hEq A₁ A₂
      (hKx Cl₁ hCl₁ hle_Cl₁ _ hr0.le le_rfl) (hPle Cl₁ hCl₁ hle_Cl₁)
      (hKx Cl₃ hCl₃ hle_Cl₃ _ hr0.le le_rfl) (hPle Cl₃ hCl₃ hle_Cl₃) hA₁ hA₂ hA, ?_⟩
    exact VJQ_local mw hmw hC hn hlev hD h3L hR8 h22 hG cset bset hcO hbO rM g (rUnion S n) Y
      (fun c _ hcY z hz => rUnion_ballC S n mw hmw hC c Y hcY z hz)
      (fun b _ hbY z hz => rUnion_ballB S n mw hmw hC b Y hbY z hz) _ _
      (fun κ x hx hx' => (hEq.2.1 κ x hx hx').1) A₁ A₂ hA
  · -- (ii) the support
    intro U v hv hs cset bset hcO hbO Y hadm A hA hb
    refine ⟨HSu S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 hM6 hG (hQS _ l7) hloc hPF hκ hmn U v hv hs cset bset hcO g
      (yUnion S n) Y (hYy Y) hadm A hr0
      (hKx Cu₁ hCu₁ hle_Cu₁ _ hr0.le le_rfl) (hPle Cu₁ hCu₁ hle_Cu₁)
      (hKx Cu₃ hCu₃ hle_Cu₃ _ hr0.le le_rfl) (hPle Cu₃ hCu₃ hle_Cu₃)
      (hKx Cut hCut hle_Cut _ hr0.le le_rfl) (hPle Cut hCut hle_Cut)
      (hKx Cu₂ hCu₂ hle_Cu₂ _ hr0.le le_rfl)
      (hXc Cu₂ hCu₂ hle_Cu₂ _ hcmle.2.2.2.2.2.1 _ hr0.le le_rfl).le hA hb, ?_⟩
    exact HJSu S hSh hn mw hmw hC hD hlev hR2 hRM hML h3L hR8 h22 (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (hQS _ l8) U v cset bset hcO hbO g (rUnion S n) Y
      (fun c _ hcY z hz => rUnion_ballC S n mw hmw hC c Y hcY z hz)
      (fun b _ hbY z hz => rUnion_ballB S n mw hmw hC b Y hbY z hz) hadm A hb
  · -- (ii) the invariance
    intro U v hv hs cset bset hcO hbO Y hadm u hu hadmu A hAm hA
    have hx0 := norm_nonneg ((g : ℂ) • A)
    have c3 := hcond Cv₃ hCv₃ hle_Cv₃ _ hr0.le le_rfl
    refine ⟨HG S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 hG (hQS _ l9) hloc hPF hκ hL2 hRMs hRMT hθ hr hC₁₉ hM6 h66
      hmM1 hRMo hRM1o hωL hγs (by linarith only [hκ₁2]) (by linarith only [hκp]) hmn U v hv hs cset bset hcO hbO g
      hg.ne' (yUnion S n) Y (hYy Y) hadm u hu hadmu hr0
      (hKx Cv₁ hCv₁ hle_Cv₁ _ hr0.le le_rfl) (hPle Cv₁ hCv₁ hle_Cv₁)
      (hKx Cv₂ hCv₂ hle_Cv₂ _ hr0.le le_rfl)
      (hXc Cv₂ hCv₂ hle_Cv₂ _ hcmle.2.2.2.2.2.2.1 _ hr0.le le_rfl).le
      (hKx Cv₃ hCv₃ hle_Cv₃ _ hr0.le le_rfl).le c3.2.1
      (hKx Cvg hCvg hle_Cvg _ hr0.le le_rfl).le
      (hKx Cvg1 hCvg1 hle_Cvg1 _ hr0.le le_rfl)
      (hKx Cvg2 hCvg2 hle_Cvg2 _ hr0.le le_rfl).le
      (hXc Cvg1 hCvg1 hle_Cvg1 _ hcmle.2.2.2.2.2.2.2.1 _ hr0.le le_rfl).le A (hball A hA) hAm, ?_⟩
    exact HJG S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (hQS _ l10) U v u hu cset bset hcO hbO g (rUnion S n) Y
      _ (fun c _ hcY z hz => rUnion_ballC S n mw hmw hC c Y hcY z hz)
      (fun b _ hbY z hz => rUnion_ballB S n mw hmw hC b Y hbY z hz) hadm hadmu A hAm
      (hKx Cw₁ hCw₁ hle_Cw₁ _ hx0 hA.le) (hKx Cw₂ hCw₂ hle_Cw₂ _ hx0 hA.le).le
  · -- (iv) the scaling
    intro U v hv hs cset bset hcO Y hadm A
    exact ⟨HSc S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 hG (hQS _ l11) hloc hPF hκ hmn U v hv hs cset bset hcO g
      hg.ne' (yUnion S n) Y (hYy Y) hadm hr0 (hKx Csc hCsc hle_Csc _ hr0.le le_rfl)
      (hPle Csc hCsc hle_Csc) A, VJQ_scaling S n mw hmw hC hG cset bset rM g (rUnion S n) _ Y A⟩
  · -- (i) the identity at the background
    intro md hmwS σ U α₀ C₆ d _ hnk hh hmT hW hcritA hgood r₀ hr₀ hreal hLoc U' v hUe hv hskew hadm hexpH hHid Inv hexp0
      hH0id hexpT hTid hJ hsrc hcrit ha₃ ha₅ hγ0 F hF hMono hVref hσc hσb hσreal rL hLog hrMG hFA hPot
    have h0 : ∀ w : ℂ, LieCQuad G (v + (0 : ℂ →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))) w) := fun w => by simpa using hv
    have h0s : ∀ (w : ℂ) μ ν x, (v + (0 : ℂ →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))) w).2.1 μ ν x = -(v + (0 : ℂ →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))) w).2.1 ν μ x :=
      fun w => by simpa using hskew
    have ha8 : (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * (rStarRL K cm hG rM S n mw hmw hC c₁₂ C₁₉ θ β a₄ B_H κ₁) ≤ a7 (hS S) rM := by
      have e : (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) = 2 + 2 * (2 * Lr (hS S) ^ 3) * Cul (hS S) rM := by ring
      rw [e]; exact h2C
    have hCulC : Cul (hS S) rM ≤ Cs := by rw [hCh]; exact hle_Cul
    refine remainder_local_i_ball S n mw hmw hC hmwS hG σ U d hM6 hnk hh hmT hn hrM hW hcritA hgood g hr₀ hreal hD hPF
      hLoc hc₁₂ (by linarith only [hκ₁2]) (by linarith only [hκp]) hmn hlev U' v hUe hv hskew hadm hexpH hHid Inv hexp0 hH0id
      hexpT hTid hJ hsrc hcrit ha₃ ha₄ ha₅ hγ0 F hF (yUnion S n) (fun y _ => yUnion_sub S n hmn y) (rUnion S n)
      (fun q _ => rUnion_sub S n hmn q) hMono hVref hg hr0 hGc hσreal hLog hrMG ha8 hFA hPot hBH
      (hcond (Cul (hS S) rM) hCul' hCulC _ hr0.le le_rfl).2.2.2.2.2 ?_ ?_
    · intro A₀ hA₀ hA₀r y hyΓ
      have hx0 := norm_nonneg ((g : ℂ) • A₀)
      have H := (HGY S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (RW' := RW) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (hQS _ l12) U' v
        (0 : ℂ →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))) σ.cset σ.bset hσc y hyΓ (RW := RW) Set.univ (fun _ _ => Set.mem_univ _) 0
        (by simpa using hadm) g A₀ (hKx Cy hCy hle_Cy _ hx0 hA₀r.le)
        (hXc Cy hCy hle_Cy _ hcmle.2.2.2.2.2.2.2.2 _ hx0 hA₀r.le).le).1
      have H2 := analyticAt_zero_slice _ A₀ H
      simp only [ContinuousLinearMap.zero_apply, add_zero] at H2
      rw [hVref]
      exact H2
    · intro A₀ hA₀ hA₀r Y _
      have H := hHol U' v (0 : ℂ →L[ℂ] (Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))) h0 h0s σ.cset σ.bset hσc hσb Y 0
        (by simpa using hadm.mono (Set.subset_univ _)) A₀ hA₀r
      have H1 := analyticAt_zero_slice _ A₀ H.1
      have H2 := analyticAt_zero_slice _ A₀ H.2
      simp only [ContinuousLinearMap.zero_apply, add_zero] at H1 H2
      exact ⟨H1, H2⟩

end WalkFamilies
end CoreLean
