module

public import CoreLean.LP4Gb
public import CoreLean.NearTheta
public import CoreLean.CovGaugeCharts
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # `lem:cube-terms`: the gauge of the cube has its values in `G^c`

The fields of `lem:cube-terms` are `Ad_Θ` of forms with values in `𝔤^c`; they have their values in `𝔤^c` because
`Θ = wT_𝐔` has its values in `G^c` (BALABAN_CORE.tex `959793639893`, `def:covariant-gauge`, with `w` of
`prop:cube-gauge` and the transports `T_𝐔` of a representative).

* `cube_transport_Gc`: the transports `T_𝐔(x) = W(y, x)` of a representative lie in `G^c` (`supported_W_Gc`, with the
  representation `𝐔 = e^{ia₀A'}U` on the bonds of `T_□` of `cube_move_setup`, as in `cube_transport_gauge`).
* `cubeMkPair_of_rep`: a representative `q` is `cubeMkPair A' U q.2`.
* `cube_theta_Gc`: for the gauge of a cube chart (`g.w = c.w`, `CubeGaugeChartStatement`), `Θ(x) ∈ G^c`
  (`cube_w_mem_complexified`, with the bounds of `B''(q)` of `cube_h_rep`).
* `cube_transport_Gc`, `cubeMkPair_of_rep`, `cube_theta_Gc`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **The transports of a representative lie in `G^c`.** -/
theorem cube_transport_Gc (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' → ∀ x,
      blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (pairConfig S q) x ∈
        G.complexified := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨cW, hcW, hWG⟩ := supported_W_Gc G hG hGc hComplex (hS R₀) hh
  obtain ⟨c₀, hc₀, hSet⟩ := cube_move_setup G hG R₀ P₀ hP₀ hcW
  refine ⟨c₀, hc₀, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k α₀ α₁ hα₀ hα₁ hsm q U A' hq x
  obtain ⟨hcol, hRM, hTh, hmT, hUG, ρ, hρ0, h1, hLρ, -, hPl, hAT, hpair⟩ :=
    hSet c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm q U A' hq
  have hW := hWG (cubeT S Q n hn k) hTh hmT _ hcol hRM _ hUG (formT S Q n hn k A')
    (formT_mem Q n hn k hq.form_mem) α₀ ρ hα₀ hρ0 h1 hLρ hPl hAT x
  rw [← hpair, cube_transport_restrict Q n hn k (pairConfig S q) x] at hW
  exact hW

/-- **A representative is `cubeMkPair A' U q.2`.** -/
theorem cubeMkPair_of_rep {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {Q : PairSetting hG S} {n : ℕ}
    {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)} {α₀ α₁ : ℝ} {q : PairOn (N := N) S (cube0 S n k)}
    {U : SupportedConfig S (fineSet S (cube0 S n k)) N} {A' : XBonds S (cube0 S n k) → Mat}
    (hq : CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A') : q = cubeMkPair n k A' U q.2 := by
  refine Prod.ext (funext fun b => ?_) rfl
  exact hq.rep b

open Classical in
/-- **`Θ(x) ∈ G^c`** for the gauge of a cube chart (see the module documentation). -/
theorem cube_theta_Gc (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ {xb : Site (SequenceAverages.N0 S)} (g : CubeGauge Q n hn k α₀ α₁ xb),
      (∀ q U A', g.w q U A' = c.w q U) →
    ∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' → ∀ x,
      cubeTheta g q U A' x ∈ G.complexified := by
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨c₁, hc₁, hT⟩ := cube_transport_Gc G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₂, CB, hc₂, hCB, hRep⟩ := cube_h_rep G hG hGc hN R₀ P₀ hP₀
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM h10 n hn k c α₀ α₁ hα₀ hα₁ hsm xb g hgw q U A' hq x
  obtain ⟨-, -, hBl, -, -, hBs, -⟩ := hRep c₁₁ hc₁₁ (hc₁₁₀.trans (min_le_right _ _)) S Q hSL hSame hϱ hM h10 n hn k c
    hα₀ hα₁ hsm q U A' hq
  have hTx := hT c₁₁ hc₁₁ (hc₁₁₀.trans (min_le_left _ _)) S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm q U A' hq x
  have hq' := cubeMkPair_of_rep hq
  have hw : c.w q U x ∈ G.complexified := by
    rw [hq'] at hBs hBl ⊢
    exact cube_w_mem_complexified hG hComplex c hq.real_mem q.2 hq.form_mem hBs hBl x
  show g.w q U A' x * _ ∈ G.complexified
  rw [hgw]
  exact G.complexified.mul_mem hw hTx

end RetainedSmallField
end CoreLean

end
