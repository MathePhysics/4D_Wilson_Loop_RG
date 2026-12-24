module

public import CoreLean.RemChartW
public import CoreLean.UnitFormHolo

@[expose] public section

/-! # The coordinates of the fluctuation at the configuration of a quadruple

`lem:remainder-local`(ii): `B = gCA` and `B' = B − hD̃(B)` are formed with the maps of `def:unit-average` at
`V^{(n)} = Mⁿ(𝐔)` of the configuration `𝐔` of the quadruple, and they are holomorphic in the quadruple
(`lem:unit-maps`, `lem:unit-local-field`). For a holomorphic family `P(p)` of configurations of `T^{(0)}` which at `p₀`, at every
bond `c ∈ c'`, is `e^{iB}U₀` with `SmallWith` at the scale `n` on a set `Q_c` containing the box `⋃_{z ∈ Δ'_c}Bⁿ(z)`, the maps `Q̃`, `(Lq_c)⁻¹`, `D̃` at `Mⁿ(P(p))` are holomorphic in `p` (`moved_bond_analytic_small`), and so is
`p ↦ B'_{Mⁿ(P(p))}(B̃(p))` (`BprimeW_analyticAt_family`).
* `BprimeW_moved_analyticAt`. -/

open Matrix Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialReference

variable {N : ℕ}

/-- **`B'` at `Mⁿ` of a moving configuration is holomorphic**, where at every bond `c ∈ c'` the configuration at `p₀`
is `e^{iB}U₀` and `SmallWith` (`α + α₁ < c`) on a set `Q_c` containing the box of `c`. -/
theorem BprimeW_moved_analyticAt [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (hh : 1 ≤ h) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {n : ℕ}, n ≤ S.k →
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (P : E → Config N (SequenceAverages.N0 S)) (p₀ : E),
      (∀ μ z, AnalyticAt ℂ (fun p => ((P p μ z : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) p₀) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c' ∈ cset, ∃ (Q : Set (Site (SequenceAverages.N0 S))) (U0 : Config N (SequenceAverages.N0 S))
        (B : Form1 N (SequenceAverages.N0 S)) (α α₁ : ℝ), 0 ≤ α ∧ 0 ≤ α₁ ∧ α + α₁ < c ∧
        SmallWith G S n Q U0 B α α₁ ∧
        (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → P p₀ μ x = AverageHolo.moveC U0 B μ x) ∧
        (⋃ z ∈ DeltaP (cm (hS S) S.mT S.k n c') (hS S), blockN S n z) ⊆ Q) →
      ∀ (Bf : E → Form1 N (nn (hS S) S.mT S.k n)), AnalyticAt ℂ Bf p₀ →
      (∀ c' ∈ cset, normC (cm (hS S) S.mT S.k n c') (hS S) c'.1
        (CmapW cset bset (Vq (hS S) S.mT S.k (P p₀) n) (Bf p₀)) < a7 (hS S) rM) →
      AnalyticAt ℂ (fun p => BprimeW cset bset rM (Vq (hS S) S.mT S.k (P p) n) (Bf p)) p₀ := by
  obtain ⟨c, hc, hMB⟩ := moved_bond_analytic_small G hGc hN h hh rM hrM
  refine ⟨c, hc, fun S hSh hlev n hn E _ _ P p₀ hP cset bset hloc Bf hBf hC => ?_⟩
  refine BprimeW_analyticAt_family cset bset rM (fun p => Vq (hS S) S.mT S.k (P p) n) Bf p₀ hBf
    (fun c' hc' B' hB' => ?_) (fun c' hc' => ?_) (fun c' hc' B' hB' hBa => ?_) hC
  · obtain ⟨Q, U0, B, α, α₁, hα, hα₁, hαc, hSW, hPQ, hbox⟩ := hloc c' hc'
    exact (hMB S hSh hlev hn hα hα₁ hαc hSW P p₀ hP hPQ (cm (hS S) S.mT S.k n c') c'.1 hbox).1 B' hB'
  · obtain ⟨Q, U0, B, α, α₁, hα, hα₁, hαc, hSW, hPQ, hbox⟩ := hloc c' hc'
    exact (hMB S hSh hlev hn hα hα₁ hαc hSW P p₀ hP hPQ (cm (hS S) S.mT S.k n c') c'.1 hbox).2.1
  · obtain ⟨Q, U0, B, α, α₁, hα, hα₁, hαc, hSW, hPQ, hbox⟩ := hloc c' hc'
    exact (hMB S hSh hlev hn hα hα₁ hαc hSW P p₀ hP hPQ (cm (hS S) S.mT S.k n c') c'.1 hbox).2.2.2.2 B' hB' hBa

end RetainedUnit
end CoreLean
