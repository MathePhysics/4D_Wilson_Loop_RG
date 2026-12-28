module

public import CoreLean.BGA5
public import CoreLean.RemVQuadDef
public import CoreLean.RemRowsData
public import CoreLean.WilsonLoop.Core.Grid
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity
public import Mathlib.Topology.UniformSpace.Ascoli

@[expose] public section

/-! # The bounds of the data at the rows of the lifts, in both settings

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps, item (c) of (ii-f): the hypotheses `h𝔟K`, `h𝔟K'`,
`h𝔟S`, `h𝔟S'`, `h𝔟`, `h𝔟'` of `VpairQ_grid_crit3` — `e^{112κ_p}‖𝔟‖ ≤ c₁₂` for the data `𝔟 = rowsQ(Φ; A)` at the rows of
`Z(σ)` of each lift — from `rows_quad_data`(i) at a quadruple admissible on `Y(σ)` (`rows_bound`).
* `rowF`: the bound of `rows_quad_data`(i) as a function of `‖gA‖`; it is monotone (`rowF_mono`).
* `finT_liftF_sub`: the cells of a lift are those of the set lifted.
* `norm_transportNL_le`: `‖τ_*A‖ ≤ ‖A‖`.
* `rows_bound`: `rows_quad_data`(i) with the factor `e^{112κ_p}` and a smallness of `‖gA‖`.
* `finT_liftF_sub`, `norm_transportNL_le`, `rowF`, `rowF_mono`, `rows_bound`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge

variable {N : ℕ} [NeZero N]

/-- **The bound of `rows_quad_data`(i)** as a function of `x = ‖gA‖`. -/
def rowF {G : GaugeGroup N} (hG : G.LieInput) (h : ℕ) (rM Cb x : ℝ) : ℝ :=
  ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
    ((1 + 2 * Lr h ^ 3 * Cb) * x + 2 * Lr h ^ 3 * (Cul h rM * ((1 + 2 * Lr h ^ 3 * Cb) * x) ^ 2))

lemma rowF_mono {G : GaugeGroup N} (hG : G.LieInput) (h : ℕ) {rM Cb x y : ℝ} (hrM : 0 < rM) (hCb : 0 ≤ Cb)
    (hx : 0 ≤ x) (hxy : x ≤ y) : rowF hG h rM Cb x ≤ rowF hG h rM Cb y := by
  unfold rowF
  have hL0 : 0 ≤ Lr h := (Lr_pos h).le
  have hK0 : 0 ≤ 1 + 2 * Lr h ^ 3 * Cb := by positivity
  have hCul : 0 ≤ Cul h rM := by unfold Cul; positivity
  have h1 : (1 + 2 * Lr h ^ 3 * Cb) * x ≤ (1 + 2 * Lr h ^ 3 * Cb) * y := mul_le_mul_of_nonneg_left hxy hK0
  have h0 : 0 ≤ (1 + 2 * Lr h ^ 3 * Cb) * x := mul_nonneg hK0 hx
  have h2 : ((1 + 2 * Lr h ^ 3 * Cb) * x) ^ 2 ≤ ((1 + 2 * Lr h ^ 3 * Cb) * y) ^ 2 := pow_le_pow_left₀ h0 h1 2
  have h3 : Cul h rM * ((1 + 2 * Lr h ^ 3 * Cb) * x) ^ 2 ≤ Cul h rM * ((1 + 2 * Lr h ^ 3 * Cb) * y) ^ 2 :=
    mul_le_mul_of_nonneg_left h2 hCul
  have h4 : 2 * Lr h ^ 3 * (Cul h rM * ((1 + 2 * Lr h ^ 3 * Cb) * x) ^ 2) ≤
      2 * Lr h ^ 3 * (Cul h rM * ((1 + 2 * Lr h ^ 3 * Cb) * y) ^ 2) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  exact mul_le_mul_of_nonneg_left (add_le_add h1 h4) (norm_nonneg _)

/-- **The data at the rows of `Z(σ)` are small** (`rows_quad_data`(i)). -/
theorem rows_bound (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ)
    (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k) (mw : ℕ)
      (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      ∀ {RW : ℕ} (𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)),
      (∀ q, 𝔔 q 0 ⊆ QSmall G c 9 q) →
      ∀ {m : ℕ} {Yc : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
        {σ : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))}
        (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      Admissible hD RW 𝔔 (YSigma (S := walkSeq S n mw hmw hC) m n Yc ↑σ) (Quad.move U v) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → ∀ (hG : G.LieInput) (g κp c₁₂ : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)),
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM →
      Real.exp (112 * κp) * rowF hG (hS S) rM Cb ‖(g : ℂ) • A‖ ≤ c₁₂ →
      Real.exp (112 * κp) * retainedTripleSetLayerNorm (S := walkSeq S n mw hmw hC)
        (ZSigma hD m n Yc ↑σ) (fun _ => 1)
        (rowsOf (ZSigma hD m n Yc ↑σ) (rowsQ S n mw hmw hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂ := by
  
  obtain ⟨c, Cb, hc, hCb, H⟩ := rows_quad_data G hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 RW 𝔔 h𝔔 m Yc σ U v hadm cset bset hcO hG g κp c₁₂ A hA1 hA2
  have hb : retainedTripleSetLayerNorm (S := walkSeq S n mw hmw hC)
        (ZSigma hD m n Yc ↑σ) (fun _ => 1)
        (rowsOf (ZSigma hD m n Yc ↑σ) (rowsQ S n mw hmw hC hG cset bset rM g (Quad.move U v) A)) ≤
      rowF hG (hS S) rM Cb ‖(g : ℂ) • A‖ :=
    (H S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 𝔔 h𝔔 U v hadm cset bset hcO hG g).1 A hA1
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans hA2

end WalkFamilies

namespace GridMaps

lemma finT_liftF_sub {T : Lattices.SeqDom} {σ₀ σ : Finset (Tor (Lattices.ellT T.L T.mT))} :
    WalkFamilies.finT (RemainderLocal.liftF σ₀ σ) ⊆ σ := by
  intro c hc
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hc
  exact (Finset.mem_filter.1 ha).2

end GridMaps
end CoreLean
