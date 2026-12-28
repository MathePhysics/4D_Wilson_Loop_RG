module

public import CoreLean.RemRowsSupport
public import Mathlib.MeasureTheory.Measure.Tilted

@[expose] public section

/-! # The increment of the field with parameters on the blocks

The proof of `lem:remainder-local`, "The parameters": "Summing the exponential estimate of that proposition over the
constraint bonds in layer `n` … gives `Ce^{112κ₁}r_*L^{-16(n-j-2)_+}` for the increment." For the data `𝔟 = PΛB'(gA)`
of a quadruple admissible on `Y(σ')` and parameters in the polydisc, `prop:parameter-field`(v) with `𝔟' = 0` bounds the
block norm of `ℋ_n(s; 𝔟) − ℋ_n(s; 0)` at `y` by `C₁₉e^{112κ₁}Σ_ce^{-θ/2·d(c₋, y)}a_c‖𝔟(c)‖`; the rows carrying `𝔟` are
rows of `𝖻(𝒪)` of scale `n` with initial centres of scale `n` (`rowsQ_support`), so the sum is at most
`4c₁(¼, θ)‖𝔟‖_{∞,(-1)}e^{-θ/4·RM(n − j(y) − 1)_+}` (`rows_decay_le`; `cube_delta_bound`).
* `cube_delta_bound`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Quad

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The block norms of `ℋ_n(s; 𝔟) − ℋ_n(s; 0)`** for the data `𝔟 = PΛB'(gA)`: `prop:parameter-field`(v) with
`𝔟' = 0` and the decay of the sum over the rows of `𝖻(𝒪)` (`rows_decay_le`, `rowsQ_support`). -/
theorem cube_delta_bound {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {ωT : IT → RWalk hD RW}
    {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hG : G.LieInput) (hn : n < S.k) (hL2 : 2 ≤ S.L) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 4) θ ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)) (hC₁₉ : 0 ≤ C₁₉)
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)) (σ' : Finset (stepSigma0 S n mw hmw' hC hmn k))
    (hσ' : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (stepYc S n mw hmw' hC k))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n)
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (hv : LieCQuad G v) (hs : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (stepYc S n mw hmw' hC k) (finT σ' : Set (Tor (ellT (TT).L (TT).mT))))
      (Quad.move U v))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (h𝔟 : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (t : ↥(finT σ') → ℂ) (ht : ∀ c, ‖t c‖ < Real.exp κp) (y : Bp (TT)) :
    yNorm (Quad.move U v).U β
        ((paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (finT σ') t) (Quad.move U v)
          (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))).val -
        (paramField hG S.mM n (stepYc S n mw hmw' hC k) (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅
          (extendParam (finT σ') t) (Quad.move U v) 0).val) y ≤
      C₁₉ * Real.exp (112 * κp) * (4 * (TT).toContSeq.c1 (1 / 4) θ *
        retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ')) (fun _ => 1)
          (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ'))
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) *
        Real.exp (-(θ / 4 * ((((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) *
          ((n - (TT).toDomSeq.sc y.1 - 1 : ℕ) : ℝ))))) := by
  set Z := ZSigma hD S.mM n (stepYc S n mw hmw' hC k) (finT σ') with hZd
  set 𝔟 := rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) with h𝔟d
  have hc₁₂ : 0 ≤ c₁₂ := by
    have h2 := retainedTripleSetLayerNorm_nonneg (S := TT) Z (fun _ => 1) (fun _ => zero_le_one) 𝔟
    exact (mul_nonneg (Real.exp_pos _).le h2).trans h𝔟
  have h0s : Real.exp (112 * κp) * retainedTripleSetLayerNorm Z (fun _ => 1) (0 : retainedTripleSetRows (S := TT) Z → Mat) ≤
      c₁₂ := by
    have h : retainedTripleSetLayerNorm Z (fun _ => 1) (0 : retainedTripleSetRows (S := TT) Z → Mat) ≤ 0 :=
      (retainedTripleSetLayerNorm_le (S := TT) _ _ _ le_rfl).2 fun c => by simp
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (112 * κp)).le
    linarith only [h', hc₁₂]
  obtain ⟨-, -, -, -, hdec, -⟩ := hPF (stepYc S n mw hmw' hC k) (finT σ') hσ' U t v hv hs hadm ht
  have H := hdec 𝔟 0 (fun c => rowsProj_mem hG _ _) (fun _ => (G.lieCSubmodule hG).zero_mem) h𝔟 h0s y
  refine H.trans ?_
  have hsum : ∑ c ∈ Finset.univ.filter (fun c => 𝔟 c ≠ (0 : retainedTripleSetRows (S := TT) Z → Mat) c),
      Real.exp (-(θ / 2 * dB (TT) (layerInitialCenter c.val) y)) * c.val.ac *
        ‖𝔟 c - (0 : retainedTripleSetRows (S := TT) Z → Mat) c‖ =
      ∑ c ∈ Finset.univ.filter (fun c => 𝔟 c ≠ 0),
        Real.exp (-(θ / 2 * dB (TT) (layerInitialCenter c.val) y)) * c.val.ac * ‖𝔟 c‖ := by
    simp only [Pi.zero_apply, sub_zero]
  rw [hsum]
  have hdecay := rows_decay_le (S := TT) hL2 hRMT hθ hr Z 𝔟 n
    (fun c hc => rowsQ_support S n mw hmw' hC hn hRM hRMT hG cset bset hcO hbO rM g (Quad.move U v) A c hc) y
  exact mul_le_mul_of_nonneg_left hdecay (mul_nonneg hC₁₉ (Real.exp_pos _).le)

end Quad

end RetainedUnit
end CoreLean
