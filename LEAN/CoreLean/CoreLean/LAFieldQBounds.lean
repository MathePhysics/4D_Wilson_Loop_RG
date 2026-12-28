module

public import CoreLean.LieLeaves
public import CoreLean.LAField
public import CoreLean.LAFieldUniform
public import CoreLean.LAFieldConfig

@[expose] public section

/-! # The field of a lift: values in `𝔤^c` and the bounds `eq:cube-field`

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "Let
`𝓗 ≔ 𝓗°(q; s; a)` at the quadruple of the pair, with the centre `□̂₀`. [...] by Lemma `lem:step-field`(ii), with
`i = l − 1` and `S = □^{∼4}`, the field `𝓗` satisfies `eq:cube-field`". `fieldQ_fieldBounds`: the field `fieldQ` of a lift
`σ'` at parameters `‖s‖ < e^{κ₁}` has its values in `𝔤^c`, and on a set `X` whose sites lie in blocks of scales at
least `i`, along whose short paths the transports of the configuration are bounded by `2`, it satisfies the bounds
`eq:cube-field` at a number `η ⩾ 20C₁₉c₁e^{112κ₁}B_b` (`fieldBounds_uniform`), read at any configuration which agrees with
the configuration of the quadruple on the bonds of `X` (`FieldBounds.congr_config`). This is the inner step of
`consGood_of_fieldBounds`, for one lift and at a quadruple admissible on its set `Y(σ)` only.
* `fieldQ_fieldBounds`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The field of a lift: values in `𝔤^c` and the bounds `eq:cube-field`** (see the module documentation). -/
theorem fieldQ_fieldBounds {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C))
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (Quad.move U v))
    (h𝔟s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hlayer : ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hBb : ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c‖ ≤ Bb)
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β)
    {X : Set (Tor (ellT (TT).L (TT).mT))} {i : ℕ}
    (hN : 4 * (TT).L ^ i < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ i + 2) < SequenceAverages.N0 (TT))
    (hj : ∀ x ∈ RetainedSmallField.fineSet (TT) X,
      i ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
    (hAd : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) X ∧ b.plus ∈ RetainedSmallField.fineSet (TT) X) →
      γ'.length ≤ (TT).L ^ i → ∀ Z : Mat, ‖Ad ((Quad.move U v).U.hol γ') Z‖ ≤ 2 * ‖Z‖)
    {η : ℝ} (hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η)
    {Ub : Config N (SequenceAverages.N0 (TT))}
    (hUb : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet (TT) X) μ → (Quad.move U v).U μ x = Ub μ x)
    (s : centreSigma0 S n mw hmw' hC hmn C → ℂ) (hs : ∀ c, ‖s c‖ < Real.exp κ₁) :
    (∀ μ x, fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U v) A s μ x ∈
      G.lieC) ∧
    RetainedSmallField.FieldBounds (TT) X i Ub β η
      (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U v) A s) := by
  have hσ : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) := by
    rw [← centreSigma0_coe S n mw hmw' hC hmn C]
    exact_mod_cast finT_sub σ'
  have hval : ∀ (Ω : Set (Tor (ellT (TT).L (TT).mT))) (w : retainedTripleFineSpace hG Ω) μ x,
      (w : Form1 N (SequenceAverages.N0 (TT))) μ x ∈ G.lieC := fun Ω w μ x => by
    obtain ⟨y, hy⟩ := w.2
    rw [← hy]; exact piF1_val_mem hG _ y μ x
  have hFB := fieldBounds_uniform hG hPF hC₁₉ hL hθ hr (finT σ') hσ U (restrLift σ' s) v hv hskew hadm
    (fun c => hs _) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
      (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) (fun c => rowsProj_mem hG _ _) h𝔟s hlayer hBb0 hBb
    hc1 hL9 hβ hN hj hAd
  refine ⟨fun μ x => ?_, ?_⟩
  · unfold fieldQ
    exact (GaugeGroup.mem_lieCSubmodule hG).1 (sub_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x))
      ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x)))
  · exact (⟨hFB.sup.trans hη, hFB.grad.trans hη, hFB.holder.trans hη⟩ :
      RetainedSmallField.FieldBounds (TT) X i (Quad.move U v).U β η _).congr_config hN4 hUb

end RetainedUnit
end CoreLean
