module

public import CoreLean.LAFourthRep
public import CoreLean.LACritDefs

@[expose] public section

/-! # The fourth term of the potential at the charts of two real parts

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair". `VpairQ_fourth_charts` is
`VpairQ_fourth_rep` at the quadruples `(𝐔^Y, 0, 0, p)` of two critical pairs, `p = critP`, and the transported functions
`A^T = transA`, in the form in which `lem:layer-pair`(v) and `lem:domain-pair-admissible` give the relations of the two
charts: `𝐔'^Y = (𝐔^Y)^v` on the bonds of `Y`, the currents covariant at its interior bonds (so `p' = Ad_vp`,
`critP_cov`), `T' = vT` (so `A^{T'} = Ad_vA^T`, `transA_cov`), `v = e^{iμ}` with `μ ∈ 𝔤^c`, `‖μ‖ ⩽ 1/8`, and both quadruples
admissible on `Y_m`.
* `VpairQ_fourth_charts`. -/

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

/-- **The fourth term of the potential at the critical pairs of two real parts, at the charts** (see the module
documentation). -/
theorem VpairQ_fourth_charts {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (h3L : 3 * S.L ≤ S.L ^ mw)
    (hR8 : 8 ≤ S.R) (hcO : ∀ c ∈ cset, c ∈ cO S n)
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ} (hκ : 0 < κ₁) (hc₁₂ : 0 ≤ c₁₂)
    (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT
      KT c₁₂ C₁₉ a₃ a₅)
    (Yset : Set (Tor (ellT (TT).L (TT).mT))) (Ym : Set (Site (SequenceAverages.N0 (TT))))
    (hYm : ∀ q r, (toDomainsDirichlet (TT) hM hR hD).InD q → r ≤ RW → enl (S := TT) q (r + 9) ⊆ Ym →
      enl (S := TT) q (r + 9) ⊆ (TT).ef ⁻¹' Yset)
    (UY UY' : Config N (SequenceAverages.N0 (TT))) (Tr Tr' v : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hcrit : ∀ b : supportBondSet (TT) ((TT).ef ⁻¹' Yset), UY' b.val.1 b.val.2 = (UY.gauge v) b.val.1 b.val.2)
    (hcur : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) ((TT).ef ⁻¹' Yset) μ x →
      current (aC (TT)) hG UY' μ x = Ad (v x) (current (aC (TT)) hG UY μ x))
    (hJ : ∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC) (hJ' : ∀ μ x, current (aC (TT)) hG UY' μ x ∈ G.lieC)
    (htr : ∀ x, Tr' x = v x * Tr x) (hgv : ∀ x, RetainedSmallField.GoodConst G (v x))
    (hle : G.carrier ≤ G.complexified)
    (hadmY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Ym
      ⟨UY, 0, 0, (critP (TT) hG ((TT).ef ⁻¹' Yset) UY)⟩)
    (hadmY' : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Ym
      ⟨UY', 0, 0, (critP (TT) hG ((TT).ef ⁻¹' Yset) UY')⟩)
    (A : Form1 N (nn (hS S) S.mT S.k n))
    (hrowG : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ Ym →
      rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move (UY.gauge v) ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (RelativeAverage.AdF v (critP (TT) hG ((TT).ef ⁻¹' Yset) UY)))) (transA S n Tr' A)) =
      rowAd (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) v (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' Yset) UY))) (transA S n Tr A))))
    (hsm : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ Ym →
      16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' Yset) UY))) (transA S n Tr A))) ≤ c₁₂)
    (hsmg : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ Ym →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move (UY.gauge v) ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (RelativeAverage.AdF v (critP (TT) hG ((TT).ef ⁻¹' Yset) UY)))) (transA S n Tr' A))) ≤ c₁₂)
    (hsm' : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ Ym →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' Yset) UY'))) (transA S n Tr' A))) ≤ c₁₂)
    (q₁ : Quad (TT) N) {ι : Type*} (K₁₂ K₃ : Finset ι) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (Kf₁ Kf₃ Kf₃' : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ) (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A₁ : Form1 N (nn (hS S) S.mT S.k n))
    (hY₀ : ∀ Y₀ : Finset (Tor (ellT (TT).L (TT).mT)), Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset →
      enl2Cells S n mw hmw' hC hmn Y₀ = Y → ∀ i ∈ K₃, i ∉ K₁₂ → Cc i ⊆ Y₀ →
      (TT).ef ⁻¹' centreYc S n mw hmw' hC Y₀ ⊆ Ym)
    (CS : ι → Set (Tor (ellT (TT).L (TT).mT))) (hCS : ∀ i ∈ K₃, ∀ Y₀ : Finset (Tor (ellT (TT).L (TT).mT)), Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset →
      enl2Cells S n mw hmw' hC hmn Y₀ = Y → Cc i ⊆ Y₀ → CS i ⊆ Yset)
    (hK' : ∀ i ∈ K₃, ∀ X, Kf₃' i (formP (CS i) X) = Kf₃' i X)
    (P : ι → Form1 N (SequenceAverages.N0 (TT)) → Prop) (hKK : ∀ i ∈ K₃, ∀ Y₀ : Finset (Tor (ellT (TT).L (TT).mT)), Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset →
      enl2Cells S n mw hmw' hC hmn Y₀ = Y → Cc i ⊆ Y₀ → ∀ H, P i H → Kf₃' i (AdF1 v H) = Kf₃ i H)
    (hP : ∀ i ∈ K₃, ∀ Y₀ : Finset (Tor (ellT (TT).L (TT).mT)), Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset →
      enl2Cells S n mw hmw' hC hmn Y₀ = Y → Cc i ⊆ Y₀ → ∀ (σ' : Finset (centreSigma0 S n mw hmw' hC hmn (Cc i))) (s : centreSigma0 S n mw hmw' hC hmn (Cc i) → ℂ),
      YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (Cc i)) (finT σ') ⊆ Ym → (∀ c, ‖s c‖ < Real.exp κ₁) →
      P i (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) σ' cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' Yset) UY))) (transA S n Tr A) s)) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' Yset) UY'))) K₁₂ K₃ Cc Kf₁ Kf₃' Y A₁ (transA S n Tr' A) =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' Yset) UY))) K₁₂ K₃ Cc Kf₁ Kf₃ Y A₁ (transA S n Tr A) := by
  have hlie : ∀ (U : Config N (SequenceAverages.N0 (TT))), (∀ μ x, current (aC (TT)) hG U μ x ∈ G.lieC) →
      ∀ μ x, critP (TT) hG ((TT).ef ⁻¹' Yset) U μ x ∈ G.lieC := fun U hU μ x => by
    unfold critP
    split_ifs
    · exact hU μ x
    · exact (G.lieCSubmodule hG).zero_mem
  have hAT := transA_cov S n htr A
  refine VpairQ_fourth_rep S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g hn hlev h3L hR8 hcO hκ hc₁₂
    hPF UY UY' _ _ (hlie UY hJ) (hlie UY' hJ') v hgv hle Yset Ym hYm
    (fun μ x hx hx' => hcrit ⟨(μ, x), hx, hx'⟩) (fun μ x _ _ => critP_cov (TT) hG _ hcur μ x)
    (by rw [critQuad_move]; exact hadmY) (by rw [critQuad_move]; exact hadmY') (transA S n Tr A) (transA S n Tr' A) hrowG hsm hsmg
    hsm' q₁ K₁₂ K₃ Cc Kf₁ Kf₃ Kf₃' Y A₁ hY₀ CS hCS hK' P hKK hP hAT

end RetainedUnit
end CoreLean
