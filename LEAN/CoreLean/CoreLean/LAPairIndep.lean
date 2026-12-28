module

public import CoreLean.LAPairRepInst
public import CoreLean.LAFourthCharts

@[expose] public section

/-! # The potential at a pair does not depend on the real part or the forms

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair": the first three terms of
`eq:potential-pair` do not depend on the real part and the forms of the representative (`VpairQ_rep_indep`), and the
fourth, formed at the critical pair and the transported function of each real part, does not depend on the real part
(`VpairQ_fourth_charts`). `VpairQ_pair_indep`: the potential at two representatives `(U, K, ψ, p)` and `(U', K', ψ', p')`
of one pair, with the critical quadruples, the functions of the third kind, and the transports of their charts.
* `VpairQ_pair_indep`. -/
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

/-- **The potential at a pair at two representatives** (see the module documentation). -/
theorem VpairQ_pair_indep {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    {ι : Type*} (K₁₂ K₃ : Finset ι) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (Kf₁ Kf₃ Kf₃' : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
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
      P i (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) σ' cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' Yset) UY))) (transA S n Tr A) s))
    {𝔔 : DomFamily (S := TT) (hM := hM) (hR := hR) (N := N)}
    (hSEH : GridMaps.SEProper 𝔔 (VOk G) ωH KH) (hSE0 : GridMaps.SEProper 𝔔 (VOk G) ω0 K0)
    (hSET : GridMaps.SEProper 𝔔 (VOk G) ωT KT) (hM3 : 3 ≤ (TT).mM)
    {Z : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S Z)
    (hqG : ∀ b, q.1 b ∈ G.complexified) {βd γ₀ γ₀' : ℝ} {j j' : ℕ}
    (U U' : SupportedConfig S (RetainedSmallField.fineSet S Z) N)
    (K K' : Form2 N (SequenceAverages.N0 S)) (ψ ψ' : Form0 N (SequenceAverages.N0 S))
    (p p' : Form1 N (SequenceAverages.N0 S))
    (hdiv : RetainedSmallField.DivergenceFormsOn S hG βd Z (supportedConfigValue S (RetainedSmallField.fineSet S Z) U)
      j γ₀ (RetainedSmallField.formValue S Z q.2) K ψ p)
    (hdiv' : RetainedSmallField.DivergenceFormsOn S hG βd Z
      (supportedConfigValue S (RetainedSmallField.fineSet S Z) U') j' γ₀' (RetainedSmallField.formValue S Z q.2) K' ψ' p')
    (hskew : ∀ μ ν x, K ν μ x = -K μ ν x) (hskew' : ∀ μ ν x, K' ν μ x = -K' μ ν x)
    (hadm₁ : WalkFamilies.Admissible hD RW 𝔔
      {x | S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y} (repQuad S n mw hmw' hC q U K ψ p))
    (hadm₁' : WalkFamilies.Admissible hD RW 𝔔
      {x | S.ef x ∈ Z ∧ ∀ y, y ∉ Z → SequenceAverages.a0 S ≤ dist (S.ef x) y} (repQuad S n mw hmw' hC q U' K' ψ' p'))
    {sz : ℝ} {Mz : ℕ} (hsz : 0 < sz) (hMz : 0 < Mz) (hpz : ellT S.L S.mT = Mz * sz) (haz : SequenceAverages.a0 S ≤ sz)
    (hYc : RetainedSmallField.IsCubeUnion S sz (centreYc S n mw hmw' hC Y))
    (hYZ : RetainedSmallField.tilde S sz (centreYc S n mw hmw' hC Y) ⊆ Z)
    (hdisj : ∀ i ∈ K₃, i ∉ K₁₂) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (repQuad S n mw hmw' hC q U' K' ψ' p') (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' Yset) UY'))) K₁₂ K₃ Cc Kf₁ Kf₃' Y A (transA S n Tr' A) =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (repQuad S n mw hmw' hC q U K ψ p) (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' Yset) UY))) K₁₂ K₃ Cc Kf₁ Kf₃ Y A (transA S n Tr A) := by
  rw [VpairQ_rep_indep S n mw hmw' hC hD hSEH hSE0 hSET hM3 a₃ a₅ hG hmn cset bset rM g q hqG U U' K K' ψ ψ' p p' hdiv
    hdiv' hskew hskew' hadm₁ hadm₁' _ K₁₂ K₃ hdisj Cc Kf₁ Kf₃' Y hsz hMz hpz haz hYc hYZ A (transA S n Tr' A)]
  exact VpairQ_fourth_charts (hD := hD) (ωH := ωH) (KH := KH) (ω0 := ω0) (K0 := K0) (ωT := ωT) (KT := KT) (a₃ := a₃) (a₅ := a₅) (hG := hG) (hmn := hmn) (cset := cset) (bset := bset) (rM := rM) (g := g) (hn := hn) (hlev := hlev) (h3L := h3L) (hR8 := hR8) (hcO := hcO) (hκ := hκ) (hc₁₂ := hc₁₂) (hPF := hPF) (Yset := Yset) (Ym := Ym) (hYm := hYm) (UY := UY) (UY' := UY') (Tr := Tr) (Tr' := Tr') (v := v) (hcrit := hcrit) (hcur := hcur) (hJ := hJ) (hJ' := hJ') (htr := htr) (hgv := hgv) (hle := hle) (hadmY := hadmY) (hadmY' := hadmY') (A := A) (hrowG := hrowG) (hsm := hsm) (hsmg := hsmg) (hsm' := hsm') (K₁₂ := K₁₂) (K₃ := K₃) (Cc := Cc) (Kf₁ := Kf₁) (Kf₃ := Kf₃) (Kf₃' := Kf₃') (Y := Y) (hY₀ := hY₀) (CS := CS) (hCS := hCS) (hK' := hK') (P := P) (hKK := hKK) (hP := hP) (q₁ := (repQuad S n mw hmw' hC q U K ψ p)) (A₁ := A)

end RetainedUnit
end CoreLean
