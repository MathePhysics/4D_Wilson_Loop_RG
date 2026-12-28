module

public import CoreLean.LAIII31
public import CoreLean.LAIII6

@[expose] public section

/-! # `prop:localised-action`(iii) at a pair: the constituents of the first kind

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "The constituents of the first two kinds", at the
restrictions of (ii): there the quadruple is `q₁ = (e^{ia₀A'}U, K, ψ, p″)` with a gauge field `U` (`repQuad_eq_move`),
and the field `𝓗` satisfies the first three bounds of `eq:direct-field` with respect to the real part `U`, with
`h ≔ 2η₀ω_M^{max{0, n − i_X − 1}}` (Lemma `lem:step-field`(ii), (iii), with `α = α'₁`; `fieldBounds_decay_real`), the
form `A'` being small on the domains of the terms.
* `consTQ_bound_field_loc_real`: `consTQ_bound_field_loc` with the bounds of the field with respect to `U`.
* `first_kind_pair_le`: `first_quad_le` with these bounds (the summation is `first_terms_le`). -/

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

/-- **The terms of a constituent from a bound of its function at the fields with bounds with respect to the real
part** (see the module documentation). -/
theorem consTQ_bound_field_loc_real {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (K : Form1 N (SequenceAverages.N0 (TT)) → ℂ) (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A c ∈ G.lieC)
    (σ : Finset (Tor (ellT (TT).L (TT).mT))) (hσ : σ ⊆ centreSigma0 S n mw hmw' hC hmn C)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) σ) (Quad.move U v))
    (h𝔟s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (hgood : ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) A κ₁ C K σ)
    -- the bounds of the field on `X`
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hlayer : ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hBb : ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c‖ ≤ Bb)
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β)
    {X : Set (Tor (ellT (TT).L (TT).mT))} {i : ℕ} (hN : 4 * (TT).L ^ i < SequenceAverages.N0 (TT))
    (iX : ℕ) (hj : ∀ x ∈ RetainedSmallField.fineSet (TT) X,
      i ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x ∧ ((TT).toDomSeq).sc x ≤ iX)
    -- the transports of the configuration of the quadruple along the short paths of `X` are at most `2`
    (hAd : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) X ∧ b.plus ∈ RetainedSmallField.fineSet (TT) X) →
      γ'.length ≤ (TT).L ^ i → ∀ Z : Mat, ‖Ad ((Quad.move U v).U.hol γ') Z‖ ≤ 2 * ‖Z‖)
    -- the real part: a gauge field, and the form `A'` of the quadruple small on `X`
    (hU : U.IsGaugeField) (hβ1 : β ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 88)
    (hN2 : 4 * ((TT).L ^ i + 2) < SequenceAverages.N0 (TT))
    (hA1 : ∀ μ y, y ∈ RetainedSmallField.fineSet (TT) X → y + unit _ μ ∈ RetainedSmallField.fineSet (TT) X →
      sp (TT).L (TT).k i * ‖v.1 μ y‖ ≤ α)
    (hA2 : ∀ μ κ y, y ∈ RetainedSmallField.fineSet (TT) X → y + unit _ κ ∈ RetainedSmallField.fineSet (TT) X →
      y + unit _ μ ∈ RetainedSmallField.fineSet (TT) X →
      y + unit _ κ + unit _ μ ∈ RetainedSmallField.fineSet (TT) X →
      sp (TT).L (TT).k i ^ 2 * ‖Dfw ((a0 (TT) : ℝ) : ℂ) U κ (v.1 μ) y‖ ≤ α)
    {η : ℝ} (hη : 2 * (20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb *
      Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - iX - 1)) ≤ η)
    -- the bound of the function at the fields with bounds with respect to the real part
    {F₀ : ℝ} (hKB : ∀ H₀ : Form1 N (SequenceAverages.N0 (TT)), (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds (TT) X i U β η H₀ → ‖K H₀‖ ≤ F₀) :
    ‖consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ A‖ ≤
      F₀ * Real.exp (-(κp - 1) * σ.card) := by
  obtain ⟨CS, hK, hKan⟩ := hgood
  have hσP : ((σ : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) := fun c hc => by
    have h := hσ hc
    rw [centreSigma0, Finset.mem_filter, Set.Finite.mem_toFinset] at h
    exact ⟨h.1, h.2⟩
  -- the values of the fields lie in `𝔤^c`
  have hval : ∀ (Ω : Set (Tor (ellT (TT).L (TT).mT))) (w : retainedTripleFineSpace hG Ω) μ x,
      (w : Form1 N (SequenceAverages.N0 (TT))) μ x ∈ G.lieC := fun Ω w μ x => by
    obtain ⟨y, hy⟩ := w.2
    rw [← hy]; exact piF1_val_mem hG _ y μ x
  refine consTQ_bound_loc S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g U v K A hPF hc₁₂ hκ1 hκ₁
    hv hskew h𝔟 σ hσ hadm h𝔟s CS hK hKan fun t ht => ?_
  have ht' : ∀ c, ‖t c‖ < Real.exp κ₁ := fun c => (ht c).trans (Real.exp_lt_exp.2 hκ₁)
  have hFB := fieldBounds_decay_real hG hPF hC₁₉ hL hθ hr σ hσP U t v hv hskew hadm ht'
    (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) σ)
      (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A))
    (fun c => h𝔟 c.val) h𝔟s hlayer hBb0 hBb hc1 hL9 hβ (fun x hx => ⟨(hj x hx).1, (hj x hx).2.1⟩) hAd hU hβ1 hα0
    hα hN2 hA1 hA2 iX (fun x hx => (hj x hx).2.2)
  refine hKB _ (fun μ x => ?_) ⟨hFB.sup.trans hη, hFB.grad.trans hη, hFB.holder.trans hη⟩
  exact (GaugeGroup.mem_lieCSubmodule hG).1 (sub_mem ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x))
    ((GaugeGroup.mem_lieCSubmodule hG).2 (hval _ _ μ x)))

/-- **The constituents of the first kind at a pair** (see the module documentation). -/
theorem first_kind_pair_le {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ Yc, PFConclusions hG S.mM n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A c ∈ G.lieC)
    (OD : RetainedSmallField.OldTermData S n) (T : Finset (RetainedSmallField.OldTerm S))
    (hT : ∀ τ ∈ T, τ.Mem OD)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hYd : RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y))
    -- the admissibility and the data on the sets `Y(Y ∖ X̂)` of the constituents
    (hadm : ∀ i ∈ RetainedSmallField.consK12 OD T, consCc S n mw hmw' hC hmn i ⊆ Y →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
          ((Y \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) :
            Set (Tor (ellT (TT).L (TT).mT)))) (Quad.move U v))
    (h𝔟s : ∀ i ∈ RetainedSmallField.consK12 OD T, consCc S n mw hmw' hC hmn i ⊆ Y →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm
        (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ((Y \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
        (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
            ((Y \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (Kf : RetainedSmallField.ConsIdx S n → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hgood : ∀ i ∈ RetainedSmallField.consK12 OD T, consCc S n mw hmw' hC hmn i ⊆ Y →
      ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) A κ₁
        (consCc S n mw hmw' hC hmn i) (Kf i) (Y \ consCc S n mw hmw' hC hmn i))
    -- the transports of the configuration of the quadruple along the short paths of the domains of the terms are at
    -- most `2`
    (hAd : ∀ j X z, RetainedSmallField.OldTerm.triple j X z ∈ T → hatCells S n mw hmw' hC hmn X ⊆ Y →
      ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) X ∧ b.plus ∈ RetainedSmallField.fineSet (TT) X) →
      γ'.length ≤ (TT).L ^ j → ∀ Z : Mat, ‖Ad ((Quad.move U v).U.hol γ') Z‖ ≤ 2 * ‖Z‖)
    -- the real part: a gauge field, and the form `A'` of the quadruple small on the domains of the terms
    (hU : U.IsGaugeField) (hβ1 : β ≤ 1) {α : ℝ} (hα0 : 0 ≤ α) (hα : α ≤ 1 / 88)
    (hA1 : ∀ j X z, RetainedSmallField.OldTerm.triple j X z ∈ T → hatCells S n mw hmw' hC hmn X ⊆ Y →
      ∀ μ y, y ∈ RetainedSmallField.fineSet (TT) X →
      y + unit _ μ ∈ RetainedSmallField.fineSet (TT) X → sp (TT).L (TT).k j * ‖v.1 μ y‖ ≤ α)
    (hA2 : ∀ j X z, RetainedSmallField.OldTerm.triple j X z ∈ T → hatCells S n mw hmw' hC hmn X ⊆ Y →
      ∀ μ κ y,
      y ∈ RetainedSmallField.fineSet (TT) X → y + unit _ κ ∈ RetainedSmallField.fineSet (TT) X →
      y + unit _ μ ∈ RetainedSmallField.fineSet (TT) X →
      y + unit _ κ + unit _ μ ∈ RetainedSmallField.fineSet (TT) X →
      sp (TT).L (TT).k j ^ 2 * ‖Dfw ((a0 (TT) : ℝ) : ℂ) U κ (v.1 μ) y‖ ≤ α)
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hlayer : ∀ (Z : Set (Tor (ellT (TT).L (TT).mT))) c,
      rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hBb : ∀ i ∈ RetainedSmallField.consK12 OD T, consCc S n mw hmw' hC hmn i ⊆ Y → ∀ c,
      c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
        ((Y \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c‖ ≤ Bb)
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β)
    (hN4 : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    (hn : n + 1 ≤ S.k) (hRS : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hML : S.L ^ 2 ≤ S.L ^ S.mM)
    -- the functions of the constituents of the first kind: vanishing and `eq:constituent-direct`
    (hK0 : ∀ j X z (i : RetainedSmallField.GIdx S n),
      (∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ X → RetainedSmallField.zetaSite i x = 0) →
      ∀ H, Kf (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i)) H = 0)
    {η₁ Fd κ : ℝ} (hη₁ : 2 * (20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb) ≤ η₁)
    (hFd : 0 ≤ Fd * η₁)
    (hKB : ∀ j X z, RetainedSmallField.OldTerm.triple j X z ∈ T →
      ¬ RetainedSmallField.TreatedByBox S OD (.triple j X z) → hatCells S n mw hmw' hC hmn X ⊆ Y →
      ∀ (i : RetainedSmallField.GIdx S n) (H₀ : Form1 N (SequenceAverages.N0 (TT))), (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds (TT) X j U β
        (η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - topX S n X - 1)) H₀ →
      ‖Kf (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i)) H₀‖ ≤
        Fd * η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - topX S n X - 1) *
          Real.exp (-(κ * RetainedSmallField.linearSize S j X)))
    -- the numbers of the sum over the terms
    (hκ : 0 < κ) (hκp : 15 * κ + 1 ≤ κp - 1) (hκ20 : 2 + 2 ^ 8 ≤ κ / 20)
    (hκd : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ / 10)
    (hLω : (S.L : ℝ) ^ 4 * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ≤ 1 / 2) :
    ∑ τ ∈ T.filter (IsDirectIn S n mw hmw' hC hmn OD Y),
        ∑ i, ‖consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn (Sum.inl (τ, i)))
          cset bset rM g (Quad.move U v) (Kf (Sum.inl (τ, i)))
          (Y \ consCc S n mw hmw' hC hmn (Sum.inl (τ, i))) A‖ ≤
      ((2 * (2 * S.L ^ 2 + 3) ^ 4 + 1 : ℕ) : ℝ) * (Fd * η₁) * ((S.L ^ S.mM + 1) ^ 4 : ℕ) *
        (2 ^ 18 * Real.exp (2 ^ 9)) * Cdom * (16 * (3 * (S.L : ℝ) ^ 4) * ThetaC OD.Nt κ S.L) *
        Real.exp (-(4 / 5 * κ * RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y))) := by
  have hω0 : 0 ≤ Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) := (Real.exp_pos _).le
  refine first_terms_le S n mw hmw' hC hmn OD T hT Y hYL hYd hn hRS hΩ hML
    (fun k σ => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn k) cset bset rM g
      (Quad.move U v) (Kf k) σ A)
    (fun j X z i hlive => consTQ_zero S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn _ cset bset rM g _ _
      (hK0 j X z i hlive) _ A) hω0 hLω hFd ?_ hκ hκp hκ20 hκd
  intro j X z hτT hnot hXY i
  obtain ⟨hj1, hjn, -, -, -, hXΛ⟩ := hT _ hτT
  -- the centre lies on the lattice of `π_n`
  have hCL : ((hatCells S n mw hmw' hC hmn X : Finset (Tor (ellT (TT).L (TT).mT))) :
      Set (Tor (ellT (TT).L (TT).mT))) ⊆ Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM n) := fun c hc =>
    (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (hatCells_sub S n mw hmw' hC hmn _ hc)
  have hN : 4 * (TT).L ^ j < SequenceAverages.N0 (TT) := by
    have h1 : S.L ^ j ≤ S.L ^ n := Nat.pow_le_pow_right S.Lpos hjn
    change 4 * S.L ^ j < SequenceAverages.N0 S
    omega
  -- the scales of the sites of `X ⊂ Λ_j ⊂ Ω_j` lie between `j` and `i_X`
  have hsites : ∀ x ∈ RetainedSmallField.fineSet (TT) X,
      j ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x ∧ ((TT).toDomSeq).sc x ≤ topX S n X := fun x hx => by
    have h := le_sc_walk S n mw hmw' hC hjn ((OD.Λ_sub j hj1 hjn).2 (hXΛ hx))
    exact ⟨h, le_trans hj1 h, sc_walk_le_topX S n mw hmw' hC hx⟩
  have hη : 2 * (20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb *
      Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - topX S n X - 1)) ≤
      η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - topX S n X - 1) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hη₁ (pow_nonneg hω0 _)
  have hN2 : 4 * ((TT).L ^ j + 2) < SequenceAverages.N0 (TT) := by
    have h1 : S.L ^ j ≤ S.L ^ n := Nat.pow_le_pow_right S.Lpos hjn
    change 4 * (S.L ^ j + 2) < SequenceAverages.N0 S
    omega
  have hmem : Sum.inl (RetainedSmallField.OldTerm.triple j X z, i) ∈ RetainedSmallField.consK12 OD T :=
    Finset.mem_map_of_mem _ (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hτT, hnot⟩, Finset.mem_univ _⟩)
  -- the centre of the constituent is `X̂`
  have hcc : consCc S n mw hmw' hC hmn (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i)) =
      hatCells S n mw hmw' hC hmn X := rfl
  have hadm' := hadm _ hmem hXY
  have h𝔟s' := h𝔟s _ hmem hXY
  have hBb' := hBb _ hmem hXY
  have hgood' := hgood _ hmem hXY
  rw [hcc] at hadm' h𝔟s' hBb' hgood' ⊢
  have h := consTQ_bound_field_loc_real S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn _ cset bset rM g U v
    (Kf (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i))) A (hPF _) hc₁₂ hκ1 hκ₁ hv hskew h𝔟 _
    (sdiff_sub_centreSigma0 S n mw hmw' hC hmn hYL hCL) hadm' h𝔟s' hgood' hC₁₉ hL h27 hθ hr
    (hlayer _) hBb0 hBb' hc1 hL9 hβ hN _ hsites (hAd j X z hτT hXY) hU hβ1 hα0 hα hN2 (hA1 j X z hτT hXY) (hA2 j X z hτT hXY) hη
    (fun H₀ hH₀ hFB => hKB j X z hτT hnot hXY i H₀ hH₀ hFB)
  exact h

end RetainedUnit
end CoreLean
