module

public import CoreLean.LAFourthTerm

@[expose] public section

/-! # The fourth term at the critical pairs of two real parts

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair". The critical pair formed with a
second real part `U'` is the transform by `v` of the one formed with `U` on the bonds of `Y` only (`lem:domain-pair`(v)):
outside `Y` both configurations are those of the real parts. The core: "The field is read on a subset of the centre
[...] by the locality of Proposition `prop:parameter-field`(iv)". So the field `𝓗°` at the second quadruple `Φ'` agrees
on `W` with the field at `Φ^u` when `Φ'` and `Φ^u` agree on the sites of `W`, the set `Y(σ)` of the lift lies in `W`, and
the rows agree on `W` (`prop:parameter-field`(iv), `SplitBy` holding trivially for `Y(σ) ⊂ W`); a function `K'` which
reads the field on `CS ⊂ W` takes the same value at the two fields, and by `fieldQ_gauge` and `K'(Ad_uH) = K(H)` the
value of `K` at `Φ` (`fieldQ_gauge_loc`). With `consTQ_congr_open` the terms `f_{□,Y₀}` agree (`consTQ_gauge_loc`).
* `fieldQ_gauge_loc`, `consTQ_gauge_loc`. -/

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

/-- **The function of a constituent at the field of a second quadruple which agrees with `Φ^u` on `W`** (see the
module documentation). -/
theorem fieldQ_gauge_loc {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅) (hc₁₂ : 0 ≤ c₁₂)
    (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U Ug U' : Config N (SequenceAverages.N0 (TT))) (v vg v' : (Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))))
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hvg : LieCQuad G vg) (hskewg : ∀ μ ν x, vg.2.1 μ ν x = -vg.2.1 ν μ x)
    (hv' : LieCQuad G v') (hskew' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    (u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.complexified)
    (hu16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) (hg : (Quad.move U v).gauge u = Quad.move Ug vg)
    (W : Set (Tor (ellT (TT).L (TT).mT))) (hEq : (Quad.move Ug vg).EqOn (Quad.move U' v') ((TT).ef ⁻¹' W))
    (A A' : Form1 N (nn (hS S) S.mT S.k n))
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (Quad.move U v))
    (hadmg : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (Quad.move Ug vg))
    (hadm' : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (Quad.move U' v'))
    (hYW : YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ (TT).ef ⁻¹' W)
    (hrow : rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move Ug vg) A') =
        rowAd (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) u (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)))
    (hrowP : rowP (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) W (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v') A')) =
        rowP (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) W (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move Ug vg) A')))
    (h𝔟 : ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ∈ G.lieC)
    (h𝔟g : ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move Ug vg) A') c ∈ G.lieC)
    (h𝔟' : ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v') A') c ∈ G.lieC)
    (h𝔟s : 16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟gs : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move Ug vg) A')) ≤ c₁₂)
    (h𝔟's : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v') A')) ≤ c₁₂)
    (s : centreSigma0 S n mw hmw' hC hmn C → ℂ) (hs : ∀ c, ‖s c‖ < Real.exp κ₁)
    {CS : Set (Tor (ellT (TT).L (TT).mT))} (hCS : CS ⊆ W) {K K' : Form1 N (SequenceAverages.N0 (TT)) → ℂ}
    (hK' : ∀ X, K' (formP CS X) = K' X) {P : Form1 N (SequenceAverages.N0 (TT)) → Prop}
    (hKK : ∀ H, P H → K' (AdF1 u H) = K H) (hP : P (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U v) A s)) :
    K' (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U' v') A' s) = K (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U v) A s) := by
  have hσ : ((finT σ' : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      paramCubes (S := TT) S.mM n (centreYc S n mw hmw' hC C) := by
    rw [← centreSigma0_coe S n mw hmw' hC hmn C]
    exact_mod_cast finT_sub σ'
  obtain ⟨-, -, -, hloc, -⟩ := hPF (finT σ') hσ Ug (restrLift σ' s) vg hvg hskewg hadmg (fun c => hs _)
  have hsplit : SplitBy (hD := hD) (RW := RW) (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
      ((TT).ef ⁻¹' W) := fun q _ r _ hq => Or.inl (hq.trans hYW)
  have h0 : ∀ c, (0 : retainedTripleSetRows (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) → Mat) c ∈ G.lieC :=
    fun _ => (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  have h0s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1)
      (0 : retainedTripleSetRows (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) → Mat) ≤ c₁₂ := by
    have hn : retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1)
        (0 : retainedTripleSetRows (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) → Mat) ≤ 0 :=
      (retainedTripleSetLayerNorm_le _ _ _ le_rfl).2 fun c => by
        rw [Pi.zero_apply, norm_zero, mul_zero]
    exact (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans (by rw [mul_zero]; exact hc₁₂)
  have e1 := hloc W U' (restrLift σ' s) v' hv' hskew' hadm' (fun c => hs _) hsplit hEq (fun _ _ _ => rfl)
    (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move Ug vg) A')) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v') A')) h𝔟g h𝔟'
    h𝔟gs h𝔟's hrowP.symm
  have e0 := hloc W U' (restrLift σ' s) v' hv' hskew' hadm' (fun c => hs _) hsplit hEq (fun _ _ _ => rfl)
    (0 : retainedTripleSetRows (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) → Mat) (0 : retainedTripleSetRows (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) → Mat) h0 h0 h0s h0s rfl
  have eW : formP W (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U' v') A' s) = formP W (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move Ug vg) A' s) := by
    unfold fieldQ
    rw [formP_sub, formP_sub, show rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (0 : LBond (TT) → Mat) = 0 from rfl, e1, e0]
  have hgf := fieldQ_gauge S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C hPF hc₁₂ σ' cset bset rM g U v hv hskew
    hadm u hu hu16 (by rw [hg]; exact hadmg) A A' (by rw [hg]; exact hrow) h𝔟 h𝔟s s hs
  rw [hg] at hgf
  calc K' (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U' v') A' s)
      = K' (formP CS (formP W (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U' v') A' s))) := by rw [formP_formP_sub hCS, hK']
    _ = K' (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move Ug vg) A' s) := by rw [eW, formP_formP_sub hCS, hK']
    _ = K (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C σ' cset bset rM g (Quad.move U v) A s) := by rw [hgf]; exact hKK _ hP

/-- **The terms of a constituent at `(Φ, K, A)` and at a second quadruple which agrees with `Φ^u` on `W`**, with
`(K', A')`, `K'(Ad_uH) = K(H)` and `K'` reading the field on `CS ⊂ W` (see the module documentation). -/
theorem consTQ_gauge_loc {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k) (C : Finset (Tor (ellT (TT).L (TT).mT)))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      a₃ a₅) (hc₁₂ : 0 ≤ c₁₂) (hκ : 0 < κ₁)
    (σ : Finset (Tor (ellT (TT).L (TT).mT)))
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U Ug U' : Config N (SequenceAverages.N0 (TT))) (v vg v' : (Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))))
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hvg : LieCQuad G vg) (hskewg : ∀ μ ν x, vg.2.1 μ ν x = -vg.2.1 ν μ x)
    (hv' : LieCQuad G v') (hskew' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    (u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.complexified)
    (hu16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) (hg : (Quad.move U v).gauge u = Quad.move Ug vg)
    (W : Set (Tor (ellT (TT).L (TT).mT))) (hEq : (Quad.move Ug vg).EqOn (Quad.move U' v') ((TT).ef ⁻¹' W))
    (A A' : Form1 N (nn (hS S) S.mT S.k n))
    (hadm : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (Quad.move U v))
    (hadmg : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (Quad.move Ug vg))
    (hadm' : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (Quad.move U' v'))
    (hYW : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ)) ⊆ (TT).ef ⁻¹' W)
    (hrow : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move Ug vg) A') =
        rowAd (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) u (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)))
    (hrowP : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → rowP (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) W (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v') A')) =
        rowP (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) W (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move Ug vg) A')))
    (h𝔟 : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ∈ G.lieC)
    (h𝔟g : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move Ug vg) A') c ∈ G.lieC)
    (h𝔟' : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v') A') c ∈ G.lieC)
    (h𝔟s : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → 16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (h𝔟gs : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move Ug vg) A')) ≤ c₁₂)
    (h𝔟's : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT (liftF (centreSigma0 S n mw hmw' hC hmn C) σ))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v') A')) ≤ c₁₂)
    {CS : Set (Tor (ellT (TT).L (TT).mT))} (hCS : CS ⊆ W) {K K' : Form1 N (SequenceAverages.N0 (TT)) → ℂ}
    (hK' : ∀ X, K' (formP CS X) = K' X) {P : Form1 N (SequenceAverages.N0 (TT)) → Prop}
    (hKK : ∀ H, P H → K' (AdF1 u H) = K H)
    (hP : σ ⊆ centreSigma0 S n mw hmw' hC hmn C → ∀ s : centreSigma0 S n mw hmw' hC hmn C → ℂ,
      (∀ c, ‖s c‖ < Real.exp κ₁) →
      P (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C (liftF (centreSigma0 S n mw hmw' hC hmn C) σ) cset bset rM g (Quad.move U v) A s)) :
    consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U' v') K' σ A' =
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g (Quad.move U v) K σ A :=
  consTQ_congr_open S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C cset bset rM g σ A A'
    (Real.one_lt_exp_iff.2 hκ) fun hσ s hs => fieldQ_gauge_loc S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn C hPF
      hc₁₂ _ cset bset rM g U Ug U' v vg v' hv hskew hvg hskewg hv' hskew' u hu hu16 hg W hEq A A' (hadm hσ)
      (hadmg hσ) (hadm' hσ) (hYW hσ) (hrow hσ) (hrowP hσ) (h𝔟 hσ) (h𝔟g hσ) (h𝔟' hσ) (h𝔟s hσ) (h𝔟gs hσ) (h𝔟's hσ) s hs
      hCS hK' hKK (hP hσ s hs)

end RetainedUnit
end CoreLean
