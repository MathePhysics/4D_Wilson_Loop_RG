module

public import CoreLean.SupportUniv
public import CoreLean.CubeAsm7
public import CoreLean.DPA1
public import CoreLean.RemRowsLocal
public import CoreLean.LAPairQY
public import CoreLean.LACritQuad
public import CoreLean.LAPairRepCongr

@[expose] public section

/-! # The fourth term of the potential at the critical pairs of two real parts

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): the function of the pair": "Let `U'` be a second real part,
and `v = e^{iμ}` the transformation of Lemma `lem:domain-pair`(v) [...] with `‖μ‖_∞ ⩽ 6C_dpα'₁ ⩽ 1/8`. Both quadruples
are admissible on `Y^{∼−2}`, and `‖Ad_{v(x)}^{±1}‖ ⩽ e^{2‖μ‖_∞} ⩽ 16`. [...] `𝔟(q^v; Ad_va) = Ad_v𝔟(q; a)`, and by
Proposition `prop:parameter-field`(vi), `𝓗°(q^v; s; Ad_va) = Ad_v𝓗°(q; s; a)`. [...] `𝖪_□` takes the same value at both.
Hence `f_□(s)` is the same function for the two real parts, and so are its terms `f_{□,Y₀}`."

`VpairQ_fourth_rep`: the quadruples `Φ = (𝐔^Y, 0, 0, p)` and `Φ' = (𝐔'^Y, 0, 0, p')` of the two critical pairs, with
`𝐔'^Y = (𝐔^Y)^v` and `p' = Ad_vp` at the bonds of `Y`, both admissible on a set `Y_m ⊂ Y` which contains the sets `Y₀` of
the fourth term, and `A^{T'} = Ad_vA^T`. The transform `Φ^v` agrees with `Φ'` on `Y` (`critQuad_eqOn`) and is admissible
on `Y_m` (`admissible_QXT_eqOn`); the rows at `Φ'` and at `Φ^v` agree on the sets `Y(σ)` (`rowsQ_local`); with the
covariance of the rows at `Φ^v` (`rows_quad_gauge_C`), their smallness, and the functions of the third kind, which read
the field on sets in `Y` and satisfy `K'(Ad_v𝓗) = K(𝓗)` at the fields with a property which the fields at `Φ` have
(`KCube_rep_v_field`, `KCubeP_formP`), the terms agree (`consTQ_gauge_loc`) and so do the potentials
(`VpairQ_congr_qY`).
* `VpairQ_fourth_rep`. -/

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

/-- **The fourth term of the potential at the critical pairs of two real parts** (see the module documentation). -/
theorem VpairQ_fourth_rep {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (UY UY' : Config N (SequenceAverages.N0 (TT))) (pY pY' : Form1 N (SequenceAverages.N0 (TT)))
    (hpY : ∀ μ x, pY μ x ∈ G.lieC) (hpY' : ∀ μ x, pY' μ x ∈ G.lieC)
    (v : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hgv : ∀ x, RetainedSmallField.GoodConst G (v x))
    (hle : G.carrier ≤ G.complexified)
    (Yset : Set (Tor (ellT (TT).L (TT).mT))) (Ym : Set (Site (SequenceAverages.N0 (TT))))
    (hYm : ∀ q r, (toDomainsDirichlet (TT) hM hR hD).InD q → r ≤ RW → enl (S := TT) q (r + 9) ⊆ Ym →
      enl (S := TT) q (r + 9) ⊆ (TT).ef ⁻¹' Yset)
    (hUY : ∀ μ x, x ∈ (TT).ef ⁻¹' Yset → x + unit _ μ ∈ (TT).ef ⁻¹' Yset → UY' μ x = (UY.gauge v) μ x)
    (hpYv : ∀ μ x, x ∈ (TT).ef ⁻¹' Yset → x + unit _ μ ∈ (TT).ef ⁻¹' Yset → pY' μ x = Ad (v x) (pY μ x))
    (hadmY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Ym (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)))
    (hadmY' : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Ym (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY')))
    (AT AT' : Form1 N (nn (hS S) S.mT S.k n))
    (hrowG : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ Ym →
      rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move (UY.gauge v) ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (RelativeAverage.AdF v pY))) AT') =
      rowAd (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) v (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) AT)))
    (hsm : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ Ym →
      16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) AT)) ≤ c₁₂)
    (hsmg : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ Ym →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move (UY.gauge v) ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (RelativeAverage.AdF v pY))) AT')) ≤ c₁₂)
    (hsm' : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)), YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ Ym →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY')) AT')) ≤ c₁₂)
    (q₁ : Quad (TT) N) {ι : Type*} (K₁₂ K₃ : Finset ι) (Cc : ι → Finset (Tor (ellT (TT).L (TT).mT)))
    (Kf₁ Kf₃ Kf₃' : ι → Form1 N (SequenceAverages.N0 (TT)) → ℂ) (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A : Form1 N (nn (hS S) S.mT S.k n))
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
      P i (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) σ' cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) AT s))
    (hAT : AT' = RelativeAverage.AdF (v ∘ SFCov.ups (hS S) S.mT S.k n) AT) :
    VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY')) K₁₂ K₃ Cc Kf₁ Kf₃' Y A AT' =
      VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY)) K₁₂ K₃ Cc Kf₁ Kf₃ Y A AT := by
  subst hAT
  -- the transformation `v`: values in `G^c`, `‖Ad_v‖ ⩽ 16`
  have hvc : ∀ x, v x ∈ G.complexified := fun x =>
    (hgv x).mem hle
  have hv16 : ∀ x (Y : Mat), ‖Ad (v x) Y‖ ≤ 16 * ‖Y‖ := fun x Y => by
    have h := (hgv x).norm_Ad_le Y
    have h0 := norm_nonneg Y
    linarith only [h, h0]
  -- the quadruples
  have hvq : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY) :=
    ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun _ _ _ => (G.lieCSubmodule hG).zero_mem,
      fun _ => (G.lieCSubmodule hG).zero_mem, hpY⟩
  have hvq' : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY') :=
    ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun _ _ _ => (G.lieCSubmodule hG).zero_mem,
      fun _ => (G.lieCSubmodule hG).zero_mem, hpY'⟩
  have hvqg : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
      RelativeAverage.AdF v pY) :=
    ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun _ _ _ => (G.lieCSubmodule hG).zero_mem,
      fun _ => (G.lieCSubmodule hG).zero_mem, fun μ x => GaugeGroup.Ad_mem_lieC hG (hvc x) (hpY μ x)⟩
  have hsk : ∀ μ ν x, (0 : Form2 N (SequenceAverages.N0 (TT))) μ ν x = -(0 : Form2 N (SequenceAverages.N0 (TT))) ν μ x :=
    fun _ _ _ => by simp
  have hEq : (Quad.move (UY.gauge v) ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (RelativeAverage.AdF v pY))).EqOn (Quad.move UY' ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), pY')) ((TT).ef ⁻¹' Yset) :=
    critQuad_eqOn (fun μ x hx hx' => (hUY μ x hx hx').symm) (fun μ x hx hx' => (hpYv μ x hx hx').symm)
  have hadmg : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Ym (Quad.move (UY.gauge v) ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (RelativeAverage.AdF v pY))) :=
    admissible_QXT_eqOn_cubes G ccube cE RX γ β hadmY' hEq hYm
  refine VpairQ_congr_qY S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g q₁ K₁₂ K₃ Cc Kf₁ Y A
    fun Y₀ hY₀p hY₀e i hi₃ hi₁ hiY => ?_
  have hYs : ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ ⊆ Y₀ → YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (Cc i)) (σ : Set (Tor (ellT (TT).L (TT).mT))) ⊆ Ym :=
    fun σ hσ => (ysigma_sub_centre S n mw hmw' hC (fun x hx => by
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
      exact Set.mem_iUnion₂.2 ⟨c, hiY hc, hxc⟩) hσ).trans (hY₀ Y₀ hY₀p hY₀e i hi₃ hi₁ hiY)
  have hfin : ∀ hσ : Y₀ \ Cc i ⊆ centreSigma0 S n mw hmw' hC hmn (Cc i),
      finT (liftF (centreSigma0 S n mw hmw' hC hmn (Cc i)) (Y₀ \ Cc i)) = Y₀ \ Cc i := fun hσ => by
    unfold finT; exact map_liftF hσ
  have hYsL : ∀ hσ : Y₀ \ Cc i ⊆ centreSigma0 S n mw hmw' hC hmn (Cc i),
      YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (Cc i))
        (finT (liftF (centreSigma0 S n mw hmw' hC hmn (Cc i)) (Y₀ \ Cc i)) : Set (Tor (ellT (TT).L (TT).mT))) ⊆ Ym :=
    fun hσ => by rw [hfin hσ]; exact hYs _ Finset.sdiff_subset
  refine consTQ_gauge_loc S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (Cc i) (hPF (Cc i)) hc₁₂ hκ (Y₀ \ Cc i)
    cset bset rM g UY (UY.gauge v) UY' _ _ _ hvq hsk hvqg hsk hvq' hsk v hvc hv16 (critQuad_gauge UY pY v) Yset (hEq.mono Set.inter_subset_left) AT _
    (fun hσ => hadmY.mono (hYsL hσ)) (fun hσ => hadmg.mono (hYsL hσ)) (fun hσ => hadmY'.mono (hYsL hσ))
    (fun hσ q hq r hr h => Or.inl (hYm q r hq hr (h.trans (hYsL hσ)))) (fun hσ => hrowG _ _ (hYsL hσ)) (fun hσ => ?_) (fun _ c => rowsProj_mem hG _ _)
    (fun _ c => rowsProj_mem hG _ _) (fun _ c => rowsProj_mem hG _ _) (fun hσ => hsm _ _ (hYsL hσ))
    (fun hσ => hsmg _ _ (hYsL hσ)) (fun hσ => hsm' _ _ (hYsL hσ)) (hCS i hi₃ Y₀ hY₀p hY₀e hiY) (hK' i hi₃)
    (hKK i hi₃ Y₀ hY₀p hY₀e hiY) (fun hσ s hs => hP i hi₃ Y₀ hY₀p hY₀e hiY _ s (hYsL hσ) hs)
  -- the rows at `Φ'` and at `Φ^v` agree on `Y(σ)`
  refine congrArg (rowP _ Yset) ?_
  refine rowsQ_local_cubes S n mw hmw' hC hn hlev hD h3L hR8 hG cset bset hcO rM g _ _ (fun q hq h9 κ x hx hx' => ?_) _ _
    (fun _ _ _ _ _ _ _ => rfl) _ _ rfl rfl
  have h0 := hYm q 0 hq (Nat.zero_le _) (h9.trans (hYsL hσ))
  have h1 := h0 hx
  have h2 := h0 hx'
  rw [critQuad_move, critQuad_move]
  exact hUY κ x h1 h2

end RetainedUnit
end CoreLean
