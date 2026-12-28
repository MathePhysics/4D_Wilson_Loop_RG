module

public import CoreLean.AA4f2
public import CoreLean.NearDataGeom
public import CoreLean.LAIIFC9
public import CoreLean.LACritDefs
public import CoreLean.LAPairKf3
public import CoreLean.LAFourthGeom
public import CoreLean.LALocalI
public import CoreLean.LAPairBgTerm
public import CoreLean.LACritKBg

@[expose] public section

/-! # The fourth terms at the critical pair in the layers and at the background

BALABAN_CORE.tex, proof of `prop:localised-action`(vi), the background: "by Lemma `lem:layer-pair`(iii),
`𝐔^Y = U_{n+1}` on the bonds of `Y^{∼−2}` and `T(x) = id` at its sites, so that `A^T = A` at the bonds whose first ends
lie in `Y^{∼−2}`. The quadruple of `q^Y` and `q_b` therefore have the same configuration on every `Y₀ ⊂ Y^{∼−2}` and
the same second entry at its interior bonds, the gauges of the cubes are formed from the configuration on
`□₀ ⊂ Y₀`, and the fourth terms agree."

`hcube_bg`: the hypothesis `hcube` of `VpairQ_background` for the constituents of the third kind of all the levels
(`consK3`), at the critical quadruple `(𝐔^Y, 0, 0, p)`, `p = critP`, with the functions `critKf` of a chart (real part
`U₀`, field `𝓗`) and the transported function `A^T`, and at a quadruple `q_b` of the background `U` with the functions
`consKf` of the background (`bgHc`, `bgΘc`) and `A`. The hypotheses: `𝐔^Y`, `U₀` agree with `U` and `𝓗` vanishes on
the bonds of `Y^{∼−2}`, `A^T = A` at its points, both quadruples are admissible there and the second entry of `q_b` is
`J(U)` at its interior bonds, the gauges `w`, `𝔥` read the pair only through its configuration (`hgJ`), and the gauges
of the potential and of the background are one construction (`hgb`). For a cube with `□̂₀ ⊂ Y₀`, `Y₀^{∼2} = Y`,
`□₀ ⊂ Y^{∼−2}` (`cube0_sub_tildeNeg_le`); there `critK_bg2` turns the function at the chart into that of the
background, `critK_formP` shows that it reads the field on `□^{∼4} ⊂ □₀`, and `consTQ_bg_term` gives the terms.
* `hcube_bg`. -/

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

/-- **The fourth terms at the critical pair in the layers and at the background** (see the module documentation). -/
theorem hcube_bg {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (hSEH : GridMaps.SEProper (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (VOk G) ωH KH) (hSE0 : GridMaps.SEProper (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (VOk G) ω0 K0)
    (hSET : GridMaps.SEProper (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (VOk G) ωT KT) (hM3 : 3 ≤ (TT).mM)
    (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ
      ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (Q : RetainedSmallField.PairSetting hG S) (hRS : 27 ≤ S.R) (hΩ2 : S.Ω (n + 2) = ∅) (hLS : 15 ≤ S.L)
    (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    {α₀ α₁ αb : ℝ}
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 α₀ α₁ (RetainedSmallField.baseSite S m k.1))
    (ggb : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 αb αb (RetainedSmallField.baseSite S m k.1))
    (hgJ : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) (q q' : RetainedSmallField.PairOn (N := N) S (RetainedSmallField.cube0 S m k.1))
      U A', q.1 = q'.1 → (gg m k).h q U A' = (gg m k).h q' U A' ∧ (gg m k).w q U A' = (gg m k).w q' U A')
    (hgb : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) q U A', (gg m k).h q U A' = (ggb m k).h q U A' ∧
      (gg m k).w q U A' = (ggb m k).w q U A')
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) {Yp : Set (Tor (ellT (TT).L (TT).mT))}
    (hYp : CritRegion S n mw hmw' hC hD RW (centreYc S n mw hmw' hC Y) Yp) (UY U₀ Ub : Config N (SequenceAverages.N0 (TT)))
    (F : Form1 N (SequenceAverages.N0 (TT))) (hUYG : ∀ μ x, UY μ x ∈ G.complexified)
    (hUY : ∀ μ x, x ∈ (TT).ef ⁻¹' ((RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) ∩ Yp) → x + unit _ μ ∈ (TT).ef ⁻¹' ((RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) ∩ Yp) → UY μ x = Ub μ x)
    (hU₀ : ∀ μ x, x ∈ (TT).ef ⁻¹' ((RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) ∩ Yp) → x + unit _ μ ∈ (TT).ef ⁻¹' ((RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) ∩ Yp) → U₀ μ x = Ub μ x)
    (hF : ∀ μ x, x ∈ (TT).ef ⁻¹' ((RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) ∩ Yp) → x + unit _ μ ∈ (TT).ef ⁻¹' ((RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) ∩ Yp) → F μ x = 0)
    (qb : Quad (TT) N) (hOkb : VOk G qb) (hqbU : qb.U = Ub)
    (hqbJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) ((TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))) μ x →
      qb.J μ x = current (aC (TT)) hG Ub μ x)
    (hadmY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))) (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' Yp) UY))))
    (hadmb : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))) qb)
    (A AT : Form1 N (nn (hS S) S.mT S.k n)) (hA : ∀ μ z, levelPoint S n z ∈ (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) ∩ Yp → AT μ z = A μ z)
    (hsm : ∀ (C : Finset (Tor (ellT (TT).L (TT).mT))) (σ' : Finset (centreSigma0 S n mw hmw' hC hmn C)),
      YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC C) (finT σ') ⊆ (TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) →
      16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
        (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC C) (finT σ'))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' Yp) UY))) AT)) ≤ c₁₂)
    (K₁₂ : Finset (RetainedSmallField.ConsIdx S n)) :
    ∀ Y₀ : Finset (Tor (ellT (TT).L (TT).mT)), Y₀ ⊆ (lat_piSide_finite (S := TT) hmn).toFinset →
      enl2Cells S n mw hmw' hC hmn Y₀ = Y → ∀ i ∈ RetainedSmallField.consK3 S n, i ∉ K₁₂ → (consCc S n mw hmw' hC hmn) i ⊆ Y₀ →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn ((consCc S n mw hmw' hC hmn) i) cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))), (critP (TT) hG ((TT).ef ⁻¹' Yp) UY))) ((RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) i) (Y₀ \ (consCc S n mw hmw' hC hmn) i) AT =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn ((consCc S n mw hmw' hC hmn) i) cset bset rM g qb ((RetainedSmallField.consKf hG Q OD E βo cZ Ub (bgHc Q (Nat.succ_le_of_lt hn) ggb Ub) (bgΘc Q (Nat.succ_le_of_lt hn) ggb Ub)) i) (Y₀ \ (consCc S n mw hmw' hC hmn) i) A := by
  intro Y₀ hp he i hi _ hiY
  obtain ⟨m, k, -, rfl⟩ := RetainedSmallField.mem_consK3_inr hi
  -- `□₀ ⊂ Y^{∼−2}` and the cells of `Y₀` lie in `Y^{∼−2}`
  have hk0 : RetainedSmallField.cube0 S m k.1 ⊆ (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) := by
    subst he
    exact cube0_sub_tildeNeg_le S n mw hmw' hC hmn (Nat.lt_succ_iff.1 m.2) k.1 Y₀ hp hiY
  have hY0W : centreYc S n mw hmw' hC Y₀ ⊆ (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) := by
    subst he
    exact centre_sub_tildeNeg_enl2 S n mw hmw' hC hmn Y₀ hp
  have hkp : RetainedSmallField.cube0 S m k.1 ⊆ (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) ∩ Yp :=
    fun x hx => ⟨hk0 hx, (hYp.cube m k hk0).1 hx⟩
  have hYW : ∀ q r, (toDomainsDirichlet (TT) hM hR hD).InD q → r ≤ RW →
      enl (S := TT) q (r + 9) ⊆ (TT).ef ⁻¹' centreYc S n mw hmw' hC Y₀ → enl (S := TT) q (r + 9) ⊆ (TT).ef ⁻¹' ((RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) ∩ Yp) :=
    fun q r hq hr h x hx => ⟨hY0W (h hx), hYp.walk q r hq hr (h.trans (Set.preimage_mono hY0W)) hx⟩
  -- the function at the chart is that of the background
  have hKeq : (RetainedSmallField.consKf hG Q OD E βo cZ Ub (bgHc Q (Nat.succ_le_of_lt hn) ggb Ub) (bgΘc Q (Nat.succ_le_of_lt hn) ggb Ub)) (Sum.inr ⟨m, k⟩) = (RetainedSmallField.critKf hn Q OD E βo cZ gg UY U₀ F) (Sum.inr ⟨m, k⟩) := by
    funext H
    show RetainedSmallField.KCube Q OD E βo m k cZ (bgHc Q (Nat.succ_le_of_lt hn) ggb Ub m k)
        (bgΘc Q (Nat.succ_le_of_lt hn) ggb Ub m k) (RetainedSmallField.formProj hG H) =
      RetainedSmallField.critK Q OD E βo m k cZ (gg m k) UY U₀ F H
    rw [RetainedSmallField.critK_bg2 Q OD E βo m k cZ (gg m k) (hgJ m k) UY U₀ Ub F H
      (fun μ x hx => hUY μ x (hkp hx.1) (hkp hx.2)) (fun μ x hx => hU₀ μ x (hkp hx.1) (hkp hx.2))
      (fun μ x hx => hF μ x (hkp hx.1) (hkp hx.2))]
    unfold bgHc bgΘc RetainedSmallField.cubeTheta
    rw [(hgb m k _ _ _).1, (hgb m k _ _ _).2]
  rw [hKeq]
  -- the hypotheses of `consTQ_bg_term`
  have hpY : ∀ μ x, (critP (TT) hG ((TT).ef ⁻¹' Yp) UY) μ x ∈ G.lieC := fun μ x => by
    show (if RetainedSmallField.IsInteriorBond (TT) ((TT).ef ⁻¹' Yp) μ x then current (aC (TT)) hG UY μ x else 0) ∈ G.lieC
    split_ifs
    · exact current_mem (aC (TT)) hG hUYG μ x
    · exact (G.lieCSubmodule hG).zero_mem
  have hJ : ∀ μ x, RetainedSmallField.IsInteriorBond (TT) ((TT).ef ⁻¹' ((RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) ∩ Yp)) μ x →
      (critP (TT) hG ((TT).ef ⁻¹' Yp) UY) μ x = qb.J μ x := fun μ x hx => by
    have hxW : RetainedSmallField.IsInteriorBond (TT) ((TT).ef ⁻¹' (RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))) μ x :=
      isInteriorBond_mono (Set.preimage_mono Set.inter_subset_left) hx
    have hxY : RetainedSmallField.IsInteriorBond (TT) ((TT).ef ⁻¹' Yp) μ x :=
      isInteriorBond_mono (Set.preimage_mono Set.inter_subset_right) hx
    show (if RetainedSmallField.IsInteriorBond (TT) ((TT).ef ⁻¹' Yp) μ x then current (aC (TT)) hG UY μ x else 0) = qb.J μ x
    rw [ite_eq_left hxY, hqbJ μ x hxW]
    exact current_eq_of_interior (TT) hG (fun ν y hy hy' => hUY ν y hy hy') hx
  have hYc : centreYc S n mw hmw' hC ((consCc S n mw hmw' hC hmn) (Sum.inr ⟨m, k⟩)) ⊆ centreYc S n mw hmw' hC Y₀ := fun x hx => by
    obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.1 hx
    exact Set.mem_iUnion₂.2 ⟨c, hiY hc, hxc⟩
  refine consTQ_bg_term S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g hn hlev h3L hR8 hcO hκ hc₁₂
    hSEH hSE0 hSET hM3 ((consCc S n mw hmw' hC hmn) (Sum.inr ⟨m, k⟩)) Y₀ (Y₀ \ (consCc S n mw hmw' hC hmn) (Sum.inr ⟨m, k⟩)) hiY Finset.sdiff_subset (hPF _) UY
    (critP (TT) hG ((TT).ef ⁻¹' Yp) UY) hpY qb hOkb ((RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y)) ∩ Yp) hYW
    (fun μ x h1 h2 => (hUY μ x h1 h2).trans (by rw [hqbU])) (hadmY.mono (Set.preimage_mono Set.inter_subset_left))
    (hadmb.mono (Set.preimage_mono hY0W)) hJ A AT hA (fun hσ => hsm _ _ ?_)
    ((RetainedSmallField.cube4_sub_cube0 S ((Nat.lt_succ_iff.1 m.2).trans hn.le) k.1).trans hkp) _
    (fun X => RetainedSmallField.critK_formP (Nat.succ_le_of_lt hn) hRS hΩ2 hLS Q OD E βo m k cZ (gg _ k) UY U₀ F
      (fun x hx => hx) X)
  have hfin : finT (liftF (centreSigma0 S n mw hmw' hC hmn ((consCc S n mw hmw' hC hmn) (Sum.inr ⟨m, k⟩))) (Y₀ \ (consCc S n mw hmw' hC hmn) (Sum.inr ⟨m, k⟩))) ⊆ Y₀ := by
    have e : finT (liftF (centreSigma0 S n mw hmw' hC hmn ((consCc S n mw hmw' hC hmn) (Sum.inr ⟨m, k⟩))) (Y₀ \ (consCc S n mw hmw' hC hmn) (Sum.inr ⟨m, k⟩))) =
        Y₀ \ (consCc S n mw hmw' hC hmn) (Sum.inr ⟨m, k⟩) := by unfold finT; exact map_liftF hσ
    rw [e]
    exact Finset.sdiff_subset
  exact (ysigma_sub_centre S n mw hmw' hC hYc hfin).trans (Set.preimage_mono hY0W)

end RetainedUnit
end CoreLean
