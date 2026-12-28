module

public import CoreLean.LAIII32
public import CoreLean.SecondEntry19
public import CoreLean.LAIII27
public import CoreLean.LAIII25

@[expose] public section

/-! # `prop:localised-action`(iii): the constituent part of the potential at a quadruple

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds" and "the constituents
of the third kind": the three sums together bound the constituent part `𝐕_c(Y; A)` of the potential of a domain `Y`.

`VconsQ_le`: at the quadruple `Φ = Quad.move U v`, for functions `𝖪_𝔠` of the constituents with the hypotheses of
`sum_consTQ` (`ConsGood`), which vanish where the function of the partition vanishes on the set of the term, and with the
bounds `eq:constituent-direct` (`F_d`), `eq:constituent-action` (`F_a`), and `eq:constituent-cube` (`F_c`) at one size
`η₁ ⩾ η₀`, for a nonempty `Y` whose cells form a domain of `𝐃_n`,
`|𝐕_c(Y; A)| ⩽ (C₁F_d + C₂F_a + C₃F_c)η₁e^{−(4/5)κd_n(Y)}`. The third term of `VconsQ` is split by `first_part_le`
into the terms treated directly (`first_quad_le`) and the action terms treated directly (`second_quad_le`); the fourth is
`third_quad_le` with `d = d_n(Y) ⩽ #(Y)` (`PairTerms.linearSize_le_card`); and `e^{−κd} ⩽ e^{−(4/5)κd}`.
* `VconsQ_le`. -/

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

/-- **The constituent part of the potential at a quadruple** (see the module documentation). -/
theorem VconsQ_le {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    (hLoc : ∀ Yc, PFLocalisation hG S.mM n Yc κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (hMono : ∀ Yc, PFMono hG S.mM n Yc κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ
      (Quad.move U v))
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A c ∈ G.lieC)
    (h𝔟s : ∀ (Yc : Set (Tor (ellT (TT).L (TT).mT))) (σ : Finset (Tor (ellT (TT).L (TT).mT))),
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n Yc σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n Yc σ) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (OD : RetainedSmallField.OldTermData S n) (T : Finset (RetainedSmallField.OldTerm S))
    (hT : ∀ τ ∈ T, τ.Mem OD)
    (Kf : RetainedSmallField.ConsIdx S n → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hgood : ∀ i ∈ RetainedSmallField.consK12 OD T ∪ RetainedSmallField.consK3 S n,
      ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) A κ₁ κp
        (consCc S n mw hmw' hC hmn i) (Kf i))
    {Ub : Config N (SequenceAverages.N0 (TT))} (hUe : (Quad.move U v).U = Ub) (hUbG : ∀ μ x, Ub μ x ∈ G.carrier)
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hlayer : ∀ (Z : Set (Tor (ellT (TT).L (TT).mT))) c,
      rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hBb : ∀ (Z : Set (Tor (ellT (TT).L (TT).mT))) c,
      c.val.ac * ‖rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c‖ ≤ Bb)
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β)
    (hN4 : 4 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    (hn : n + 1 ≤ S.k) (hRS : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hML : S.L ^ 2 ≤ S.L ^ S.mM)
    -- the vanishing of the functions of the first two kinds
    (hK0d : ∀ j X z (i : RetainedSmallField.GIdx S n),
      (∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ X → RetainedSmallField.zetaSite i x = 0) →
      ∀ H, Kf (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i)) H = 0)
    (hK0a : ∀ j z (i : RetainedSmallField.GIdx S n),
      (∀ y ∈ DirectAction.cubeX S.L j z, RetainedSmallField.zetaSite i y = 0) →
      ∀ H, Kf (Sum.inl (RetainedSmallField.OldTerm.pair j z, i)) H = 0)
    -- the bounds of the functions of the three kinds at the size `η₁`
    {η₁ Fd Fa Fc κ : ℝ} (hη₁ : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η₁)
    (hFd : 0 ≤ Fd * η₁) (hFa : 0 ≤ Fa * η₁) (hFc : 0 ≤ Fc * η₁)
    (hKBd : ∀ j X z, RetainedSmallField.OldTerm.triple j X z ∈ T →
      ¬ RetainedSmallField.TreatedByBox S OD (.triple j X z) → ∀ (i : RetainedSmallField.GIdx S n)
      (H₀ : Form1 N (SequenceAverages.N0 (TT))), (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds (TT) X j Ub β
        (η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - topX S n X - 1)) H₀ →
      ‖Kf (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i)) H₀‖ ≤
        Fd * η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - topX S n X - 1) *
          Real.exp (-(κ * RetainedSmallField.linearSize S j X)))
    (hKBa : ∀ j z, RetainedSmallField.OldTerm.pair j z ∈ T →
      ¬ RetainedSmallField.TreatedByBox S OD (.pair j z) → ∀ (i : RetainedSmallField.GIdx S n)
      (H₀ : Form1 N (SequenceAverages.N0 (TT))), (∀ y ∈ DirectAction.cubeX S.L j z,
        sp (TT).L (TT).k j * ‖fun μ => H₀ μ y‖ ≤ ((TT).L : ℝ) ^ 2 *
          (η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - j - (OD.Nt + 3))) ∧
        sp (TT).L (TT).k j ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (PairConcrete.aC (TT)) Ub ι.1 (H₀ ι.2) y‖ ≤
          ((TT).L : ℝ) ^ 2 *
            (η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - j - (OD.Nt + 3)))) →
      ‖Kf (Sum.inl (RetainedSmallField.OldTerm.pair j z, i)) H₀‖ ≤
        Fa * η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - j - (OD.Nt + 3)))
    (hKBc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      Sum.inr ⟨m, k⟩ ∈ RetainedSmallField.consK3 S n → ∀ H₀ : Form1 N (SequenceAverages.N0 (TT)),
      (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds (TT) (RetainedSmallField.cube4 S m k.1) m Ub β
        (η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ ((n - m) - 3)) H₀ →
      ‖Kf (Sum.inr ⟨m, k⟩) H₀‖ ≤ Fc * η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ ((n - m) - 3))
    -- the numbers of the sums
    (hκ : 0 < κ) (hκp : 15 * κ + 1 ≤ κp - 1) (hκ20 : 2 + 2 ^ 8 ≤ κ / 20)
    (hκd : 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ / 10) (hκκ : 5 ^ 4 * (κ + 1 + Real.log 2) ≤ κp - 1)
    (hLω : (S.L : ℝ) ^ 4 * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ≤ 1 / 2)
    (Y : Finset (Tor (ellT (TT).L (TT).mT))) (hYL : Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset)
    (hYne : Y.Nonempty) (hYd : RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y)) :
    ‖VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v)
        (RetainedSmallField.consK12 OD T) (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn) Kf Y A‖ ≤
      (((2 * (2 * S.L ^ 2 + 3) ^ 4 + 1 : ℕ) : ℝ) * (Fd * η₁) * ((S.L ^ S.mM + 1) ^ 4 : ℕ) *
          (2 ^ 18 * Real.exp (2 ^ 9)) * Cdom * (16 * (3 * (S.L : ℝ) ^ 4) * ThetaC OD.Nt κ S.L) +
        ((4 ^ 4 * (2 * (S.L ^ 3 + 3) ^ 4 + 1) : ℕ) : ℝ) * (Fa * η₁) * Real.exp (256 * κp) *
          (16 * (S.L : ℝ) ^ (4 * S.mM) * ((OD.Nt + 3 + 2 : ℕ) * (S.L : ℝ) ^ (4 * (OD.Nt + 3)))) +
        Real.exp (14 ^ 4 * κp) * (4 ^ 4 * 5 * (S.L : ℝ) ^ 12 * (Fc * η₁))) *
        Real.exp (-(4 / 5 * κ * RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y))) := by
  set D := RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y) with hDd
  have hD0 : 0 ≤ D := RetainedSmallField.linearSize_nonneg' S n _
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  -- `d_n(Y) ⩽ #(Y)`
  have hDY : D ≤ (Y.card : ℝ) := by
    have hne : (centreYc S n mw hmw' hC Y).Nonempty := by
      obtain ⟨c, hc⟩ := hYne
      have hcc : c ∈ cell (piSide (S := TT) S.mM n) c := by
        rw [mem_cell, sub_self, norm_zero]; exact div_nonneg (piSide_pos (S := TT) S.mM n).le (by norm_num)
      exact ⟨c, Set.mem_iUnion₂.2 ⟨c, hc, hcc⟩⟩
    have h := PairTerms.linearSize_le_card (S := S) hnk hYd hne (C := Y)
      (fun c hc => (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (hYL hc)) rfl
    exact le_trans h ((sub_le_self _ zero_le_one).trans_eq rfl)
  have hgood12 : ∀ i ∈ RetainedSmallField.consK12 OD T,
      ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) A κ₁ κp
        (consCc S n mw hmw' hC hmn i) (Kf i) := fun i hi => hgood i (Finset.mem_union_left _ hi)
  have hgood3 : ∀ i ∈ RetainedSmallField.consK3 S n,
      ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U v) A κ₁ κp
        (consCc S n mw hmw' hC hmn i) (Kf i) := fun i hi => hgood i (Finset.mem_union_right _ hi)
  -- the three sums
  have hσ₀ : ∀ i, Y \ consCc S n mw hmw' hC hmn i ⊆ centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i) :=
    fun i => sdiff_sub_centreSigma0 S n mw hmw' hC hmn hYL (consCc_lat S n mw hmw' hC hmn i)
  have h1 := first_quad_le S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g U v A hPF hc₁₂
    hκ1 hκ₁ hv hskew h𝔟 OD T hT Y hYL hYd (fun _ _ => hadm.mono (Set.subset_univ _)) (fun _ _ => h𝔟s _ _) Kf
    (fun i hi => ConsGood.at S n mw hmw' hC (hgood12 i hi) (hσ₀ i)) hUe (fun _ _ _ _ γ' _ _ Z => ad_le_two_of_mem hUbG γ' Z) hC₁₉ hL h27 hθ hr hlayer hBb0 (fun _ _ => hBb _) hc1 hL9 hβ hN4
    hn hRS hΩ hML hK0d hη₁ hFd hKBd hκ hκp hκ20 hκd hLω
  have h2 := second_quad_le S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g U v A hPF hc₁₂
    hκ1 hκ₁ hv hskew h𝔟 OD T hT Y hYL hYd (fun _ _ _ => hadm.mono (Set.subset_univ _)) (fun _ _ _ => h𝔟s _ _) Kf
    (fun i hi _ => ConsGood.at S n mw hmw' hC (hgood12 i hi) (hσ₀ i)) hUe hC₁₉ hL h27 hθ hr hlayer hBb0 (fun _ _ _ => hBb _) hc1 hn hRS hΩ hML
    hK0a hη₁ hFa (fun j z h1 h2 _ => hKBa j z h1 h2) hκ.le (by linarith only [hκp, hκ]) hLω
  have h3 := third_quad_le S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g U v A (fun _ => hPF _) hc₁₂
    hκ1 hκ₁ hv hskew Y _ le_rfl (fun _ _ _ _ _ => hadm.mono (Set.subset_univ _)) h𝔟 (fun _ _ _ _ _ => h𝔟s _ _) Kf
    (fun Y₀ hY₀ i hi _ => ConsGood.at S n mw hmw' hC (hgood3 i hi) (sdiff_sub_centreSigma0 S n mw hmw' hC hmn
      (Finset.mem_powerset.1 (Finset.mem_filter.1 hY₀).1) (consCc_lat S n mw hmw' hC hmn i))) hUe
    (fun _ _ _ _ _ _ γ' _ _ Z => ad_le_two_of_mem hUbG γ' Z) hC₁₉ hL h27
    hθ hr hlayer hBb0 (fun _ _ _ _ _ => hBb _) hc1 hL9 hβ hN4 hn hRS hΩ hη₁ hFc (fun _ _ m k hmk _ => hKBc m k hmk) hκ.le hκκ hLω hD0 hDY
  have hsplit := first_part_le S n mw hmw' hC hmn OD T Y
    (fun i σ => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM g
      (Quad.move U v) (Kf i) σ A)
  -- `e^{−κd} ⩽ e^{−(4/5)κd}`
  have hexp : Real.exp (-(κ * D)) ≤ Real.exp (-(4 / 5 * κ * D)) := by
    refine Real.exp_le_exp.2 ?_
    have : 0 ≤ κ * D := mul_nonneg hκ.le hD0
    linarith only [this]
  set C₁ := ((2 * (2 * S.L ^ 2 + 3) ^ 4 + 1 : ℕ) : ℝ) * (Fd * η₁) * ((S.L ^ S.mM + 1) ^ 4 : ℕ) *
    (2 ^ 18 * Real.exp (2 ^ 9)) * Cdom * (16 * (3 * (S.L : ℝ) ^ 4) * ThetaC OD.Nt κ S.L) with hC₁
  set C₂ := ((4 ^ 4 * (2 * (S.L ^ 3 + 3) ^ 4 + 1) : ℕ) : ℝ) * (Fa * η₁) * Real.exp (256 * κp) *
    (16 * (S.L : ℝ) ^ (4 * S.mM) * ((OD.Nt + 3 + 2 : ℕ) * (S.L : ℝ) ^ (4 * (OD.Nt + 3)))) with hC₂
  set C₃ := Real.exp (14 ^ 4 * κp) * (4 ^ 4 * 5 * (S.L : ℝ) ^ 12 * (Fc * η₁)) with hC₃
  have hC₂0 : 0 ≤ C₂ := by
    have : 0 ≤ ((4 ^ 4 * (2 * (S.L ^ 3 + 3) ^ 4 + 1) : ℕ) : ℝ) * (Fa * η₁) := mul_nonneg (Nat.cast_nonneg _) hFa
    positivity
  have hC₃0 : 0 ≤ C₃ := by
    have : 0 ≤ 4 ^ 4 * 5 * (S.L : ℝ) ^ 12 * (Fc * η₁) := mul_nonneg (by positivity) hFc
    positivity
  have hE := Real.exp_pos (-(4 / 5 * κ * D))
  have e2 : C₂ * Real.exp (-(κ * D)) ≤ C₂ * Real.exp (-(4 / 5 * κ * D)) := mul_le_mul_of_nonneg_left hexp hC₂0
  have e3 : C₃ * Real.exp (-(κ * D)) ≤ C₃ * Real.exp (-(4 / 5 * κ * D)) := mul_le_mul_of_nonneg_left hexp hC₃0
  unfold VconsQ Vcons
  calc _ ≤ _ := norm_add_le _ _
    _ ≤ (C₁ * Real.exp (-(4 / 5 * κ * D)) + C₂ * Real.exp (-(κ * D))) + C₃ * Real.exp (-(κ * D)) :=
        add_le_add (hsplit.trans (add_le_add h1 h2)) h3
    _ ≤ (C₁ + C₂ + C₃) * Real.exp (-(4 / 5 * κ * D)) := by
        rw [add_mul, add_mul]; linarith only [e2, e3]

end RetainedUnit
end CoreLean

end
