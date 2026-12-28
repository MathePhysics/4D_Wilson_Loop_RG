module

public import CoreLean.LAIII17
public import CoreLean.LAIII30
public import CoreLean.LAIII31

@[expose] public section

/-! # `prop:localised-action`(iii): the constituents of the second kind at a quadruple

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds", the action terms
`τ = (j, z)` treated directly: the sites of the cube `X'` lie in `Ω_{j−1}` and in blocks of the scales between `j − 1`
and `i_{X'}`, "`a_j‖𝓗‖_∞` and `a_j²‖∇_𝐔𝓗‖_∞` are at most `h' ≔ L²η₀ω_M^{max{0, n − i_{X'} − 1}}` on `X'`",
`eq:constituent-action`, and the sum over the action terms treated directly.

`second_quad_le`: at the quadruple `Φ = Quad.move U v`, admissible on the sets `Y(Y ∖ X̂')`, for functions `𝖪_{((j,z),□)}` which vanish when `ζ_□` vanishes
on `X'` and are bounded by `F_a η₁ω^{n−j−(N_t+3)}` at the fields with `a_j‖𝓗(y)‖, a_j²‖∇_U𝓗(y)‖ ⩽ L²η₁ω^{n−j−(N_t+3)}`
at the sites `y` of `X'`, `η₁ ⩾ η₀`, the sum over the action terms treated directly with `X̂' ⊂ Y` of
`Σ_□|f_{((j,z),□),Y}|` is at most the bound of `sum_pairs_le` with `A = C'_𝒢F_aη₁`: the sites of `X'` have scales between
`j − 1` (`cubeX_sub_omega`) and `j + N_t + 2` (`scale_pair_le`, `mem_Omega_sc_walk`), which is the core's
`i_{X'} ⩽ j + N_t + 2`; each `|f_{((j,z),□),Y}| ⩽ F_aη₁ω^{n−j−(N_t+3)}e^{−(κ_p−1)#(Y∖X̂')}` (`consTQ_bound_sites` with
`i = j − 1`), the indices with `ζ_□ = 0` on `X'` give `0` (`consTQ_zero`), and at most `C'_𝒢` indices remain
(`sum_index_pair`).
* `second_quad_le`. -/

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

/-- **The constituents of the second kind at a quadruple** (see the module documentation). -/
theorem second_quad_le {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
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
    -- the admissibility and the data on the sets `Y(Y ∖ X̂')` of the constituents
    (hadm : ∀ i ∈ RetainedSmallField.consK12 OD T, consCc S n mw hmw' hC hmn i ⊆ Y →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
          ((Y \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT)))) (Quad.move U v))
    (h𝔟s : ∀ i ∈ RetainedSmallField.consK12 OD T, consCc S n mw hmw' hC hmn i ⊆ Y →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm
        (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ((Y \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
        (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ((Y \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂)
    (Kf : RetainedSmallField.ConsIdx S n → Form1 N (SequenceAverages.N0 (TT)) → ℂ)
    (hgood : ∀ i ∈ RetainedSmallField.consK12 OD T, consCc S n mw hmw' hC hmn i ⊆ Y →
      ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move U v) A κ₁
        (consCc S n mw hmw' hC hmn i) (Kf i) (Y \ consCc S n mw hmw' hC hmn i))
    {Ub : Config N (SequenceAverages.N0 (TT))} (hUe : (Quad.move U v).U = Ub)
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
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2))
    (hn : n + 1 ≤ S.k) (hRS : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hML : S.L ^ 2 ≤ S.L ^ S.mM)
    -- the functions of the constituents of the second kind: vanishing and `eq:constituent-action`
    (hK0 : ∀ j z (i : RetainedSmallField.GIdx S n),
      (∀ y ∈ DirectAction.cubeX S.L j z, RetainedSmallField.zetaSite i y = 0) →
      ∀ H, Kf (Sum.inl (RetainedSmallField.OldTerm.pair j z, i)) H = 0)
    {η₁ Fa : ℝ} (hη₁ : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η₁)
    (hFa : 0 ≤ Fa * η₁)
    (hKB : ∀ j z, RetainedSmallField.OldTerm.pair j z ∈ T →
      ¬ RetainedSmallField.TreatedByBox S OD (.pair j z) →
      hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) ⊆ Y → ∀ (i : RetainedSmallField.GIdx S n)
      (H₀ : Form1 N (SequenceAverages.N0 (TT))), (∀ y ∈ DirectAction.cubeX S.L j z,
        sp (TT).L (TT).k j * ‖fun μ => H₀ μ y‖ ≤ ((TT).L : ℝ) ^ 2 *
          (η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - j - (OD.Nt + 3))) ∧
        sp (TT).L (TT).k j ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (PairConcrete.aC (TT)) Ub ι.1 (H₀ ι.2) y‖ ≤
          ((TT).L : ℝ) ^ 2 *
            (η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - j - (OD.Nt + 3)))) →
      ‖Kf (Sum.inl (RetainedSmallField.OldTerm.pair j z, i)) H₀‖ ≤
        Fa * η₁ * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ^ (n - j - (OD.Nt + 3)))
    -- the numbers of the sum over the action terms
    {κ : ℝ} (hκ : 0 ≤ κ) (hκp : κ + 1 ≤ κp - 1)
    (hLω : (S.L : ℝ) ^ 4 * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ≤ 1 / 2) :
    ∑ τ ∈ T.filter (IsPairIn S n mw hmw' hC hmn OD Y),
        ∑ i, ‖consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn (Sum.inl (τ, i)))
          cset bset rM g (Quad.move U v) (Kf (Sum.inl (τ, i)))
          (Y \ consCc S n mw hmw' hC hmn (Sum.inl (τ, i))) A‖ ≤
      ((4 ^ 4 * (2 * (S.L ^ 3 + 3) ^ 4 + 1) : ℕ) : ℝ) * (Fa * η₁) * Real.exp (256 * κp) *
        (16 * (S.L : ℝ) ^ (4 * S.mM) * ((OD.Nt + 3 + 2 : ℕ) * (S.L : ℝ) ^ (4 * (OD.Nt + 3)))) *
        Real.exp (-(κ * RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y))) := by
  set ω := Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) with hωd
  have hω0 : 0 ≤ ω := (Real.exp_pos _).le
  have hCG : (0 : ℝ) ≤ ((4 ^ 4 * (2 * (S.L ^ 3 + 3) ^ 4 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM2 : 2 ≤ S.L ^ S.mM := by
    have h3 := S.three_le_L
    exact (le_trans (by omega) (Nat.le_self_pow (by norm_num) S.L)).trans hML
  refine sum_pairs_le S n mw hmw' hC hmn hn hML OD T hT Y hYL hYd hκ hκp hω0 hLω (mul_nonneg hCG hFa) _
    (fun τ => Finset.sum_nonneg fun i _ => norm_nonneg _) ?_
  intro j z hτT hnot hXY
  have hτ := hT _ hτT
  have hj1 : 1 ≤ j := hτ.1
  have hjn : j ≤ n := hτ.2.1
  set σY := Y \ hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) with hσY
  set B := Fa * η₁ * ω ^ (n - j - (OD.Nt + 3)) * Real.exp (-(κp - 1) * (σY.card : ℝ)) with hBd
  have hB0 : 0 ≤ B := by
    rw [hBd]
    have := pow_nonneg hω0 (n - j - (OD.Nt + 3))
    positivity
  -- the centre lies on the lattice of `π_n`
  have hCL : ((hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) :
      Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))) ⊆
      Lat (ellT (TT).L (TT).mT) (piSide (S := TT) S.mM n) := fun c hc =>
    (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (hatCells_sub S n mw hmw' hC hmn _ hc)
  -- the scales of the sites of `X'` lie between `j − 1` and `j + N_t + 2`
  have hsites : ∀ x ∈ (DirectAction.cubeX S.L j z : Set (Site (SequenceAverages.N0 (TT)))),
      j - 1 ≤ ((TT).toDomSeq).sc x ∧ ((TT).toDomSeq).sc x ≤ j + OD.Nt + 2 := fun x hx => by
    obtain ⟨hxΩ, hxn⟩ := mem_Omega_sc_walk S n mw hmw' hC x
    exact ⟨le_sc_walk S n mw hmw' hC (by omega) (RetainedSmallField.cubeX_sub_omega S hn hRS hML OD hτ hx),
      RetainedSmallField.scale_pair_le S hn hRS OD hnot hM2 hxn hx hxΩ⟩
  have he : n - (j + OD.Nt + 2) - 1 = n - j - (OD.Nt + 3) := by omega
  have hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb * ω ^ (n - (j + OD.Nt + 2) - 1) ≤
      η₁ * ω ^ (n - j - (OD.Nt + 3)) := by
    rw [he]; exact mul_le_mul_of_nonneg_right hη₁ (pow_nonneg hω0 _)
  have hj' : j - 1 + 1 = j := Nat.sub_add_cancel hj1
  -- the indices: at most `C'_𝒢`
  refine (RetainedSmallField.sum_index_pair S hn hRS hΩ hML OD hτ _ hB0 fun i => ?_).trans (le_of_eq ?_)
  · split_ifs with hlive
    · have hmem : Sum.inl (RetainedSmallField.OldTerm.pair j z, i) ∈ RetainedSmallField.consK12 OD T :=
        Finset.mem_map_of_mem _ (Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hτT, hnot⟩, Finset.mem_univ _⟩)
      -- the centre of the constituent is `X̂'`
      have hcc : consCc S n mw hmw' hC hmn (Sum.inl (RetainedSmallField.OldTerm.pair j z, i)) =
          hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) := rfl
      have hadm' := hadm _ hmem hXY
      have h𝔟s' := h𝔟s _ hmem hXY
      have hBb' := hBb _ hmem hXY
      have hgood' := hgood _ hmem hXY
      rw [hcc] at hadm' h𝔟s' hBb' hgood'
      refine consTQ_bound_sites S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn _ cset bset rM g U v
        (Kf (Sum.inl (RetainedSmallField.OldTerm.pair j z, i))) A (hPF _) hc₁₂ hκ1 hκ₁ hv hskew h𝔟 σY
        (sdiff_sub_centreSigma0 S n mw hmw' hC hmn hYL hCL) hadm' h𝔟s' hgood' hUe hC₁₉ hL h27 hθ hr
        (hlayer _) hBb0 hBb' hc1 (i := j - 1) _ hsites hη (fun H₀ hH₀ => hKB j z hτT hnot hXY i H₀ ?_)
      intro y hy
      have h := hH₀ y hy
      rw [hj'] at h
      exact h
    · push Not at hlive
      rw [consTQ_zero S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn _ cset bset rM g _ _ (hK0 j z i hlive) _ A,
        norm_zero]
  · rw [hBd, neg_mul (κp - 1)]; ring

end RetainedUnit
end CoreLean
