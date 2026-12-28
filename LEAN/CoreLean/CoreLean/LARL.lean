module

public import CoreLean.LAFourthSum
public import CoreLean.LAIIFC1
public import CoreLean.LAIII38

@[expose] public section

/-! # `prop:localised-action`(iii), the part of `remainder_local`

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "(iii): the form `𝒬`" and the bound of `𝐕_J`, at a quadruple
`q₁ = Quad.move U v` admissible on `Y(Y)`: the part of `localised_action_iii_pair` which does not involve the
constituents, shared with `prop:localised-action`(vi). For `0 < ε ⩽ r_*/2` with `(1 + K)ε ⩽ a₇` and `g‖A‖ ⩽ ε`:
* the data `𝔟(B)` at every quadruple admissible on `Y(σ)`, for `g‖B‖ ⩽ ε`, are bounded by `F_𝔟(ε)` (`rows_quad_data`(i),
  `rowF_mono`);
* `𝐕_g(Y; q₁, A) = ½Σ_{b,b'}𝒬(Y; A)(b, b')(A(b), A(b'))` and the bound of `𝒬` (`remainder_local`(iii),
  `form_bound_of_rl`);
* `|𝐕_J(Y; q₁, A)| ⩽ K_J εe^{16κ}e^{−(4/5)κd_n(Y)}` (`vj_decay`);
* at `g‖A‖ < ε`, the continuity in `g` of `𝐕_g` and `𝐕_J` (`remainder_local`(ii) at `g = 1` with the scaling (iv)),
  and of the data at `g‖B‖ < ε` (`rows_quad_data`(ii)).
* `localised_action_rl`. -/

open Set Filter Topology Metric
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC


/-- **The part of `remainder_local` of `prop:localised-action`(iii)** (see the module documentation). -/
theorem localised_action_rl (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ)
    (hrM : 0 < rM) (βh : ℝ) :
    ∃ (c₀r Krl cm cQ CJ₁ CJ₂ CdJ cr Cb : ℝ),
      0 < c₀r ∧ 0 < cm ∧ 0 < cQ ∧ 0 ≤ CJ₁ ∧ 0 ≤ CJ₂ ∧ 0 ≤ CdJ ∧ 1 ≤ Krl ∧ 0 < cr ∧ 0 ≤ Cb ∧
    ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (_hj : n < S.k) (mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
      (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)],
    -- the sizes of `remainder_local` and of `rows_quad_data`
    (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (TT).R →
    2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R → 22 * S.L ^ mw < S.L ^ S.mM →
    ∀ {RW : ℕ} {ccube cE γ : ℝ} {RX : ℕ},
    (∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh q 0 ⊆ QSmall G c₀r 9 q) →
    (∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh q 0 ⊆ QSmall G cr 9 q) →
    IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh) →
    ∀ {κp B δ θ : ℝ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
      {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
      {ω0 : I0 → RWalk hD RW}
      {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
      {ωT : IT → RWalk hD RW}
      {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
        Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
      {c₁₂ C₁₉ a₃ a₅ : ℝ},
    (∀ Yc, PFConclusions hG S.mM n Yc κp βh B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅) → 0 < κp →
    2 ≤ S.L → 2 * S.L ≤ S.R * S.L ^ S.mM → (TT).L ≤ (TT).R * (TT).L ^ (TT).mM → 0 < θ →
    (TT).toContSeq.r1 (1 / 4) θ ≤ ((((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)) → 0 ≤ C₁₉ →
    6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM →
    66 * S.L ^ mw ≤ S.L ^ S.mM → 1 ≤ (oldSeq S n).mM →
    ((oldSeq S n).L : ℝ) < (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) →
    1 ≤ (oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM →
    Real.exp (-(θ / 4 * ((((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)))) * ((S.L : ℝ) ^ 8) ≤ 1 →
    ∀ {κ₁ : ℝ}, 2 ≤ κ₁ → κp = κ₁ + 1 / 2 → 0 < c₁₂ → ∀ {a₄ B_H : ℝ}, 0 < a₄ → 0 ≤ B_H →
    γ ≤ (rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ βh a₄ B_H κ₁) →
    ∀ (hmn : S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ), 0 < g →
    ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
    ∀ (Y : Finset (Tor (ellT (TT).L (TT).mT))),
    -- the quadruple `q₁`, admissible on `Y(Y)`
    ∀ (U : Config N (SequenceAverages.N0 (TT)))
      (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
        Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))),
      LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
        ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) (Quad.move U v) →
    ∀ {κ : ℝ}, 0 ≤ κ → 4 * κ ≤ κ₁ - 2 → ∀ qM : ℕ, 4 ≤ qM →
    ∀ ε : ℝ, 0 < ε → ε ≤ rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ βh a₄ B_H κ₁ / 2 →
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ε ≤ a7 (hS S) rM →
    ∀ A : Form1 N (nn (hS S) S.mT S.k n), ‖(g : ℂ) • A‖ ≤ ε →
      Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset → Y.Nonempty →
      RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y) →
      -- the data at the admissible quadruples
      (∀ (U' : Config N (SequenceAverages.N0 (TT)))
        (v' : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
        Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
        (B' : Form1 N (nn (hS S) S.mT S.k n)), ‖(g : ℂ) • B'‖ ≤ ε →
        ∀ {Yc : Set (Tor (ellT (TT).L (TT).mT))} {σ : Finset (Tor (ellT (TT).L (TT).mT))},
        WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
          (YSigma (S := TT) S.mM n Yc ↑σ) (Quad.move U' v') →
        retainedTripleSetLayerNorm (S := TT) (ZSigma hD S.mM n Yc ↑σ) (fun _ => 1)
          (rowsOf (ZSigma hD S.mM n Yc ↑σ) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v') B')) ≤
          rowF hG (hS S) rM Cb ε) ∧
      0 ≤ rowF hG (hS S) rM Cb ε ∧
      -- the quadratic form of `𝐕_g`
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n)
          (Quad.move U v) Y A =
          1 / 2 * ∑ b, ∑ b', VgQForm S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n)
            (Quad.move U v) Y A b b' (A b) (A b') ∧
      -- the bound of `𝒬`
      (∀ b b', ‖VgQForm S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n)
          (Quad.move U v) Y A b b'‖ ≤
        243 * ((crlRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ βh a₄ B_H))⁻¹ ^ 3 *
            (16 * (252 * 16 * (Real.sqrt N * (10 * cQ) + 10 * (1 / 512)) * (1 / 512 / 5) * (S.L : ℝ) ^ 12) *
              Real.exp 256 + 1 * (3 * (2 * (hS S : ℝ) + 1) ^ 4) * Real.exp 32) *
          Real.exp (640 * κ₁) * ε * ((S.L : ℝ) ^ S.mM) ^ qM *
          Real.exp (-(2 * κ * (RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y) + Y.card)))) ∧
      -- the bound of `𝐕_J`
      ‖VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) (Quad.move U v) Y A‖ ≤
        128 * ((S.L : ℝ) ^ S.mM) ^ 4 * (3 / 2 * detK hG * 2 * Lr (hS S) ^ 3 * 4 * Cul (hS S) rM *
          (1 + 2 * Lr (hS S) ^ 3 * CJ₁) + CdJ * ((1 + 2 * Lr (hS S) ^ 3 * CJ₂) +
          2 * Lr (hS S) ^ 3 * Cul (hS S) rM * (1 + 2 * Lr (hS S) ^ 3 * CJ₂) ^ 2)) * ε * Real.exp (16 * κ) *
          Real.exp (-(4 / 5 * κ * RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y))) ∧
      -- the continuity in `g` at `g‖A‖ < ε`, and of the data at `g‖B‖ < ε`
      (‖(g : ℂ) • A‖ < ε →
        ContinuousAt (fun g' : ℝ => VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g' (yUnion S n)
          (Quad.move U v) Y A) g ∧
        ContinuousAt (fun g' : ℝ => VJQ S n mw hmw' hC hG cset bset rM g' (rUnion S n) (Quad.move U v) Y A) g) ∧
      ∀ (U' : Config N (SequenceAverages.N0 (TT)))
        (v' : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
        Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
        {Yc : Set (Tor (ellT (TT).L (TT).mT))} {σ : Finset (Tor (ellT (TT).L (TT).mT))},
        WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
          (YSigma (S := TT) S.mM n Yc ↑σ) (Quad.move U' v') →
        ∀ B : Form1 N (nn (hS S) S.mT S.k n), ‖(g : ℂ) • B‖ < ε →
        ContinuousAt (fun g' : ℝ => rowsOf (ZSigma hD S.mM n Yc ↑σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g' (Quad.move U' v') B)) g := by
  obtain ⟨c₀r, Krl, cm, cQ, CJ₁, CJ₂, CdJ, hc₀r, hcm, hcQ, hCJ₁, hCJ₂, hCdJ, -, hK1, hRL⟩ :=
    remainder_local G hG hGc hconn hN h h28 rM hrM
  obtain ⟨cr, Cb, hcr, hCb, HD⟩ := WalkFamilies.rows_quad_data G hGc hN h h28 rM hrM
  refine ⟨c₀r, Krl, cm, cQ, CJ₁, CJ₂, CdJ, cr, Cb, hc₀r, hcm, hcQ, hCJ₁, hCJ₂, hCdJ, hK1, hcr, hCb, ?_⟩
  intro S hSh n hj mw hmw' hC hM hR ΩD hD hWD hlev hR2 hRM hML3w hR8 h22 RW ccube cE γ RX hQS hQSr hLD κp B δ θ IH I0 IT ωH
    KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκp0 hL2 hRMS hRMT hθ hr14 hC₁₉ hM6o h66 hmMo hLRo hRLo hexpθ κ₁ hκ₁2 hκp
    hc₁₂ a₄ B_H ha₄ hBH hγ hmn g hg cset bset hcO hbO Y U v hv hskew hadm₁ κ hκ0 hκ4 qM hqM ε hε hεr ha7ε A hA hYL
    hYne hYd
  -- the data at a quadruple admissible on `Y(σ)` (`rows_quad_data`(i), `rowF_mono`)
  have hCbK : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb := by have := (Lr_pos (hS S)).le; positivity
  have hdata : ∀ (U : Config N (SequenceAverages.N0 (TT)))
      (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
        Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
      (B' : Form1 N (nn (hS S) S.mT S.k n)), ‖(g : ℂ) • B'‖ ≤ ε →
      ∀ {Yc : Set (Tor (ellT (TT).L (TT).mT))} {σ : Finset (Tor (ellT (TT).L (TT).mT))},
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
        (YSigma (S := TT) S.mM n Yc ↑σ) (Quad.move U v) →
      retainedTripleSetLayerNorm (S := TT) (ZSigma hD S.mM n Yc ↑σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n Yc ↑σ) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) B')) ≤
        rowF hG (hS S) rM Cb ε := by
    intro U v B' hB' Yc σ had
    have hB1 : (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • B'‖ ≤ a7 (hS S) rM :=
      (mul_le_mul_of_nonneg_left hB' hCbK).trans ha7ε
    exact ((HD S hSh hj mw hmw' hC hD hlev hR2 hRM hML3w hR8 _ hQSr U v had cset bset hcO hG g).1 B' hB1).trans
      (rowF_mono hG (hS S) hrM hCb (norm_nonneg _) hB')
  have hrowF0 : 0 ≤ rowF hG (hS S) rM Cb ε := by
    unfold rowF
    have := (Lr_pos (hS S)).le
    have : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
    positivity
  -- `remainder_local` at this setting, at `q₁`, on `Y(Y)`
  obtain ⟨-, hiii, hquad, -⟩ := hRL S hSh hj mw hmw' hC hD hlev hR2 hRM hML3w hR8 h22 hQS hLD hPF hκp0 hL2 hRMS hRMT
    hθ hr14 hC₁₉ hM6o h66 hmMo hLRo hRLo hexpθ hκ₁2 hκp hc₁₂ ha₄ hBH hγ hmn g hg
  obtain ⟨hQb, hVJb, hVJ0⟩ := hiii _ _ hv hskew cset bset hcO hbO Y hadm₁
  obtain ⟨hVgQ, -, -⟩ := hquad _ _ hv hskew cset bset hcO hbO Y hadm₁
  -- the norms of `gA` and the radius `r_*`
  have hgn : ‖(g : ℂ)‖ = g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
  have hgA : ‖(g : ℂ) • A‖ = g * ‖A‖ := by rw [norm_smul, hgn]
  have hA' : g * ‖A‖ ≤ ε := hgA ▸ hA
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have hLr : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  have hcrl : 0 < crlRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ βh a₄ B_H := by
    have hc1' : 0 ≤ (TT).toContSeq.c1 (1 / 4) θ := by unfold Summation.ContSeq.c1; positivity
    exact crlOf_pos (by linarith only [hK1]) (by positivity) hCul (a7_pos hrM) (norm_nonneg _) hc₁₂ hcm
      (detK_pos hG).le hC₁₉ hc1' (by positivity) ha₄ hBH
  have hrs : 0 < rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ βh a₄ B_H κ₁ := mul_pos hcrl (Real.exp_pos _)
  have hAε : ‖(g : ℂ) • A‖ < rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ βh a₄ B_H κ₁ := by
    linarith only [hA, hεr, hrs]
  -- `d_n(Y) ⩽ #(Y)`
  have hDY : RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y) ≤ (Y.card : ℝ) := by
    have hne : (centreYc S n mw hmw' hC Y).Nonempty := by
      obtain ⟨c, hc⟩ := hYne
      have hcc : c ∈ cell (piSide (S := TT) S.mM n) c := by
        rw [mem_cell, sub_self, norm_zero]; exact div_nonneg (piSide_pos (S := TT) S.mM n).le (by norm_num)
      exact ⟨c, Set.mem_iUnion₂.2 ⟨c, hc, hcc⟩⟩
    have h := PairTerms.linearSize_le_card (S := S) (Nat.le_of_succ_le hj) hYd hne (C := Y)
      (fun c hc => (lat_piSide_finite (S := TT) hmn).mem_toFinset.1 (hYL hc)) rfl
    exact le_trans h ((sub_le_self _ zero_le_one).trans_eq rfl)
  have hCbK' : 0 < 1 + 2 * Lr (hS S) ^ 3 * Cb := by have := (Lr_pos (hS S)).le; positivity
  have hcA : ∀ B : Form1 N (nn (hS S) S.mT S.k n),
      ContinuousAt (fun g' : ℝ => ((0 : ℂ), ((g' : ℂ) • B))) g := fun B =>
    continuousAt_const.prodMk (Complex.continuous_ofReal.continuousAt.smul continuousAt_const)
  have hrows : ∀ (U : Config N (SequenceAverages.N0 (TT)))
      (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
        Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
      {Yc : Set (Tor (ellT (TT).L (TT).mT))} {σ : Finset (Tor (ellT (TT).L (TT).mT))},
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
        (YSigma (S := TT) S.mM n Yc ↑σ) (Quad.move U v) →
      ∀ B : Form1 N (nn (hS S) S.mT S.k n), ‖(g : ℂ) • B‖ < ε →
      ContinuousAt (fun g' : ℝ => rowsOf (ZSigma hD S.mM n Yc ↑σ)
        (rowsQ S n mw hmw' hC hG cset bset rM g' (Quad.move U v) B)) g := by
    intro U v Yc σ had B hB
    have hB1 : (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖((1 : ℝ) : ℂ) • ((g : ℂ) • B)‖ < a7 (hS S) rM := by
      rw [Complex.ofReal_one, one_smul]
      exact (mul_lt_mul_of_pos_left hB hCbK').trans_le ha7ε
    have han := (HD S hSh hj mw hmw' hC hD hlev hR2 hRM hML3w hR8 _ hQSr U v had cset bset hcO hG 1).2
      (W := ℂ) 0 ((g : ℂ) • B) hB1
    refine (han.continuousAt.comp_of_eq (hcA B) rfl).congr (Filter.Eventually.of_forall fun g' => ?_)
    simp only [Function.comp_apply, zero_apply, add_zero, Complex.ofReal_one, one_smul, rowsQ]
    rfl
  refine ⟨hdata, hrowF0, ?_, fun b b' => ?_, ?_, ?_, fun U' v' Yc σ had B hB => hrows U' v' had B hB⟩
  · exact hVgQ A (by rw [Metric.mem_ball, dist_zero_right, hgn, lt_div_iff₀ hg]; linarith only [hA', hεr, hrs])
  · -- `𝒬`: `remainder_local`(iii) at `g‖A‖ ⩽ ε ⩽ r_*/2`, and `form_bound_of_rl`
    have hA2 : ‖A‖ ≤ rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ βh a₄ B_H κ₁ / ‖(g : ℂ)‖ / 2 := by
      rw [hgn, div_div, le_div_iff₀ (by positivity)]
      linarith only [hA', hεr]
    have hKQ : 0 ≤ 243 * ((crlRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ βh a₄ B_H))⁻¹ ^ 3 *
        (16 * (252 * 16 * (Real.sqrt N * (10 * cQ) + 10 * (1 / 512)) * (1 / 512 / 5) * (S.L : ℝ) ^ 12) *
          Real.exp 256 + 1 * (3 * (2 * (hS S : ℝ) + 1) ^ 4) * Real.exp 32) := by
      generalize crlRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ βh a₄ B_H = r at hcrl ⊢
      positivity
    exact form_bound_of_rl hKQ (mul_nonneg hg.le (norm_nonneg A)) hA'
      (one_le_pow₀ (by exact_mod_cast (le_trans (by norm_num) hL2 : 1 ≤ S.L))) hqM hκ4 hκ0 hDY (Nat.cast_nonneg _)
      (hQb A hA2 b b')
  · -- `𝐕_J`: `|𝐕_J| ⩽ K_J g‖A‖ ⩽ K_J ε`, and `𝐕_J = 0` for `#(Y) > 16`
    have hKJ : 0 ≤ 128 * ((S.L : ℝ) ^ S.mM) ^ 4 * (3 / 2 * detK hG * 2 * Lr (hS S) ^ 3 * 4 * Cul (hS S) rM *
        (1 + 2 * Lr (hS S) ^ 3 * CJ₁) + CdJ * ((1 + 2 * Lr (hS S) ^ 3 * CJ₂) +
        2 * Lr (hS S) ^ 3 * Cul (hS S) rM * (1 + 2 * Lr (hS S) ^ 3 * CJ₂) ^ 2)) := by
      have hd := (detK_pos hG).le
      generalize detK hG = d at hd ⊢
      generalize Lr (hS S) = l at hLr ⊢
      generalize Cul (hS S) rM = u at hCul ⊢
      positivity
    exact vj_decay (norm_nonneg _) ((hVJb A hAε).trans (mul_le_mul_of_nonneg_left hA hKJ))
      (fun h16 => (congrArg (‖·‖) (hVJ0 (by exact_mod_cast h16) A)).trans norm_zero) hDY hκ0
  · -- the continuity in `g`: `remainder_local`(ii) at `g = 1` and the scaling (iv), `g'²𝐕_g(g'; A) = 𝐕_g(1; g'A)`,
    -- `𝐕_J(g'; A) = 𝐕_J(1; g'A)`, at `g' > 0`
    intro hAs
    have hsc : ∀ g' : ℝ, 0 < g' →
        (g' : ℂ) ^ 2 * VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g' (yUnion S n)
          (Quad.move U v) Y A =
          VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM 1 (yUnion S n)
            (Quad.move U v) Y
            ((g' : ℂ) • A) ∧
        VJQ S n mw hmw' hC hG cset bset rM g' (rUnion S n)
          (Quad.move U v) Y A =
          VJQ S n mw hmw' hC hG cset bset rM 1 (rUnion S n)
            (Quad.move U v) Y
            ((g' : ℂ) • A) := fun g' hg' => by
      obtain ⟨-, -, -, -, -, -, hs, -⟩ := hRL S hSh hj mw hmw' hC hD hlev hR2 hRM hML3w hR8 h22 hQS hLD hPF hκp0
        hL2 hRMS hRMT hθ hr14 hC₁₉ hM6o h66 hmMo hLRo hRLo hexpθ hκ₁2 hκp hc₁₂ ha₄ hBH hγ hmn g' hg'
      exact hs _ _ hv hskew cset bset hcO Y hadm₁ A
    have hlt : ‖((1 : ℝ) : ℂ) • ((g : ℂ) • A)‖ < rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ βh a₄ B_H κ₁ := by
      rw [Complex.ofReal_one, one_smul]
      linarith only [hAs, hεr, hrs]
    obtain ⟨hii, -⟩ := hRL S hSh hj mw hmw' hC hD hlev hR2 hRM hML3w hR8 h22 hQS hLD hPF hκp0 hL2 hRMS hRMT hθ hr14
      hC₁₉ hM6o h66 hmMo hLRo hRLo hexpθ hκ₁2 hκp hc₁₂ ha₄ hBH hγ hmn 1 one_pos
    have han := hii U v
      (W := ℂ) 0 (fun _ => by rw [zero_apply, add_zero]; exact hv)
      (fun _ μ ν x => by rw [zero_apply, add_zero]; exact hskew μ ν x) cset
      bset hcO hbO Y 0 (by rw [zero_apply, add_zero]; exact hadm₁) _ hlt
    refine ⟨?_, ?_⟩
    · refine (((Complex.continuous_ofReal.continuousAt.pow 2).inv₀
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hg.ne'))).mul
        (han.1.continuousAt.comp_of_eq (hcA A) rfl)).congr ((lt_mem_nhds hg).mono fun g' hg' => ?_)
      simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, zero_apply, add_zero]
      rw [← (hsc g' hg').1, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hg'.ne')),
        one_mul]
    · refine (han.2.continuousAt.comp_of_eq (hcA A) rfl).congr ((lt_mem_nhds hg).mono fun g' hg' => ?_)
      simp only [Function.comp_apply, zero_apply, add_zero]
      exact (hsc g' hg').2.symm


end RetainedUnit
end CoreLean

end
