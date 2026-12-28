module

public import CoreLean.LAIII1
public import CoreLean.RemLocalWrap
public import CoreLean.RemRowsSmall
public import CoreLean.LAIII37

@[expose] public section

/-! # `prop:localised-action`(iii) at the background

BALABAN_CORE.tex, `prop:localised-action`(iii): "At the background […] `𝐕(Y; ·) = ½⟨A, 𝒬(Y; A)A⟩ + 𝐕''(Y; ·)`, with a
symmetric operator `𝒬(Y; A)` and a function `𝐕''` […], and
`‖𝒬(Y; A)(b, b')‖ ⩽ C₁₀ε^f M^q e^{−2κ(d_n(Y) + #(Y))}`, `|𝐕''(Y; ·)| ⩽ C₁₀E₀ε^f M^q e^{−(4/5)κd_n(Y)}`
(`eq:localised-action-bounds`)"; proof, "(iii): the form `𝒬`", "the constituents of the first two kinds", "the
constituents of the third kind", "conclusion".

`localised_action_iii_bg`: with constants uniform in the setting, at the background quadruple `q_b = Quad.move U' v`
of `remainder_local` with the coordinate setting `σ` of the step (`V^{ref} = Mⁿ(U)`), for every `ε > 0` below the radius
`r_*/2` of `remainder_local`, with `(1 + K)ε ⩽ a₇` and `e^{112κ_p}C_Bε ⩽ c₁₂` (`C_B` of `rows_linear`), and every size
`η₁ ⩾ 20C₁₉c₁e^{112κ_p}C_Bε` with the conditions of `VconsQ_bg`, for every `A` with `g‖A‖ ⩽ ε` and every nonempty `Y`
whose cells form a domain of `𝐃_n`:
* `𝐕_g(Y; A) = ½Σ_{b,b'}𝒬(Y; A)(b, b')(A(b), A(b'))` (`remainder_local`(iii), `𝒬 = VgQForm`);
* `‖𝒬(Y; A)(b, b')‖ ⩽ K_Q e^{640κ₁}εM^q e^{−2κ(d_n(Y) + #(Y))}` for `q ⩾ 4`, `4κ ⩽ κ₁ − 2` (`form_bound_of_rl`);
* `|𝐕_J(Y; A) + 𝐕_c(Y; A)| ⩽ (K_J εe^{16κ} + C_c)e^{−(4/5)κd_n(Y)}`, where `|𝐕_J| ⩽ K_J g‖A‖` vanishes for
  `#(Y) > 16` (`vj_decay`) and `C_c` is the bound of `VconsQ_bg` at `η₁`, linear in `η₁`.
The data `𝔟(A)` are those of `σ` (`rowsQ = rows`), `𝔤^c`-valued (`rowsProj_mem`), supported in the layer `n`
(`rowsQ_support`), and of the layer norm `B_𝔟 ⩽ C_Bg‖A‖` (`rows_linear`), which gives `η₀ = 20C₁₉c₁e^{112κ_p}B_𝔟 ⩽ η₁`.
The core's `q = max{q_K, 21}` and `C₁₀(κ, 𝗆)` are the explicit powers of `M` and the explicit coefficients here.
For `prop:localised-action`(iv) the statement records moreover, at `g‖A‖ < ε`, the continuity in `g` of `𝐕_g(Y; A)`,
`𝐕_J(Y; A)` (`remainder_local`(ii) at `g = 1` with the scaling (iv)) and of the data `𝔟(A)` (`Bprime_analyticAt_of`),
and, at `g`, the hypotheses of the constituent sum (the data in `𝔤^c` and small, `ConsGood`) with the continuity of the
constituents in a parameter of the terms (`VconsQ_bg`).
* `rows_linear`, `vj_decay`, `localised_action_iii_bg`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The layer norm of the data is linear in `‖B‖`**: `B_𝔟 ⩽ P(1 + K)(1 + Ka₇)‖B‖` for `(1 + K)‖B‖ ⩽ a₇`,
`K = 2L³C_ul`, `P` the norm of the projection onto `𝔤^c` (`rows_layerNorm_le`). -/
theorem rows_linear {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ) {ΩD : Set (Tor (ellT S.L S.mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k)
    (hrM : 0 < rM) (B : Form1 N (nn (hS S) S.mT S.k n))
    (hB : (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖B‖ ≤ a7 (hS S) rM) :
    retainedLinearisingLayerNorm (S := oldSeq S n) ΩD (fun _ => 1)
        (rowsProj (ι := retainedLayerBonds (oldSeq S n) ΩD) hG (constraintRowL S n (Bprime σ B))) ≤
      ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
        (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM * a7 (hS S) rM) * ‖B‖ := by
  have h := rows_layerNorm_le hG S n (Ω := ΩD) σ hh hmT hj hrM B hB
  set K := 2 * Lr (hS S) ^ 3 * Cul (hS S) rM with hKd
  have hK : 0 ≤ K := by have := (Lr_pos (hS S)).le; have : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
                        positivity
  set P := ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖
  have hx : 0 ≤ (1 + K) * ‖B‖ := mul_nonneg (by linarith only [hK]) (norm_nonneg B)
  -- `K((1 + K)‖B‖)² ⩽ Ka₇(1 + K)‖B‖`
  have h2 : K * ((1 + K) * ‖B‖) ^ 2 ≤ K * a7 (hS S) rM * ((1 + K) * ‖B‖) := by
    rw [pow_two, ← mul_assoc, mul_assoc K]
    have := mul_le_mul_of_nonneg_left hB (mul_nonneg hK hx)
    linarith only [this]
  calc _ ≤ P * ((1 + K) * ‖B‖ + K * ((1 + K) * ‖B‖) ^ 2) := h
    _ ≤ P * ((1 + K) * ‖B‖ + K * a7 (hS S) rM * ((1 + K) * ‖B‖)) :=
        mul_le_mul_of_nonneg_left (by linarith only [h2]) (norm_nonneg _)
    _ = P * (1 + K) * (1 + K * a7 (hS S) rM) * ‖B‖ := by ring

/-- **A term which vanishes on the large sets decays**: if `0 ⩽ x ⩽ Ke` and `x = 0` for `c > 16`, then for
`0 ⩽ d ⩽ c`, `x ⩽ Ke·e^{16κ}e^{−(4/5)κd}`. -/
theorem vj_decay {x Ke κ d c : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ Ke) (hz : 16 < c → x = 0) (hdc : d ≤ c)
    (hκ : 0 ≤ κ) : x ≤ Ke * Real.exp (16 * κ) * Real.exp (-(4 / 5 * κ * d)) := by
  have hKe : 0 ≤ Ke := hx0.trans hx
  by_cases hc : 16 < c
  · rw [hz hc]; positivity
  · have hd : d ≤ 16 := (hdc.trans (not_lt.1 hc))
    have h1 : 1 ≤ Real.exp (16 * κ) * Real.exp (-(4 / 5 * κ * d)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp_iff.2 ?_
      have : 4 / 5 * κ * d ≤ 4 / 5 * κ * 16 := mul_le_mul_of_nonneg_left hd (by positivity)
      linarith only [this, hκ]
    calc x ≤ Ke := hx
      _ ≤ Ke * (Real.exp (16 * κ) * Real.exp (-(4 / 5 * κ * d))) := le_mul_of_one_le_right hKe h1
      _ = _ := by ring

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`prop:localised-action`(iii) at the background** (see the module documentation). -/
theorem localised_action_iii_bg (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ)
    (hrM : 0 < rM) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁)
    (hBox : RetainedGauge.RetainedBoxGaugeTheorem hG R₀.L m₁ R₁)
    (hsimple : RetainedSmallField.SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p)
    (hδp : 0 < δp) (hCt : 0 < Ct) (hCs : 1 ≤ Cs)
    (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (βh : ℝ) (hβ0 : 0 < βh) (hβ1 : βh ≤ 1) :
    ∃ (c₀r Krl cm cQ CJ₁ CJ₂ CdJ : ℝ) (c₅ B₂ cbt a₆ c₁₅ cζ cζ' c₀ a C C₂₀ c₁₅' CM : ℝ) (pns : ℕ) (c₀₂ a₂ Cct : ℝ),
      0 < c₀r ∧ 0 < cm ∧ 0 < cQ ∧ 0 ≤ CJ₁ ∧ 0 ≤ CJ₂ ∧ 0 ≤ CdJ ∧ 1 ≤ Krl ∧
      0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < cbt ∧ 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < cζ ∧ 0 < cζ' ∧ 0 < c₀ ∧ 0 < a ∧ 0 < C ∧ 0 < C₂₀ ∧
      0 < c₁₅' ∧ 0 < CM ∧ 0 < c₀₂ ∧ 0 < a₂ ∧ 0 < Cct ∧
    ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hj : n < S.k) (mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
      (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)],
    -- the sizes of `remainder_local`
    (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (TT).R →
    2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R → 22 * S.L ^ mw < S.L ^ S.mM →
    ∀ {RW : ℕ} {ccube cE γ β : ℝ} {RX : ℕ},
    (∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₀r 9 q) →
    IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) →
    ∀ {κp B δ θ : ℝ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
      {KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
      {ω0 : I0 → RWalk hD RW}
      {K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
      {ωT : IT → RWalk hD RW}
      {KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
        Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT))}
      {c₁₂ C₁₉ a₃ a₅ : ℝ},
    (∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅) →
    (∀ Yc, PFLocalisation hG S.mM n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅) →
    (∀ Yc, PFMono hG S.mM n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅) → 0 < κp →
    2 ≤ S.L → 2 * S.L ≤ S.R * S.L ^ S.mM → (TT).L ≤ (TT).R * (TT).L ^ (TT).mM → 0 < θ →
    (TT).toContSeq.r1 (1 / 4) θ ≤ ((((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)) → 0 ≤ C₁₉ →
    6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM →
    66 * S.L ^ mw ≤ S.L ^ S.mM → 1 ≤ (oldSeq S n).mM →
    ((oldSeq S n).L : ℝ) < (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) →
    1 ≤ (oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM →
    Real.exp (-(θ / 4 * ((((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ)))) * ((S.L : ℝ) ^ 8) ≤ 1 →
    ∀ {κ₁ : ℝ}, 2 ≤ κ₁ → κp = κ₁ + 1 / 2 → 0 < c₁₂ → ∀ {a₄ B_H : ℝ}, 0 < a₄ → 0 ≤ B_H →
    γ ≤ (rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H κ₁) →
    ∀ (hmn : S.mM + n ≤ (TT).mT + (TT).k) (g : ℝ), 0 < g →
    -- the background quadruple and the coordinate setting of the step
    ∀ (U' : Config N (SequenceAverages.N0 (TT)))
      (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
        Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))),
    LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
    WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Set.univ (Quad.move U' v) →
    ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), 1 ≤ hS S → 1 ≤ S.mT →
      σ.Vref = Vq (hS S) S.mT S.k (Quad.move U' v).U n → (∀ c ∈ σ.cset, c ∈ cO S n) →
      (∀ b ∈ σ.bset, b ∈ bO S n) →
    ∀ (U : Config N (SequenceAverages.N0 S)), (Quad.move U' v).U = U →
    -- the numbers of the sums of `VconsQ_bg`
    2 ≤ (TT).L → 27 ≤ (TT).R → (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) →
    0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2) → 9 ≤ (TT).L →
    4 * (S.L ^ n + 2) < SequenceAverages.N0 S → 27 ≤ S.R → S.Ω (n + 2) = ∅ → 15 ≤ S.L →
    S.L ^ 2 ≤ S.L ^ S.mM → S.L ^ 3 ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    6 ≤ S.L ^ S.mM → m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    -- the old terms
    ∀ (Q : RetainedSmallField.PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.Good → Q.βd = βh → βh ≤ P₀.βb → Q.βd ≤ Q.P.βb → β = Q.βd →
    ∀ (OD : RetainedSmallField.OldTermData S n) {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ →
      α₀ ≤ a₆ → α₁ ≤ a₆ → α₀ ≤ a → α₁ ≤ a → α₀ ≤ a₂ → α₁ ≤ a₂ → 0 < E₀ →
    ∀ (Tt : ∀ j : ℕ, RetainedSmallField.OldFamily (S := S) Q j α₀ α₁ E₀ κ)
      (E : ℕ → RetainedSmallField.TermFamily (N := N) S), (∀ j, E j = (Tt j).E) → ∀ (βs : ℕ → ℝ)
      (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
        RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj),
    -- the background and its cubes
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, RetainedSmallField.SupportNear S W →
    RetainedSmallField.RegularOn S hG W U Q.P.aV0 → CriticalField S hG U →
    RetainedSmallField.BgArgs OD Tt U →
    ∀ {αb C₁₇ : ℝ}, 0 < αb → 0 ≤ C₁₇ → RetainedSmallField.RegularOn S hG W U αb →
      (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₀ → (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₀₂ →
      16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))) ≤ 1 →
      20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * αb ≤ c₅ →
      max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ cbt → (S.L : ℝ) ^ 2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ cbt →
      (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb))) ≤ cbt →
      Q.P.C_d' * (2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb)) ≤ Q.P.aV1' →
      2 * (max 1 ((S.L : ℝ) ^ 3 * B₂) * αb) ≤ Q.P.aV1 →
      max 1 ((S.L : ℝ) ^ 3 * B₂) * αb ≤ α₀ / 2 →
      Real.sqrt N * ((S.L : ℝ) ^ 2 * αb) ≤ 1 / 512 →
    ∀ (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
        RetainedSmallField.CubeChart Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1)
      (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
        RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αb αb
          (RetainedSmallField.baseSite S m k.1)),
      (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
        1 ≤ (m : ℕ) → RetainedSmallField.BgCube Q U αb C₁₇ m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1
          (cc m k) (gg m k)) →
    (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) j
      (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q (RetainedSmallField.cube0 S m k.1) j hj) →
    ∀ (c_u : ∀ j (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q Set.univ j hj),
      C ≤ (S.L : ℝ) ^ S.mM → 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
      (∀ m : Fin (n + 1), ∀ j ≤ (m : ℕ), 32 * (RetainedSmallField.ngR S m j * sp S.L S.k j) ≤ ellT S.L S.mT) →
      (∀ m : Fin (n + 1), ∀ j ≤ (m : ℕ), 3 * StepCubes.stepSide S m + sp S.L S.k j ≤ ellT S.L S.mT / 2) →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ (βj ℓr : ℕ → ℝ),
      (∀ j (hj : j ≤ S.k), Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q hj (c_u j hj) (Tt j) (βj j) (ℓr j)) →
      (∀ m : Fin (n + 1), ∀ j, 32 * (RetainedSmallField.ngR S m j * sp S.L S.k j) ≤ ℓr j) →
      (∀ j, βs j = (N : ℝ) * βj j) →
    ∀ {Bβ : ℝ}, 0 ≤ Bβ → (∀ j, 1 ≤ j → j ≤ n → |βs j| ≤ Bβ) →
    -- the numbers `κ` and `q`
      4 * κ ≤ κ₁ - 2 → 15 * κ + 1 ≤ κ₁ - 1 → 2 + 2 ^ 8 ≤ κ / 20 → 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ / 10 →
      5 ^ 4 * (κ + 1 + Real.log 2) ≤ κ₁ - 1 →
      (S.L : ℝ) ^ 4 * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ≤ 1 / 2 →
    ∀ q : ℕ, 4 ≤ q →
    -- the radius `ε` and the size `η₁`
    ∀ ε η₁ : ℝ, 0 < ε → ε ≤ rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H κ₁ / 2 →
      (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ε ≤ a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
        (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM * a7 (hS S) rM) * ε) ≤ c₁₂ →
      20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) *
        (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
          (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM * a7 (hS S) rM) * ε) ≤
        η₁ → 0 < η₁ →
      η₁ < c₁₅ * min α₀ α₁ / 3 →
      Cct * (η₁ + η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ 1 →
      1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁ →
      C * (η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ 1 →
      (∀ m : Fin (n + 1), ∀ j, 1 ≤ j → j + OD.Nt ≤ (m : ℕ) →
        C * (sp S.L S.k j / sp S.L S.k m) * (η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ min α₀ α₁) →
      (S.L : ℝ) ^ OD.Nt ≤ S.L / min α₀ α₁ →
      (2 + cζ') * ((S.L : ℝ) ^ 2 * η₁) ≤ 1 / 512 →
    ∀ (A : Form1 N (nn (hS S) S.mT S.k n)), ‖(g : ℂ) • A‖ ≤ ε →
    ∀ (Y : Finset (Tor (ellT (TT).L (TT).mT))), Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset → Y.Nonempty →
      RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y) →
      -- the quadratic form of `𝐕_g`
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (yUnion S n) (Quad.move U' v) Y A =
          1 / 2 * ∑ b, ∑ b', VgQForm S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (yUnion S n)
            (Quad.move U' v) Y A b b' (A b) (A b') ∧
      -- the bound of `𝒬`
      (∀ b b', ‖VgQForm S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (yUnion S n)
          (Quad.move U' v) Y A b b'‖ ≤
        243 * ((crlRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H))⁻¹ ^ 3 *
            (16 * (252 * 16 * (Real.sqrt N * (10 * cQ) + 10 * (1 / 512)) * (1 / 512 / 5) * (S.L : ℝ) ^ 12) *
              Real.exp 256 + 1 * (3 * (2 * (hS S : ℝ) + 1) ^ 4) * Real.exp 32) *
          Real.exp (640 * κ₁) * ε * ((S.L : ℝ) ^ S.mM) ^ q *
          Real.exp (-(2 * κ * (RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y) + Y.card)))) ∧
      -- the bound of `𝐕'' = 𝐕_J + 𝐕_c`
      ‖VJQ S n mw hmw' hC hG σ.cset σ.bset rM g (rUnion S n) (Quad.move U' v) Y A +
          VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (Quad.move U' v)
            (RetainedSmallField.consK12 OD
              (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset)
            (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn)
            (RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U
              (bgHc Q (Nat.succ_le_of_lt hj) gg U) (bgΘc Q (Nat.succ_le_of_lt hj) gg U)) Y A‖ ≤
        (128 * ((S.L : ℝ) ^ S.mM) ^ 4 * (3 / 2 * detK hG * 2 * Lr (hS S) ^ 3 * 4 * Cul (hS S) rM *
              (1 + 2 * Lr (hS S) ^ 3 * CJ₁) + CdJ * ((1 + 2 * Lr (hS S) ^ 3 * CJ₂) +
              2 * Lr (hS S) ^ 3 * Cul (hS S) rM * (1 + 2 * Lr (hS S) ^ 3 * CJ₂) ^ 2)) * ε * Real.exp (16 * κ) +
          (((2 * (2 * S.L ^ 2 + 3) ^ 4 + 1 : ℕ) : ℝ) * (3 * (1 + 3 * cζ) * E₀ / (c₁₅ * min α₀ α₁) * η₁) *
              ((S.L ^ S.mM + 1) ^ 4 : ℕ) * (2 ^ 18 * Real.exp (2 ^ 9)) * Cdom *
              (16 * (3 * (S.L : ℝ) ^ 4) * ThetaC OD.Nt κ S.L) +
            ((4 ^ 4 * (2 * (S.L ^ 3 + 3) ^ 4 + 1) : ℕ) : ℝ) *
              (Bβ * (28800 * Real.sqrt N * (2 + cζ') *
                ((S.L : ℝ) ^ 2 * αb + (2 + cζ') * ((S.L : ℝ) ^ 2 * η₁)) * (S.L : ℝ) ^ 2) * η₁) *
              Real.exp (256 * κ₁) *
              (16 * (S.L : ℝ) ^ (4 * S.mM) * ((OD.Nt + 3 + 2 : ℕ) * (S.L : ℝ) ^ (4 * (OD.Nt + 3)))) +
            Real.exp (14 ^ 4 * κ₁) * (4 ^ 4 * 5 * (S.L : ℝ) ^ 12 *
              (RetainedSmallField.cubeFc C C₂₀ c₁₅' (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) βh κ E₀ Bβ pns *
                η₁)))) *
          Real.exp (-(4 / 5 * κ * RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y))) ∧
      -- (for `prop:localised-action`(iv)) the continuity in `g` of `𝐕_g`, `𝐕_J`, and the data of the step
      (‖(g : ℂ) • A‖ < ε →
        ContinuousAt (fun g' : ℝ => VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g'
          (yUnion S n) (Quad.move U' v) Y A) g ∧
        ContinuousAt (fun g' : ℝ => VJQ S n mw hmw' hC hG σ.cset σ.bset rM g' (rUnion S n) (Quad.move U' v) Y A) g ∧
        ContinuousAt (fun g' : ℝ => rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g' (Quad.move U' v) A) g) ∧
      -- the data of the step, and the hypotheses and the continuity in a parameter of the constituents
      (∀ c, rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g (Quad.move U' v) A c ∈ G.lieC) ∧
      (∀ Z : Set (Tor (ellT (TT).L (TT).mT)), Real.exp (112 * κp) * retainedTripleSetLayerNorm Z (fun _ => 1)
        (rowsOf Z (rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g (Quad.move U' v) A)) ≤ c₁₂) ∧
      ∀ i ∈ RetainedSmallField.consK12 OD (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset ∪
          RetainedSmallField.consK3 S n,
      ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g (Quad.move U' v) A κp κ₁
        (consCc S n mw hmw' hC hmn i)
        (RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U
          (bgHc Q (Nat.succ_le_of_lt hj) gg U) (bgΘc Q (Nat.succ_le_of_lt hj) gg U) i) ∧
      ∀ τ : Finset (Tor (ellT (TT).L (TT).mT)), τ ⊆ centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i) →
      ∀ t : τ → ℂ, (∀ c, ‖t c‖ < Real.exp κp) →
        RetainedSmallField.ParamCont (fun j => (Tt j).dom) E₀ κ
          (fun E' β' => RetainedSmallField.consKf (S := S) hG Q OD E' β' cZ U
            (bgHc Q (Nat.succ_le_of_lt hj) gg U) (bgΘc Q (Nat.succ_le_of_lt hj) gg U) i)
          ((paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) τ ωH KH ω0 K0 ωT KT a₃ a₅
              (extendParam τ t) (Quad.move U' v)
              (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) τ)
                (rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g (Quad.move U' v) A))).val -
            (paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) τ ωH KH ω0 K0 ωT KT a₃ a₅
              (extendParam τ t) (Quad.move U' v)
              (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) τ) 0)).val) := by
  obtain ⟨c₀r, Krl, cm, cQ, CJ₁, CJ₂, CdJ, hc₀r, hcm, hcQ, hCJ₁, hCJ₂, hCdJ, -, hK1, hRL⟩ :=
    remainder_local G hG hGc hconn hN h h28 rM hrM
  obtain ⟨c₅, B₂, cbt, a₆, c₁₅, cζ, cζ', c₀, a, C, C₂₀, c₁₅', CM, pns, c₀₂, a₂, Cct, hc₅, hB₂, hcbt, ha₆, hc₁₅, hcζ,
    hcζ', hc₀, ha, hC0, hC₂₀, hc₁₅', hCM, hc₀₂, ha₂, hCct, hVC⟩ :=
    VconsQ_bg G hG hGc hconn hN R₀ hL11 P₀ hP₀ hSize hBox hsimple ha₆p hC₂₀p hδp hCt hCs hPol βh hβ0 hβ1
  refine ⟨c₀r, Krl, cm, cQ, CJ₁, CJ₂, CdJ, c₅, B₂, cbt, a₆, c₁₅, cζ, cζ', c₀, a, C, C₂₀, c₁₅', CM, pns, c₀₂, a₂, Cct,
    hc₀r, hcm, hcQ, hCJ₁, hCJ₂, hCdJ, hK1, hc₅, hB₂, hcbt, ha₆, hc₁₅, hcζ, hcζ', hc₀, ha, hC0, hC₂₀, hc₁₅', hCM, hc₀₂,
    ha₂, hCct, ?_⟩
  intro S hSh n hj mw hmw' hC hM hR ΩD hD hWD hlev hR2 hRM hML3w hR8 h22 RW ccube cE γ β RX hQS hLD κp B δ θ IH I0 IT ωH KH
    ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hLoc hMono hκp0 hL2 hRMS hRMT hθ hr14 hC₁₉ hM6o h66 hmMo hLRo hRLo hexpθ κ₁ hκ₁2
    hκp hc₁₂ a₄ B_H ha₄ hBH hγ hmn g hg U' v hv hskew hadm σ hh hmT hVref hcO hbO U hUe hL2T h27T hr1 hc1 hL9T hN4
    hRS hΩ hLS hML hML3 h10 hM6 hm₁ hRM₁ Q hSL hSame hϱ hMQ hPg hββ hβb hβd hβp OD α₀ α₁ E₀ κ hα₀ hα₁ hα₀₆ hα₁₆ hα₀a
    hα₁a hα₀₂ hα₁₂ hE₀ Tt E hET βs cZ W hWn hreg₀ hcrit₀ hargs αb C₁₇ hαb hC₁₇ hregα hsm hsm₂ h16 h20 hαc hαLc hαBc hadmB haV1
    hαbα hsα cc gg hBg c₀' c_u hCL hδ h32 h3 hκ9 hCMe βj ℓr hRef hℓr hβw Bβ hBβ0 hBβ hκ4 hκ15 hκ20 hκd hκκ hLω q hq
    ε η₁ hε hεr ha7ε hc₁₂ε hη₁ hη₁0 hη₁c hCct1 hCct2 hCη hCη' hLNt hsh A hA Y hYL hYne hYd
  -- `remainder_local` at this setting, on `Y(Y) ⊂ 𝕋`
  obtain ⟨-, hiii, hquad, -⟩ := hRL S hSh hj mw hmw' hC hD hlev hR2 hRM hML3w hR8 h22 hQS hLD hPF hκp0 hL2 hRMS hRMT
    hθ hr14 hC₁₉ hM6o h66 hmMo hLRo hRLo hexpθ hκ₁2 hκp hc₁₂ ha₄ hBH hγ hmn g hg
  have hadmY := hadm.mono (Set.subset_univ (YSet S n mw hmw' hC Y))
  obtain ⟨hQb, hVJb, hVJ0⟩ := hiii U' v hv hskew σ.cset σ.bset hcO hbO Y hadmY
  obtain ⟨hVgQ, -, -⟩ := hquad U' v hv hskew σ.cset σ.bset hcO hbO Y hadmY
  -- the norms of `gA` and the radius `r_*`
  have hgn : ‖(g : ℂ)‖ = g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]
  have hgA : ‖(g : ℂ) • A‖ = g * ‖A‖ := by rw [norm_smul, hgn]
  have hA' : g * ‖A‖ ≤ ε := hgA ▸ hA
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have hLr : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  have hcrl : 0 < crlRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H := by
    have hc1' : 0 ≤ (TT).toContSeq.c1 (1 / 4) θ := by unfold Summation.ContSeq.c1; positivity
    exact crlOf_pos (by linarith only [hK1]) (by positivity) hCul (a7_pos hrM) (norm_nonneg _) hc₁₂ hcm
      (detK_pos hG).le hC₁₉ hc1' (by positivity) ha₄ hBH
  have hrs : 0 < rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H κ₁ := mul_pos hcrl (Real.exp_pos _)
  have hAε : ‖(g : ℂ) • A‖ < rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H κ₁ := by
    linarith only [hA, hεr, hrs]
  have hκ0 : 0 ≤ κ := by linarith only [hκ20]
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
  refine ⟨hVgQ A (by rw [Metric.mem_ball, dist_zero_right, hgn, lt_div_iff₀ hg]; linarith only [hA', hεr, hrs]),
    fun b b' => ?_, ?_⟩
  · -- `𝒬`: `remainder_local`(iii) at `g‖A‖ ⩽ ε ⩽ r_*/2`, and `form_bound_of_rl`
    have hA2 : ‖A‖ ≤ rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H κ₁ / ‖(g : ℂ)‖ / 2 := by
      rw [hgn, div_div, le_div_iff₀ (by positivity)]
      linarith only [hA', hεr]
    have hKQ : 0 ≤ 243 * ((crlRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H))⁻¹ ^ 3 *
        (16 * (252 * 16 * (Real.sqrt N * (10 * cQ) + 10 * (1 / 512)) * (1 / 512 / 5) * (S.L : ℝ) ^ 12) *
          Real.exp 256 + 1 * (3 * (2 * (hS S : ℝ) + 1) ^ 4) * Real.exp 32) := by
      generalize crlRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H = r at hcrl ⊢
      positivity
    exact form_bound_of_rl hKQ (mul_nonneg hg.le (norm_nonneg A)) hA'
      (one_le_pow₀ (by exact_mod_cast (le_trans (by norm_num) hL2 : 1 ≤ S.L))) hq hκ4 hκ0 hDY (Nat.cast_nonneg _)
      (hQb A hA2 b b')
  · -- `𝐕'' = 𝐕_J + 𝐕_c`
    -- the data `𝔟(A)` of the step: those of `σ`
    have hB7 : (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM :=
      le_trans (mul_le_mul_of_nonneg_left hA (by positivity)) ha7ε
    have hCB : 0 ≤ ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
        (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM * a7 (hS S) rM) := by
      have := (a7_pos (h := hS S) hrM).le
      positivity
    have hlinε : retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => (1 : ℝ))
        (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n
          (BprimeW σ.cset σ.bset rM (Vq (hS S) S.mT S.k (Quad.move U' v).U n) ((g : ℂ) • A)))) ≤
        ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
          (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM * a7 (hS S) rM) * ε := by
      have hlin := rows_linear hG S n (ΩD := Set.univ) σ hh hmT hj hrM ((g : ℂ) • A) hB7
      rw [Bprime_eq_W, hVref] at hlin
      exact hlin.trans (mul_le_mul_of_nonneg_left hA hCB)
    have hBb0 := retainedLinearisingLayerNorm_nonneg (S := oldSeq S n) Set.univ (fun _ => (1 : ℝ))
      (fun _ => zero_le_one) (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n
        (BprimeW σ.cset σ.bset rM (Vq (hS S) S.mT S.k (Quad.move U' v).U n) ((g : ℂ) • A))))
    have hc1₂ : 0 ≤ 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) := by positivity
    have hη := (mul_le_mul_of_nonneg_left hlinε hc1₂).trans hη₁
    have hlay : ∀ Z : Set (Tor (ellT (TT).L (TT).mT)), Real.exp (112 * κp) *
        retainedTripleSetLayerNorm Z (fun _ => 1)
          (rowsOf Z (rowsQ S n mw hmw' hC hG σ.cset σ.bset rM g (Quad.move U' v) A)) ≤ c₁₂ := fun Z =>
      le_trans (mul_le_mul_of_nonneg_left ((tripleLayerNorm_rowsOf_le Z _).trans hlinε) (Real.exp_pos _).le) hc₁₂ε
    have hVc := hVC S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hmn σ.cset σ.bset rM g U' v A hPF hLoc hMono hc₁₂.le
      (by linarith only [hκ₁2]) (by rw [hκp]; linarith only) hv hskew hadm (fun c => rowsProj_mem hG _ _) hlay U hUe
      hC₁₉ hL2T h27T hθ hr1
      (fun Z c h => rowsQ_support S n mw hmw' hC hj hRMS hRMT hG σ.cset σ.bset hcO hbO rM g _ _ c h) hBb0
      (fun Z c => (layerNorm_ge Z _ c).trans (tripleLayerNorm_rowsOf_le Z _)) hc1 hL9T hN4 hj hRS hΩ hLS hML hML3
      hRMS h10 hM6 hm₁ hRM₁ Q hSL hSame hϱ hMQ hPg hββ hβb hβd hβp OD hα₀ hα₁ hα₀₆ hα₁₆ hα₀a hα₁a hα₀₂ hα₁₂ hE₀ Tt E
      hET βs cZ hWn hreg₀ hcrit₀ hargs hαb hC₁₇ hregα hsm hsm₂ h16 h20 hαc hαLc hαBc hadmB haV1 hαbα hsα cc gg hBg c₀' c_u hCL
      hδ h32 h3 hκ9 hCMe βj ℓr hRef hℓr hβw hBβ0 hBβ hη hη₁0 hη₁c hCct1 hCct2 hCη hCη' hLNt hsh hκ15 hκ20 hκd hκκ
      hLω Y hYL hYne hYd
    -- `𝐕_J`: `|𝐕_J| ⩽ K_J g‖A‖ ⩽ K_J ε`, and `𝐕_J = 0` for `#(Y) > 16`
    have hKJ : 0 ≤ 128 * ((S.L : ℝ) ^ S.mM) ^ 4 * (3 / 2 * detK hG * 2 * Lr (hS S) ^ 3 * 4 * Cul (hS S) rM *
        (1 + 2 * Lr (hS S) ^ 3 * CJ₁) + CdJ * ((1 + 2 * Lr (hS S) ^ 3 * CJ₂) +
        2 * Lr (hS S) ^ 3 * Cul (hS S) rM * (1 + 2 * Lr (hS S) ^ 3 * CJ₂) ^ 2)) := by
      have hd := (detK_pos hG).le
      generalize detK hG = d at hd ⊢
      generalize Lr (hS S) = l at hLr ⊢
      generalize Cul (hS S) rM = u at hCul ⊢
      positivity
    have hJ := vj_decay (norm_nonneg _) ((hVJb A hAε).trans (mul_le_mul_of_nonneg_left hA hKJ))
      (fun h16 => by rw [hVJ0 (by exact_mod_cast h16) A, norm_zero]) hDY hκ0
    refine ⟨by rw [add_mul]; exact (norm_add_le _ _).trans (add_le_add hJ hVc.1), fun hAs => ?_,
      fun c => rowsProj_mem hG _ _, hlay, hVc.2⟩
    -- the continuity in `g`: the rows by the holomorphy of `B ↦ B'(B)` at `gA` (`Bprime_analyticAt_of` at `g = 1`);
    -- `𝐕_g`, `𝐕_J` by `remainder_local`(ii) at `g = 1` and the scaling (iv), `g'²𝐕_g(g'; A) = 𝐕_g(1; g'A)`,
    -- `𝐕_J(g'; A) = 𝐕_J(1; g'A)`, at `g' > 0`
    have hcA : ContinuousAt (fun g' : ℝ => ((0 : ℂ), ((g' : ℂ) • A))) g :=
      continuousAt_const.prodMk (Complex.continuous_ofReal.continuousAt.smul continuousAt_const)
    have hK0 : 0 < 1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM := by positivity
    have hC1 : ‖σ.Cmap (((1 : ℝ) : ℂ) • ((g : ℂ) • A))‖ < a7 (hS S) rM := by
      rw [Complex.ofReal_one, one_smul]
      exact (norm_Cmap_le σ hh hmT hj hrM _).trans_lt ((mul_lt_mul_of_pos_left hAs hK0).trans_le ha7ε)
    have hBan := Bprime_analyticAt_of σ hh hmT hj hrM 1 ((g : ℂ) • A) hC1
    let hrowsL := (rowsAllL (TT)).comp ((rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG).comp
      (constraintRowL S n))
    have hsc : ∀ g' : ℝ, 0 < g' →
        (g' : ℂ) ^ 2 * VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM g' (yUnion S n)
          (Quad.move U' v) Y A =
          VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM 1 (yUnion S n) (Quad.move U' v) Y
            ((g' : ℂ) • A) ∧
        VJQ S n mw hmw' hC hG σ.cset σ.bset rM g' (rUnion S n) (Quad.move U' v) Y A =
          VJQ S n mw hmw' hC hG σ.cset σ.bset rM 1 (rUnion S n) (Quad.move U' v) Y ((g' : ℂ) • A) := fun g' hg' => by
      obtain ⟨-, -, -, -, -, -, hs, -⟩ := hRL S hSh hj mw hmw' hC hD hlev hR2 hRM hML3w hR8 h22 hQS hLD hPF hκp0 hL2
        hRMS hRMT hθ hr14 hC₁₉ hM6o h66 hmMo hLRo hRLo hexpθ hκ₁2 hκp hc₁₂ ha₄ hBH hγ hmn g' hg'
      exact hs U' v hv hskew σ.cset σ.bset hcO Y hadmY A
    have hlt : ‖((1 : ℝ) : ℂ) • ((g : ℂ) • A)‖ < rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ β a₄ B_H κ₁ := by
      rw [Complex.ofReal_one, one_smul]
      linarith only [hAs, hεr, hrs]
    obtain ⟨hii, -⟩ := hRL S hSh hj mw hmw' hC hD hlev hR2 hRM hML3w hR8 h22 hQS hLD hPF hκp0 hL2 hRMS hRMT hθ hr14
      hC₁₉ hM6o h66 hmMo hLRo hRLo hexpθ hκ₁2 hκp hc₁₂ ha₄ hBH hγ hmn 1 one_pos
    have han := hii U' v (W := ℂ) 0 (fun _ => by simpa using hv) (fun _ μ ν x => by simpa using hskew μ ν x) σ.cset
      σ.bset hcO hbO Y 0 (by simpa using hadmY) _ hlt
    refine ⟨?_, ?_, ?_⟩
    · refine (((Complex.continuous_ofReal.continuousAt.pow 2).inv₀
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hg.ne'))).mul
        (han.1.continuousAt.comp_of_eq hcA rfl)).congr ((lt_mem_nhds hg).mono fun g' hg' => ?_)
      simp only [Function.comp_apply, Pi.mul_apply, Pi.inv_apply, Pi.pow_apply, ContinuousLinearMap.zero_apply, add_zero]
      rw [← (hsc g' hg').1, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 hg'.ne')),
        one_mul]
    · refine (han.2.continuousAt.comp_of_eq hcA rfl).congr ((lt_mem_nhds hg).mono fun g' hg' => ?_)
      simp only [Function.comp_apply, ContinuousLinearMap.zero_apply, add_zero]
      exact (hsc g' hg').2.symm
    · have hcA' : ContinuousAt (fun g' : ℝ => (g' : ℂ) • A) g :=
        Complex.continuous_ofReal.continuousAt.smul continuousAt_const
      refine (hrowsL.continuous.continuousAt.comp_of_eq (hBan.continuousAt.comp_of_eq hcA' rfl) rfl).congr
        (Filter.Eventually.of_forall fun g' => ?_)
      simp only [Function.comp_apply, Complex.ofReal_one, one_smul]
      rw [Bprime_eq_W, hVref]
      simp only [hrowsL, ContinuousLinearMap.comp_apply]
      rfl

end RetainedUnit
end CoreLean

end
