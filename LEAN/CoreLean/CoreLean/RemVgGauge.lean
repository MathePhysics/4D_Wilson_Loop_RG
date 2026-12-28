module

public import CoreLean.RemCubeTermRows
public import CoreLean.RemGaugeY
public import CoreLean.RemVgTermsGauge
public import CoreLean.RemT2Gauge
public import CoreLean.RemFormProj

@[expose] public section

/-! # The invariance of `𝐕_g(Y)`

`lem:remainder-local`(ii), invariance of `𝐕_g(Y; Φ, A)` under a gauge transformation `u` with values in a connected `G`
(F601) which keeps the quadruple admissible on `Y_s`, for `A` with values in `𝔤^c` and `‖gA‖ < r₁`, `w = u ∘ ups_n`:
with `L = Ad_w` on forms and the projection `P` onto the forms with values in `𝔤^c` (`formProjC`), the terms satisfy
`t' ∘ L ∘ P = t ∘ P` near `0` and `t'(LA) = t(A)` (`VgQ_terms_gauge` at `PA''` and at `A`), and they are holomorphic at
`0` at `Φ` and at `Φ^u`, a moved quadruple (`Quad_move_gauge`; `cube_term_rows`, `gaugeY_Y` at the constant family), so
`Vg_gauge_sub` gives `𝐕_g(Y; Φ^u, LA) = 𝐕_g(Y; Φ, A)` (`VgQ_gauge`).
* `VgQ_gauge`. -/

open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal ParamExp

/-- **`𝐕_g(Y)` is invariant** under a gauge transformation with values in a connected `G` which keeps the quadruple
admissible on `Y_s`, for `A` with values in `𝔤^c` and `‖gA‖ < r₁`. -/
theorem VgQ_gauge {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb₁ Cb₂ c' Cb₃ Cbg Cg1 Cg2 c'' : ℝ, 0 < c ∧ 0 ≤ Cb₁ ∧ 0 ≤ Cb₂ ∧ 0 < c' ∧ 0 ≤ Cb₃ ∧ 0 ≤ Cbg ∧ 0 ≤ Cg1 ∧
      0 ≤ Cg2 ∧ 0 < c'' ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
      (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R →
      22 * S.L ^ mw < S.L ^ S.mM →
      ∀ {RW : ℕ} (hG : G.LieInput) {ccube cE γ β : ℝ} {RX : ℕ},
      (∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c 9 q) →
      IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) →
      ∀ {κp B δ θ : ℝ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
        {KH : IH → Quad (walkSeq S n mw hmw hC) N →
          (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {ω0 : I0 → RWalk hD RW}
        {K0 : I0 → Quad (walkSeq S n mw hmw hC) N →
          (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {ωT : IT → RWalk hD RW}
        {KT : IT → Quad (walkSeq S n mw hmw hC) N →
          (Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
            Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))) →L[ℂ]
            Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))}
        {c₁₂ C₁₉ a₃ a₅ : ℝ},
      (∀ Yc, PFConclusions hG S.mM n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅) → 0 < κp →
      2 ≤ S.L → 2 * S.L ≤ S.R * S.L ^ S.mM → (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM → 0 < θ →
      (walkSeq S n mw hmw hC).toContSeq.r1 (1 / 4) θ ≤ ((((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ)) → 0 ≤ C₁₉ → 6 ≤ (oldSeq S n).L ^ (oldSeq S n).mM →
      66 * S.L ^ mw ≤ S.L ^ S.mM → 1 ≤ (oldSeq S n).mM →
      ((oldSeq S n).L : ℝ) < (((oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM : ℕ) : ℝ) →
      1 ≤ (oldSeq S n).R * (oldSeq S n).L ^ (oldSeq S n).mM →
      Real.exp (-(θ / 4 * ((((walkSeq S n mw hmw hC).R * (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM : ℕ) : ℝ)))) * ((S.L : ℝ) ^ 8) ≤ 1 →
      C₁₉ * Real.exp (112 * κp) *
        (6 * C₁₉ * Real.exp (16 * κp) * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ)) ≤ 1 / 1024 →
      ∀ {κ₁ : ℝ}, 1 ≤ κ₁ → κ₁ < κp →
      ∀ (hmn : S.mM + n ≤ (walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k)
        (U : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
      ∀ (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n)),
      (∀ c ∈ cset, c ∈ cO S n) → (∀ b ∈ bset, b ∈ bO S n) →
      ∀ (g : ℝ), g ≠ 0 → ∀ (Yy : Site (nn (hS S) S.mT S.k (n + 1)) → Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (Y : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))),
      (∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) → Yy y = Y →
        ∀ z : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)),
        dist ((walkSeq S n mw hmw hC).ef z) (levelPoint S (n + 1) y) < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n / 2 →
        z ∈ (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c)) →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c))
        (Quad.move U v) →
      ∀ (u : Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.carrier) →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c))
        ((Quad.move U v).gauge u) →
      ∀ {r₁ : ℝ}, 0 < r₁ →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ < a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁) ^ 2))) ≤ c₁₂ →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₂) * r₁ < a7 (hS S) rM →
      ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * r₁) ^ 2)) ≤ c' →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ ≤ a7 (hS S) rM →
      16 * (Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁) ^ 2)))) ≤ c₁₂ →
      (1 + 2 * Lr (hS S) ^ 3 * Cbg) * r₁ ≤ a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cg1) * r₁ < a7 (hS S) rM →
      (1 + 2 * Lr (hS S) ^ 3 * Cg2) * r₁ ≤ a7 (hS S) rM →
      ((1 + 2 * Lr (hS S) ^ 3 * Cg1) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cg1) * r₁) ^ 2)) ≤ c'' →
      ∀ A ∈ Metric.ball (0 : Form1 N (nn (hS S) S.mT S.k n)) (r₁ / ‖(g : ℂ)‖), (∀ μ z, A μ z ∈ G.lieC) →
        VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy ((Quad.move U v).gauge u) Y
            (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) =
          VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U v) Y A := by
  obtain ⟨c₁, Cb₁, hc₁, hCb₁, HCT⟩ := cube_term_rows G hGc hN h h28 rM hrM
  obtain ⟨c₂, Cb₂, c', hc₂, hCb₂, hc', HGY⟩ := gaugeY_Y G hGc hN h h28 rM hrM
  obtain ⟨cT, Cb₃, Cbg, Cg1, Cg2, c'', hcT, hCb₃, hCbg, hCg1, hCg2, hc'', HT⟩ :=
    VgQ_terms_gauge G hGc hconn hN h h28 rM hrM
  refine ⟨min (min c₁ c₂) cT, Cb₁, Cb₂, c', Cb₃, Cbg, Cg1, Cg2, c'', lt_min (lt_min hc₁ hc₂) hcT, hCb₁, hCb₂, hc',
    hCb₃, hCbg, hCg1, hCg2, hc'', ?_⟩
  intro S hSh n hn mw hmw hC hM hR ΩD hD hWD hlev hR2 hRM hML hR8 h22 RW hG ccube cE γ β RX h𝔔 hloc κp B δ θ IH I0
    IT ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκ hL2 hRMs hRMT hθ hr hC₁₉ hM6 h66 hmM1 hRMo hRM1o hωL hγs κ₁ hκ₁ hκ₁p
    hmn U v hv hs cset bset hcO hbO g hg Yy Y hYy hadm u hu hadmu r₁ hr₁ hr₁a hr₁s hr₂a hr₂c hr₃a hr16 hrga hrg1 hrg2
    hrgc A hA hAm
  have h𝔔1 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₁ 9 q := fun q _ hx =>
    qSmall_mono_c ((min_le_left _ _).trans (min_le_left _ _)) (h𝔔 q hx)
  have h𝔔2 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₂ 9 q := fun q _ hx =>
    qSmall_mono_c ((min_le_left _ _).trans (min_le_right _ _)) (h𝔔 q hx)
  have h𝔔T : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G cT 9 q := fun q _ hx =>
    qSmall_mono_c (min_le_right _ _) (h𝔔 q hx)
  obtain ⟨HTc, HTg⟩ := HT S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 hG h𝔔T hloc hPF hκ hL2 hRMs hRMT hθ hr hC₁₉
    hM6 h66 hmM1 hRMo hRM1o hωL hγs hκ₁ hκ₁p hmn U v hv hs cset bset hcO hbO g hg Yy Y hYy hadm u hu hadmu hr₁ hr₃a hr16
    hrga hrg1 hrg2 hrgc
  have hg0 : 0 < ‖(g : ℂ)‖ := norm_pos_iff.2 (Complex.ofReal_ne_zero.2 hg)
  have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have hmono : ∀ (Cb x : ℝ), 0 ≤ Cb → 0 ≤ x → x ≤ r₁ → ((1 + 2 * Lr (hS S) ^ 3 * Cb) * x + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * x) ^ 2)) ≤ ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁) ^ 2)) := by
    intro Cb x hCb hx hxr
    have h1K : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb := by positivity
    have a1 : (1 + 2 * Lr (hS S) ^ 3 * Cb) * x ≤ (1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁ :=
      mul_le_mul_of_nonneg_left hxr h1K
    have a2 : ((1 + 2 * Lr (hS S) ^ 3 * Cb) * x) ^ 2 ≤ ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg h1K hx) a1 2
    have a3 := mul_le_mul_of_nonneg_left a2 hCul
    have a4 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ 2 * Lr (hS S) ^ 3 by positivity)
    exact add_le_add a1 a4
  have hP0 := norm_nonneg ((G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG))
  have hin : AnalyticAt ℂ (fun A : Form1 N (nn (hS S) S.mT S.k n) => ((0 : ℂ), A)) 0 :=
    analyticAt_const.prod analyticAt_id
  -- the terms at a moved quadruple admissible on `Y_s` are holomorphic at `0`
  have hTan : ∀ (U' : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
      (v' : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
        Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      LieCQuad G v' → (∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x) →
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c)) (Quad.move U' v') →
      ∀ k ∈ Finset.univ.filter (fun k => stepCellsW S n mw hmw hC k ⊆ Y),
        AnalyticAt ℂ ((fun k : Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n) => cubeTQ (stepSigma0 S n mw hmw hC hmn k)
            (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := (walkSeq S n mw hmw hC)) S.mM n
              (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
              (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
            (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList
            (fun σ' A => cubeFQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U' v') A)) k (Y \ stepCellsW S n mw hmw hC k)) 0 := by
    intro U' v' hv' hs' hadm' k hk
    have hkY : stepCellsW S n mw hmw hC k ⊆ Y := (Finset.mem_filter.1 hk).2
    have hσ₀ : ((stepSigma0 S n mw hmw hC hmn k : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) :
        Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆ paramCubes (S := (walkSeq S n mw hmw hC)) S.mM n (stepYc S n mw hmw hC k) := by
      intro c hc
      simpa only [stepSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using hc
    show AnalyticAt ℂ (cubeTQ _ _ _ _ _) 0
    unfold cubeTQ liftT
    by_cases hcnd : Y \ stepCellsW S n mw hmw hC k ⊆ stepSigma0 S n mw hmw hC hmn k ∧
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := (walkSeq S n mw hmw hC)) S.mM n
          (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
          (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
          (liftF (stepSigma0 S n mw hmw hC hmn k) (Y \ stepCellsW S n mw hmw hC k))
    · simp only [if_pos hcnd]
      have hfin := map_liftF hcnd.1
      generalize liftF (stepSigma0 S n mw hmw hC hmn k) (Y \ stepCellsW S n mw hmw hC k) = σ' at hfin ⊢
      replace hfin : finT σ' = Y \ stepCellsW S n mw hmw hC k := hfin
      have hσ'P : ((finT σ' : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆
          paramCubes (S := (walkSeq S n mw hmw hC)) S.mM n (stepYc S n mw hmw hC k) :=
        (Finset.coe_subset.2 (finT_sub σ')).trans hσ₀
      have hsub : YSigma (S := (walkSeq S n mw hmw hC)) S.mM n (stepYc S n mw hmw hC k)
          ((finT σ' : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆ ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c)) := by
        intro x hx
        simp only [YSigma, Set.mem_preimage, Set.mem_union] at hx ⊢
        rcases hx with hx | hx
        · obtain ⟨c, hc', hxc⟩ := Set.mem_iUnion₂.1 hx
          exact Set.mem_iUnion₂.2 ⟨c, Finset.mem_coe.2 (hkY hc'), hxc⟩
        · obtain ⟨c, hc', hxc⟩ := Set.mem_iUnion₂.1 hx
          rw [Finset.mem_coe, hfin] at hc'
          exact Set.mem_iUnion₂.2 ⟨c, Finset.mem_coe.2 (Finset.mem_sdiff.1 hc').1, hxc⟩
      have hρ : ∀ s : stepSigma0 S n mw hmw hC hmn k → ℂ, (∀ i, ‖s i‖ < Real.exp κp) →
          ∀ c, ‖restrLift σ' s c‖ < Real.exp κp := fun s hs c => hs _
      have hφ0 : ∀ w : ℂ, LieCQuad G (v' + (0 : ℂ →L[ℂ] _) w) := fun w => by simpa using hv'
      have hφs0 : ∀ (w : ℂ) μ ν x, (v' + (0 : ℂ →L[ℂ] _) w).2.1 μ ν x = -(v' + (0 : ℂ →L[ℂ] _) w).2.1 ν μ x :=
        fun w => by simpa using hs'
      have H := HCT S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) hG h𝔔1 hloc
        (hPF (stepYc S n mw hmw hC k)) hκ (finT σ') hσ'P U' v' (0 : ℂ →L[ℂ] _) hφ0 hφs0 cset bset hcO g
        (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
        (StepCubes.stepZeta (oldSeq S n) n k) (a0 (oldSeq S n)) hr₁a hr₁s (restrLift σ') hρ
        (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList σ' (0 : ℂ) 0
        (by simpa using hadm'.mono hsub) (by simpa using hr₁)
      refine (AnalyticAt.comp_of_eq H hin rfl).congr (Filter.Eventually.of_forall fun A' => ?_)
      simp only [Function.comp_apply, ContinuousLinearMap.zero_apply, add_zero]
      rfl
    · simp only [if_neg hcnd]
      exact analyticAt_const
  have hGan : ∀ (U' : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC)))
      (v' : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) ×
        Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw hC))),
      Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))), cell (piSide (S := (walkSeq S n mw hmw hC)) S.mM n) c)) (Quad.move U' v') →
      ∀ y ∈ (Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) =>
          levelPoint S (n + 1) y ∈ S.Γ (n + 1))).filter (fun y => Yy y = Y),
        AnalyticAt ℂ (gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k (Quad.move U' v').U n) g y) 0 := by
    intro U' v' hadm' y hy
    obtain ⟨hyΓ', hyY⟩ := Finset.mem_filter.1 hy
    have hyΓ : levelPoint S (n + 1) y ∈ S.Γ (n + 1) := (Finset.mem_filter.1 hyΓ').2
    have h1K : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb₂ := by positivity
    have H := HGY S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (RW' := RW)
      (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔2 U' v' (0 : ℂ →L[ℂ] _) cset bset hcO y hyΓ
      (RW := RW) _ (hYy y hyΓ hyY) (0 : ℂ) (by simpa using hadm') g 0
      (by simpa using (mul_nonneg h1K hr₁.le).trans_lt (lt_of_le_of_lt (le_refl _) hr₂a) |>.trans_le' (by simp))
      (by simpa using (hmono Cb₂ 0 hCb₂ le_rfl hr₁.le).trans hr₂c)
    refine (AnalyticAt.comp_of_eq H.1 hin rfl).congr (Filter.Eventually.of_forall fun A' => ?_)
    simp only [Function.comp_apply, ContinuousLinearMap.zero_apply, add_zero]
  -- the transformed quadruple is a moved quadruple
  have hgauge := Quad_move_gauge U v u
  have hvu := LieCQuad_gauge hu hv
  have hsu : ∀ μ ν x, (AdF u v.1, (fun μ ν x => Ad (u x) (v.2.1 μ ν x)), (fun x => Ad (u x) (v.2.2.1 x)),
      AdF u v.2.2.2).2.1 μ ν x = -(AdF u v.1, (fun μ ν x => Ad (u x) (v.2.1 μ ν x)),
        (fun x => Ad (u x) (v.2.2.1 x)), AdF u v.2.2.2).2.1 ν μ x := fun μ ν x => by
    show Ad (u x) (v.2.1 μ ν x) = -Ad (u x) (v.2.1 ν μ x)
    rw [hs μ ν x, Ad_neg]
  have hadmu' := hadmu
  rw [hgauge] at hadmu'
  -- the projection onto the forms with values in `𝔤^c`, and the neighbourhood of `0` where `‖gPA''‖ < r₁`
  have hPev : ∀ᶠ A'' in 𝓝 (0 : Form1 N (nn (hS S) S.mT S.k n)), ‖(g : ℂ) • formProjC hG A''‖ < r₁ := by
    have hc : Continuous fun A'' : Form1 N (nn (hS S) S.mT S.k n) => ‖(g : ℂ) • formProjC hG A''‖ :=
      ((continuous_const_smul (g : ℂ)).comp (formProjC hG).continuous).norm
    have := hc.tendsto (0 : Form1 N (nn (hS S) S.mT S.k n))
    simp only [map_zero, smul_zero, norm_zero] at this
    exact this.eventually (gt_mem_nhds hr₁)
  have hgA : ‖(g : ℂ) • A‖ < r₁ := by
    rw [norm_smul]
    have h := mem_ball_zero_iff.1 hA
    rw [lt_div_iff₀ hg0] at h
    linarith only [h]
  have hL : ∀ A' : Form1 N (nn (hS S) S.mT S.k n), adFEquiv (u ∘ SFCov.ups (hS S) S.mT S.k n) A' = AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A' := fun A' => rfl
  rw [← hL A]
  unfold VgQ
  refine Vg_gauge_sub (adFEquiv (u ∘ SFCov.ups (hS S) S.mT S.k n)) (formProjC hG) (g : ℂ) _ _ _ _ _ _ _ _ Y A (formProjC_of_mem hG hAm)
    (fun k hk => ⟨(hTan U v hv hs hadm k hk).contDiffAt, ?_⟩) (fun k hk => ?_) (fun k hk => ?_)
    (fun y hy => ⟨(hGan U v hadm y hy).contDiffAt, ?_⟩) (fun y hy => ?_) (fun y hy => ?_)
  · have H := hTan _ _ hvu hsu hadmu' k hk
    rw [← hgauge] at H
    exact (H.comp_of_eq ((adFEquiv (u ∘ SFCov.ups (hS S) S.mT S.k n)).analyticAt 0) (map_zero _)).contDiffAt
  · filter_upwards [hPev] with A'' hA''
    exact HTc k hk (formProjC hG A'') (formProjC_mem hG A'') hA''
  · exact HTc k hk A hAm hgA
  · have H := hGan _ _ hadmu' y hy
    rw [← hgauge] at H
    exact (H.comp_of_eq ((adFEquiv (u ∘ SFCov.ups (hS S) S.mT S.k n)).analyticAt 0) (map_zero _)).contDiffAt
  · filter_upwards [hPev] with A'' hA''
    exact HTg y hy (formProjC hG A'') (formProjC_mem hG A'') hA''
  · exact HTg y hy A hAm hgA

end WalkFamilies
end CoreLean
