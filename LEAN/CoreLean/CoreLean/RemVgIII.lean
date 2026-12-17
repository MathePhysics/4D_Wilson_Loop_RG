import CoreLean.RemVgQuadratic
import CoreLean.RemCubeBound
import CoreLean.RemVScaling

/-! # `lem:remainder-local`(iii) for `𝐕_g(Y)` at a quadruple

At a quadruple admissible on the sites `Y_s` of the cubes of `Y`, for `‖gA‖ < r₁` with `r₁` small, the cube terms of
`𝐕_g(Y)` are holomorphic in `A` (`cube_term_rows`) and bounded by `F e^{-(κ₁ − 1)#(Y ∖ Y_c(□))}`, `F` the bound of
`cube_fun_bound` (`cube_term_bound`, with the data small by `rows_quad_data`), and the gauge-fixing terms are holomorphic
and bounded by `3(2h + 1)⁴` (`gaugeY_Y`); so `Vg_quadratic` applies on the ball of the radius `R = r₁/|g|`
(`VgQForm`, `VgQ_iii`).
* `VgQForm`, `VgQ_iii`. -/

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

section Quad

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The operator `𝒬(Y; Φ, A)` of `𝐕_g(Y; Φ, A)`.** -/
def VgQForm {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (Yy : Site (nn (hS S) S.mT S.k (n + 1)) → Finset (Tor (ellT (TT).L (TT).mT)))
    (Φ : Quad (TT) N) (Y : Finset (Tor (ellT (TT).L (TT).mT))) (A : Form1 N (nn (hS S) S.mT S.k n)) (b b' : Fin 4) :
    (Site (nn (hS S) S.mT S.k n) → Mat) →L[ℂ] (Site (nn (hS S) S.mT S.k n) → Mat) →L[ℂ] ℂ :=
  VgForm (g : ℂ) Finset.univ (fun k => stepCellsW S n mw hmw' hC k)
    (fun k => cubeTQ (stepSigma0 S n mw hmw' hC hmn k)
      (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := TT) S.mM n
        (stepCellsW S n mw hmw' hC k : Set (Tor (ellT (TT).L (TT).mT)))
        (finT τ : Set (Tor (ellT (TT).L (TT).mT))))
      (Finset.univ : Finset (stepSigma0 S n mw hmw' hC hmn k)).toList
      (fun σ' A => cubeFQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g Φ A))
    (Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)))
    Yy (gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k Φ.U n) g) Y A b b'

end Quad

end RetainedUnit

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge
  RelativeAverage AxialReference LatticePaths RegularAverages RemainderLocal ParamExp

/-- **`lem:remainder-local`(iii) for `𝐕_g(Y)` at a quadruple**: `𝐕_g(Y; A) = ½Σ𝒬(Y; A)(b, b')(A(b), A(b'))` on the
ball of the radius `r₁/|g|`, `𝒬` symmetric, `0` at `A = 0`, and bounded by the sums over the cube terms and the
gauge-fixing terms with the union `Y`. -/
theorem VgQ_iii {N : ℕ} [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ)
    (h28 : 28 ≤ 2 * h + 1) (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb₁ Cb₂ Cb₃ c' : ℝ, 0 < c ∧ 0 ≤ Cb₁ ∧ 0 ≤ Cb₂ ∧ 0 ≤ Cb₃ ∧ 0 < c' ∧ ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hn : n < S.k)
      (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
      {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
        (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))),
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
      ∀ {r₁ : ℝ}, 0 < r₁ →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ < a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₁) * r₁) ^ 2))) ≤ c₁₂ →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₂) * r₁ < a7 (hS S) rM →
      ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * r₁) ^ 2)) ≤ c' →
      (1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ ≤ a7 (hS S) rM →
      Real.exp (112 * κp) * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁) ^ 2))) ≤ c₁₂ →
      C₁₉ * Real.exp (112 * κp) * (4 * (walkSeq S n mw hmw hC).toContSeq.c1 (1 / 4) θ * (‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁) ^ 2)))) ≤ 1 / 512 / 5 →
      (∀ A ∈ Metric.ball (0 : Form1 N (nn (hS S) S.mT S.k n)) (r₁ / ‖(g : ℂ)‖),
        VgQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U v) Y A =
          1 / 2 * ∑ b, ∑ b', VgQForm S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy
            (Quad.move U v) Y A b b' (A b) (A b')) ∧
      (∀ A ∈ Metric.ball (0 : Form1 N (nn (hS S) S.mT S.k n)) (r₁ / ‖(g : ℂ)‖), ∀ b b' X Z,
        VgQForm S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U v) Y A b b' X Z =
          VgQForm S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U v) Y A b' b Z X) ∧
      (∀ b b', VgQForm S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U v) Y 0 b b' = 0) ∧
      (∀ A : Form1 N (nn (hS S) S.mT S.k n), ‖A‖ ≤ r₁ / ‖(g : ℂ)‖ / 2 → ∀ b b',
        ‖VgQForm S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g Yy (Quad.move U v) Y A b b'‖ ≤
          VgBound (g : ℂ) (Finset.univ : Finset (Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)))
            (fun k => stepCellsW S n mw hmw hC k)
            (fun k => 252 * 16 * (Real.sqrt N * (10 * c) + 10 * (1 / 512)) * (1 / 512 / 5) * (S.L : ℝ) ^ 12 *
              (S.L : ℝ) ^ (4 * S.mM) * Real.exp (-(κ₁ - 1) * (Y \ stepCellsW S n mw hmw hC k).card))
            (Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)))
            Yy (fun _ => 3 * (2 * (hS S : ℝ) + 1) ^ 4) Y ‖A‖ (r₁ / ‖(g : ℂ)‖)) := by
  obtain ⟨c₁, Cb₁, hc₁, hCb₁, HCT⟩ := cube_term_rows G hGc hN h h28 rM hrM
  obtain ⟨c₂, Cb₂, c', hc₂, hCb₂, hc', HGY⟩ := gaugeY_Y G hGc hN h h28 rM hrM
  obtain ⟨c₃, Cb₃, hc₃, hCb₃, HRD⟩ := rows_quad_data G hGc hN h h28 rM hrM
  set c₀ : ℝ := min (1 / 512) (1 / (5120 * (Real.sqrt N + 1))) with hc₀d
  have hc₀ : 0 < c₀ := lt_min (by norm_num) (by positivity)
  refine ⟨min (min c₁ (min c₂ c₃)) c₀, Cb₁, Cb₂, Cb₃, c', lt_min (lt_min hc₁ (lt_min hc₂ hc₃)) hc₀, hCb₁, hCb₂,
    hCb₃, hc', ?_⟩
  intro S hSh n hn mw hmw hC hM hR hD hlev hR2 hRM hML hR8 h22 RW hG ccube cE γ β RX h𝔔 hloc κp B δ θ IH I0
    IT ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκ hL2 hRMs hRMT hθ hr hC₁₉ hM6 h66 hmM1 hRMo hRM1o hωL hγs κ₁ hκ₁ hκ₁p
    hmn U v hv hs cset bset hcO hbO g hg Yy Y hYy hadm r₁ hr₁ hr₁a hr₁s hr₂a hr₂c hr₃a hr₃s hr₃n
  set c := min (min c₁ (min c₂ c₃)) c₀ with hcd
  have hcc₁ : c ≤ c₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hcc₂ : c ≤ c₂ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcc₃ : c ≤ c₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcc₀ : c ≤ c₀ := min_le_right _ _
  have hc0 : 0 ≤ c := (lt_min (lt_min hc₁ (lt_min hc₂ hc₃)) hc₀).le
  have hc4 : c ≤ 1 / 512 := hcc₀.trans (min_le_left _ _)
  have hcN : Real.sqrt N * (10 * c) ≤ 1 / 512 := by
    have hN0 := Real.sqrt_nonneg (N : ℝ)
    have h1 : c ≤ 1 / (5120 * (Real.sqrt N + 1)) := hcc₀.trans (min_le_right _ _)
    have h2 : c * (5120 * (Real.sqrt N + 1)) ≤ 1 := by
      rwa [le_div_iff₀ (by positivity)] at h1
    nlinarith
  have h𝔔1 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₁ 9 q := fun q _ hx =>
    qSmall_mono_c hcc₁ (h𝔔 q hx)
  have h𝔔2 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₂ 9 q := fun q _ hx =>
    qSmall_mono_c hcc₂ (h𝔔 q hx)
  have h𝔔3 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G c₃ 9 q := fun q _ hx =>
    qSmall_mono_c hcc₃ (h𝔔 q hx)
  have hg0 : 0 < ‖(g : ℂ)‖ := norm_pos_iff.2 (Complex.ofReal_ne_zero.2 hg)
  set R := r₁ / ‖(g : ℂ)‖ with hRd
  have hR0 : 0 < R := div_pos hr₁ hg0
  have hgA : ∀ A ∈ Metric.ball (0 : Form1 N (nn (hS S) S.mT S.k n)) R, ‖(g : ℂ) • A‖ < r₁ := fun A hA => by
    rw [norm_smul]
    have h := mem_ball_zero_iff.1 hA
    rw [hRd, lt_div_iff₀ hg0] at h
    linarith
  set Ys := (walkSeq S n mw hmw hC).ef ⁻¹' (⋃ c ∈ (Y : Set (Tor (ellT (walkSeq S n mw hmw hC).L
    (walkSeq S n mw hmw hC).mT))), cell (piSide (S := walkSeq S n mw hmw hC) S.mM n) c) with hYsd
  have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  -- the bound of the data is monotone in `‖gA‖`
  have hmono : ∀ (Cb x : ℝ), 0 ≤ Cb → 0 ≤ x → x ≤ r₁ →
      ((1 + 2 * Lr (hS S) ^ 3 * Cb) * x + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * x) ^ 2))
        ≤ ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁ +
          2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁) ^ 2)) := by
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
  have hin : ∀ A₀ : Form1 N (nn (hS S) S.mT S.k n),
      AnalyticAt ℂ (fun A : Form1 N (nn (hS S) S.mT S.k n) => ((0 : ℂ), A)) A₀ :=
    fun A₀ => analyticAt_const.prod analyticAt_id
  have hφ0 : ∀ w : ℂ, LieCQuad G (v + (0 : ℂ →L[ℂ] _) w) := fun w => by simpa using hv
  have hφs0 : ∀ (w : ℂ) μ ν x, (v + (0 : ℂ →L[ℂ] _) w).2.1 μ ν x = -(v + (0 : ℂ →L[ℂ] _) w).2.1 ν μ x :=
    fun w => by simpa using hs
  refine (fun H => ⟨H.1, H.2.1, H.2.2.1, fun A hA b b' => H.2.2.2 A hA b b'⟩) (Vg_quadratic (g : ℂ) (Finset.univ : Finset (Fin 4 → Fin (StepCubes.stepQ (oldSeq S n) n)))
    (fun k => stepCellsW S n mw hmw hC k)
    (fun k => cubeTQ (stepSigma0 S n mw hmw hC hmn k)
      (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := walkSeq S n mw hmw hC) S.mM n
        (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
        (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
      (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList
      (fun σ' A => cubeFQ S n mw hmw hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn k σ' cset bset rM g (Quad.move U v) A))
    (Finset.univ.filter (fun y : Site (nn (hS S) S.mT S.k (n + 1)) => levelPoint S (n + 1) y ∈ S.Γ (n + 1)))
    Yy (gaugeYW S n cset bset rM (Vq (hS S) S.mT S.k (Quad.move U v).U n) g) Y hR0
    (fun k => 252 * 16 * (Real.sqrt N * (10 * c) + 10 * (1 / 512)) * (1 / 512 / 5) * (S.L : ℝ) ^ 12 *
      (S.L : ℝ) ^ (4 * S.mM) * Real.exp (-(κ₁ - 1) * (Y \ stepCellsW S n mw hmw hC k).card))
    (fun _ => 3 * (2 * (hS S : ℝ) + 1) ^ 4) (fun k hk => ?_) (fun y hy => ?_))
  · -- the cube terms
    have hkY : stepCellsW S n mw hmw hC k ⊆ Y := (Finset.mem_filter.1 hk).2
    have hσ₀ : ((stepSigma0 S n mw hmw hC hmn k : Finset (Tor (ellT (walkSeq S n mw hmw hC).L
        (walkSeq S n mw hmw hC).mT))) : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆
        paramCubes (S := walkSeq S n mw hmw hC) S.mM n (stepYc S n mw hmw hC k) := by
      intro c hc
      simpa only [stepSigma0, Finset.coe_filter, Set.Finite.mem_toFinset, paramCubes, Set.mem_ofPred_eq] using hc
    unfold cubeTQ liftT
    by_cases hcnd : Y \ stepCellsW S n mw hmw hC k ⊆ stepSigma0 S n mw hmw hC hmn k ∧
        (fun τ => ∀ c ∈ τ, c.val ∈ reachCells (S := walkSeq S n mw hmw hC) S.mM n
          (stepCellsW S n mw hmw hC k : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT)))
          (finT τ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
          (liftF (stepSigma0 S n mw hmw hC hmn k) (Y \ stepCellsW S n mw hmw hC k))
    · simp only [if_pos hcnd]
      set σ' := liftF (stepSigma0 S n mw hmw hC hmn k) (Y \ stepCellsW S n mw hmw hC k) with hσ'd
      have hfin : finT σ' = Y \ stepCellsW S n mw hmw hC k := map_liftF hcnd.1
      have hσ'P : ((finT σ' : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) :
          Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆
          paramCubes (S := walkSeq S n mw hmw hC) S.mM n (stepYc S n mw hmw hC k) :=
        (Finset.coe_subset.2 (finT_sub σ')).trans hσ₀
      have hsub : YSigma (S := walkSeq S n mw hmw hC) S.mM n (stepYc S n mw hmw hC k)
          ((finT σ' : Finset (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) :
            Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))) ⊆ Ys := by
        intro x hx
        simp only [YSigma, Set.mem_preimage, Set.mem_union] at hx ⊢
        rcases hx with hx | hx
        · obtain ⟨c, hc', hxc⟩ := Set.mem_iUnion₂.1 hx
          exact Set.mem_iUnion₂.2 ⟨c, Finset.mem_coe.2 (hkY hc'), hxc⟩
        · obtain ⟨c, hc', hxc⟩ := Set.mem_iUnion₂.1 hx
          rw [Finset.mem_coe, hfin] at hc'
          exact Set.mem_iUnion₂.2 ⟨c, Finset.mem_coe.2 (Finset.mem_sdiff.1 hc').1, hxc⟩
      have hadmσ := hadm.mono hsub
      have hρ : ∀ s : stepSigma0 S n mw hmw hC hmn k → ℂ, (∀ i, ‖s i‖ < Real.exp κp) →
          ∀ c, ‖restrLift σ' s c‖ < Real.exp κp := fun s hs c => hs _
      have hcard : (σ'.card : ℝ) = ((Y \ stepCellsW S n mw hmw hC k).card : ℝ) := by
        rw [← hfin]
        exact_mod_cast (Finset.card_map _).symm
      refine ⟨fun A hA => ?_, fun A hA => ?_⟩
      · -- holomorphy: `cube_term_rows` at the constant family
        have H := HCT S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW) hG h𝔔1 hloc
          (hPF (stepYc S n mw hmw hC k)) hκ (finT σ') hσ'P U v (0 : ℂ →L[ℂ] _) hφ0 hφs0 cset bset hcO g
          (⋃ c ∈ StepCubes.stepCells (oldSeq S n) n k, cell (StepCubes.stepSide (oldSeq S n) n) c)
          (StepCubes.stepZeta (oldSeq S n) n k) (a0 (oldSeq S n)) hr₁a hr₁s (restrLift σ') hρ
          (Finset.univ : Finset (stepSigma0 S n mw hmw hC hmn k)).toList σ' (0 : ℂ) A
          (by simpa using hadmσ) (hgA A hA)
        refine (AnalyticAt.comp_of_eq H (hin A) rfl).congr (Filter.Eventually.of_forall fun A' => ?_)
        simp only [Function.comp_apply, ContinuousLinearMap.zero_apply, add_zero]
        rfl
      · -- the bound: `cube_term_bound`
        have hgA' := hgA A hA
        have hx0 : 0 ≤ ‖(g : ℂ) • A‖ := norm_nonneg _
        have h1K : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb₃ := by positivity
        have hK : (1 + 2 * Lr (hS S) ^ 3 * Cb₃) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM :=
          (mul_le_mul_of_nonneg_left hgA'.le h1K).trans hr₃a
        have hb' : retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw hC k) (finT σ')) (fun _ => 1)
            (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw hC k) (finT σ'))
              (rowsQ S n mw hmw hC hG cset bset rM g (Quad.move U v) A)) ≤
            ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
              ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁ +
                2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₃) * r₁) ^ 2)) :=
          ((HRD S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 (RW := RW)
            (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔3 U v hadmσ cset bset hcO hG g).1 A hK).trans
            (mul_le_mul_of_nonneg_left (hmono Cb₃ ‖(g : ℂ) • A‖ hCb₃ hx0 hgA'.le) hP0)
        have hE0 := (Real.exp_pos (112 * κp)).le
        have h𝔟 := (mul_le_mul_of_nonneg_left hb' hE0).trans hr₃s
        have hc1 : 0 ≤ (walkSeq S n mw hmw hC).toContSeq.c1 (1 / 4) θ :=
          (c1_pos (walkSeq S n mw hmw hC) (by norm_num : (0 : ℝ) < 1 / 4) hθ).le
        have hnb : C₁₉ * Real.exp (112 * κp) * (4 * (walkSeq S n mw hmw hC).toContSeq.c1 (1 / 4) θ *
            retainedTripleSetLayerNorm (ZSigma hD S.mM n (stepYc S n mw hmw hC k) (finT σ')) (fun _ => 1)
              (rowsOf (ZSigma hD S.mM n (stepYc S n mw hmw hC k) (finT σ'))
                (rowsQ S n mw hmw hC hG cset bset rM g (Quad.move U v) A))) ≤ 1 / 512 / 5 := by
          refine le_trans ?_ hr₃n
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb' (mul_nonneg (by norm_num) hc1))
            (mul_nonneg hC₁₉ hE0)
        have H := cube_term_bound S n mw hmw hC hD hG hn hL2 hRMs hRMT hθ hr hC₁₉ hN hR2T hM6 h66 hmM1 hRMo hRM1o
          hc0 h𝔔 hcN hc4 hωL hγs hPF hmn k σ' hσ'P cset bset hcO hbO rM g U v hv hs hadmσ A h𝔟 hnb hκ₁ hκ₁p σ'
        refine H.trans (le_of_eq ?_)
        rw [hcard]
    · simp only [if_neg hcnd]
      refine ⟨fun A _ => analyticAt_const, fun A _ => ?_⟩
      rw [norm_zero]
      positivity
  · -- the gauge-fixing terms
    obtain ⟨hyΓ', hyY⟩ := Finset.mem_filter.1 hy
    have hyΓ : levelPoint S (n + 1) y ∈ S.Γ (n + 1) := (Finset.mem_filter.1 hyΓ').2
    have hcond : ∀ A ∈ Metric.ball (0 : Form1 N (nn (hS S) S.mT S.k n)) R,
        (1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A‖ < a7 (hS S) rM ∧
        (1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A‖ +
          2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb₂) * ‖(g : ℂ) • A‖) ^ 2) ≤ c' := by
      intro A hA
      have hgA' := hgA A hA
      have h1K : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb₂ := by positivity
      exact ⟨(mul_le_mul_of_nonneg_left hgA'.le h1K).trans_lt hr₂a,
        (hmono Cb₂ _ hCb₂ (norm_nonneg _) hgA'.le).trans hr₂c⟩
    have HA : ∀ A ∈ Metric.ball (0 : Form1 N (nn (hS S) S.mT S.k n)) R, _ := fun A hA =>
      HGY S hSh hn mw hmw hC hD hlev hR2 hRM hML hR8 h22 (RW' := RW)
        (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) h𝔔2 U v (0 : ℂ →L[ℂ] _) cset bset hcO y hyΓ
        (RW := RW) _ (hYy y hyΓ hyY) (0 : ℂ) (by simpa using hadm) g A (hcond A hA).1 (hcond A hA).2
    refine ⟨fun A hA => ?_, fun A hA => ?_⟩
    · refine (AnalyticAt.comp_of_eq (HA A hA).1 (hin A) rfl).congr (Filter.Eventually.of_forall fun A' => ?_)
      simp only [Function.comp_apply, ContinuousLinearMap.zero_apply, add_zero]
    · have h := (HA A hA).2
      simp only [ContinuousLinearMap.zero_apply, add_zero] at h
      exact h

end WalkFamilies
end CoreLean
