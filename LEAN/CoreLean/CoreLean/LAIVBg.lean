module

public import CoreLean.LAIII38
public import CoreLean.LAIVCons

@[expose] public section

/-! # `prop:localised-action`(iv) at the background

BALABAN_CORE.tex, `prop:localised-action`(iv): "Let `𝒫` be a metric space, and for `h ∈ 𝒫` let a number `g(h) > 0`,
real numbers `β_j(h)`, and families `𝐄^{(j)}_h` be given such that the hypotheses hold for every `h`, with all the
other data fixed, such that `g` and the `β_j` are continuous, and such that `h ↦ 𝐄^{(j)}_h(X', q', z')` is continuous
at every real pair `q'` of `𝔘^c_j(X'; α₀, α₁)` […]. Let `h₀ ∈ 𝒫` and let `A` be real with `g(h₀)‖A‖_∞ < ε^f`. Then
the potentials `𝐕_h(Y; A)` at the background […] are continuous in `h` at `h₀`."

`localised_action_iv_bg`: the hypotheses of `localised_action_iii_bg` at every parameter `x` of a topological space
`P`, the coupling `g`, the coefficients `β_o = Nβ_j`, the regular terms and their families `E` depending on `x`, with
`g` and the `β_o(·)_j` continuous and `x ↦ E(x)_j(X, q', z)` continuous at the real pairs `q'` of the second space; at
`x₀` with `g(x₀)‖A‖ < ε`, `x ↦ 𝐕_x(Y; A) = 𝐕_g(Y; A) + 𝐕_J(Y; A) + 𝐕_c(Y; A)` (the potential of
`localised_action_i_bg`) is continuous at `x₀`. As at a pair (`localised_action_iv_pair`), the dominated convergence of
the core is replaced by the compactness of the closed polydisc (`consTQ_continuousAt`): on the open set `O` of the
parameters with `g‖A‖ < ε` the hypotheses of (iii) hold, and (iii) gives at every `x ∈ O` the continuity in `g` at
`g(x)` of `𝐕_g`, `𝐕_J` and of the data `𝔟(A)`, and for every constituent the hypotheses `ConsGood` with the continuity
of `𝖪_𝔠` in a parameter of the old terms at the fields (`ParamCont`); so every term `consTQ` of `𝐕_c` is continuous
at `x₀`, with the families `x ↦ E(x)`, `x ↦ β_o(x)` composed with the first projection of `P × 𝔤^c`-forms, and so is
the finite sum. The constants are those of (iii).
* `localised_action_iv_bg`. -/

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

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **`prop:localised-action`(iv) at the background** (see the module documentation). -/
theorem localised_action_iv_bg (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
    ∀ (hmn : S.mM + n ≤ (TT).mT + (TT).k) {P : Type} [TopologicalSpace P] (gf : P → ℝ), Continuous gf →
      (∀ x, 0 < gf x) →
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
    ∀ (Ttf : P → ∀ j : ℕ, RetainedSmallField.OldFamily (S := S) Q j α₀ α₁ E₀ κ)
      (Ef : P → ℕ → RetainedSmallField.TermFamily (N := N) S), (∀ x j, Ef x j = (Ttf x j).E) →
      (∀ x x' j, (Ttf x j).dom = (Ttf x' j).dom) →
      -- the continuity in the parameter: of the old terms at the real pairs, and of the coefficients
      (∀ j X, RetainedSmallField.IsLocDomain S j X → ∀ z, ∀ q', (∀ x, q' ∈ (Ttf x j).dom.set X) →
        (∀ b, q'.1 b ∈ G.carrier) → (∀ b, q'.2 b ∈ G.lie) → Continuous fun x => (Ttf x j).E X q' z) →
    ∀ (βsf : P → ℕ → ℝ), (∀ j, Continuous fun x => βsf x j) →
    ∀       (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
        RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj),
    -- the background and its cubes
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, RetainedSmallField.SupportNear S W →
    RetainedSmallField.RegularOn S hG W U Q.P.aV0 → CriticalField S hG U →
    (∀ x, RetainedSmallField.BgArgs OD (Ttf x) U) →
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
    ∀ (c_u : ∀ (_ : P) (j : ℕ) (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q Set.univ j hj),
      C ≤ (S.L : ℝ) ^ S.mM → 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
      (∀ m : Fin (n + 1), ∀ j ≤ (m : ℕ), 32 * (RetainedSmallField.ngR S m j * sp S.L S.k j) ≤ ellT S.L S.mT) →
      (∀ m : Fin (n + 1), ∀ j ≤ (m : ℕ), 3 * StepCubes.stepSide S m + sp S.L S.k j ≤ ellT S.L S.mT / 2) →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ (βjf : P → ℕ → ℝ) (ℓr : P → ℕ → ℝ),
      (∀ x j (hj : j ≤ S.k),
        Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q hj (c_u x j hj) (Ttf x j) (βjf x j) (ℓr x j)) →
      (∀ x, ∀ m : Fin (n + 1), ∀ j, 32 * (RetainedSmallField.ngR S m j * sp S.L S.k j) ≤ ℓr x j) →
      (∀ x j, βsf x j = (N : ℝ) * βjf x j) →
    ∀ {Bβ : ℝ}, 0 ≤ Bβ → (∀ x j, 1 ≤ j → j ≤ n → |βsf x j| ≤ Bβ) →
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
    ∀ (A : Form1 N (nn (hS S) S.mT S.k n)) (x₀ : P), ‖(gf x₀ : ℂ) • A‖ < ε →
    ∀ (Y : Finset (Tor (ellT (TT).L (TT).mT))), Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset → Y.Nonempty →
      RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y) →
      ContinuousAt (fun x => VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM (gf x)
          (yUnion S n) (Quad.move U' v) Y A +
        VJQ S n mw hmw' hC hG σ.cset σ.bset rM (gf x) (rUnion S n) (Quad.move U' v) Y A +
        VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn σ.cset σ.bset rM (gf x) (Quad.move U' v)
          (RetainedSmallField.consK12 OD
            (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset)
          (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn)
          (RetainedSmallField.consKf (S := S) hG Q OD (Ef x) (βsf x) cZ U
            (bgHc Q (Nat.succ_le_of_lt hj) gg U) (bgΘc Q (Nat.succ_le_of_lt hj) gg U)) Y A) x₀ := by
  obtain ⟨c₀r, Krl, cm, cQ, CJ₁, CJ₂, CdJ, c₅, B₂, cbt, a₆, c₁₅, cζ, cζ', c₀, a, C, C₂₀, c₁₅', CM, pns, c₀₂, a₂, Cct,
    hc₀r, hcm, hcQ, hCJ₁, hCJ₂, hCdJ, hK1, hc₅, hB₂, hcbt, ha₆, hc₁₅, hcζ, hcζ', hc₀, ha, hC0, hC₂₀, hc₁₅', hCM, hc₀₂,
    ha₂, hCct, hLA⟩ :=
    localised_action_iii_bg G hG hGc hconn hN h h28 rM hrM R₀ hL11 P₀ hP₀ hSize hBox hsimple ha₆p hC₂₀p hδp hCt hCs
      hPol βh hβ0 hβ1
  refine ⟨c₀r, Krl, cm, cQ, CJ₁, CJ₂, CdJ, c₅, B₂, cbt, a₆, c₁₅, cζ, cζ', c₀, a, C, C₂₀, c₁₅', CM, pns, c₀₂, a₂, Cct,
    hc₀r, hcm, hcQ, hCJ₁, hCJ₂, hCdJ, hK1, hc₅, hB₂, hcbt, ha₆, hc₁₅, hcζ, hcζ', hc₀, ha, hC0, hC₂₀, hc₁₅', hCM, hc₀₂,
    ha₂, hCct, ?_⟩
  intro S hSh n hj mw hmw' hC hM hR ΩD hD hWD hlev hR2 hRM hML3w hR8 h22 RW ccube cE γ β RX hQS hLD κp B δ θ IH I0 IT ωH KH
    ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hLoc hMono hκp0 hL2 hRMS hRMT hθ hr14 hC₁₉ hM6o h66 hmMo hLRo hRLo hexpθ κ₁ hκ₁2 hκp
    hc₁₂ a₄ B_H ha₄ hBH hγ hmn P _ gf hgf hg0 U' v hv hskew hadm σ hh hmT hVref hcO hbO U hUe hL2T h27T hr1 hc1 hL9T
    hN4 hRS hΩ hLS hML hML3 h10 hM6 hm₁ hRM₁ Q hSL hSame hϱ hMQ hPg hββ hβb hβd hβp OD α₀ α₁ E₀ κ hα₀ hα₁ hα₀₆ hα₁₆
    hα₀a hα₁a hα₀₂ hα₁₂ hE₀ Ttf Ef hET hdom hEc βsf hβc cZ W hWn hreg₀ hcrit₀ hargs αb C₁₇ hαb hC₁₇ hregα hsm hsm₂ h16 h20 hαc hαLc
    hαBc hadmB haV1 hαbα hsα cc gg hBg c₀' c_u hCL hδ h32 h3 hκ9 hCMe βjf ℓr hRef hℓr hβw Bβ hBβ0 hBβ hκ4 hκ15 hκ20
    hκd hκκ hLω q hq ε η₁ hε hεr ha7ε hc₁₂ε hη₁ hη₁0 hη₁c hCct1 hCct2 hCη hCη' hLNt hsh A x₀ hA Y hYL hYne hYd
  -- the open set `O` of the parameters with `g‖A‖ < ε`, and (iii) at its parameters
  have hgc : Continuous fun x => ((gf x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hgf
  have hO : IsOpen {x | ‖(gf x : ℂ) • A‖ < ε} :=
    isOpen_lt (continuous_norm.comp (hgc.smul continuous_const)) continuous_const
  have hx₀ : x₀ ∈ {x | ‖(gf x : ℂ) • A‖ < ε} := hA
  have hL := fun x (hx : x ∈ {x | ‖(gf x : ℂ) • A‖ < ε}) =>
    hLA S hSh hj mw hmw' hC hD hlev hR2 hRM hML3w hR8 h22 hQS hLD hPF hLoc hMono hκp0 hL2 hRMS hRMT hθ hr14 hC₁₉ hM6o
      h66 hmMo hLRo hRLo hexpθ hκ₁2 hκp hc₁₂ ha₄ hBH hγ hmn (gf x) (hg0 x) U' v hv hskew hadm σ hh hmT hVref hcO hbO U
      hUe hL2T h27T hr1 hc1 hL9T hN4 hRS hΩ hLS hML hML3 h10 hM6 hm₁ hRM₁ Q hSL hSame hϱ hMQ hPg hββ hβb hβd hβp OD
      hα₀ hα₁ hα₀₆ hα₁₆ hα₀a hα₁a hα₀₂ hα₁₂ hE₀ (Ttf x) (Ef x) (hET x) (βsf x) cZ hWn hreg₀ hcrit₀ (hargs x) hαb hC₁₇ hregα hsm hsm₂
      h16 h20 hαc hαLc hαBc hadmB haV1 hαbα hsα cc gg hBg c₀' (c_u x) hCL hδ h32 h3 hκ9 hCMe (βjf x) (ℓr x) (hRef x) (hℓr x)
      (hβw x) hBβ0 (hBβ x) hκ4 hκ15 hκ20 hκd hκκ hLω q hq ε η₁ hε hεr ha7ε hc₁₂ε hη₁ hη₁0 hη₁c hCct1 hCct2 hCη hCη'
      hLNt hsh A hx.le Y hYL hYne hYd
  -- the parameter `(x, H)` of the functions of the constituents: `E(x)`, `β_o(x)` and the field `H`
  have hβc' : ∀ j, Continuous fun y : P × Form1 N (SequenceAverages.N0 (TT)) => βsf y.1 j := fun j =>
    (hβc j).comp continuous_fst
  have hEc' : ∀ j X, RetainedSmallField.IsLocDomain S j X → ∀ z, ∀ q', (∀ y : P × Form1 N (SequenceAverages.N0 (TT)), q' ∈ (Ttf y.1 j).dom.set X) →
      (∀ b, q'.1 b ∈ G.carrier) → (∀ b, q'.2 b ∈ G.lie) →
      Continuous fun y : P × Form1 N (SequenceAverages.N0 (TT)) => (Ttf y.1 j).E X q' z :=
    fun j X hX z q' hq' h1 h2 => (hEc j X hX z q' (fun x => hq' (x, 0)) h1 h2).comp continuous_fst
  -- every term of a constituent is continuous at `x₀` (`consTQ_continuousAt`)
  have hterm : ∀ i ∈ RetainedSmallField.consK12 OD
      (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset ∪ RetainedSmallField.consK3 S n,
      ∀ τ : Finset (Tor (ellT (TT).L (TT).mT)), τ ⊆ centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i) →
      ContinuousAt (fun x => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i)
        σ.cset σ.bset rM (gf x) (Quad.move U' v)
        (RetainedSmallField.consKf (S := S) hG Q OD (Ef x) (βsf x) cZ U
          (bgHc Q (Nat.succ_le_of_lt hj) gg U) (bgΘc Q (Nat.succ_le_of_lt hj) gg U) i) τ A) x₀ := by
    intro i hi τ hτ
    have hf := fun x (hx : x ∈ {x | ‖(gf x : ℂ) • A‖ < ε}) => (hL x hx).2.2.2.2.2.2 i hi
    refine consTQ_continuousAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i)
      σ.cset σ.bset rM U' v A (hPF _) hc₁₂.le hκp0 hv hskew τ hτ (hadm.mono (Set.subset_univ _)) gf
      (fun x H => RetainedSmallField.consKf (S := S) hG Q OD (Ef x) (βsf x) cZ U
        (bgHc Q (Nat.succ_le_of_lt hj) gg U) (bgΘc Q (Nat.succ_le_of_lt hj) gg U) i H) hO hx₀
      (fun x hx => (hL x hx).2.2.2.2.1) (fun x hx => (hL x hx).2.2.2.2.2.1 _) (fun x hx => ?_)
      (fun x hx => ConsGood.at S n mw hmw' hC (hf x hx).1 hτ) (fun x hx t ht => ?_)
    · exact ((rowsOfL _).continuous.continuousAt.comp
        ((((hL x hx).2.2.2.1 hx).2.2).comp hgf.continuousAt)).continuousWithinAt
    · exact ((hf x hx).2 τ hτ t ht).1 (fun y : P × Form1 N (SequenceAverages.N0 (TT)) => Ef y.1) (fun y => βsf y.1)
        (fun y => Ttf y.1) (fun y j => hET y.1 j) (fun y j => hdom y.1 x j) hβc' hEc' Prod.snd continuous_snd _ rfl
  have hc := (hL x₀ hx₀).2.2.2.1 hA
  unfold VconsQ Vcons
  refine ((hc.1.comp hgf.continuousAt).add (hc.2.1.comp hgf.continuousAt)).add
    ((tendsto_finsetSum _ fun i hi => ?_).add (tendsto_finsetSum _ fun Y₀ hY₀ => tendsto_finsetSum _ fun i hi => ?_))
  · -- a constituent of the first two kinds, at `Y \ C(i)`
    exact hterm i (Finset.mem_union_left _ (Finset.mem_filter.1 hi).1) _
      (sdiff_sub_centreSigma0 S n mw hmw' hC hmn hYL (consCc_lat S n mw hmw' hC hmn i))
  · -- a constituent of the third kind, at `Y₀ \ C(i)`
    exact hterm i (Finset.mem_union_right _ (Finset.mem_filter.1 hi).1) _
      (sdiff_sub_centreSigma0 S n mw hmw' hC hmn
        (Finset.mem_powerset.1 (Finset.mem_filter.1 hY₀).1) (consCc_lat S n mw hmw' hC hmn i))

end RetainedUnit
end CoreLean

end
