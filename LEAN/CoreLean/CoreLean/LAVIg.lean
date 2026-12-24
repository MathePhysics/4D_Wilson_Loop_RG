module

public import CoreLean.LAVI4
public import CoreLean.LARL

@[expose] public section

/-! # `prop:localised-action`(vi): the bounds of the potential at a pair in the layers

BALABAN_CORE.tex, `prop:localised-action`(vi) and its proof: the bounds of (iii) for the function of a pair in the
layers, with the statement of `localised_action_iii_pair` and the constituent part of `VconsQ_layer` in place of
`VconsQ_pair`. The quadruple `q₁ = repQuad(q, U, K, ψ, p)` is formed at a pair `𝐔 = e^{ia₀A'}U` whose restrictions to the
domains of the terms treated directly are representatives of their spaces (per term, in place of a representative of
the space of `Z ⊃ Y`); the transports and plaquettes of `𝐔` on the cubes of the action terms are bounded with `α_a`; the
critical pair `q^Y` of `Y` in the layers enters through the cubes of the step at every level `1 ⩽ m ⩽ n` (`consK3`),
with the transports bounded on the cubes of the step (`layer_cube_transport`). The part of `remainder_local` is
`localised_action_rl`.
* `localised_action_vi`. -/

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

/-- **`prop:localised-action`(vi): the bounds at a pair in the layers** (see the module documentation). -/
theorem localised_action_vi (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ)
    (hrM : 0 < rM) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : RetainedSmallField.SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p)
    (hδp : 0 < δp) (hCt : 0 < Ct) (hCs : 1 ≤ Cs)
    (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (βh : ℝ) (hβ0 : 0 < βh) (hβ1 : βh ≤ 1) :
    ∃ (c₀r Krl cm cQ CJ₁ CJ₂ CdJ cr Cb : ℝ) (a₆ c₁₅ cζ a₆' c₁₅' cζ' c₀ a Cct C C₂₀ c₁₅'' CM : ℝ) (pns : ℕ),
      0 < c₀r ∧ 0 < cm ∧ 0 < cQ ∧ 0 ≤ CJ₁ ∧ 0 ≤ CJ₂ ∧ 0 ≤ CdJ ∧ 1 ≤ Krl ∧ 0 < cr ∧ 0 ≤ Cb ∧
      0 < a₆ ∧ 0 < c₁₅ ∧ 0 < cζ ∧ 0 < a₆' ∧ 0 < c₁₅' ∧ 0 < cζ' ∧ 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < C ∧ 0 < C₂₀ ∧
      0 < c₁₅'' ∧ 0 < CM ∧
    ∀ (S : SeqDom), hS S = h → ∀ {n : ℕ} (hj : n < S.k) (mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM)
      (hC : RetainedBaseCells (oldSeq S n) mw)
      {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
      (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))),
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
    -- the numbers of the sums of `VconsQ_pair`
    2 ≤ (TT).L → 27 ≤ (TT).R → (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) →
    0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2) → 9 ≤ (TT).L →
    4 * (TT).L ^ n < SequenceAverages.N0 (TT) → 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT) →
    4 * (S.L ^ n + 2) < SequenceAverages.N0 S → 27 ≤ S.R → S.Ω (n + 2) = ∅ → 15 ≤ S.L →
    S.L ^ 2 ≤ S.L ^ S.mM → S.L ^ 3 ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT → 6 ≤ S.L ^ S.mM →
    -- the pair setting and the old terms
    ∀ (Q : RetainedSmallField.PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → βh = Q.βd → βh ≤ P₀.βb →
    ∀ (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
      (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
        RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
      {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → α₀ ≤ a₆' → α₁ ≤ a₆' → α₀ ≤ a → α₁ ≤ a → 0 < E₀ →
      α₁ / 2 ≤ 1 / 88 →
    ∀ (T' : ∀ j : ℕ, RetainedSmallField.RegularTerms (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T' j).E) →
    ∀ {Bβ : ℝ}, 0 ≤ Bβ → (∀ j, 1 ≤ j → j ≤ n → |βo j| ≤ Bβ) →
    -- the pair `𝐔 = e^{ia₀A'}U` with a gauge field `U`, and its forms
    ∀ {Zq : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S Zq)
      (Ux : SupportedConfig S (RetainedSmallField.fineSet S Zq) N) (A' : RetainedSmallField.XBonds S Zq → Mat)
      (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)),
      (∀ b, q.1 b = expU ((Complex.I * PairConcrete.aC S) • A' b) * Ux b) → (∀ b, Ux b ∈ G.carrier) →
    -- its restrictions to the domains of the terms treated directly are representatives of their spaces
      (∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD → hatCells S n mw hmw' hC hmn X ⊆ Y →
        X ⊆ Zq ∧ RetainedSmallField.PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2)
          (RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.restrictRealTo S Zq X Ux)
          (RetainedSmallField.restrictFormTo S Zq X A')) →
    -- the transports and the plaquettes of `𝐔` on the cubes of the action terms
    ∀ {αa : ℝ}, 0 ≤ αa → Real.sqrt N * αa ≤ 1 / 512 →
      (∀ j z, (RetainedSmallField.OldTerm.pair j z).Mem OD →
        hatCells S n mw hmw' hC hmn (RetainedSmallField.actCube S j z) ⊆ Y →
        (∀ μ y, y ∈ DirectAction.cubeX S.L j z → y + unit _ μ ∈ DirectAction.cubeX S.L j z →
          ∀ Z : Mat, ‖Ad (RetainedSmallField.pairConfig S q μ y) Z‖ ≤ 2 * ‖Z‖) ∧
        ∀ μ ν y, μ ≠ ν → LatticePaths.PlaqIn (DirectAction.cubeX S.L j z) μ ν y →
          hs (((plaq (RetainedSmallField.pairConfig S q) μ ν y : Matˣ) : Mat) - 1) ≤
            αa * (a0 S / ((S.L : ℝ) ^ j * a0 S)) ^ 2) →
      LieCQuad G (RetainedSmallField.formValue S Zq A', K, ψ, (repQuad S n mw hmw' hC q Ux K ψ p).p) →
      (∀ μ ν x, K μ ν x = -K ν μ x) →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
        ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) (repQuad S n mw hmw' hC q Ux K ψ p) →
    -- the critical quadruple `q^Y`, admissible on `Y^{∼−2}`
    ∀ (UY : Config N (SequenceAverages.N0 (TT))), (∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC) →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
        ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
        ⟨UY, 0, 0, critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY⟩ →
      (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
        RetainedSmallField.cube0 S m k.1 ⊆
          RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
        ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
        (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1) ∧
          b.plus ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1)) →
        γ'.length ≤ (TT).L ^ (m : ℕ) → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖) →
    -- the cubes of the step at `q^Y` and the reference coefficients
    ∀ {αg₀ αg₁ : ℝ}, 0 ≤ αg₀ → 0 ≤ αg₁ → (S.L : ℝ) ^ S.mM * (αg₀ + αg₁) ≤ c₀ → ∀ (C₁₇ : ℝ), 0 ≤ C₁₇ →
      16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αg₀ + αg₁))) ≤ 1 →
    ∀ (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
        RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αg₀ αg₁
          (RetainedSmallField.baseSite S m k.1)),
      (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
        RetainedSmallField.IsCubeGaugeOf Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 C₁₇ (gg m k)) →
    ∀ (U₀ : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S)),
      UY = AverageHolo.moveC U₀ (aC S • F) →
      (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
        RetainedSmallField.cube0 S m k.1 ⊆
          RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
        RetainedSmallField.CubePairRep Q ((m : ℕ) + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj))
            (RetainedSmallField.cube0 S m k.1) αg₀ αg₁
            (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S m k.1) UY (current (aC S) hG UY))
            (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) U₀)
            (RetainedSmallField.restrictForm S (RetainedSmallField.cube0 S m k.1) F) ∧
          ∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ y : BPt (RetainedSmallField.derivedSeq S hG Q.P Q.mc ((m : ℕ) + 1)
                (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) Q.mc_le (RetainedSmallField.cube0 S m k.1)),
                g' (crd S 0 y.val.2) = 1) ∧
            ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) μ →
              RetainedSmallField.derivedMinimiser S hG Q.P Q.mc ((m : ℕ) + 1)
                (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) Q.mc_le Q.m₁_le
                (RetainedSmallField.cube0 S m k.1) U₀ UY μ x = (UY.gauge g') μ x) →
    ∀ (c₀c : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k})
        j (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q (RetainedSmallField.cube0 S m k.1) j hj)
      (c_u : ∀ j (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q Set.univ j hj),
      C ≤ (S.L : ℝ) ^ S.mM → 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
      (∀ m ≤ n, ∀ j ≤ m, 32 * (RetainedSmallField.ngR S m j * sp S.L S.k j) ≤ ellT S.L S.mT) →
      (∀ m ≤ n, ∀ j ≤ m, 3 * StepCubes.stepSide S m + sp S.L S.k j ≤ ellT S.L S.mT / 2) →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ (βj ℓr : ℕ → ℝ),
      (∀ j (hj : j ≤ S.k), Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q hj (c_u j hj) (T' j) (βj j) (ℓr j)) →
      (∀ m ≤ n, ∀ j, 32 * (RetainedSmallField.ngR S m j * sp S.L S.k j) ≤ ℓr j) → (∀ j, βo j = (N : ℝ) * βj j) →
    -- the numbers `κ` and `q`
      4 * κ ≤ κ₁ - 2 → 15 * κ + 1 ≤ κ₁ - 1 → 2 + 2 ^ 8 ≤ κ / 20 → 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ / 10 →
      5 ^ 4 * (κ + 1 + Real.log 2) ≤ κ₁ - 1 →
      (S.L : ℝ) ^ 4 * Real.exp (-(27 / 2 * (θ / 2) * ((TT).L ^ (TT).mM : ℕ))) ≤ 1 / 2 →
    ∀ qM : ℕ, 4 ≤ qM →
    -- the radius `ε` and the size `η₁`
    ∀ ε η₁ : ℝ, 0 < ε → ε ≤ rStarRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ βh a₄ B_H κ₁ / 2 →
      (1 + 2 * Lr (hS S) ^ 3 * Cb) * ε ≤ a7 (hS S) rM →
      Real.exp (112 * κp) * rowF hG (hS S) rM Cb ε ≤ c₁₂ →
      2 * (20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * rowF hG (hS S) rM Cb ε) ≤ η₁ →
      0 < η₁ → η₁ < c₁₅ * min α₀ α₁ / 3 → η₁ < c₁₅' * min α₀ α₁ / 3 →
      (2 + cζ') * ((S.L : ℝ) ^ 2 * η₁) ≤ 1 / 512 →
      Cct * (2 * η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αg₀) ≤ 1 →
      1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁ →
      C * (η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αg₀) ≤ 1 →
      (∀ m ≤ n, ∀ j, 1 ≤ j → j + OD.Nt ≤ m →
        C * (sp S.L S.k j / sp S.L S.k m) * (η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αg₀) ≤ min α₀ α₁) →
      (S.L : ℝ) ^ OD.Nt ≤ S.L / min α₀ α₁ →
    -- the fields, the domain, and the constituents of the first two kinds
    ∀ (A AT : Form1 N (nn (hS S) S.mT S.k n)), ‖(g : ℂ) • A‖ ≤ ε → ‖(g : ℂ) • AT‖ ≤ ε →
      Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset → Y.Nonempty →
      RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y) →
    ∀ K₁₂ : Finset (RetainedSmallField.ConsIdx S n),
      K₁₂ ⊆ RetainedSmallField.consK12 OD (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset →
      -- the quadratic form of `𝐕_g`
      VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n)
          (repQuad S n mw hmw' hC q Ux K ψ p) Y A =
          1 / 2 * ∑ b, ∑ b', VgQForm S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n)
            (repQuad S n mw hmw' hC q Ux K ψ p) Y A b b' (A b) (A b') ∧
      -- the bound of `𝒬`
      (∀ b b', ‖VgQForm S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (yUnion S n)
          (repQuad S n mw hmw' hC q Ux K ψ p) Y A b b'‖ ≤
        243 * ((crlRL Krl cm hG rM S n mw hmw' hC c₁₂ C₁₉ θ βh a₄ B_H))⁻¹ ^ 3 *
            (16 * (252 * 16 * (Real.sqrt N * (10 * cQ) + 10 * (1 / 512)) * (1 / 512 / 5) * (S.L : ℝ) ^ 12) *
              Real.exp 256 + 1 * (3 * (2 * (hS S : ℝ) + 1) ^ 4) * Real.exp 32) *
          Real.exp (640 * κ₁) * ε * ((S.L : ℝ) ^ S.mM) ^ qM *
          Real.exp (-(2 * κ * (RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y) + Y.card)))) ∧
      -- the bound of `𝐕'' = 𝐕_J + 𝐕_c`
      ‖VJQ S n mw hmw' hC hG cset bset rM g (rUnion S n) (repQuad S n mw hmw' hC q Ux K ψ p) Y A +
          Vcons (lat_piSide_finite (S := TT) hmn).toFinset K₁₂ (RetainedSmallField.consK3 S n)
            (consCc S n mw hmw' hC hmn) (enl2Cells S n mw hmw' hC hmn)
            (fun i σ => if i ∈ K₁₂ then
                consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset
                  rM g (repQuad S n mw hmw' hC q Ux K ψ p)
                  (RetainedSmallField.consKfP (S := S) hG Q OD E βo cZ
                    (fun X => RetainedSmallField.restrictPairTo S Zq X q)
                    (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1) i) σ A
              else consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset
                  rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
                    (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
                    critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
                  (RetainedSmallField.critKf (S := S) hj Q OD E βo cZ gg UY U₀ F i) σ AT) Y‖ ≤
        (128 * ((S.L : ℝ) ^ S.mM) ^ 4 * (3 / 2 * detK hG * 2 * Lr (hS S) ^ 3 * 4 * Cul (hS S) rM *
              (1 + 2 * Lr (hS S) ^ 3 * CJ₁) + CdJ * ((1 + 2 * Lr (hS S) ^ 3 * CJ₂) +
              2 * Lr (hS S) ^ 3 * Cul (hS S) rM * (1 + 2 * Lr (hS S) ^ 3 * CJ₂) ^ 2)) * ε * Real.exp (16 * κ) +
          (((2 * (2 * S.L ^ 2 + 3) ^ 4 + 1 : ℕ) : ℝ) * (3 * (1 + 3 * cζ) * E₀ / (c₁₅ * min α₀ α₁) * η₁) *
              ((S.L ^ S.mM + 1) ^ 4 : ℕ) * (2 ^ 18 * Real.exp (2 ^ 9)) * Cdom *
              (16 * (3 * (S.L : ℝ) ^ 4) * ThetaC OD.Nt κ S.L) +
            ((4 ^ 4 * (2 * (S.L ^ 3 + 3) ^ 4 + 1) : ℕ) : ℝ) *
              (Bβ * (28800 * Real.sqrt N * (2 + cζ') * (αa + (2 + cζ') * ((S.L : ℝ) ^ 2 * η₁)) * (S.L : ℝ) ^ 2) *
                η₁) * Real.exp (256 * κ₁) *
              (16 * (S.L : ℝ) ^ (4 * S.mM) * ((OD.Nt + 3 + 2 : ℕ) * (S.L : ℝ) ^ (4 * (OD.Nt + 3)))) +
            Real.exp (14 ^ 4 * κ₁) * (4 ^ 4 * 5 * (S.L : ℝ) ^ 12 *
              (RetainedSmallField.cubeFc C C₂₀ c₁₅'' (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) βh κ E₀ Bβ pns *
                η₁)))) *
          Real.exp (-(4 / 5 * κ * RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y))) ∧
    -- the continuity in `g` at `g‖A‖, g‖Aᵀ‖ < ε`: the potentials `𝐕_g`, `𝐕_J`, and the rows at the admissible
    -- quadruples
    (‖(g : ℂ) • A‖ < ε → ‖(g : ℂ) • AT‖ < ε →
      ContinuousAt (fun g' : ℝ => VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g' (yUnion S n)
        (repQuad S n mw hmw' hC q Ux K ψ p) Y A) g ∧
      ContinuousAt (fun g' : ℝ => VJQ S n mw hmw' hC hG cset bset rM g' (rUnion S n)
        (repQuad S n mw hmw' hC q Ux K ψ p) Y A) g ∧
      ∀ (U : Config N (SequenceAverages.N0 (TT)))
        (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
          Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
        {Yc : Set (Tor (ellT (TT).L (TT).mT))} {σ : Finset (Tor (ellT (TT).L (TT).mT))},
        WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
          (YSigma (S := TT) S.mM n Yc ↑σ) (Quad.move U v) →
        ContinuousAt (fun g' : ℝ => rowsOf (ZSigma hD S.mM n Yc ↑σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g' (Quad.move U v) A)) g ∧
        ContinuousAt (fun g' : ℝ => rowsOf (ZSigma hD S.mM n Yc ↑σ)
          (rowsQ S n mw hmw' hC hG cset bset rM g' (Quad.move U v) AT)) g) ∧
    -- the data of every term at `g`: the parameter set, the admissibility, the rows, the holomorphy, and the
    -- continuity of the functions in a parameter of the old terms at the fields (at a real pair for `K₁₂`)
    (∀ i ∈ K₁₂.filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y),
        Y \ (consCc S n mw hmw' hC hmn i) ⊆ centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i) ∧
        WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
          (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ((Y \ (consCc S n mw hmw' hC hmn i) : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
          (repQuad S n mw hmw' hC q Ux K ψ p) ∧
        Real.exp (112 * κp) * retainedTripleSetLayerNorm
          (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y \ (consCc S n mw hmw' hC hmn i))) (fun _ => 1)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y \ (consCc S n mw hmw' hC hmn i)))
            (rowsQ S n mw hmw' hC hG cset bset rM g (repQuad S n mw hmw' hC q Ux K ψ p) A)) ≤ c₁₂ ∧
        ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (repQuad S n mw hmw' hC q Ux K ψ p) A κp (consCc S n mw hmw' hC hmn i)
          (RetainedSmallField.consKfP (S := S) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X q)
            (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1) i) (Y \ (consCc S n mw hmw' hC hmn i)) ∧
        ((∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) →
          ∀ t : (Y \ (consCc S n mw hmw' hC hmn i) : Finset (Tor (ellT (TT).L (TT).mT))) → ℂ, (∀ c, ‖t c‖ < Real.exp κp) →
          RetainedSmallField.ParamCont Q α₀ α₁ E₀ κ (fun E' β' H => RetainedSmallField.consKfP (S := S) hG Q OD E' β' cZ
              (fun X => RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0)
              (fun _ _ _ => 1) i H)
            ((paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (Y \ (consCc S n mw hmw' hC hmn i)) ωH KH ω0 K0 ωT KT a₃ a₅
                (extendParam _ t) (repQuad S n mw hmw' hC q Ux K ψ p)
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y \ (consCc S n mw hmw' hC hmn i)))
                  (rowsQ S n mw hmw' hC hG cset bset rM g (repQuad S n mw hmw' hC q Ux K ψ p) A))).val -
              (paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (Y \ (consCc S n mw hmw' hC hmn i)) ωH KH ω0 K0 ωT KT a₃ a₅
                (extendParam _ t) (repQuad S n mw hmw' hC q Ux K ψ p)
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y \ (consCc S n mw hmw' hC hmn i))) 0)).val))) ∧
    ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
        (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y),
      ∀ i ∈ (RetainedSmallField.consK3 S n).filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y₀),
        Y₀ \ (consCc S n mw hmw' hC hmn i) ⊆ centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i) ∧
        WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
          (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ((Y₀ \ (consCc S n mw hmw' hC hmn i) : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
          (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) ∧
        Real.exp (112 * κp) * retainedTripleSetLayerNorm
          (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y₀ \ (consCc S n mw hmw' hC hmn i))) (fun _ => 1)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y₀ \ (consCc S n mw hmw' hC hmn i)))
            (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT)) ≤ c₁₂ ∧
        ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT κp (consCc S n mw hmw' hC hmn i)
          (RetainedSmallField.critKf (S := S) hj Q OD E βo cZ gg UY U₀ F i) (Y₀ \ (consCc S n mw hmw' hC hmn i)) ∧
        (∀ t : (Y₀ \ (consCc S n mw hmw' hC hmn i) : Finset (Tor (ellT (TT).L (TT).mT))) → ℂ, (∀ c, ‖t c‖ < Real.exp κp) →
          RetainedSmallField.ParamCont Q α₀ α₁ E₀ κ (fun E' β' H => RetainedSmallField.critKf (S := S) hj Q OD E' β' cZ gg UY U₀ F i H)
            ((paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (Y₀ \ (consCc S n mw hmw' hC hmn i)) ωH KH ω0 K0 ωT KT a₃ a₅
                (extendParam _ t) (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y₀ \ (consCc S n mw hmw' hC hmn i)))
                  (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT))).val -
              (paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (Y₀ \ (consCc S n mw hmw' hC hmn i)) ωH KH ω0 K0 ωT KT a₃ a₅
                (extendParam _ t) (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y₀ \ (consCc S n mw hmw' hC hmn i))) 0)).val)) := by
  obtain ⟨c₀r, Krl, cm, cQ, CJ₁, CJ₂, CdJ, cr, Cb, hc₀r, hcm, hcQ, hCJ₁, hCJ₂, hCdJ, hK1, hcr, hCb, hRLp⟩ :=
    localised_action_rl G hG hGc hconn hN h h28 rM hrM βh
  obtain ⟨a₆, c₁₅, cζ, a₆', c₁₅', cζ', c₀, a, Cct, C, C₂₀, c₁₅'', CM, pns, ha₆, hc₁₅, hcζ, ha₆', hc₁₅', hcζ', hc₀,
    ha, hCct, hC0, hC₂₀, hc₁₅'', hCM, hVC⟩ :=
    VconsQ_layer G hG hGc hconn hN R₀ hL11 P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol βh hβ0 hβ1
  refine ⟨c₀r, Krl, cm, cQ, CJ₁, CJ₂, CdJ, cr, Cb, a₆, c₁₅, cζ, a₆', c₁₅', cζ', c₀, a, Cct, C, C₂₀, c₁₅'', CM, pns,
    hc₀r, hcm, hcQ, hCJ₁, hCJ₂, hCdJ, hK1, hcr, hCb, ha₆, hc₁₅, hcζ, ha₆', hc₁₅', hcζ', hc₀, ha, hCct, hC0, hC₂₀,
    hc₁₅'', hCM, ?_⟩
  intro S hSh n hj mw hmw' hC hM hR hD hlev hR2 hRM hML3w hR8 h22 RW ccube cE γ RX hQS hQSr hLD κp B δ θ IH I0 IT ωH
    KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκp0 hL2 hRMS hRMT hθ hr14 hC₁₉ hM6o h66 hmMo hLRo hRLo hexpθ κ₁ hκ₁2 hκp
    hc₁₂ a₄ B_H ha₄ hBH hγ hmn g hg cset bset hcO hbO Y hL2T h27T hr1 hc1 hL9T hN' hN4T hN4 hRS hΩ hLS hML hML3 h10
    hM6 Q hSL hSame hϱ hMQ hββ hβb OD E βo cZ α₀ α₁ E₀ κ hα₀ hα₁ hα₀₆ hα₁₆ hα₀₆' hα₁₆' hα₀a hα₁a hE₀ hα₁88 T'
    hET Bβ hBβ0 hBβ Zq q Ux A' K ψ p hrepR hUmem hrepX αa hαa hsαa hact hv hskew hadm UY hJ hadmY hAdY
    αg₀ αg₁ hαg₀ hαg₁ hsm C₁₇ hC₁₇ h16 gg hgg U₀ F hUY hqd c₀c c_u hCM_M hδM hℓ hsmall hκ9 hCM' βj ℓr hRef hℓr hβw
    hκ4 hκ15 hκ20 hκd hκκ hLω qM hqM ε η₁ hε hεr ha7ε hc₁₂ε hη₁ hη₁0 hη₁c hη₁c' hsh hC1 hC2 hC1' hC2' hNt A AT hA
    hAT hYL hYne hYd K₁₂ hK
  -- the quadruple `q₁ = Quad.move U (A', K, ψ, p″)`
  have hq₁ := repQuad_eq_move S n mw hmw' hC q Ux A' hrepR K ψ p
  have hadm₁ := hadm
  rw [hq₁] at hadm₁
  -- the part of `remainder_local`: the data at the admissible quadruples, `𝒬`, `𝐕_J`, the continuity in `g`
  obtain ⟨hdata, hrowF0, hVgQ, hQ, hJb, hcont, hrows⟩ := hRLp S hSh hj mw hmw' hC hD hlev hR2 hRM hML3w hR8 h22 hQS
    hQSr hLD hPF hκp0 hL2 hRMS hRMT hθ hr14 hC₁₉ hM6o h66 hmMo hLRo hRLo hexpθ hκ₁2 hκp hc₁₂ ha₄ hBH hγ hmn g hg cset
    bset hcO hbO Y _ _ hv hskew hadm₁ (by linarith only [hκ20]) hκ4 qM hqM ε hε hεr ha7ε A hA hYL hYne hYd
  have hadmY₀ := hadmY
  rw [← critQuad_move] at hadmY₀
  have hηY : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * rowF hG (hS S) rM Cb ε ≤ η₁ := by
    have : 0 ≤ 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * rowF hG (hS S) rM Cb ε := by
      positivity
    linarith only [this, hη₁]
  -- `𝐕_c`: `VconsQ_pair` at `κ_p` with the data of `rows_quad_data`
  have hVc := hVC S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g hj Y hPF hc₁₂.le
    (by linarith only [hκ₁2]) (by rw [hκp]; linarith only) hC₁₉ hL2T h27T hθ hr1 hc1 hL9T hN' hN4T hN4 hRMS hRMT hcO
    hbO hRS hΩ hLS hML hML3 h10 hM6 Q hSL hSame hϱ hMQ hββ hβb OD E βo cZ hα₀ hα₁ hα₀₆ hα₁₆ hα₀₆' hα₁₆' hα₀a
    hα₁a hE₀ hα₁88 T' hET hBβ0 hBβ q Ux A' K ψ p hrepR hUmem hrepX hαa hsαa hact hv hskew hadm A hrowF0
    (fun Cc σ hsub => by
      rw [hq₁]
      exact (mul_le_mul_of_nonneg_left (hdata _ _ A hA (GridMaps.admissible_mono hadm₁ hsub))
        (Real.exp_pos _).le).trans hc₁₂ε)
    (fun Cc σ hsub c => by
      rw [hq₁]
      exact (layerNorm_ge _ _ c).trans (hdata _ _ A hA (GridMaps.admissible_mono hadm₁ hsub)))
    UY hJ hadmY AT hrowF0
    (fun Cc σ hsub => (mul_le_mul_of_nonneg_left (hdata _ _ AT hAT (GridMaps.admissible_mono hadmY₀ hsub))
      (Real.exp_pos _).le).trans hc₁₂ε)
    (fun Cc σ hsub c => (layerNorm_ge _ _ c).trans (hdata _ _ AT hAT (GridMaps.admissible_mono hadmY₀ hsub)))
    hAdY hαg₀ hαg₁ hsm C₁₇ hC₁₇ h16 gg hgg U₀ F hUY hqd c₀c c_u hCM_M hδM hℓ hsmall hκ9 hCM' βj ℓr hRef hℓr hβw
    hη₁ hηY hη₁0 hη₁c hη₁c' hsh hC1 hC2 hC1' hC2' hNt hκ15 hκ20 hκd hκκ hLω hYL hYne hYd K₁₂ hK
  refine ⟨?_, fun b b' => ?_, ?_, ?_, hVc.2⟩
  · rw [hq₁]; exact hVgQ
  · rw [hq₁]; exact hQ b b'
  · -- `𝐕'' = 𝐕_J + 𝐕_c`
    rw [add_mul]
    exact (norm_add_le _ _).trans (add_le_add (by rw [hq₁]; exact hJb) hVc.1)
  · -- the continuity in `g`
    intro hAs hATs
    obtain ⟨h1, h2⟩ := hcont hAs
    refine ⟨?_, ?_, fun U v Yc σ had => ⟨hrows U v had A hAs, hrows U v had AT hATs⟩⟩ <;> rw [hq₁]
    · exact h1
    · exact h2

end RetainedUnit
end CoreLean

end
