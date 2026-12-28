module

public import CoreLean.LAIVCons
public import CoreLean.LAConsLin
public import CoreLean.LAIII47

@[expose] public section

/-! # `prop:localised-action`(iv) at a pair

BALABAN_CORE.tex, `prop:localised-action`(iv): "Let `𝒫` be a metric space, and for `h ∈ 𝒫` let a number `g(h) > 0`,
real numbers `β_j(h)`, and families `𝐄^{(j)}_h` be given such that the hypotheses hold for every `h`, with all the
other data fixed, such that `g` and the `β_j` are continuous, and such that `h ↦ 𝐄^{(j)}_h(X', q', z')` is continuous
at every real pair `q'` of `𝔘^c_j(X'; α₀, α₁)` […]. Let `h₀ ∈ 𝒫` and let `A` be real with `g(h₀)‖A‖_∞ < ε^f`. Then
the potentials […] `𝐕_h(Y; (𝐔, 𝐉), A)` at a real representative `(𝐔, 𝐉)` of the space of (ii) are continuous in `h`
at `h₀`."

`localised_action_iv_pair`: the hypotheses of `localised_action_iii_pair` at every parameter `x` of a topological space
`P`, the coupling `g`, the coefficients `β_o = Nβ_j`, the regular terms `T'` and their families `E` depending on `x`,
with `g` and the `β_o(·)_j` continuous and `x ↦ E(x)_j(X, q', z)` continuous at the real pairs `q'` of the second
space; at `x₀` with `g(x₀)‖A‖ < ε`, `g(x₀)‖A^T‖ < ε` and a real pair `q`, `x ↦ 𝐕_x(Y; q₁, q^Y, A, A^T)` (`VpairQ`) is
continuous at `x₀`. The proof is that of the core with the dominated convergence replaced by the compactness of the
closed polydisc (`consTQ_continuousAt`): on the open set `O` of the parameters with `g‖A‖, g‖A^T‖ < ε` the hypotheses
of (iii) hold, and (iii) gives at every `x ∈ O`
* the continuity in `g` at `g(x)` of `𝐕_g` and `𝐕_J` (`remainder_local`(ii), (iv)) and of the rows of the data;
* for every term of a constituent: the parameter set, the admissibility, the bound of the rows, the holomorphy
  (`ConsGoodAt`), and the continuity of `𝖪_𝔠` in a parameter of the old terms at the fields (`ParamCont`);
so every term of `Vcons` is continuous at `x₀` (`consTQ_continuousAt`, with the families `x ↦ E(x)`, `x ↦ β_o(x)`
composed with the first projection of `P × 𝔤^c`-forms), and so is the finite sum. The constants are those of (iii).
* `localised_action_iv_pair`. -/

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

/-- **`prop:localised-action`(iv) at a pair** (see the module documentation). -/
theorem localised_action_iv_pair (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
    ∀ (hmn : S.mM + n ≤ (TT).mT + (TT).k) {P : Type} [TopologicalSpace P] (gf : P → ℝ), Continuous gf →
      (∀ x, 0 < gf x) →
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
    ∀ (OD : RetainedSmallField.OldTermData S n) (Ef : P → ℕ → RetainedSmallField.TermFamily (N := N) S)
      (βof : P → ℕ → ℝ)
      (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
        RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
      {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → α₀ ≤ a₆' → α₁ ≤ a₆' → α₀ ≤ a → α₁ ≤ a → 0 < E₀ →
      α₁ / 2 ≤ 1 / 88 →
    ∀ (T'f : P → ∀ j : ℕ, RetainedSmallField.OldFamily (S := S) Q j α₀ α₁ E₀ κ),
      (∀ x j, Ef x j = (T'f x j).E) → (∀ x x' j, (T'f x j).dom = (T'f x' j).dom) →
      -- the continuity in the parameter: of the coefficients, and of the old terms at the real pairs
      (∀ j, Continuous fun x => βof x j) →
      (∀ j X, RetainedSmallField.IsLocDomain S j X → ∀ z, ∀ q', (∀ x, q' ∈ (T'f x j).dom.set X) →
        (∀ b, q'.1 b ∈ G.carrier) → (∀ b, q'.2 b ∈ G.lie) → Continuous fun x => (T'f x j).E X q' z) →
    ∀ {Bβ : ℝ}, 0 ≤ Bβ → (∀ x j, 1 ≤ j → j ≤ n → |βof x j| ≤ Bβ) →
    -- the representative `q₁` of the space of `Z ⊃ Y`, admissible on `Y`
    ∀ {Zq : Set (Tor (ellT S.L S.mT))},
      RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) (n + 1)) Zq →
      centreYc S n mw hmw' hC Y ⊆ Zq →
    ∀ (q : RetainedSmallField.PairOn (N := N) S Zq) (Ux : SupportedConfig S (RetainedSmallField.fineSet S Zq) N)
      (A' : RetainedSmallField.XBonds S Zq → Mat) (K : Form2 N (SequenceAverages.N0 S))
      (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) {α₀' α₁' : ℝ},
      0 ≤ α₀' → 0 ≤ α₁' → 6 * α₀' ≤ S.L * α₀ → 2 * α₁' ≤ S.L * α₁ → α₁' ≤ 1 / 88 →
      Real.sqrt N * α₀' ≤ 1 / 512 →
      RetainedSmallField.PairSpaceRep Q (n + 1) Zq α₀' α₁' α₀' q Ux A' →
      -- the restrictions to the domains of the terms treated directly are arguments
      (∀ x j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD → hatCells S n mw hmw' hC hmn X ⊆ Y →
        (RetainedSmallField.restrictPairTo S Zq X q, RetainedSmallField.restrictRealTo S Zq X Ux) ∈ (T'f x j).dom.arg X) →
      LieCQuad G (RetainedSmallField.formValue S Zq A', K, ψ, (repQuad S n mw hmw' hC q Ux K ψ p).p) →
      (∀ μ ν x, K μ ν x = -K ν μ x) →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
        ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) (repQuad S n mw hmw' hC q Ux K ψ p) →
    -- the critical quadruple `q^Y`, admissible on `Y^{∼−2}`
    ∀ (UY : Config N (SequenceAverages.N0 (TT))), (∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC) →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βh)
        ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
        ⟨UY, 0, 0, critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY⟩ →
      (1 ≤ n → ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ centreYc S n mw hmw' hC Y →
        n ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x) →
      (∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
        (∀ b ∈ γ', (TT).ef b.site ∈
            RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y) ∧
          (TT).ef b.plus ∈
            RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y)) →
        γ'.length ≤ (TT).L ^ n → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖) →
    -- the cubes of the step at `q^Y` and the reference coefficients
    ∀ {αg₀ αg₁ : ℝ}, 0 ≤ αg₀ → 0 ≤ αg₁ → (S.L : ℝ) ^ S.mM * (αg₀ + αg₁) ≤ c₀ → ∀ (C₁₇ : ℝ), 0 ≤ C₁₇ →
      16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αg₀ + αg₁))) ≤ 1 →
    ∀ (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
        RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αg₀ αg₁
          (RetainedSmallField.baseSite S m k.1)),
      (∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k},
        RetainedSmallField.IsCubeGaugeOf Q n (Nat.succ_le_of_lt hj) k.1 C₁₇ (gg (Fin.last n) k)) →
    ∀ (U₀ : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S)),
      UY = AverageHolo.moveC U₀ (aC S • F) →
      (∀ k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k},
        RetainedSmallField.cube0 S n k.1 ⊆
          RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
        RetainedSmallField.CubePairRep Q (n + 1) (Nat.succ_le_of_lt hj) (RetainedSmallField.cube0 S n k.1) αg₀ αg₁
            (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S n k.1) UY (current (aC S) hG UY))
            (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S n k.1)) U₀)
            (RetainedSmallField.restrictForm S (RetainedSmallField.cube0 S n k.1) F) ∧
          ∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ y : BPt (RetainedSmallField.derivedSeq S hG Q.P Q.mc (n + 1) (Nat.succ_le_of_lt hj) Q.mc_le
                (RetainedSmallField.cube0 S n k.1)), g' (crd S 0 y.val.2) = 1) ∧
            ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S n k.1)) μ →
              RetainedSmallField.derivedMinimiser S hG Q.P Q.mc (n + 1) (Nat.succ_le_of_lt hj) Q.mc_le Q.m₁_le
                (RetainedSmallField.cube0 S n k.1) U₀ UY μ x = (UY.gauge g') μ x) →
    ∀ (c₀c : ∀ (k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k})
        j (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q (RetainedSmallField.cube0 S n k.1) j hj)
      (c_u : ∀ (_ : P) (j : ℕ) (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q Set.univ j hj),
      C ≤ (S.L : ℝ) ^ S.mM → 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
      (∀ j ≤ n, 32 * (RetainedSmallField.ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT) →
      (∀ j ≤ n, 3 * StepCubes.stepSide S n + sp S.L S.k j ≤ ellT S.L S.mT / 2) →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ (βjf : P → ℕ → ℝ) (ℓr : P → ℕ → ℝ),
      (∀ x j (hj : j ≤ S.k),
        Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q hj (c_u x j hj) (T'f x j) (βjf x j) (ℓr x j)) →
      (∀ x j, 32 * (RetainedSmallField.ngR S n j * sp S.L S.k j) ≤ ℓr x j) →
      (∀ x j, βof x j = (N : ℝ) * βjf x j) →
    -- the numbers `κ` and `q`
      4 * κ ≤ κ₁ - 2 → 15 * κ + 1 ≤ κ₁ - 1 → 2 + 2 ^ 8 ≤ κ / 20 → 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ / 10 →
      5 ^ 4 * (κ + 1 + Real.log 2) ≤ κ₁ - 1 →
      (S.L : ℝ) ^ 4 * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ≤ 1 / 2 →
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
      (∀ j, 1 ≤ j → j + OD.Nt ≤ n →
        C * (sp S.L S.k j / sp S.L S.k n) * (η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αg₀) ≤ min α₀ α₁) →
      (S.L : ℝ) ^ OD.Nt ≤ S.L / min α₀ α₁ →
    -- the fields, the domain, and the constituents of the first two kinds
    ∀ (A AT : Form1 N (nn (hS S) S.mT S.k n)) (x₀ : P), ‖(gf x₀ : ℂ) • A‖ < ε → ‖(gf x₀ : ℂ) • AT‖ < ε →
      Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset → Y.Nonempty →
      RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y) →
    ∀ K₁₂ : Finset (RetainedSmallField.ConsIdx S n),
      K₁₂ ⊆ RetainedSmallField.consK12 OD (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset →
    -- at a real representative: the continuity
      ((∀ b, q.1 b ∈ G.carrier) → (∀ b, q.2 b ∈ G.lie) →
      ContinuousAt (fun x => VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM (gf x)
        (repQuad S n mw hmw' hC q Ux K ψ p)
        (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
        K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn)
        (fun i => RetainedSmallField.consKfP (S := S) hG Q OD (Ef x) (βof x) cZ
          (fun X => RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0)
          (fun _ _ _ => 1) i)
        (fun i => RetainedSmallField.critKf (S := S) hj Q OD (Ef x) (βof x) cZ gg UY U₀ F i) Y A AT) x₀) ∧
    -- the linearity in the old terms, at every representative
      ∀ (s : Finset P) (c : P → ℂ), (∀ x ∈ s, gf x = gf x₀) → ∑ x ∈ s, c x = 0 →
        (∀ j X q z, ∑ x ∈ s, c x * Ef x j X q z = 0) → (∀ j, ∑ x ∈ s, c x * (βof x j : ℂ) = 0) →
        ∑ x ∈ s, c x * VpairQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM (gf x)
        (repQuad S n mw hmw' hC q Ux K ψ p)
        (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
        K₁₂ (RetainedSmallField.consK3top S n) (consCc S n mw hmw' hC hmn)
        (fun i => RetainedSmallField.consKfP (S := S) hG Q OD (Ef x) (βof x) cZ
          (fun X => RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0)
          (fun _ _ _ => 1) i)
        (fun i => RetainedSmallField.critKf (S := S) hj Q OD (Ef x) (βof x) cZ gg UY U₀ F i) Y A AT = 0 := by
  obtain ⟨c₀r, Krl, cm, cQ, CJ₁, CJ₂, CdJ, cr, Cb, a₆, c₁₅, cζ, a₆', c₁₅', cζ', c₀, a, Cct, C, C₂₀, c₁₅'', CM, pns,
    hc₀r, hcm, hcQ, hCJ₁, hCJ₂, hCdJ, hK1, hcr, hCb, ha₆, hc₁₅, hcζ, ha₆', hc₁₅', hcζ', hc₀, ha, hCct, hC0, hC₂₀,
    hc₁₅'', hCM, hLA⟩ :=
    localised_action_iii_pair G hG hGc hconn hN h h28 rM hrM R₀ hL11 P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol βh
      hβ0 hβ1
  refine ⟨c₀r, Krl, cm, cQ, CJ₁, CJ₂, CdJ, cr, Cb, a₆, c₁₅, cζ, a₆', c₁₅', cζ', c₀, a, Cct, C, C₂₀, c₁₅'', CM, pns,
    hc₀r, hcm, hcQ, hCJ₁, hCJ₂, hCdJ, hK1, hcr, hCb, ha₆, hc₁₅, hcζ, ha₆', hc₁₅', hcζ', hc₀, ha, hCct, hC0, hC₂₀,
    hc₁₅'', hCM, ?_⟩
  intro S hSh n hj mw hmw' hC hM hR ΩD hD hWD hlev hR2 hRM hML3w hR8 h22 RW ccube cE γ RX hQS hQSr hLD κp B δ θ IH I0 IT ωH
    KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ hPF hκp0 hL2 hRMS hRMT hθ hr14 hC₁₉ hM6o h66 hmMo hLRo hRLo hexpθ κ₁ hκ₁2 hκp hc₁₂ a₄
    B_H ha₄ hBH hγ hmn P _ gf hgf hg0 cset bset hcO hbO Y hL2T h27T hr1 hc1 hL9T hN' hN4T hN4 hRS hΩ hLS hML hML3 h10
    hM6 Q hSL hSame hϱ hMQ hββ hβb OD Ef βof cZ α₀ α₁ E₀ κ hα₀ hα₁ hα₀₆ hα₁₆ hα₀₆' hα₁₆' hα₀a hα₁a hE₀ hα₁88 T'f
    hET hdom hβc hEc Bβ hBβ0 hBβ Zq hZq hYZ q Ux A' K ψ p α₀' α₁' hα₀' hα₁' h6 h2 h88 hsα hrep harg hv hskew hadm UY hJ hadmY
    hjY hAdY αg₀ αg₁ hαg₀ hαg₁ hsm C₁₇ hC₁₇ h16 gg hgg U₀ F hUY hqd c₀c c_u hCM_M hδM hℓ hsmall hκ9 hCM' βjf ℓr hRef
    hℓr hβw hκ4 hκ15 hκ20 hκd hκκ hLω qM hqM ε η₁ hε hεr ha7ε hc₁₂ε hη₁ hη₁0 hη₁c hη₁c' hsh hC1 hC2 hC1' hC2' hNt A AT
    x₀ hA hAT hYL hYne hYd K₁₂ hK
  -- the quadruple `q₁ = Quad.move U (A', K, ψ, p″)`
  have hq₁ := repQuad_eq_move S n mw hmw' hC q Ux A' hrep.rep K ψ p
  -- the open set `O` of the parameters with `g‖A‖, g‖A^T‖ < ε`, and (iii) at its parameters
  have hgc : Continuous fun x => ((gf x : ℝ) : ℂ) := Complex.continuous_ofReal.comp hgf
  have hO : IsOpen {x | ‖(gf x : ℂ) • A‖ < ε ∧ ‖(gf x : ℂ) • AT‖ < ε} := by
    rw [Set.setOf_and]
    exact (isOpen_lt (continuous_norm.comp (hgc.smul continuous_const)) continuous_const).inter
      (isOpen_lt (continuous_norm.comp (hgc.smul continuous_const)) continuous_const)
  have hx₀ : x₀ ∈ {x | ‖(gf x : ℂ) • A‖ < ε ∧ ‖(gf x : ℂ) • AT‖ < ε} := ⟨hA, hAT⟩
  have hL := fun x (hx : x ∈ {x | ‖(gf x : ℂ) • A‖ < ε ∧ ‖(gf x : ℂ) • AT‖ < ε}) =>
    hLA S hSh hj mw hmw' hC hD hlev hR2 hRM hML3w hR8 h22 hQS hQSr hLD hPF hκp0 hL2 hRMS hRMT hθ hr14 hC₁₉ hM6o h66
      hmMo hLRo hRLo hexpθ hκ₁2 hκp hc₁₂ ha₄ hBH hγ hmn (gf x) (hg0 x) cset bset hcO hbO Y hL2T h27T hr1 hc1 hL9T hN'
      hN4T hN4 hRS hΩ hLS hML hML3 h10 hM6 Q hSL hSame hϱ hMQ hββ hβb OD (Ef x) (βof x) cZ hα₀ hα₁ hα₀₆ hα₁₆ hα₀₆'
      hα₁₆' hα₀a hα₁a hE₀ hα₁88 (T'f x) (hET x) hBβ0 (hBβ x) hZq hYZ q Ux A' K ψ p hα₀' hα₁' h6 h2 h88 hsα hrep (harg x) hv
      hskew hadm UY hJ hadmY hjY hAdY hαg₀ hαg₁ hsm C₁₇ hC₁₇ h16 gg hgg U₀ F hUY hqd c₀c (c_u x) hCM_M hδM hℓ hsmall hκ9
      hCM' (βjf x) (ℓr x) (hRef x) (hℓr x) (hβw x) hκ4 hκ15 hκ20 hκd hκκ hLω qM hqM ε η₁ hε hεr ha7ε hc₁₂ε hη₁ hη₁0 hη₁c hη₁c'
      hsh hC1 hC2 hC1' hC2' hNt A AT hx.1.le hx.2.le hYL hYne hYd K₁₂ hK
  -- the good cubes are not in `K₁₂`
  have hK3 : ∀ i ∈ RetainedSmallField.consK3top S n, i ∉ K₁₂ := by
    intro i hi hiK
    obtain ⟨τ, -, rfl⟩ := Finset.mem_map.1 (hK hiK)
    simp [RetainedSmallField.consK3top] at hi
  -- the critical quadruple has `𝔤^c`-valued entries and a zero second entry
  have hvY : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
      (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY) :=
    ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun _ _ _ => (G.lieCSubmodule hG).zero_mem,
      fun _ => (G.lieCSubmodule hG).zero_mem, fun μ x => by
        change critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY μ x ∈ G.lieC
        unfold critP
        split_ifs
        · exact hJ μ x
        · exact (G.lieCSubmodule hG).zero_mem⟩
  -- the parameter `(x, H)` of the functions of the constituents: `E(x)`, `β_o(x)` and the field `H`
  have hβc' : ∀ j, Continuous fun y : P × Form1 N (SequenceAverages.N0 (TT)) => βof y.1 j := fun j =>
    (hβc j).comp continuous_fst
  have hEc' : ∀ j X, RetainedSmallField.IsLocDomain S j X → ∀ z, ∀ q', (∀ y : P × Form1 N (SequenceAverages.N0 (TT)), q' ∈ (T'f y.1 j).dom.set X) →
      (∀ b, q'.1 b ∈ G.carrier) → (∀ b, q'.2 b ∈ G.lie) →
      Continuous fun y : P × Form1 N (SequenceAverages.N0 (TT)) => (T'f y.1 j).E X q' z :=
    fun j X hX z q' hq' h1 h2 => (hEc j X hX z q' (fun x => hq' (x, 0)) h1 h2).comp continuous_fst
  refine ⟨fun hq₁r hq₂r => ?_, fun s c hgs hc hrE hrβ => ?_⟩
  swap
  · have hO' : ∀ x ∈ s, x ∈ {x | ‖(gf x : ℂ) • A‖ < ε ∧ ‖(gf x : ℂ) • AT‖ < ε} := fun x hx =>
      ⟨by rw [hgs x hx]; exact hA, by rw [hgs x hx]; exact hAT⟩
    refine (Finset.sum_congr rfl fun x hx => ?_).trans (RetainedSmallField.sum_linRel s c hc
      (VgQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM (gf x₀) (yUnion S n)
          (repQuad S n mw hmw' hC q Ux K ψ p) Y A +
        VJQ S n mw hmw' hC hG cset bset rM (gf x₀) (rUnion S n) (repQuad S n mw hmw' hC q Ux K ψ p) Y A)
      (K₁₂.filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y))
      ((lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y))
      (fun Y₀ => (RetainedSmallField.consK3top S n).filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y₀))
      (fun x i => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM (gf x₀)
        (repQuad S n mw hmw' hC q Ux K ψ p) (RetainedSmallField.consKfP (S := S) hG Q OD (Ef x) (βof x) cZ
          (fun X => RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0)
          (fun _ _ _ => 1) i) (Y \ consCc S n mw hmw' hC hmn i) A)
      (fun x Y₀ i => consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM (gf x₀)
        (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
        (RetainedSmallField.critKf (S := S) hj Q OD (Ef x) (βof x) cZ gg UY U₀ F i) (Y₀ \ consCc S n mw hmw' hC hmn i) AT)
      (fun i hi => ?_) fun Y₀ hY₀ i hi => ?_)
    · unfold VpairQ Vcons
      rw [hgs x hx]
      refine congrArg (fun a : ℂ => c x * (_ + a)) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i hi => ?_)
        (Finset.sum_congr rfl fun Y₀ _ => Finset.sum_congr rfl fun i hi => ?_))
      · exact if_pos (Finset.mem_filter.1 hi).1
      · exact if_neg (hK3 i (Finset.mem_filter.1 hi).1)
    · -- a constituent of the first two kinds
      have hf := fun x (hx : x ∈ {x | ‖(gf x : ℂ) • A‖ < ε ∧ ‖(gf x : ℂ) • AT‖ < ε}) =>
        (hL x hx).2.2.2.2.1 i hi
      have hadm₀ := (hf x₀ hx₀).2.1
      rw [hq₁] at hadm₀ ⊢
      refine consTQ_linRel S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset
        bset rM (gf x₀) (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux)
        (RetainedSmallField.formValue S Zq A', K, ψ, (repQuad S n mw hmw' hC q Ux K ψ p).p) A (hPF _) hc₁₂.le hκp0 hv
        hskew _ (hf x₀ hx₀).1 hadm₀ (fun _ => rowsProj_mem hG _ _) ?_ s c _ (fun x hx => ?_) fun t ht => ?_
      · rw [← hq₁]
        exact (hf x₀ hx₀).2.2.1
      · have h := (hf x (hO' x hx)).2.2.2.1
        rw [hgs x hx, hq₁] at h
        exact h
      · rw [← hq₁]
        exact ((hf x₀ hx₀).2.2.2.2 t ht).2 s c Ef βof T'f hET (fun x j => hdom x x₀ j) hrE hrβ
    · -- a constituent of the third kind
      have hf := fun x (hx : x ∈ {x | ‖(gf x : ℂ) • A‖ < ε ∧ ‖(gf x : ℂ) • AT‖ < ε}) =>
        (hL x hx).2.2.2.2.2 Y₀ hY₀ i hi
      refine consTQ_linRel S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset
        bset rM (gf x₀) UY _ AT (hPF _) hc₁₂.le hκp0 hvY (fun _ _ _ => by simp) _ (hf x₀ hx₀).1 (hf x₀ hx₀).2.1
        (fun _ => rowsProj_mem hG _ _) (hf x₀ hx₀).2.2.1 s c _ (fun x hx => ?_) fun t ht =>
          ((hf x₀ hx₀).2.2.2.2 t ht).2 s c Ef βof T'f hET (fun x j => hdom x x₀ j) hrE hrβ
      have h := (hf x (hO' x hx)).2.2.2.1
      rw [hgs x hx] at h
      exact h
  unfold VpairQ Vcons
  refine (((hL x₀ hx₀).2.2.2.1 hA hAT).1.comp hgf.continuousAt).add
    (((hL x₀ hx₀).2.2.2.1 hA hAT).2.1.comp hgf.continuousAt) |>.add
    ((tendsto_finsetSum _ fun i hi => ?_).add (tendsto_finsetSum _ fun Y₀ hY₀ => tendsto_finsetSum _ fun i hi => ?_))
  · -- a constituent of the first two kinds, at `q₁` and `A`
    simp only [if_pos (Finset.mem_filter.1 hi).1]
    have hf := fun x (hx : x ∈ {x | ‖(gf x : ℂ) • A‖ < ε ∧ ‖(gf x : ℂ) • AT‖ < ε}) =>
      (hL x hx).2.2.2.2.1 i hi
    have hadm₀ := (hf x₀ hx₀).2.1
    rw [hq₁] at hadm₀ ⊢
    refine consTQ_continuousAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset
      bset rM (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux)
      (RetainedSmallField.formValue S Zq A', K, ψ, (repQuad S n mw hmw' hC q Ux K ψ p).p) A (hPF _) hc₁₂.le hκp0 hv
      hskew _ (hf x₀ hx₀).1 hadm₀ gf
      (fun x H => RetainedSmallField.consKfP (S := S) hG Q OD (Ef x) (βof x) cZ
        (fun X => RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.pairConfig S q) (fun _ _ => 0)
        (fun _ _ _ => 1) i H) hO hx₀ (fun _ _ _ => rowsProj_mem hG _ _) (fun x hx => ?_) (fun x hx => ?_)
      (fun x hx => ?_) (fun x hx t ht => ?_)
    · rw [← hq₁]
      exact (hf x hx).2.2.1
    · exact ((((hL x hx).2.2.2.1 hx.1 hx.2).2.2 _ _ hadm₀).1.comp hgf.continuousAt).continuousWithinAt
    · rw [← hq₁]
      exact (hf x hx).2.2.2.1
    · rw [← hq₁]
      exact (((hf x hx).2.2.2.2 t ht).1 hq₁r hq₂r).1 (fun y : P × Form1 N (SequenceAverages.N0 (TT)) => Ef y.1)
        (fun y => βof y.1) (fun y => T'f y.1) (fun y j => hET y.1 j) (fun y j => hdom y.1 x j) hβc' hEc' Prod.snd continuous_snd _ rfl
  · -- a constituent of the third kind, at `q^Y` and `A^T`
    simp only [if_neg (hK3 i (Finset.mem_filter.1 hi).1)]
    have hf := fun x (hx : x ∈ {x | ‖(gf x : ℂ) • A‖ < ε ∧ ‖(gf x : ℂ) • AT‖ < ε}) =>
      (hL x hx).2.2.2.2.2 Y₀ hY₀ i hi
    refine consTQ_continuousAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset
      bset rM UY _ AT (hPF _) hc₁₂.le hκp0 hvY (fun _ _ _ => by simp) _ (hf x₀ hx₀).1 (hf x₀ hx₀).2.1 gf
      (fun x H => RetainedSmallField.critKf (S := S) hj Q OD (Ef x) (βof x) cZ gg UY U₀ F i H) hO hx₀
      (fun _ _ _ => rowsProj_mem hG _ _) (fun x hx => (hf x hx).2.2.1)
      (fun x hx => ((((hL x hx).2.2.2.1 hx.1 hx.2).2.2 _ _ (hf x₀ hx₀).2.1).2.comp
        hgf.continuousAt).continuousWithinAt)
      (fun x hx => (hf x hx).2.2.2.1) (fun x hx t ht => ?_)
    exact ((hf x hx).2.2.2.2 t ht).1 (fun y : P × Form1 N (SequenceAverages.N0 (TT)) => Ef y.1) (fun y => βof y.1)
      (fun y => T'f y.1) (fun y j => hET y.1 j) (fun y j => hdom y.1 x j) hβc' hEc' Prod.snd continuous_snd _ rfl

end RetainedUnit
end CoreLean

end
