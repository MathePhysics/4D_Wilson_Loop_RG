module

public import CoreLean.LAConsts
public import CoreLean.LAIII36
public import CoreLean.LAIII35
public import CoreLean.LAIII33
public import CoreLean.LAIII34

@[expose] public section

/-! # `prop:localised-action`(iii): the constituent part of the potential at the background

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the first two kinds" and "the constituents
of the third kind", at the background: the constituent part `𝐕_c(Y; A)` of the potential of a domain `Y` with the
functions `𝖪_𝔠 = consKf` of `def:constituents` at the background `U = U_{n+1}`, the gauges of the good cubes chosen at
the background (`bgHc`, `bgΘc`).

`VconsQ_bg`: with constants uniform in the setting, at a function `A` whose data `𝔟(A)` are `𝔤^c`-valued and small
(`h𝔟`, `h𝔟s`, layer norm `B_𝔟`), for every size `η₁ ⩾ η₀ = 20C₁₉c₁e^{112κ₁}B_𝔟` below the radii of the three kinds,
`|𝐕_c(Y; A)| ⩽ (C₁F_d + C₂F_a + C₃F_c)η₁e^{−(4/5)κd_n(Y)}` for every nonempty `Y` whose cells form a domain of `𝐃_n`,
with `F_d = 3(1 + 3c_ζ)E₀/(c₁₅min{α₀, α₁})` (`eq:constituent-direct`, `triple_bound_bg`),
`F_a = B_β·28800√N(2 + c'_ζ)(L²α_b + (2 + c'_ζ)L²η₁)L²` (`eq:constituent-action`, `pair_bound_bg`, the background
regular with `α_b`), and `F_c = cubeFc` (`eq:constituent-cube`, `cube_bound_bg`). The hypotheses `ConsGood` of the sum
are `consGood_bg`, with the holomorphy of the first kind from `triple_bound_bg` and of the third from
`KCube_analytic_bg`; the functions of the pairs which are not constituents vanish (`consKf_eq_zero`); the sum is
`VconsQ_le`. The second conjunct records these hypotheses and, for `prop:localised-action`(iv), the continuity of every constituent
in a parameter of the terms and the weights at the differences of the fields of its lifts (`consGood_bg`, with the
continuity of the first kind from `triple_bound_bg` and of the third from `KCube_analytic_bg`).
* `VconsQ_bg`. -/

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

/-- **The constituent part of the potential at the background** (see the module documentation). -/
theorem VconsQ_bg (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hL11 : 11 ≤ R₀.L)
    (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁)
    (hBox : RetainedGauge.RetainedBoxGaugeTheorem hG R₀.L m₁ R₁)
    (hsimple : RetainedSmallField.SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p)
    (hδp : 0 < δp) (hCt : 0 < Ct) (hCs : 1 ≤ Cs)
    (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (βh : ℝ) (hβ0 : 0 < βh) (hβ1 : βh ≤ 1) :
    ∃ (c₅ B₂ cbt a₆ c₁₅ cζ cζ' c₀ a C C₂₀ c₁₅' CM : ℝ) (pns : ℕ) (c₀₂ a₂ Cct : ℝ),
      0 < c₅ ∧ 0 ≤ B₂ ∧ 0 < cbt ∧ 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < cζ ∧ 0 < cζ' ∧ 0 < c₀ ∧ 0 < a ∧ 0 < C ∧ 0 < C₂₀ ∧
      0 < c₁₅' ∧ 0 < CM ∧ 0 < c₀₂ ∧ 0 < a₂ ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    -- the walk sequence, the families of `prop:parameter-field`, and the background quadruple
    {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (U' : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (A : Form1 N (nn (hS S) S.mT S.k n))
    {κ₁ βp B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ},
    (∀ Yc, PFConclusions hG S.mM n Yc κ₁ βp B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅) →
    (∀ Yc, PFLocalisation hG S.mM n Yc κ₁ βp ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅) →
    (∀ Yc, PFMono hG S.mM n Yc κ₁ βp ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅) →
    0 ≤ c₁₂ → ∀ {κp : ℝ}, 1 ≤ κp → κp < κ₁ →
    LieCQuad G v → (∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) →
    WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ βp) Set.univ
      (Quad.move U' v) →
    -- the data of `A`
    (∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v) A c ∈ G.lieC) →
    (∀ Z : Set (Tor (ellT (TT).L (TT).mT)), Real.exp (112 * κ₁) * retainedTripleSetLayerNorm Z (fun _ => 1)
        (rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v) A)) ≤ c₁₂) →
    ∀ (U : Config N (SequenceAverages.N0 S)), (Quad.move U' v).U = U →
    0 ≤ C₁₉ → 2 ≤ (TT).L → 27 ≤ (TT).R → 0 < θ →
    (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) →
    (∀ (Z : Set (Tor (ellT (TT).L (TT).mT))) c,
      rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v) A) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n) →
    ∀ {Bb : ℝ}, 0 ≤ Bb →
    (∀ (Z : Set (Tor (ellT (TT).L (TT).mT))) c,
      c.val.ac * ‖rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v) A) c‖ ≤ Bb) →
    0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2) → 9 ≤ (TT).L →
    -- the sequence of the step
    4 * (S.L ^ n + 2) < SequenceAverages.N0 S → ∀ (hj : n < S.k), 27 ≤ S.R → S.Ω (n + 2) = ∅ → 15 ≤ S.L →
    S.L ^ 2 ≤ S.L ^ S.mM → S.L ^ 3 ≤ S.L ^ S.mM → 2 * S.L ≤ S.R * S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
    6 ≤ S.L ^ S.mM → m₁ ≤ S.mM → S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    -- the old terms
    ∀ (Q : RetainedSmallField.PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.P.Good → Q.βd = βh → βh ≤ P₀.βb → Q.βd ≤ Q.P.βb → βp = Q.βd →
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
    -- the reference coefficients and the geometry of the cubes (`KCube_background`)
    (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}) j
      (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q (RetainedSmallField.cube0 S m k.1) j hj) →
    ∀ (c_u : ∀ j (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q Set.univ j hj),
      C ≤ (S.L : ℝ) ^ S.mM → 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
      (∀ m : Fin (n + 1), ∀ j ≤ (m : ℕ), 32 * (RetainedSmallField.ngR S m j * sp S.L S.k j) ≤ ellT S.L S.mT) →
      (∀ m : Fin (n + 1), ∀ j ≤ (m : ℕ), 3 * StepCubes.stepSide S m + sp S.L S.k j ≤ ellT S.L S.mT / 2) →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ (βj ℓr : ℕ → ℝ),
      (∀ j (hj : j ≤ S.k), Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q hj (c_u j hj) (Tt j)
        (βj j) (ℓr j)) →
      (∀ m : Fin (n + 1), ∀ j, 32 * (RetainedSmallField.ngR S m j * sp S.L S.k j) ≤ ℓr j) →
      (∀ j, βs j = (N : ℝ) * βj j) →
    ∀ {Bβ : ℝ}, 0 ≤ Bβ → (∀ j, 1 ≤ j → j ≤ n → |βs j| ≤ Bβ) →
    -- the size `η₁` of the fields
    ∀ {η₁ : ℝ}, 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η₁ → 0 < η₁ →
      η₁ < c₁₅ * min α₀ α₁ / 3 →
      Cct * (η₁ + η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ 1 →
      1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁ →
      C * (η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ 1 →
      (∀ m : Fin (n + 1), ∀ j, 1 ≤ j → j + OD.Nt ≤ (m : ℕ) →
        C * (sp S.L S.k j / sp S.L S.k m) * (η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ min α₀ α₁) →
      (S.L : ℝ) ^ OD.Nt ≤ S.L / min α₀ α₁ →
      (2 + cζ') * ((S.L : ℝ) ^ 2 * η₁) ≤ 1 / 512 →
    -- the numbers of the sums
      15 * κ + 1 ≤ κp - 1 → 2 + 2 ^ 8 ≤ κ / 20 → 2 ^ 9 * (6 * Real.log 2 + 1) ≤ κ / 10 →
      5 ^ 4 * (κ + 1 + Real.log 2) ≤ κp - 1 →
      (S.L : ℝ) ^ 4 * Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) ≤ 1 / 2 →
    ∀ (Y : Finset (Tor (ellT (TT).L (TT).mT))), Y ⊆ (lat_piSide_finite (S := TT) hmn).toFinset → Y.Nonempty →
      RetainedSmallField.IsLocDomain S n (centreYc S n mw hmw' hC Y) →
      ‖VconsQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U' v)
          (RetainedSmallField.consK12 OD (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset)
          (RetainedSmallField.consK3 S n) (consCc S n mw hmw' hC hmn)
          (RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U
            (bgHc Q (Nat.succ_le_of_lt hj) gg U) (bgΘc Q (Nat.succ_le_of_lt hj) gg U)) Y A‖ ≤
        (((2 * (2 * S.L ^ 2 + 3) ^ 4 + 1 : ℕ) : ℝ) * (3 * (1 + 3 * cζ) * E₀ / (c₁₅ * min α₀ α₁) * η₁) *
            ((S.L ^ S.mM + 1) ^ 4 : ℕ) * (2 ^ 18 * Real.exp (2 ^ 9)) * Cdom *
            (16 * (3 * (S.L : ℝ) ^ 4) * ThetaC OD.Nt κ S.L) +
          ((4 ^ 4 * (2 * (S.L ^ 3 + 3) ^ 4 + 1) : ℕ) : ℝ) *
            (Bβ * (28800 * Real.sqrt N * (2 + cζ') *
              ((S.L : ℝ) ^ 2 * αb + (2 + cζ') * ((S.L : ℝ) ^ 2 * η₁)) * (S.L : ℝ) ^ 2) * η₁) *
            Real.exp (256 * κp) *
            (16 * (S.L : ℝ) ^ (4 * S.mM) * ((OD.Nt + 3 + 2 : ℕ) * (S.L : ℝ) ^ (4 * (OD.Nt + 3)))) +
          Real.exp (14 ^ 4 * κp) * (4 ^ 4 * 5 * (S.L : ℝ) ^ 12 *
            (RetainedSmallField.cubeFc C C₂₀ c₁₅' (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) βh κ E₀ Bβ pns * η₁))) *
        Real.exp (-(4 / 5 * κ * RetainedSmallField.linearSize S n (centreYc S n mw hmw' hC Y))) ∧
    -- the hypotheses of the sum and the continuity of the constituents in a parameter (`prop:localised-action`(iv))
    ∀ i ∈ RetainedSmallField.consK12 OD (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset ∪
        RetainedSmallField.consK3 S n,
    ConsGood S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move U' v) A κ₁ κp
      (consCc S n mw hmw' hC hmn i)
      (RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U
        (bgHc Q (Nat.succ_le_of_lt hj) gg U) (bgΘc Q (Nat.succ_le_of_lt hj) gg U) i) ∧
    ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ ⊆ centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i) →
    ∀ t : σ → ℂ, (∀ c, ‖t c‖ < Real.exp κ₁) →
      RetainedSmallField.ParamCont (fun j => (Tt j).dom) E₀ κ
        (fun E' β' => RetainedSmallField.consKf (S := S) hG Q OD E' β' cZ U
          (bgHc Q (Nat.succ_le_of_lt hj) gg U) (bgΘc Q (Nat.succ_le_of_lt hj) gg U) i)
        ((paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) σ ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam σ t) (Quad.move U' v)
            (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) σ)
              (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U' v) A))).val -
          (paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) σ ωH KH ω0 K0 ωT KT a₃ a₅
            (extendParam σ t) (Quad.move U' v)
            (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) σ) 0)).val) := by
  obtain ⟨c₅, B₂, cbt, a₆, c₁₅, cζ, hc₅, hB₂, hcbt, ha₆, hc₁₅, hcζ, hTB⟩ :=
    RetainedSmallField.triple_bound_bg G hG hGc hconn R₀ P₀ hP₀ hSize hBox
  obtain ⟨cζ', hcζ', hPB⟩ := RetainedSmallField.pair_bound_bg (N := N) hG
  obtain ⟨c₀, a, C, C₂₀, c₁₅', CM, pns, hc₀, ha, hC0, hC₂₀, hc₁₅', hCM, hCB⟩ :=
    RetainedSmallField.cube_bound_bg G hG hGc hconn hN R₀ hL11 P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol βh hβ0 hβ1
  obtain ⟨c₀₂, a₂, Cct, hc₀₂, ha₂, hCct, hKA⟩ := RetainedSmallField.KCube_analytic_bg G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₅, B₂, cbt, a₆, c₁₅, cζ, cζ', c₀, a, C, C₂₀, c₁₅', CM, pns, c₀₂, a₂, Cct, hc₅, hB₂, hcbt, ha₆, hc₁₅, hcζ,
    hcζ', hc₀, ha, hC0, hC₂₀, hc₁₅', hCM, hc₀₂, ha₂, hCct, ?_⟩
  intro S n mw hmw' hC hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g U' v A κ₁ βp B δ θ ccube cE γ RX
    c₁₂ C₁₉ hPF hLoc hMono hc₁₂ κp hκ1 hκ₁ hv hskew hadm h𝔟 h𝔟s U hUe hC₁₉ hL2T h27T hθ hr1 hlayer Bb hBb0 hBb hc1
    hL9T hN4 hj hRS hΩ hLS hML hML3 hRMS h10 hM6 hm₁ hRM₁ Q hSL hSame hϱ hMQ hPg hββ hβb hβd hβp OD α₀ α₁ E₀ κ hα₀ hα₁
    hα₀₆ hα₁₆ hα₀a hα₁a hα₀₂ hα₁₂ hE₀ Tt E hET βs cZ W hWn hreg₀ hcrit₀ hargs αb C₁₇ hαb hC₁₇ hregα hsm hsm₂ h16 h20 hαc hαLc hαBc
    hadmB haV1 hαbα hsα cc gg hBg c₀' c_u hCL hδ h32 h3 hκ9 hCMe βj ℓr hRef hℓr hβw Bβ hBβ0 hBβ η₁ hη₁ hη₁0 hη₁c
    hCct1 hCct2 hCη hCη' hLNt hsh hκp hκ20 hκd hκκ hLω Y hYL hYne hYd
  subst hβp
  have hn : n + 1 ≤ S.k := Nat.succ_le_of_lt hj
  have hβd0 : 0 ≤ Q.βd := hββ ▸ hβ0.le
  have hUG : ∀ μ x, U μ x ∈ G.carrier := fun μ x => hreg₀.1 μ x
  have hT : ∀ τ ∈ (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset, τ.Mem OD :=
    fun τ hτ => (Set.Finite.mem_toFinset _).1 hτ
  have hLpos := S.Lpos
  have hNle : ∀ i ≤ n, 4 * (S.L ^ i + 2) < SequenceAverages.N0 S := fun i hi => by
    have h1 : S.L ^ i ≤ S.L ^ n := Nat.pow_le_pow_right hLpos hi
    omega
  -- the numbers `ω^p`
  set ω := Real.exp (-(1 / 2 * (θ / 2) * ((TT).R * (TT).L ^ (TT).mM : ℕ))) with hωd
  have hω0 : 0 < ω := Real.exp_pos _
  have hω1 : ω ≤ 1 := by
    refine Real.exp_le_one_iff.2 ?_
    have : 0 ≤ 1 / 2 * (θ / 2) * (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) := by positivity
    linarith only [this]
  have hωp : ∀ p : ℕ, 0 < ω ^ p ∧ ω ^ p ≤ 1 := fun p => ⟨pow_pos hω0 p, pow_le_one₀ hω0.le hω1⟩
  -- the constituent functions
  set Kf := RetainedSmallField.consKf (S := S) hG Q OD E βs cZ U (bgHc Q hn gg U) (bgΘc Q hn gg U) with hKfd
  have hTBi := fun j X z (hτ : (RetainedSmallField.OldTerm.triple j X z).Mem OD) =>
    hTB S Q hSL hSame hϱ hMQ hPg hRMS hβd0 hm₁ hRM₁ hRS hML hn hΩ hN4 hWn OD U hreg₀ hcrit₀ αb hαb hregα h20 hαc hαLc
      hαBc hadmB haV1 hα₀ hα₁ hα₀₆ hα₁₆ hE₀.le hαbα Tt E hET βs cZ (bgHc Q hn gg U) (bgΘc Q hn gg U) j X z hτ (hargs j X z hτ)
  have hgood := consGood_bg S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g U' v A hPF hc₁₂ hκ1 hκ₁
    hv hskew hadm h𝔟 h𝔟s hUe hUG hC₁₉ hL2T h27T hθ hr1 hlayer hBb0 hBb hc1 hL9T hβd0 hN4 Q OD E βs cZ
    (bgHc Q hn gg U) (bgΘc Q hn gg U) hn hRS hΩ hLS _ hT hη₁ hη₁
    (fun j X z hτ _ i H₀ hH₀ hF => (hTBi j X z hτ).1 i H₀ η₁ hη₁0.le hη₁c hH₀ hF)
    (fun x hm1 _ H₀ hH₀ hF => (hKA S Q hSL hSame hϱ hMQ h10 hβd hβd0 hM6 U hUG αb C₁₇ hαb hC₁₇ hsm₂ h16 x.1
      (Nat.lt_of_lt_of_le x.1.2 hn) hm1 x.2.1 x.2.2 (cc x.1 x.2) (gg x.1 x.2) (hBg x.1 x.2 hm1) H₀ η₁ η₁ hη₁0 hη₁0
      hH₀ (hNle x.1 (Nat.lt_succ_iff.1 x.1.2)) hF hn hRS hΩ hLS OD x.1.2 E βs cZ hα₀ hα₁ hα₀₂ hα₁₂ Tt hET hCct1 hCct2).imp_right fun h => ⟨fun {_} _ Ef βf Tf hE _ => h.1 Ef βf Tf hE, h.2 _⟩)
  -- the functions of the pairs which are not constituents vanish
  have hK0d : ∀ j X z (i : RetainedSmallField.GIdx S n),
      (∀ x : Site (SequenceAverages.N0 S), S.ef x ∈ X → RetainedSmallField.zetaSite i x = 0) →
      ∀ H, Kf (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i)) H = 0 := fun j X z i h0 H =>
    RetainedSmallField.consKf_eq_zero hG Q OD E βs cZ U _ _ (Sum.inl (.triple j X z, i))
      (fun ⟨x, hx, hz⟩ => hz (h0 x hx)) H
  have hK0a : ∀ j z (i : RetainedSmallField.GIdx S n),
      (∀ y ∈ DirectAction.cubeX S.L j z, RetainedSmallField.zetaSite i y = 0) →
      ∀ H, Kf (Sum.inl (RetainedSmallField.OldTerm.pair j z, i)) H = 0 := fun j z i h0 H =>
    RetainedSmallField.consKf_eq_zero hG Q OD E βs cZ U _ _ (Sum.inl (.pair j z, i))
      (fun ⟨y, hy, hz⟩ => hz (h0 y hy)) H
  -- `eq:constituent-direct`
  have hKBd : ∀ j X z, RetainedSmallField.OldTerm.triple j X z ∈
      (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset →
      ¬ RetainedSmallField.TreatedByBox S OD (.triple j X z) → ∀ (i : RetainedSmallField.GIdx S n)
      (H₀ : Form1 N (SequenceAverages.N0 (TT))), (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds (TT) X j U Q.βd (η₁ * ω ^ (n - topX S n X - 1)) H₀ →
      ‖Kf (Sum.inl (RetainedSmallField.OldTerm.triple j X z, i)) H₀‖ ≤
        3 * (1 + 3 * cζ) * E₀ / (c₁₅ * min α₀ α₁) * η₁ * ω ^ (n - topX S n X - 1) *
          Real.exp (-(κ * RetainedSmallField.linearSize S j X)) := by
    intro j X z hτT _ i H₀ hH₀ hF
    have hp := hωp (n - topX S n X - 1)
    have hη : η₁ * ω ^ (n - topX S n X - 1) ≤ c₁₅ * min α₀ α₁ / 3 :=
      (mul_le_of_le_one_right hη₁0.le hp.2).trans hη₁c.le
    have h := (hTBi j X z (hT _ hτT)).2 i H₀ _ (mul_pos hη₁0 hp.1) hη hH₀ ⟨hF.sup, hF.grad, hF.holder⟩
    exact h.trans_eq (by ring)
  -- `eq:constituent-action`
  have hKBa : ∀ j z, RetainedSmallField.OldTerm.pair j z ∈
      (RetainedSmallField.oldTerms_finite (S := S) (Nat.le_of_lt hj) OD).toFinset →
      ¬ RetainedSmallField.TreatedByBox S OD (.pair j z) → ∀ (i : RetainedSmallField.GIdx S n)
      (H₀ : Form1 N (SequenceAverages.N0 (TT))), (∀ y ∈ DirectAction.cubeX S.L j z,
        sp (TT).L (TT).k j * ‖fun μ => H₀ μ y‖ ≤ ((TT).L : ℝ) ^ 2 * (η₁ * ω ^ (n - j - (OD.Nt + 3))) ∧
        sp (TT).L (TT).k j ^ 2 * ‖fun ι : Fin 4 × Fin 4 => Dfw (PairConcrete.aC (TT)) U ι.1 (H₀ ι.2) y‖ ≤
          ((TT).L : ℝ) ^ 2 * (η₁ * ω ^ (n - j - (OD.Nt + 3)))) →
      ‖Kf (Sum.inl (RetainedSmallField.OldTerm.pair j z, i)) H₀‖ ≤
        Bβ * (28800 * Real.sqrt N * (2 + cζ') * ((S.L : ℝ) ^ 2 * αb + (2 + cζ') * ((S.L : ℝ) ^ 2 * η₁)) *
          (S.L : ℝ) ^ 2) * η₁ * ω ^ (n - j - (OD.Nt + 3)) := by
    intro j z hτT _ i H₀ hH₀
    have hτ := hT _ hτT
    have hp := hωp (n - j - (OD.Nt + 3))
    exact hPB S n hn hRS hΩ hML3 Q OD E βs cZ U (bgHc Q hn gg U) (bgΘc Q hn gg U) j z hτ Bβ (hBβ j hτ.1 hτ.2.1) αb
      hWn hregα hαb.le hsα η₁ _ hη₁0.le hp.1.le hp.2 hsh i H₀ hH₀
  -- `eq:constituent-cube`
  have hKBc : ∀ (m : Fin (n + 1))
      (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      Sum.inr ⟨m, k⟩ ∈ RetainedSmallField.consK3 S n → ∀ H₀ : Form1 N (SequenceAverages.N0 (TT)),
      (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds (TT) (RetainedSmallField.cube4 S m k.1) m U Q.βd
        (η₁ * ω ^ ((n - m) - 3)) H₀ →
      ‖Kf (Sum.inr ⟨m, k⟩) H₀‖ ≤
        RetainedSmallField.cubeFc C C₂₀ c₁₅' (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) βh κ E₀ Bβ pns * η₁ *
          ω ^ ((n - m) - 3) := by
    intro m k hmem H₀ hH₀ hF
    have hm1 : 1 ≤ (m : ℕ) := by
      simp only [RetainedSmallField.consK3, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.inr_apply, Sum.inr.injEq] at hmem
      obtain ⟨x, ⟨hx1, -⟩, rfl⟩ := hmem
      exact hx1
    have hp := hωp ((n - m) - 3)
    have h := hCB S Q hSL hSame hϱ hMQ h10 hββ hβb hM6 U αb C₁₇ hαb hC₁₇ hsm h16 hj hRS hΩ hLS hN4 cc gg hBg OD E βs
      cZ c₀' c_u hCL hδ h32 h3 hα₀ hα₁ hα₀a hα₁a hE₀ hBβ0 hκ9 hCMe Tt hET βj ℓr hRef hℓr hβw hBβ η₁ hCη hCη' hLNt
      m k hm1 H₀ _ (mul_pos hη₁0 hp.1) (mul_le_of_le_one_right hη₁0.le hp.2) hH₀
      ⟨hF.sup, hF.grad, hF.holder⟩
    exact h.trans_eq (by ring)
  -- the coefficients are nonnegative
  have hm : 0 < c₁₅ * min α₀ α₁ := mul_pos hc₁₅ (lt_min hα₀ hα₁)
  have hFd : 0 ≤ 3 * (1 + 3 * cζ) * E₀ / (c₁₅ * min α₀ α₁) * η₁ := by positivity
  have hFa : 0 ≤ Bβ * (28800 * Real.sqrt N * (2 + cζ') * ((S.L : ℝ) ^ 2 * αb + (2 + cζ') * ((S.L : ℝ) ^ 2 * η₁)) *
      (S.L : ℝ) ^ 2) * η₁ := by positivity
  have hFc0 : 0 ≤ RetainedSmallField.cubeFc C C₂₀ c₁₅' (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) βh κ E₀ Bβ
      pns * η₁ := by
    -- the number `F_c` is nonnegative term by term: `L^β > 1`, `L > 1`, `δ > 0`, `κ > 2⁹(6 log 2 + 1)`
    have hmα : 0 < min α₀ α₁ := lt_min hα₀ hα₁
    have hL1 : (1 : ℝ) < S.L := by exact_mod_cast (show 1 < S.L by omega)
    have hLβ : (1 : ℝ) < (S.L : ℝ) ^ βh := Real.one_lt_rpow hL1 hβ0
    have h1 : 0 ≤ 1 / (1 - ((S.L : ℝ) ^ βh)⁻¹) := by
      have : ((S.L : ℝ) ^ βh)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hLβ
      exact div_nonneg zero_le_one (by linarith only [this])
    have h2 : 0 ≤ 1 / (1 - ((S.L : ℝ))⁻¹) := by
      have : ((S.L : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1
      exact div_nonneg zero_le_one (by linarith only [this])
    have ht : 0 ≤ RetainedSmallField.tailC := zero_le_one.trans RetainedSmallField.one_le_tailC
    have hδ0 : 0 < P₀.δ := by
      by_contra hneg
      have hM0 : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by positivity
      have : P₀.δ / 4 * (S.L : ℝ) ^ S.mM ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (by norm_num)) hM0
      linarith only [this, hδ]
    have hsc : 0 ≤ RetainedSmallField.scaleW κ C C₂₀ (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) := by
      have hd : 0 < κ - 2 ^ 9 * (6 * Real.log 2 + 1) := by linarith only [hκ9]
      unfold RetainedSmallField.scaleW
      generalize κ - 2 ^ 9 * (6 * Real.log 2 + 1) = d at hd ⊢
      generalize RetainedSmallField.tailC = tc at ht ⊢
      positivity
    unfold RetainedSmallField.cubeFc
    generalize RetainedSmallField.scaleW κ C C₂₀ (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) = sw at hsc ⊢
    generalize 1 / (1 - ((S.L : ℝ) ^ βh)⁻¹) = x₁ at h1 ⊢
    generalize 1 / (1 - ((S.L : ℝ))⁻¹) = x₂ at h2 ⊢
    generalize RetainedSmallField.tailC = tc at ht ⊢
    positivity
  refine ⟨?_, hgood⟩
  exact VconsQ_le S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g U' v A hPF hLoc hMono hc₁₂ hκ1 hκ₁
    hv hskew hadm h𝔟 (fun Yc σ' => h𝔟s _) OD _ hT Kf (fun i hi => (hgood i hi).1) hUe hUG hC₁₉ hL2T h27T hθ hr1 hlayer hBb0 hBb hc1 hL9T
    hβd0 hN4 hn hRS hΩ hML hK0d hK0a hη₁ hFd hFa hFc0 hKBd hKBa hKBc
    (by linarith only [hκ20]) hκp hκ20 hκd hκκ hLω Y hYL hYne hYd

end RetainedUnit
end CoreLean

end
