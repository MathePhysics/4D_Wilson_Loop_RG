module

public import CoreLean.LAIII40
public import CoreLean.LAIII25

@[expose] public section

/-! # `prop:localised-action`(vi): the constituents of the third kind at the critical pair in the layers

BALABAN_CORE.tex, proof of `prop:localised-action`(vi), "the constituents of the third kind": at the critical pair `q^Y`
of `Y` in the layers the fourth term of `eq:potential-pair` runs over the cubes of all the sets `𝒢_l`, `2 ⩽ l ⩽ n + 1`
(`consK3`), and "the step on the constituents of the third kind applies to `□` and to this pair without change, for
every `l`, as it does at the background". `third_layer_le` is `third_pair_le` with all the levels: for a cube `□` of the
level `m = l − 1` and a `Y₀` with `Y₀^{∼2} = Y`, `□̂₀ ⊂ Y₀`, `□₀ ⊂ Y^{∼−2}` (`cube0_sub_tildeNeg_le`), so that the data of
the cube are those of `lem:layer-pair`(iv) (`critCubeData_of_gauge`), the transports of `𝐔^Y` along the short paths of
`□^{∼4}` are at most `2`, and the field of a lift has the bounds `eq:cube-field` on `□^{∼4}` at the scale `m`
(`crit_fieldBounds_lvl`, the scales of `cube4_scale_walk`); `𝖪_□` is holomorphic at these fields and continuous in a
parameter of the old terms (`critK_analyticAt`). The bound is `third_quad_le` at the critical quadruple, whose cube
bound `eq:constituent-cube` at the size `ηω^{(n−m)∸3}` is `critK_bound` at the level `m`; the decay `ω^{(n−m)∸3}` of
the fields of the cubes of the lower levels (`fieldBounds_decay`) makes the sum over the levels converge (`L⁴ω ⩽ ½`).
The conditions on the radii and the geometry of the cubes are those of `critK_bound` at every level `m ⩽ n`.
* `third_layer_le`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

set_option hygiene false in
/-- The second to fourth entries of the critical quadruple. -/
local notation "VY" => ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
  (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)

set_option hygiene false in
/-- The sets `Y₀` with `Y₀^{∼2} = Y`. -/
local notation "FY" => (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
  (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y)

set_option hygiene false in
/-- The decay factor `ω`. -/
local notation "ωM" => Real.exp (-(27 / 2 * (θ / 2) * ((TT).L ^ (TT).mM : ℕ)))

/-- **The bound of the constituents of the third kind at the critical pair in the layers** (see the module
documentation). -/
theorem third_layer_le (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : RetainedSmallField.SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p)
    (hδp : 0 < δp) (hCt : 0 < Ct) (hCs : 1 ≤ Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (c₀ a Cct C C₂₀ c₁₅ CM : ℝ) (pns : ℕ), 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < C ∧ 0 < C₂₀ ∧ 0 < c₁₅ ∧ 0 < CM ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (hn : n < S.k) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    {κ₁ B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ
      ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hc₁₂ : 0 ≤ c₁₂) {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁)
    -- the critical quadruple of `Y` in the layers, admissible on `Y^{∼−2}`
    (UY : Config N (SequenceAverages.N0 (TT))) (hJ : ∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC)
    (hadmY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
      ⟨UY, 0, 0, critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY⟩)
    (AT : Form1 N (nn (hS S) S.mT S.k n))
    -- the rows of the constraint field at the critical quadruple
    (h𝔟 : ∀ c, rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
      (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
      critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT c ∈ G.lieC)
    (h𝔟s : ∀ Cc σ : Finset (Tor (ellT (TT).L (TT).mT)),
      YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC Cc) (σ : Set (Tor (ellT (TT).L (TT).mT))) ⊆
        (TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) σ) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) σ) (rowsQ S n mw hmw' hC hG cset bset rM g
          (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
            (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
          AT)) ≤ c₁₂)
    (hlayer : ∀ (Z : Set (Tor (ellT (TT).L (TT).mT))) c,
      rowsOf Z (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
        (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
        critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    {Bb η : ℝ} (hBb0 : 0 ≤ Bb)
    (hBb : ∀ Cc σ : Finset (Tor (ellT (TT).L (TT).mT)),
      YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC Cc) (σ : Set (Tor (ellT (TT).L (TT).mT))) ⊆
        (TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) σ) (rowsQ S n mw hmw' hC hG cset bset rM g
        (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
          (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT) c‖
        ≤ Bb)
    (hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η)
    -- the setting of the walks
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L)
    (hN' : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
    (hAdY : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.cube0 S m k.1 ⊆
        RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1) ∧
        b.plus ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1)) →
      γ'.length ≤ (TT).L ^ (m : ℕ) → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖)
    (hη0 : 0 < η)
    -- the pair setting and the cubes
    (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM' : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hββ : β = Q.βd)
    (hβb : β ≤ P₀.βb) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hM6 : 6 ≤ S.L ^ S.mM) (hR27 : 27 ≤ S.R)
    (hΩ2 : S.Ω (n + 2) = ∅) (hL15 : 15 ≤ S.L)
    (OD : RetainedSmallField.OldTermData S n) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    {α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁') (hsm : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀) (C₁₇ : ℝ)
    (hC₁₇ : 0 ≤ C₁₇) (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1)
    (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 α₀' α₁'
        (RetainedSmallField.baseSite S m k.1))
    (hgg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.IsCubeGaugeOf Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k.1 C₁₇ (gg m k))
    (U₀ : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S))
    (hUY : UY = AverageHolo.moveC U₀ (aC S • F))
    (hqd : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      RetainedSmallField.cube0 S m k.1 ⊆
        RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) →
      RetainedSmallField.CubePairRep Q ((m : ℕ) + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) (RetainedSmallField.cube0 S m k.1) α₀' α₁'
          (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S m k.1) UY (current (aC S) hG UY))
          (RetainedVariational.restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) U₀)
          (RetainedSmallField.restrictForm S (RetainedSmallField.cube0 S m k.1) F) ∧
        ∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
          (∀ y : BPt (RetainedSmallField.derivedSeq S hG Q.P Q.mc ((m : ℕ) + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le
              (RetainedSmallField.cube0 S m k.1)), g' (crd S 0 y.val.2) = 1) ∧
          ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) μ →
            RetainedSmallField.derivedMinimiser S hG Q.P Q.mc ((m : ℕ) + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) Q.mc_le Q.m₁_le
              (RetainedSmallField.cube0 S m k.1) U₀ UY μ x = (UY.gauge g') μ x)
    -- the reference coefficients and the geometry of the cubes (`KCube_bound`)
    (c₀c : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k})
      j (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q (RetainedSmallField.cube0 S m k.1) j hj)
    (c_u : ∀ j (hj : j ≤ S.k), RetainedSmallField.ZoneChart S Q univ j hj)
    (hCM_M : C ≤ (S.L : ℝ) ^ S.mM) (hδM : 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM)
    (hℓ : ∀ m ≤ n, ∀ j ≤ m, 32 * (RetainedSmallField.ngR S m j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (hsmall : ∀ m ≤ n, ∀ j ≤ m, 3 * StepCubes.stepSide S m + sp S.L S.k j ≤ ellT S.L S.mT / 2)
    {α₀ α₁ E₀ κ Bβ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a) (hα₁a : α₁ ≤ a) (hE₀ : 0 < E₀)
    (hBβp : 0 ≤ Bβ) (hκ9 : 2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ)
    (hCM' : CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁)
    (T' : ∀ j : ℕ, RetainedSmallField.RegularTerms (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T' j).E)
    (βj ℓr : ℕ → ℝ)
    (hRef : ∀ j (hj : j ≤ S.k), Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q hj (c_u j hj) (T' j) (βj j) (ℓr j))
    (hℓr : ∀ m ≤ n, ∀ j, 32 * (RetainedSmallField.ngR S m j * sp S.L S.k j) ≤ ℓr j) (hβw : ∀ j, βo j = (N : ℝ) * βj j)
    (hBβ : ∀ j, 1 ≤ j → j + OD.Nt ≤ n → |βo j| ≤ Bβ)
    -- the sizes of the fields against the radii
    (hC1 : Cct * (2 * η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1)
    (hC2 : 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁)
    (hC1' : C * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1)
    (hC2' : ∀ m ≤ n, ∀ j, 1 ≤ j → j + OD.Nt ≤ m →
      C * (sp S.L S.k j / sp S.L S.k m) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁)
    (hNt : (S.L : ℝ) ^ OD.Nt ≤ S.L / min α₀ α₁)
    -- the numbers of the sum
    {κe d : ℝ} (hκe : 0 ≤ κe) (hκκ : 5 ^ 4 * (κe + 1 + Real.log 2) ≤ κp - 1)
    (hLω : (S.L : ℝ) ^ 4 * Real.exp (-(27 / 2 * (θ / 2) * ((TT).L ^ (TT).mM : ℕ))) ≤ 1 / 2) (hd0 : 0 ≤ d) (hdY : d ≤ Y.card),
    (‖∑ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
          (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y),
        ∑ i ∈ (RetainedSmallField.consK3 S n).filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y₀),
          consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM g
            (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
            (RetainedSmallField.critKf (S := S) hn Q OD E βo cZ gg UY U₀ F i) (Y₀ \ consCc S n mw hmw' hC hmn i) AT‖ ≤
      Real.exp (14 ^ 4 * κp) * (4 ^ 4 * 5 * (S.L : ℝ) ^ 12 *
        (RetainedSmallField.cubeFc C C₂₀ c₁₅ (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) β κ E₀ Bβ pns * η)) *
        Real.exp (-(κe * d))) ∧
    -- the data of every term at `g`: the parameter set, the admissibility, the rows, the holomorphy, and the
    -- continuity of `𝖪_□` in a parameter of the old terms at the fields
    ∀ Y₀ ∈ (lat_piSide_finite (S := TT) hmn).toFinset.powerset.filter
        (fun Y₀ => enl2Cells S n mw hmw' hC hmn Y₀ = Y),
      ∀ i ∈ (RetainedSmallField.consK3 S n).filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y₀),
        Y₀ \ consCc S n mw hmw' hC hmn i ⊆ centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i) ∧
        WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
          (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
            ((Y₀ \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) :
              Set (Tor (ellT (TT).L (TT).mT))))
          (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
            (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) ∧
        Real.exp (112 * κ₁) * retainedTripleSetLayerNorm
          (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y₀ \ consCc S n mw hmw' hC hmn i))
          (fun _ => 1)
          (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
            ↑(Y₀ \ consCc S n mw hmw' hC hmn i)) (rowsQ S n mw hmw' hC hG cset bset rM g
            (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
              (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
            AT)) ≤ c₁₂ ∧
        ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g
          (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
            (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
          AT κ₁ (consCc S n mw hmw' hC hmn i) (RetainedSmallField.critKf (S := S) hn Q OD E βo cZ gg UY U₀ F i)
          (Y₀ \ consCc S n mw hmw' hC hmn i) ∧
        ∀ t : (Y₀ \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) → ℂ,
          (∀ c, ‖t c‖ < Real.exp κ₁) →
          RetainedSmallField.ParamCont Q α₀ α₁ E₀ κ
            (fun E' β' H => RetainedSmallField.critKf (S := S) hn Q OD E' β' cZ gg UY U₀ F i H)
            ((paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
                (Y₀ \ consCc S n mw hmw' hC hmn i) ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam _ t)
                (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
                  (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
                  ↑(Y₀ \ consCc S n mw hmw' hC hmn i)) (rowsQ S n mw hmw' hC hG cset bset rM g
                  (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
                    (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
                  AT))).val -
              (paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
                (Y₀ \ consCc S n mw hmw' hC hmn i) ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam _ t)
                (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
                  (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY))
                (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
                  ↑(Y₀ \ consCc S n mw hmw' hC hmn i)) 0)).val) := by
  obtain ⟨c₀₁, a₁, Cct, hc₀₁, ha₁, hCct, hA⟩ := RetainedSmallField.critK_analyticAt G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨c₀₂, a₂, C, C₂₀, c₁₅, CM, pns, hc₀₂, ha₂, hCpos, hC₂₀, hc₁₅, hCM, hKc⟩ :=
    RetainedSmallField.critK_bound G hG hGc hconn hN R₀ hL11 P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol β hβ0 hβ1
  refine ⟨min c₀₁ c₀₂, min a₁ a₂, Cct, C, C₂₀, c₁₅, CM, pns, lt_min hc₀₁ hc₀₂, lt_min ha₁ ha₂, hCct, hCpos, hC₂₀, hc₁₅,
    hCM, ?_⟩
  intro S n mw hmw' hC hM hR hD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g hn Y κ₁ B δ θ ccube cE γ RX
    c₁₂ C₁₉ hPF hc₁₂ κp hκ1 hκ₁ UY hJ hadmY AT h𝔟 h𝔟s hlayer Bb η hBb0 hBb hη hC₁₉ hL h27 hθ hr hc1 hL9 hN' hN4
    hAdY hη0 Q hSL hSame hϱ hM' hββ hβb h10 hM6 hR27 hΩ2 hL15 OD E βo cZ α₀' α₁' hα₀' hα₁' hsm C₁₇ hC₁₇ h16 gg hgg
    U₀ F hUY hqd c₀c c_u hCM_M hδM hℓ hsmall α₀ α₁ E₀ κ Bβ hα₀ hα₁ hα₀a hα₁a hE₀ hBβp hκ9 hCM' T' hET βj ℓr hRef hℓr
    hβw hBβ hC1 hC2 hC1' hC2' hNt κe d hκe hκκ hLω hd0 hdY
  have hβ : 0 ≤ β := hβ0.le
  have hβP : Q.P.βb = P₀.βb := hSame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hβd : Q.βd ≤ Q.P.βb := by rw [← hββ, hβP]; exact hβb
  have hsm₁ : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀₁ := hsm.trans (min_le_left _ _)
  have hsm₂ : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀₂ := hsm.trans (min_le_right _ _)
  -- the critical quadruple has `𝔤^c`-valued entries, a zero second entry, and the configuration `𝐔^Y`
  have hv : LieCQuad G VY :=
    ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun _ _ _ => (G.lieCSubmodule hG).zero_mem,
      fun _ => (G.lieCSubmodule hG).zero_mem, fun μ x => by
        change critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY μ x ∈ G.lieC
        unfold critP
        split_ifs
        · exact hJ μ x
        · exact (G.lieCSubmodule hG).zero_mem⟩
  have hU : (Quad.move UY VY).U = UY := by rw [critQuad_move]
  -- the number `F_cη` of the cubes
  have hFc0 : 0 ≤ RetainedSmallField.cubeFc C C₂₀ c₁₅ (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) β κ E₀ Bβ pns :=
    by
    have hδ0 : 0 < P₀.δ := by
      by_contra hneg
      have hM0 : (0 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by positivity
      have : P₀.δ / 4 * (S.L : ℝ) ^ S.mM ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (by norm_num)) hM0
      linarith only [this, hδM]
    exact cubeFc_nonneg pns hCpos hC₂₀ (lt_min hα₀ hα₁) hδ0 (by exact_mod_cast (show 1 < S.L by omega)) hβ0
      (by positivity) (by linarith only [hκ9]) hE₀.le hBβp
  -- the decay factor `ω ∈ [0, 1]`
  have hω0 : 0 ≤ ωM := (Real.exp_pos _).le
  have hω1 : ωM ≤ 1 := Real.exp_le_one_iff.2 (by
    have : 0 ≤ 27 / 2 * (θ / 2) * (((TT).L ^ (TT).mM : ℕ) : ℝ) := by positivity
    linarith only [this])
  have h21 : RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y) :=
    RetainedSmallField.cubeCompl_anti (TT)
      (RetainedSmallField.tildeIter_mono (TT) (piSide (S := TT) S.mM n) _ (show 1 ≤ 2 by norm_num))
  -- the constituents of the third kind are the cubes of the levels `1 ⩽ m ⩽ n` whose functions do not vanish, and
  -- the sites of `□^{∼4}` have the scales `m ⩽ j ⩽ m + 2`
  have hinr : ∀ i ∈ RetainedSmallField.consK3 S n, ∃ (m : Fin (n + 1))
      (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}), i = Sum.inr ⟨m, k⟩ := by
    intro i hi
    unfold RetainedSmallField.consK3 at hi
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hi
    exact ⟨x.1, x.2, rfl⟩
  have hcube : ∀ (m : Fin (n + 1))
      (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      Sum.inr ⟨m, k⟩ ∈ RetainedSmallField.consK3 S n → 1 ≤ (m : ℕ) ∧
        ∀ x ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1),
          (m : ℕ) ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x ∧ ((TT).toDomSeq).sc x ≤ (m : ℕ) + 2 := by
    intro m k hmk
    unfold RetainedSmallField.consK3 at hmk
    obtain ⟨x, hx, hxe⟩ := Finset.mem_map.1 hmk
    simp only [Function.Embedding.inr_apply, Sum.inr.injEq] at hxe
    subst hxe
    obtain ⟨hm1, hζ⟩ := (Finset.mem_filter.1 hx).2
    exact ⟨hm1, cube4_scale_walk S n mw hmw' hC hn hR27 hΩ2 m k hm1 (by obtain ⟨y, hy⟩ := hζ; exact ⟨S.ef y, hy⟩)⟩
  -- `□₀ ⊂ Y^{∼−2}` and `Y(σ) ⊂ Y₀ ⊂ Y^{∼−2}` for `□̂₀ ⊂ Y₀`, `σ ⊂ Y₀`
  have hY₀Y : ∀ Y₀ ∈ FY, centreYc S n mw hmw' hC Y₀ ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) := by
    intro Y₀ hY₀
    obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
    have h := centre_sub_tildeNeg_enl2 S n mw hmw' hC hmn Y₀ (Finset.mem_powerset.1 hpow)
    rw [henl] at h
    exact h
  have hk0 : ∀ Y₀ ∈ FY, ∀ (m : Fin (n + 1))
      (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1) ⊆ Y₀ →
      RetainedSmallField.cube0 S m k.1 ⊆
        RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) := by
    intro Y₀ hY₀ m k hCY
    obtain ⟨hpow, henl⟩ := Finset.mem_filter.1 hY₀
    have h := cube0_sub_tildeNeg_le S n mw hmw' hC hmn (Nat.lt_succ_iff.1 m.2) k.1 Y₀ (Finset.mem_powerset.1 hpow) hCY
    rw [henl] at h
    exact h
  have hYs : ∀ Y₀ ∈ FY, ∀ i, consCc S n mw hmw' hC hmn i ⊆ Y₀ → ∀ σ : Finset (Tor (ellT (TT).L (TT).mT)), σ ⊆ Y₀ →
      YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (σ : Set (Tor (ellT (TT).L (TT).mT)))
        ⊆ (TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) :=
    fun Y₀ hY₀ i hCY σ hσ =>
      (GridMaps.ySigma_sub_cells (T := TT) S.mM n hCY hσ).trans (Set.preimage_mono (hY₀Y Y₀ hY₀))
  -- the transports of `𝐔^Y` along the short paths of `□^{∼4}` are at most `2`
  have hAdm : ∀ Y₀ ∈ FY, ∀ (m : Fin (n + 1))
      (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1) ⊆ Y₀ →
      ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1) ∧
        b.plus ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1)) →
      γ'.length ≤ (TT).L ^ (m : ℕ) → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖ := by
    intro Y₀ hY₀ m k hCY γ' hγ hlen Z
    have hmn' : (m : ℕ) ≤ n := Nat.lt_succ_iff.1 m.2
    have h40 := RetainedSmallField.cube4_sub_cube0 S (hmn'.trans hn.le) k.1
    have hk0m := hk0 Y₀ hY₀ m k hCY
    exact hAdY m k hk0m γ' hγ hlen Z
  -- the holomorphy of `𝖪_□` at the fields of the lifts and its continuity in a parameter of the old terms
  have hAn : ∀ Y₀ ∈ FY, ∀ (m : Fin (n + 1))
      (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      Sum.inr ⟨m, k⟩ ∈ RetainedSmallField.consK3 S n →
      hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1) ⊆ Y₀ →
      ∀ σ' : Finset (centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1))),
      finT σ' ⊆ Y₀ →
      ∀ p : centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)) → ℂ,
      (∀ c, ‖p c‖ < Real.exp κ₁) →
      AnalyticAt ℂ (RetainedSmallField.critKf (S := S) hn Q OD E βo cZ gg UY U₀ F (Sum.inr ⟨m, k⟩))
        (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
          (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)) σ' cset bset rM g (Quad.move UY VY) AT p) ∧
      RetainedSmallField.ParamCont Q α₀ α₁ E₀ κ
        (fun E' β' H => RetainedSmallField.critKf (S := S) hn Q OD E' β' cZ gg UY U₀ F (Sum.inr ⟨m, k⟩) H)
        (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
          (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)) σ' cset bset rM g (Quad.move UY VY) AT p) := by
    intro Y₀ hY₀ m k hmk hCY σ' hσ' p hp
    obtain ⟨hm1, hj⟩ := hcube m k hmk
    have h40 := RetainedSmallField.cube4_sub_cube0 S ((Nat.lt_succ_iff.1 m.2).trans hn.le) k.1
    have hk0m := hk0 Y₀ hY₀ m k hCY
    have hYs' := hYs Y₀ hY₀ (Sum.inr ⟨m, k⟩) hCY _ hσ'
    obtain ⟨hl, hFB⟩ := crit_fieldBounds_lvl S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g hn Y hPF
      UY hJ hadmY AT hC₁₉ hL h27 hθ hr hc1 hL9 hβ hN' hN4 hBb0 hη m k (fun x hx => h21 (hk0m (h40 hx)))
      (fun x hx => ⟨(hj x hx).1, (hj x hx).2.1⟩) (hAdY m k hk0m) σ' hYs' (h𝔟s _ _ hYs') (hlayer _) (hBb _ _ hYs') p hp
    obtain ⟨cc, hwh, hdec, -⟩ := hgg m k
    obtain ⟨hq, hder⟩ := hqd m k hk0m
    have hCD := critCubeData_of_gauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k C₁₇ (gg m k) (hgg m k)
      U₀ UY F hq hder
    subst hUY hββ
    exact hA S Q hSL hSame hϱ hM' hβd hβ h10 hM6 (Nat.succ_le_of_lt hn) hR27 hΩ2 hL15 OD E βo cZ m
      (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) hm1 k cc hα₀' hα₁' hsm₁ C₁₇ (gg m k)
      (fun q U A' => (hwh q U A').1) hC₁₇ h16 hdec (fun q U A' => (hwh q U A').2) U₀ F hCD hα₀ hα₁
      (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T' hET _ η hη0 hl hFB hC1 hC2
  -- the data of every term
  have hdata : ∀ Y₀ ∈ FY, ∀ i ∈ (RetainedSmallField.consK3 S n).filter (fun i => consCc S n mw hmw' hC hmn i ⊆ Y₀),
      Y₀ \ consCc S n mw hmw' hC hmn i ⊆ centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i) ∧
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
        (YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
          ((Y₀ \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) : Set (Tor (ellT (TT).L (TT).mT))))
        (Quad.move UY VY) ∧
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm
        (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) ↑(Y₀ \ consCc S n mw hmw' hC hmn i))
        (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
          ↑(Y₀ \ consCc S n mw hmw' hC hmn i)) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY VY) AT)) ≤ c₁₂ ∧
      ConsGoodAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG cset bset rM g (Quad.move UY VY) AT κ₁
        (consCc S n mw hmw' hC hmn i) (RetainedSmallField.critKf (S := S) hn Q OD E βo cZ gg UY U₀ F i)
        (Y₀ \ consCc S n mw hmw' hC hmn i) ∧
      ∀ t : (Y₀ \ consCc S n mw hmw' hC hmn i : Finset (Tor (ellT (TT).L (TT).mT))) → ℂ,
        (∀ c, ‖t c‖ < Real.exp κ₁) →
        RetainedSmallField.ParamCont Q α₀ α₁ E₀ κ
          (fun E' β' H => RetainedSmallField.critKf (S := S) hn Q OD E' β' cZ gg UY U₀ F i H)
          ((paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
              (Y₀ \ consCc S n mw hmw' hC hmn i) ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam _ t) (Quad.move UY VY)
              (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
                ↑(Y₀ \ consCc S n mw hmw' hC hmn i)) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY VY) AT))).val -
            (paramField hG S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
              (Y₀ \ consCc S n mw hmw' hC hmn i) ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam _ t) (Quad.move UY VY)
              (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i))
                ↑(Y₀ \ consCc S n mw hmw' hC hmn i)) 0)).val) := by
    intro Y₀ hY₀ i hi
    have hY₀L := Finset.mem_powerset.1 (Finset.mem_filter.1 hY₀).1
    obtain ⟨hiK, hCY⟩ := Finset.mem_filter.1 hi
    have hσ0 := sdiff_sub_centreSigma0 S n mw hmw' hC hmn hY₀L (consCc_lat S n mw hmw' hC hmn i)
    have hYs1 := hYs Y₀ hY₀ i hCY (Y₀ \ consCc S n mw hmw' hC hmn i) Finset.sdiff_subset
    have hadm := hadmY.mono hYs1
    rw [← critQuad_move] at hadm
    have hu : ∀ X : Form1 N (SequenceAverages.N0 (TT)), formP (S := TT) Set.univ X = X := fun X =>
      funext fun _ => funext fun _ => if_pos (Set.mem_univ _)
    obtain ⟨m, k, rfl⟩ := hinr i hiK
    have hAn' := fun p hp => hAn Y₀ hY₀ m k hiK hCY
      (liftF (centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)))
        (Y₀ \ hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)))
      ((GridMaps.finT_liftF_sub (T := TT)
        (σ₀ := centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)))
        (σ := Y₀ \ hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1))).trans Finset.sdiff_subset) p hp
    have hFQ := fun Pr : Form1 N (SequenceAverages.N0 (TT)) → Prop => forall_field_of_fieldQ S n mw hmw' hC hD ωH KH
      ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g (Quad.move UY VY) AT κ₁ (consCc S n mw hmw' hC hmn (Sum.inr ⟨m, k⟩)) Pr
      hσ0
    refine ⟨hσ0, hadm, h𝔟s _ _ hYs1, ⟨Set.univ, fun X => by rw [hu], fun t ht => ?_⟩,
      hFQ (fun H => RetainedSmallField.ParamCont Q α₀ α₁ E₀ κ
        (fun E' β' H' => RetainedSmallField.critKf (S := S) hn Q OD E' β' cZ gg UY U₀ F (Sum.inr ⟨m, k⟩) H') H)
        (fun p hp => (hAn' p hp).2)⟩
    rw [hu, hu]
    exact hFQ (fun H => AnalyticAt ℂ (RetainedSmallField.critKf (S := S) hn Q OD E βo cZ gg UY U₀ F (Sum.inr ⟨m, k⟩)) H)
      (fun p hp => (hAn' p hp).1) t ht
  -- the bound `eq:constituent-cube` of the cubes at the size `ηω^{(n−m)∸3}` (`critK_bound` at the level `m`)
  have hKB : ∀ Y₀ ∈ FY, ∀ (m : Fin (n + 1))
      (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      Sum.inr ⟨m, k⟩ ∈ RetainedSmallField.consK3 S n → consCc S n mw hmw' hC hmn (Sum.inr ⟨m, k⟩) ⊆ Y₀ →
      ∀ H₀ : Form1 N (SequenceAverages.N0 (TT)), (∀ μ x, H₀ μ x ∈ G.lieC) →
      RetainedSmallField.FieldBounds (TT) (RetainedSmallField.cube4 S m k.1) m UY β (η * ωM ^ ((n - m) - 3)) H₀ →
      ‖RetainedSmallField.critKf (S := S) hn Q OD E βo cZ gg UY U₀ F (Sum.inr ⟨m, k⟩) H₀‖ ≤
        RetainedSmallField.cubeFc C C₂₀ c₁₅ (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) β κ E₀ Bβ pns * η *
          ωM ^ ((n - m) - 3) := by
    intro Y₀ hY₀ m k hmk hCY H₀ hH₀ hFB
    obtain ⟨hm1, -⟩ := hcube m k hmk
    have hmn' : (m : ℕ) ≤ n := Nat.lt_succ_iff.1 m.2
    have h40 := RetainedSmallField.cube4_sub_cube0 S (hmn'.trans hn.le) k.1
    obtain ⟨hq, hder⟩ := hqd m k (hk0 Y₀ hY₀ m k hCY)
    have hCD := critCubeData_of_gauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) k C₁₇ (gg m k) (hgg m k)
      U₀ UY F hq hder
    have hpos : 0 < η * ωM ^ ((n - m) - 3) := mul_pos hη0 (pow_pos (Real.exp_pos _) _)
    have hle : η * ωM ^ ((n - m) - 3) ≤ η := mul_le_of_le_one_right hη0.le (pow_le_one₀ hω0 hω1)
    have hN4m : 4 * ((TT).L ^ (m : ℕ) + 2) < SequenceAverages.N0 (TT) :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.add_le_add_right (Nat.pow_le_pow_right (TT).Lpos hmn') 2)) hN4
    -- the bounds at the configuration of the restriction of the critical pair to `□₀`
    have hFB' : RetainedSmallField.FieldBounds S (RetainedSmallField.cube4 S m k.1) m
        (RetainedSmallField.pairConfig S (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S m k.1) UY
          (current (aC S) hG UY))) Q.βd (η * ωM ^ ((n - m) - 3)) H₀ := by
      have h := RetainedSmallField.FieldBounds.congr_config (S := TT) (X := RetainedSmallField.cube4 S m k.1) hN4m
        (U' := RetainedSmallField.pairConfig S (RetainedSmallField.restrictPair S
        (RetainedSmallField.cube0 S m k.1) UY (current (aC S) hG UY))) (fun μ x hx => by
          have hb : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) :=
            ⟨h40 hx.1, h40 hx.2⟩
          exact (RetainedSmallField.configValue_on S
            (restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) UY) hb).symm) hFB
      rw [hββ] at h
      exact ⟨h.sup, h.grad, h.holder⟩
    have hCsp : ∀ j : ℕ, 0 ≤ C * (sp S.L S.k j / sp S.L S.k m) := fun j =>
      mul_nonneg hCpos.le (div_nonneg (Lattices.sp_pos (k := S.k) S.Lpos j).le (Lattices.sp_pos (k := S.k) S.Lpos m).le)
    have hC1m : C * (η * ωM ^ ((n - m) - 3) + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (add_le_add hle le_rfl) hCpos.le) hC1'
    have hC2m : ∀ j, 1 ≤ j → j + OD.Nt ≤ (m : ℕ) → C * (sp S.L S.k j / sp S.L S.k m) *
        (η * ωM ^ ((n - m) - 3) + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁ := fun j hj1 hjm =>
      le_trans (mul_le_mul_of_nonneg_left (add_le_add hle le_rfl) (hCsp j)) (hC2' m hmn' j hj1 hjm)
    refine le_of_le_of_eq (hKc S Q hSL hSame hϱ hM' h10 hββ.symm hβb hM6 hn hR27 hΩ2 hL15 OD m
      (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hn)) hm1 k C₁₇ hα₀' hα₁' hC₁₇ hsm₂ h16 (gg m k) (hgg m k) U₀ UY F
      hUY hCD H₀ (η * ωM ^ ((n - m) - 3)) hpos hH₀ hFB' E βo cZ (c₀c m k) c_u hCM_M hδM (hℓ m hmn') (hsmall m hmn') hα₀ hα₁
      (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) hE₀ hBβp hκ9 hCM' T' hET βj ℓr hRef (hℓr m hmn')
      hβw (fun j hj1 hjm => hBβ j hj1 (hjm.trans hmn'))
      hC1m hC2m hNt) ?_
    unfold RetainedSmallField.cubeFc
    ring
  -- the sum: `third_quad_le` at the critical quadruple
  refine ⟨third_quad_le S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g UY VY AT hPF hc₁₂ hκ1 hκ₁
    hv (fun _ _ _ => by simp) Y (RetainedSmallField.consK3 S n) le_rfl
    (fun Y₀ hY₀ i hi hCY => (hdata Y₀ hY₀ i (Finset.mem_filter.2 ⟨hi, hCY⟩)).2.1) h𝔟
    (fun Y₀ hY₀ i hi hCY => (hdata Y₀ hY₀ i (Finset.mem_filter.2 ⟨hi, hCY⟩)).2.2.1)
    (RetainedSmallField.critKf (S := S) hn Q OD E βo cZ gg UY U₀ F)
    (fun Y₀ hY₀ i hi hCY => (hdata Y₀ hY₀ i (Finset.mem_filter.2 ⟨hi, hCY⟩)).2.2.2.1) hU
    (fun Y₀ hY₀ m k _ hCY => hAdm Y₀ hY₀ m k hCY) hC₁₉ hL h27 hθ hr hlayer hBb0
    (fun Y₀ hY₀ i _ hCY => hBb _ _ (hYs Y₀ hY₀ i hCY (Y₀ \ consCc S n mw hmw' hC hmn i) Finset.sdiff_subset)) hc1 hL9 hβ hN4 hn hR27 hΩ2 hη
    (mul_nonneg hFc0 hη0.le) hKB hκe hκκ hLω hd0 hdY, hdata⟩

end RetainedUnit
end CoreLean
