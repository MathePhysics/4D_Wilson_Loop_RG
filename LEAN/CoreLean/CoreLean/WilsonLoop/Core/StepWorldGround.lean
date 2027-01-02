module

public import CoreLean.WilsonLoop.Core.StepWorldThresholds
public import CoreLean.StepTorusExist
public import CoreLean.WilsonLoop.Core.SelfRepresentative
public import CoreLean.WilsonLoop.Core.DensityMargin
public import CoreLean.WilsonLoop.Core.DomainChangeClasses
public import CoreLean.WilsonLoop.Core.StepClassHolds
public import CoreLean.WilsonLoop.Core.BoundaryMove
public import CoreLean.WilsonLoop.Core.DensityStepRegular
public import CoreLean.WilsonLoop.Core.MinimiserRegime
public import CoreLean.WilsonLoop.Core.MinimiserRoots
public import CoreLean.WilsonLoop.Core.OldTestsExistence

@[expose] public section

/-!
# The Constants Which Depend on `L` and `G` Only

`GroundStage`: the constants of a step which are chosen before the rate `κ` and the block size: the numbers of the grid and of the boxes, the radius `r_M`, the numbers of the walks, those of the activities
and of the minimiser, the constants of the tests, the block size of the walks of the activities, the numbers of the pair settings, and the radii of the classes, each with the statement which it satisfies.
`exists_groundStage`: they exist. The order of the choices is that of the proof.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm
open WalkFamilies.ActStep GridMaps

variable {N : ℕ} [NeZero N]

theorem SmallMove.mono {G : GaugeGroup N} {S : SeqDom} {c c' α : ℝ} {U₀ : Config N (SequenceAverages.N0 S)} {A H : Form1 N (SequenceAverages.N0 S)} {𝔅 : Set (BPt S)}
    (h : SmallMove G S c' U₀ A H α 𝔅) (hc : c' ≤ c) : SmallMove G S c U₀ A H α 𝔅 :=
  { h with
    le := h.le.trans hc
    size := fun μ x h1 h2 => ⟨(h.size μ x h1 h2).1.trans hc, (h.size μ x h1 h2).2.trans hc⟩ }

/-- **The numbers of a move for a smaller bound** `c`. -/
theorem MoveConst.mono {G : GaugeGroup N} {h : ℕ} {c c' C : ℝ} (K : MoveConst G h c C) (h0 : 0 < c') (hc : c' ≤ c) : MoveConst G h c' C where
  c_pos := h0
  C_pos := K.C_pos
  holo S hS U₀ A H α 𝔅 hs := K.holo S hS U₀ A H α 𝔅 (hs.mono hc)
  real S hS U₀ A H α 𝔅 hs := K.real S hS U₀ A H α 𝔅 (hs.mono hc)
  principal S hS U₀ A H α 𝔅 hs := K.principal S hS U₀ A H α 𝔅 (hs.mono hc)
  size S hS U₀ A H α 𝔅 hs p hp h1 t ht htc := K.size S hS U₀ A H α 𝔅 (hs.mono hc) p hp h1 t ht (htc.trans hc)
  field S hS U₀ A H α 𝔅 hs n p₁ p₂ μ y hB t ht htc := K.field S hS U₀ A H α 𝔅 (hs.mono hc) n p₁ p₂ μ y hB t ht (htc.trans hc)
  gauge S hS U₀ A H α 𝔅 hs := K.gauge S hS U₀ A H α 𝔅 (hs.mono hc)
  real_field S hS U₀ A H α 𝔅 hs := K.real_field S hS U₀ A H α 𝔅 (hs.mono hc)

/-- **The constant `C₁₉` of the operators of a step is positive** (part (ix) of `prop:parameter-field`: `0 < B' ≤ C₁₉e^{16κ₁}`). -/
theorem _root_.CoreLean.RetainedUnit.StepObjs.C₁₉_pos {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : WalkNums} {S : SeqDom} {n : ℕ} {hj : n < S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw} {ΩD : Set (Tor (ellT (walkSeq S n mw hmw' hC).L (walkSeq S n mw hmw' hC).mT))} [Fact (S.IsWide ΩD)] {Q : PairSetting hG S}
    {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) : 0 < C₁₉ := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := O.pf ∅ ∅ (by rw [Finset.coe_empty]; exact empty_subset _) U (fun _ => 0) _ O.bg.lie O.bg.skew (O.bg.adm.mono (subset_univ _)) (fun _ => by rw [norm_zero]; exact Real.exp_pos _)
  obtain ⟨B', -, -, -, -, -, -, -, -, h1, h2, -⟩ := h
  exact pos_of_mul_pos_left (h1.trans_le h2) (Real.exp_pos _).le

/-- **The conclusion of `small_field_step`** for the numbers which are chosen before `κ`. -/
def SmallFieldHolds {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (F : ActNums) (mF : ℕ) (cA CA rM : ℝ) (ρ : RefNumbers) (a₆ b C₁₈ aV0 aV1 B₃ εBF crl cΓ cs γ₀ : ℝ)
    (ν : SettingNumbers) (q : ℕ) : Prop :=
    ∀ κ : ℝ, kappaL ≤ κ → ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ → γ ≤ crl * Real.exp (-128 * (2 ^ (10 : ℕ) * κ)) →
    ∀ Br : ℝ, 1 ≤ Br → ∃ m₀ : ℕ, SmallFieldFrom hG R₀ P₀ F mF cA CA rM ρ a₆ b C₁₈ aV0 aV1 B₃ εBF cΓ cs ν q κ γ Br m₀

/-- **The constants which depend on `L` and `G` only**: those of the grid, of the minimiser and the tests, of the walks, and of `thm:small-field-step`, with what is proved of them. -/
structure GroundStage {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (conn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (simple : G.IsSimple)
    (R₀ : SeqDom) (L49 : 49 ≤ R₀.L) where
  P₀ : DerivedConstants hG R₀.L
  good : P₀.Good
  one_le_hS : 1 ≤ hS R₀
  gridGood : GridGood G hG G.isClosed_mats conn (hS R₀) one_le_hS P₀
  pairGrid : PairGridGood G hG G.isClosed_mats conn (hS R₀) one_le_hS P₀
  mB : ℕ
  box : RetainedBoxGaugeTheorem hG R₀.L mB (21 * R₀.L)
  (r₀R γR c₅ cdl Crm : ℝ)
  newR : FluctStepRead.IsNewRConstants hG G.isClosed_mats R₀ P₀ good mB (21 * R₀.L) r₀R γR c₅ cdl Crm
  -- the minimiser and the tests
  r : ℝ
  hr : G.IsLogRadius r
  K : MinimiserConstants G r R₀.L
  hK : K.IsMinimalOrbit hr hG
  eMc : ℕ
  L_mul_le : R₀.L * (K.R₂ + 1) * K.M₁ ≤ R₀.L ^ eMc
  O : OldTestsConstants
  B : BoundaryChangeConstants
  isOldTests : K.IsOldTestsConstants hr hG eMc O
  isBoundaryChange : K.IsBoundaryChangeConstants hr hG eMc O B
  C₁₂_pos : 0 < O.C₁₂
  fieldClose : ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = R₀.L → ∀ heMc : eMc ≤ C.mT, H.cubeTest = K.cubeTestParams hr hG C eMc heMc → B.LocalisedFieldClose O H K.eM₁ K.R₂
  c_bc_le : B.c_bc ≤ r
  (cb Cb' δb cp Cp cr cd : ℝ)
  isBoundaryField : K.IsBoundaryFieldConstants hr hG eMc cb Cb' δb
  isLayerPlaq : K.IsLayerPlaqConstants hr hG eMc cp Cp
  cb_le : cb ≤ cp
  cr_pos : 0 < cr
  isReference : K.IsStepReferenceConstant hr hG cr
  cd_pos : 0 < cd
  isBoundaryDefined : K.IsBoundaryDefinedConst eMc cd
  -- the numbers of the walks
  rM : ℝ
  rM_pos : 0 < rM
  rM_eq : rM = avgHoloRadius r R₀.L
  h28 : 28 ≤ R₀.L
  F : WalkNums
  Fa : ActNums
  C₁₇ : ℝ
  mF : ℕ
  RW_eq : F.RW = 33 * R₀.L
  RX_eq : F.RX = 32 * R₀.L
  β_eq : F.β = 1 / 2
  ccube_le : F.ccube ≤ 1 / 256
  F_e : F.e = F.m' + 2
  walk_low : (StepGrid.exists_walksCorr hG G.isClosed_mats conn R₀ h28 P₀ rM F.β F.β_pos F.β_lt F.RW F.hRW).choose ≤ F.m'
  walk_mw : (StepGrid.exists_walksCorr hG G.isClosed_mats conn R₀ h28 P₀ rM F.β F.β_pos F.β_lt F.RW F.hRW).choose_spec.choose ≤ mF
  walk_c : F.ccube ≤ (StepGrid.exists_walksCorr hG G.isClosed_mats conn R₀ h28 P₀ rM F.β F.β_pos F.β_lt F.RW F.hRW).choose_spec.choose_spec.choose
  source_c : F.ccube ≤ (WalkFamilies.FluctStep.exists_stepSource G hG G.isClosed_mats R₀ h28 rM rM_pos).choose
  size : IsWalkSize hG R₀ P₀ rM (33 * R₀.L) (1 / 2) F C₁₇ 0 mF
  second : ∃ X c : ℝ, 0 < c ∧ ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k →
      10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R → S.Ω (n + 2) = ∅ → X ≤ (S.L : ℝ) ^ S.mM →
    ∀ (hmw' : mF ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mF) (ΩD : Set (Tor (ellT S.L S.mT))),
      S.IsWide ΩD → (∀ hM hR, WalkBridge.GridDirichlet (walkSeq S n mF hmw' hC) hM hR ΩD) →
    ∀ (RW : ℕ) (W : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n mF RW ΩD W →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ c → (∀ μ x, U μ x ∈ G.carrier) →
      (∀ μ x, x ∉ bondsOf W μ → U μ x = 1) → RetainedBaseFieldBounds (S := S) hG W U α → CriticalField S hG U →
      retainedSecondProjectedGreen (S := walkSeq S n mF hmw' hC) hG ΩD U
        (current (PairConcrete.aC (walkSeq S n mF hmw' hC)) hG U)
        (current (PairConcrete.aC (walkSeq S n mF hmw' hC)) hG U) = 0
  -- the step for small fields
  (cA CA : ℝ)
  ref : RefNumbers
  (a₆ b C₁₈ εBF crl cΓ cs γ₀ : ℝ)
  ν : SettingNumbers
  q : ℕ
  actGood : Fa.IsGood R₀.L (1 / 2) (jacFactorConst.{0, 0} hG R₀ h28)
  cGam_le : Fa.cGam ≤ polymerConst hG conn hr R₀ h28 P₀ good one_le_hS gridGood
  cGam_F : Fa.cGam' ≤ F.cE
  a₆_pos : 0 < a₆
  b_pos : 0 < b
  C₁₈_pos : 0 < C₁₈
  εBF_pos : 0 < εBF
  Ct_pos : 0 < ref.Ct
  Cs_ge : 1 ≤ ref.Cs
  reference : IsReferenceNumbers hG R₀ P₀ ref
  stepData : StepDataExist hG R₀.L K.a₀v K.a₁v K.B₃ εBF
  crl_pos : 0 < crl
  cΓ_pos : 0 < cΓ
  cs_pos : 0 < cs
  γ₀_pos : 0 < γ₀
  ν_β : ν.βd = 1 / 2
  βd_le : ν.βd ≤ P₀.βb
  ν_ϱ : ν.layer.ϱb = P₀.ϱ
  ν_pairs : ∀ (Br κ : ℝ), 1 ≤ Br → 1 ≤ 2 ^ (10 : ℕ) * κ → ∃ A : PairSettingNumbers P₀, A.βd = ν.βd ∧ A.Br = Br ∧ A.layer = ν.layer ∧ A.block = ν.block ∧ A.mc = ν.mc ∧ A.κ₁ = 2 ^ (10 : ℕ) * κ
  small : SmallFieldHolds hG R₀ P₀ Fa mF cA CA rM ref a₆ b C₁₈ K.a₀v K.a₁v K.B₃ εBF crl cΓ cs γ₀ ν q
  -- the radii of the classes
  (croot Kroot crep₅ crepdl Crep crep cgau Cgau ccls cag : ℝ)
  roots : RootsHold hG R₀.L croot Kroot
  reps : RepHold hG R₀.L P₀ mB (21 * R₀.L) crep₅ crepdl Crep crep
  explicitReps : ExplicitRepHold hG R₀.L P₀ mB (21 * R₀.L) crep₅ crepdl Crep crep
  margin : MarginGaugesHold hG R₀.L mB (21 * R₀.L) cgau Cgau
  hasClass : ClassHolds R₀.L P₀ ccls
  cag_pos : 0 < cag
  agree : ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
      ∀ R' hR' Ω' h0 h1 h2 h3 h4 {j : ℕ} {α₀ α₁ : ℝ}, j ≤ S.k → (S.L : ℝ) ^ 2 * α₀ ≤ cag → (S.L : ℝ) * α₁ ≤ cag → PairsAgreeAt Q R' hR' Ω' h0 h1 h2 h3 h4 j α₀ α₁
  reads : ∃ cα : ℝ, 0 < cα ∧ ∀ {e : ℕ}, mB ≤ e → R₀.L * (21 * R₀.L * R₀.L ^ mB) < R₀.L ^ e → ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → (R₀.L : ℝ) ^ 2 * α₀ ≤ cα → (R₀.L : ℝ) * α₁ ≤ cα →
    ∃ c₃ : ℝ, 0 < c₃ ∧ StepReadHolds P₀ e α₀ α₁ c₃
  -- the terms of a region
  (c₀ C₀ Cb c5' B2' cw Cw : ℝ)
  (mP mW md R₂ Nw : ℕ)
  exp_adm : 6 * R₀.L * (21 * R₀.L) * R₀.L ^ admExp hG R₀ h28 ≤ R₀.L ^ mF
  exp_parts : 6 * R₀.L * (21 * R₀.L) * R₀.L ^ mP ≤ R₀.L ^ mF
  exp_weight : 6 * R₀.L * (21 * R₀.L) * R₀.L ^ mW ≤ R₀.L ^ mF
  moves : MoveConst G (hS R₀) c₀ C₀
  c₀_le : c₀ ≤ 1 / 2
  c₀_log : 2 * c₀ ≤ r
  weight : WeightSumHolds hr hG K eMc c5' B2' mW cw Cw
  weight_low : WeightLowerHolds hr hG K eMc c5' B2' mW cw Cw
  gap : ∃ (Mc : ℕ) (M₁ a₉ : ℝ), 0 < a₉ ∧ WalkFamilies.IsGammaGap hG R₀ rM (WalkFamilies.gammaGap hG R₀ rM) Mc M₁ a₉ ∧ Mc ≤ R₀.L ^ mF
  c5'_pos : 0 < c5'
  B2'_nonneg : 0 ≤ B2'
  cw_pos : 0 < cw
  Cw_pos : 0 < Cw
  walk : WalkFieldHolds P₀ rM K.a₀v K.a₁v K.B₃ εBF md R₂ Nw Cb
  Cb_pos : 0 < Cb
  md_le : md ≤ mF
  Nw_le : Nw ≤ R₀.L ^ mF
  stepParts : ∀ D : ThresholdData, 1 / 2 < D.p₀ → D.p₀ + 2 < D.q₀ → D.q₁ = D.q₀ → ∀ {e : ℕ} {γF κp c₁₂ C₁₉ K₂ κ₀ KD f cρ βw B₀ ct τ cζ : ℝ}, 0 < γF → 0 < κp → 0 < c₁₂ → 0 ≤ C₁₉ → 0 < K₂ → 5 < κ₀ →
    0 < f → 0 < cρ → 0 ≤ βw → 0 ≤ B₀ → 0 < ct → 0 < τ → 0 ≤ cζ →
    ∃ c₂ γ₅ : ℝ, 0 < c₂ ∧ 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → StepPartsHold G R₀ rM mP D F e mF γF κp c₁₂ C₁₉ K₂ κ₀ KD f cρ βw B₀ ct τ cζ c₂ γ hγ
  uncut : ∃ Cu cu : ℝ, ∀ D : ThresholdData, 1 / 2 < D.p₀ → D.q₁ = D.q₀ → ∀ {e : ℕ} {γF CD κ K₂ Cr cR β : ℝ}, 0 < γF → (20 + 2 * Fa.RW) * R₀.L * R₀.L ^ mF ≤ R₀.L ^ (e - 1) → eMc + 6 ≤ e → 5 * (kappaC + 1) ≤ κ →
    2 ^ 17 * (3 * (4 / 5 * κ + 1)) ≤ Fa.δI * (R₀.L : ℝ) ^ e → 0 < K₂ → 0 ≤ Cr → 0 < cR → 0 < β →
    ∃ ch₀ c₂ : ℝ, 0 < ch₀ ∧ 0 < c₂ ∧ ∀ {ch : ℝ}, 0 < ch → ch ≤ ch₀ → ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → UncutTermsHold.{0, 0} hG K eMc Cu cu D Fa e mF γF CD κ K₂ Cr cR β ch c₂ γ hγ

/-- **The constants which depend on `L` and `G` only exist.** They are chosen in this order: the numbers of the grid and of the boxes, the radius `r_M`, the numbers of the walks, those of the activities and of the
minimiser, the tests, the block size `m_F` of the walks of the activities, and the numbers of the pair settings. The constants of the minimiser have any given property `Q` which holds for all of them beyond some thresholds
(Core, the proof of `thm:minimiser`, "Constants"), and the block size `M_c` lies above a given one, which may depend on the constants of the minimiser. The constant of the roots is at least `N`. -/
theorem exists_groundStage {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (conn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (simple : G.IsSimple)
    (R₀ : SeqDom) (L49 : 49 ≤ R₀.L) {Q : ∀ r : ℝ, G.IsLogRadius r → MinimiserConstants G r R₀.L → Prop} (hQ : ∀ (r : ℝ) (hr : G.IsLogRadius r), ∀ᶠ K in MinimiserConstants.orbitRegime R₀.L hr hG, Q r hr K)
    (m₀ : ∀ (r : ℝ) (hr : G.IsLogRadius r) (K : MinimiserConstants G r R₀.L), K.IsMinimalOrbit hr hG → Q r hr K → ℕ) :
    ∃ (W : GroundStage hG conn simple R₀ L49) (h : Q W.r W.hr W.K), m₀ W.r W.hr W.K W.hK h ≤ W.eMc ∧ (N : ℝ) ≤ W.Kroot := by
  have hGc := G.isClosed_mats
  have h28 : 28 ≤ R₀.L := (by norm_num : 28 ≤ 49).trans L49
  have h33 : 33 ≤ R₀.L := (by norm_num : 33 ≤ 49).trans L49
  have hLh : R₀.L = 2 * hS R₀ + 1 := SequenceAverages.L_eq (S := R₀)
  have hh : 1 ≤ hS R₀ := by omega
  have hL0 : (0 : ℝ) < R₀.L := Nat.cast_pos.2 R₀.Lpos
  have hcc : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G hGc conn
  -- the derived configurations, the boxes, and the new `𝐑`-terms
  obtain ⟨P₀, -, -, hβb, -, hP₀, hPG, hpg⟩ := exists_pairGridGood R₀ G hG hGc conn (hS R₀) hh 0 (C_d := 1) (C_d' := 1) le_rfl one_pos (βb := 1 / 2) (by norm_num) (by norm_num)
  obtain ⟨mB, hBox⟩ := retained_landau_box R₀ G hG hGc conn
  have hSize : 2 ≤ 21 * R₀.L * R₀.L ^ mB := by
    have h1 : 1 ≤ R₀.L ^ mB := Nat.one_le_pow _ _ R₀.Lpos
    calc 2 ≤ 21 * R₀.L * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  obtain ⟨r₀R, γR, c₅, cdl, Crm, hNew⟩ := FluctStepRead.exists_newR hG hGc conn simple R₀ P₀ hP₀ h28 hh hPG hSize hBox
  obtain ⟨a, b, c, d, e, ha, hb', hc, hCt, hCs, hPol, hCov, hInf⟩ :=
    Cover.infinite_volume_coefficient G hG hGc conn R₀ P₀ hP₀ (simple.simpleLie hG)
  let ref : RefNumbers := ⟨a, b, c, d, e⟩
  -- the radius `r_M`
  obtain ⟨rM, hrM, hrG, HS⟩ := small_field_step G hG hGc conn (simple.simpleLie hG) R₀ L49 P₀ hP₀ hh hPG
    ref ha hb' hc hCt hCs hPol (1 / 2) (by norm_num) hβb.ge
  obtain ⟨r, hr, hrM_eq⟩ : ∃ r : ℝ, G.IsLogRadius r ∧ rM = avgHoloRadius r R₀.L := by
    obtain ⟨r', hr', h⟩ := hrG
    have hLr : (Lr (hS R₀) : ℝ) = R₀.L := by have := SequenceAverages.L_eq (S := R₀); rw [Lr, ← this]
    have hL0' : (0 : ℝ) < 16 * R₀.L := by positivity
    rw [hLr] at h
    refine ⟨rM * (16 * R₀.L), hr'.mono (mul_pos hrM hL0') ((le_div_iff₀ hL0').1 h), ?_⟩
    rw [avgHoloRadius, mul_div_assoc, div_self hL0'.ne', mul_one]
  -- the walks
  obtain ⟨c₁, -, mP, hc₁, -, HP⟩ := exists_gamma_stepParts G hG hGc conn R₀ h33 rM hrM
  obtain ⟨ml, mwY, cY, hcY, hWC⟩ : ∃ (ml mwY : ℕ) (cY : ℝ), 0 < cY ∧ ∀ (F : WalkNums), F.β = 1 / 2 → F.RW = 33 * R₀.L →
      (StepGrid.exists_walksCorr hG G.isClosed_mats conn R₀ h28 P₀ rM F.β F.β_pos F.β_lt F.RW F.hRW).choose = ml ∧
      (StepGrid.exists_walksCorr hG G.isClosed_mats conn R₀ h28 P₀ rM F.β F.β_pos F.β_lt F.RW F.hRW).choose_spec.choose = mwY ∧
      (StepGrid.exists_walksCorr hG G.isClosed_mats conn R₀ h28 P₀ rM F.β F.β_pos F.β_lt F.RW F.hRW).choose_spec.choose_spec.choose = cY := by
    have X := StepGrid.exists_walksCorr hG G.isClosed_mats conn R₀ h28 P₀ rM (1 / 2) (by norm_num) (by norm_num) (33 * R₀.L) (by omega)
    have key : ∀ (β : ℝ) (h1 : 0 < β) (h2 : β < 1) (RW : ℕ) (h3 : 2 ≤ RW), β = 1 / 2 → RW = 33 * R₀.L →
        (StepGrid.exists_walksCorr hG G.isClosed_mats conn R₀ h28 P₀ rM β h1 h2 RW h3).choose = X.choose ∧
        (StepGrid.exists_walksCorr hG G.isClosed_mats conn R₀ h28 P₀ rM β h1 h2 RW h3).choose_spec.choose = X.choose_spec.choose ∧
        (StepGrid.exists_walksCorr hG G.isClosed_mats conn R₀ h28 P₀ rM β h1 h2 RW h3).choose_spec.choose_spec.choose = X.choose_spec.choose_spec.choose := by
      rintro β h1 h2 RW h3 rfl rfl
      exact ⟨rfl, rfl, rfl⟩
    exact ⟨X.choose, X.choose_spec.choose, X.choose_spec.choose_spec.choose, X.choose_spec.choose_spec.choose_spec.1, fun F e1 e2 => key F.β F.β_pos F.β_lt F.RW F.hRW e1 e2⟩
  have hsrc := (WalkFamilies.FluctStep.exists_stepSource G hG G.isClosed_mats R₀ h28 rM hrM).choose_spec.choose_spec.choose_spec.1
  obtain ⟨F, C₁₇, mw₀, f1, f2, f3, f4, f5, f6, -, HW⟩ := exists_walkSize G hG hGc conn R₀ h33 P₀ hP₀ hrM (β := 1 / 2) (by norm_num) (by norm_num) hβb.ge
    (lt_min (lt_min hc₁ hcY) (lt_min hsrc (by norm_num : (0 : ℝ) < 1 / 256))) ml 0
  obtain ⟨g1, g2, g3⟩ := hWC F f3 f1
  -- the activities and the minimiser
  obtain ⟨e1, R1, HBC⟩ := exists_isBoundaryChangeConstants hr hG R₀.L
  obtain ⟨e2, R2, HBF⟩ := MinimiserConstants.exists_isBoundaryFieldConstants hr hG R₀.L
  obtain ⟨e3, R3, HLP⟩ := MinimiserConstants.exists_isLayerPlaqConstants hr hG R₀.L
  obtain ⟨mU, HU⟩ := exists_gamma_uncutTerms.{0, 0} hr hG R₀.L L49 R₀.L_odd
  obtain ⟨c5', B2', mW, hc5', hB2', HWt⟩ := exists_weightHolds hr hG R₀.L h28 R₀.L_odd
  obtain ⟨T₀, hT₀⟩ := MinimiserConstants.eventually_orbitRegime_iff.1 (hQ r hr)
  obtain ⟨eM₁, R₂, ā, Bo, k1, k2, hā, HK⟩ := exists_isMinimalOrbit_of_orbitBound hr hG R₀.three_le_L
      (e1 + e2 + e3 + T₀.e₀) (R1 + R2 + R3 + T₀.R₀)
  have hpol : 0 < polymerConst hG conn hr R₀ h28 P₀ hP₀ hh hPG := polymerConst_pos hG conn hr R₀ h28 P₀ hP₀ hh hPG
  obtain ⟨Fa, cA, CA, a₆, b, C₁₈, aV0, aV1, B₃, εBF, RW₀, hFa, ha₆, hb, hC₁₈, haV1, hB₃, hεBF, hOB, hSD, hFE, HS⟩ :=
    HS (min (polymerConst hG conn hr R₀ h28 P₀ hP₀ hh hPG) (min (jacFactorConst.{0, 0} hG R₀ h28) F.cE)) (lt_min hpol (lt_min (jacFactorConst_pos hG R₀ h28) F.cE_pos)) (min ā (T₀.ā₀ eM₁ R₂)) (lt_min hā (T₀.ā₀_pos eM₁ R₂)) Bo
  obtain ⟨K, l1, l2, rfl, rfl, rfl, hK⟩ := HK aV0 aV1 B₃ { hOB with aV0_le := hOB.aV0_le.trans (min_le_left _ _), aV1_le := hOB.aV1_le.trans (min_le_left _ _) } haV1
  have hQK : Q r hr K := hT₀ K { e₀_le := by omega, R₀_le := by omega, a₀v_le := by rw [l1, l2]; exact hOB.aV0_le.trans (min_le_right _ _) } hK
  -- the tests
  obtain ⟨m1, HBC⟩ := HBC K hK (by omega) (by omega)
  obtain ⟨m2, HBF⟩ := HBF K hK (by omega) (by omega)
  obtain ⟨m3, HLP⟩ := HLP K hK (by omega) (by omega)
  obtain ⟨m4, HBD⟩ := K.exists_isBoundaryDefinedConst hr hG hK
  obtain ⟨m5, HOT⟩ : ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ O : OldTestsConstants,
      0 < O.C₁₂ ∧ K.IsOldTestsConstants hr hG eMc O :=
    Filter.eventually_atTop.1 (hK.eventually_isOldTestsConstants.mono fun _ h ↦
      (((OldTestsConstants.eventually_le_C₁₂ 1).filter_mono
          OldTestsConstants.atBot_le_atSmall).and h).exists.imp
        fun _ hO ↦ ⟨one_pos.trans_le hO.1, hO.2⟩)
  obtain ⟨m6, HU⟩ := HU K hK
  obtain ⟨m7, HWt⟩ := HWt K hK
  obtain ⟨eMc, n1, n2, n3, n4, n5, n6, n7, n8, n9⟩ : ∃ m, m1 ≤ m ∧ m2 ≤ m ∧ m3 ≤ m ∧ m4 ≤ m ∧ m5 ≤ m ∧
      m6 ≤ m ∧ m7 ≤ m ∧ R₀.L * (K.R₂ + 1) * K.M₁ ≤ m ∧ m₀ r hr K hK hQK ≤ m :=
    ⟨m1 + m2 + m3 + m4 + m5 + m6 + m7 + R₀.L * (K.R₂ + 1) * K.M₁ + m₀ r hr K hK hQK,
        by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨O₀, hO₀, hOT⟩ := HOT eMc n5
  obtain ⟨O, -, o2, -, hO, B, hB, o3, o4⟩ := HBC eMc n1 O₀ hOT
  obtain ⟨cb, Cb', δb, hcb, hBF⟩ := HBF eMc n2
  obtain ⟨cp, Cp, hLP⟩ := HLP eMc n3
  obtain ⟨cd, hcd, hBD⟩ := HBD eMc n4
  obtain ⟨cr, hcr, hRef⟩ := HistoryTests.exists_isStepReferenceFamily K hr hG
  obtain ⟨Cu, cu, -, -, HU⟩ := HU eMc n6
  obtain ⟨cw, Cw, hcw, hCw, HWt, HWl⟩ := HWt eMc n7
  -- the walks of the fields, and the block size of the walks of the activities
  obtain ⟨md, R₂w, Nw, Cb, hCb, HWF⟩ := exists_stepWalkField_linear (P₀ := P₀) hrM (by omega) (zero_le_one.trans hB₃) hFE
  obtain ⟨mS, HSec⟩ := step_second_zero G hG hGc conn R₀
  obtain ⟨Mc, Mg, a₉, ha₉, HGap⟩ := WalkFamilies.exists_isGammaGap hG hGc conn R₀ hrM
  obtain ⟨mF, p1, HS⟩ := HS (mw₀ + mwY + mS + md + Nw + (admExp hG R₀ h28 + 4) + (mP + 4) + (mW + 4) + (mU + 4) + Mc)
  have hexp : ∀ m, m + 4 ≤ mF → 6 * R₀.L * (21 * R₀.L) * R₀.L ^ m ≤ R₀.L ^ mF := fun m hm => by
    have h2 : 6 * R₀.L * (21 * R₀.L) ≤ R₀.L ^ 4 := by
      calc 6 * R₀.L * (21 * R₀.L) = 126 * (R₀.L * R₀.L) := by ring
        _ ≤ (R₀.L * R₀.L) * (R₀.L * R₀.L) := Nat.mul_le_mul_right _ ((by norm_num : 126 ≤ 33 * 33).trans (Nat.mul_le_mul h33 h33))
        _ = R₀.L ^ 4 := by ring
    calc _ ≤ R₀.L ^ 4 * R₀.L ^ m := Nat.mul_le_mul_right _ h2
      _ = R₀.L ^ (m + 4) := by rw [pow_add, mul_comm]
      _ ≤ R₀.L ^ mF := Nat.pow_le_pow_right R₀.Lpos hm
  -- the numbers of the pair settings
  obtain ⟨mw₁, HS⟩ := HS RW₀ le_rfl
  obtain ⟨δ₁, crl, cΓ, cs, γ₀, hδ₁, hcrl, hcΓ, hcs, hγ₀, HS⟩ := HS mw₁ le_rfl
  have hR₂ : 1 ≤ P₀.R₂ := by obtain ⟨-, -, h, -⟩ := id hP₀; omega
  obtain ⟨ν, v1, v2, v3, v4, v5, v6, Hν⟩ := WalkFamilies.exists_settingNumbers (L := R₀.L) R₀.three_le_L P₀ hR₂ (1 / 2) (by norm_num) hβb.ge RW₀ mw₁ δ₁ hδ₁
  obtain ⟨q, HS⟩ := HS ν v1 v2 v3 v4 v5 v6.ge
  -- the radii of the classes, and the moves
  obtain ⟨croot, Kroot, y1, y2, y3⟩ := exists_stepRoots hG hGc hcc R₀.L R₀.three_le_L
  obtain ⟨crep₅, crepdl, Crep, crep, y4, y4'⟩ : ∃ crep₅ crepdl Crep crep : ℝ, RepHold hG R₀.L P₀ mB (21 * R₀.L) crep₅ crepdl Crep crep ∧ ExplicitRepHold hG R₀.L P₀ mB (21 * R₀.L) crep₅ crepdl Crep crep := by
    obtain ⟨a₁, a₂, a₃, a₄, h⟩ := exists_currentPair_rep G hG hGc conn hcc R₀ h28 P₀ hP₀ hSize hBox
    obtain ⟨b₁, b₂, b₃, b₄, h'⟩ := exists_explicit_rep G hG hGc conn hcc R₀ h28 P₀ hP₀ hSize hBox
    have h : RepHold hG R₀.L P₀ mB (21 * R₀.L) a₁ a₂ a₃ a₄ := h
    have h' : ExplicitRepHold hG R₀.L P₀ mB (21 * R₀.L) b₁ b₂ b₃ b₄ := h'
    have p1 := lt_min h.1 h'.1
    have p2 := lt_min h.2.1 h'.2.1
    have p4 := lt_min h.2.2.2.1 h'.2.2.2.1
    exact ⟨min a₁ b₁, min a₂ b₂, max a₃ b₃, min a₄ b₄, h.mono p1 (min_le_left _ _) p2 (min_le_left _ _) (le_max_left _ _) p4 (min_le_left _ _),
      h'.mono p1 (min_le_right _ _) p2 (min_le_right _ _) (le_max_right _ _) p4 (min_le_right _ _)⟩
  obtain ⟨cgau, Cgau, y5⟩ := Label.exists_layerGauges_of_margin (R₀ := 27) hG h28 R₀.L_odd hSize hBox
  obtain ⟨ccls, y6⟩ := exists_hasClass hG conn R₀ P₀ hP₀ hLh hh hpg
  obtain ⟨cag, y7, y8⟩ := exists_agreeAt G hG hGc conn R₀ P₀ hP₀
  obtain ⟨c₀, C₀, M⟩ := exists_moveConst G hGc (hS R₀) hh
  have hc₀ : 0 < min c₀ (min (1 / 2) (r / 2)) := lt_min M.c_pos (lt_min (by norm_num) (half_pos hr.pos))
  refine ⟨
    { P₀ := P₀, good := hP₀, one_le_hS := hh, gridGood := hPG, pairGrid := hpg, mB := mB, box := hBox, r₀R := r₀R, γR := γR, c₅ := c₅, cdl := cdl, Crm := Crm, newR := hNew, r := r, hr := hr, K := K, hK := hK
      eMc := eMc, L_mul_le := n8.trans (Nat.lt_pow_self (by omega)).le, O := O, B := B, isOldTests := hO, isBoundaryChange := hB, C₁₂_pos := o2 ▸ hO₀, fieldClose := o4, c_bc_le := o3
      cb := min cb cp, Cb' := Cb', δb := δb, cp := cp, Cp := Cp, cr := cr, cd := cd, isBoundaryField := ⟨lt_min hcb hLP.1, hBF.1, hBF.2.1, fun a1 a2 a3 a4 a5 a6 a7 _ _ a8 _ a9 _ _ b1 b2 => hBF.2.2 a1 a2 a3 a4 a5 a6 a7 a8 a9 b1 (b2.trans (min_le_left _ _))⟩, isLayerPlaq := hLP, cb_le := min_le_right _ _, cr_pos := hcr, isReference := hRef, cd_pos := hcd
      isBoundaryDefined := hBD, rM := rM, rM_pos := hrM, rM_eq := hrM_eq, h28 := h28, F := F, Fa := Fa, C₁₇ := C₁₇, mF := mF, RW_eq := f1, RX_eq := f2, β_eq := f3
      ccube_le := f4.trans ((min_le_right _ _).trans (min_le_right _ _)), F_e := f6, walk_low := g1.le.trans f5, walk_mw := g2.le.trans (by omega), walk_c := (f4.trans ((min_le_left _ _).trans (min_le_right _ _))).trans g3.ge
      source_c := f4.trans ((min_le_right _ _).trans (min_le_left _ _)), size := HW mF (by omega), second := HSec mF (by omega), cA := cA, CA := CA, ref := ref, a₆ := a₆, b := b, C₁₈ := C₁₈, εBF := εBF
      crl := crl, cΓ := cΓ, cs := cs, γ₀ := γ₀, ν := ν, q := q, actGood := { hFa with cGam_le_bound := hFa.cGam_le_bound.trans ((min_le_right _ _).trans (min_le_left _ _)) }
      cGam_le := hFa.cGam_le_bound.trans (min_le_left _ _), cGam_F := hFa.cGam'_le.trans (hFa.cGam_le_bound.trans ((min_le_right _ _).trans (min_le_right _ _))), a₆_pos := ha₆, b_pos := hb, C₁₈_pos := hC₁₈
      εBF_pos := hεBF, Ct_pos := hCt, Cs_ge := hCs, reference := ⟨ha, hb', hc, hCt, hCs, hPol, hCov, hInf⟩, stepData := hSD, crl_pos := hcrl, cΓ_pos := hcΓ, cs_pos := hcs, γ₀_pos := hγ₀, ν_β := v1, βd_le := by rw [v1, hβb]
      ν_ϱ := v6, ν_pairs := Hν, small := HS
      croot := croot, Kroot := max Kroot N, crep₅ := crep₅, crepdl := crepdl, Crep := Crep, crep := crep, cgau := cgau, Cgau := Cgau, ccls := ccls, cag := cag, roots := RootsHold.mono (K := Kroot) ⟨y1, y2, y3⟩ (le_max_left _ _), reps := y4, explicitReps := y4', margin := y5, hasClass := y6
      cag_pos := y7, agree := y8, reads := exists_stepRead hGc conn h28 hP₀ hSize hBox hLh hh hpg
      c₀ := min c₀ (min (1 / 2) (r / 2)), C₀ := C₀, Cb := Cb, c5' := c5', B2' := B2', cw := cw, Cw := Cw, mP := mP, mW := mW, md := md, R₂ := R₂w, Nw := Nw
      exp_adm := hexp _ (by omega), exp_parts := hexp _ (by omega), exp_weight := hexp _ (by omega), moves := M.mono hc₀ (min_le_left _ _), c₀_le := (min_le_right _ _).trans (min_le_left _ _)
      c₀_log := by
        have h := (min_le_right c₀ (min (1 / 2) (r / 2))).trans (min_le_right _ _)
        linarith only [h]
      weight := HWt, weight_low := HWl, gap := ⟨Mc, Mg, a₉, ha₉, HGap, (by omega : Mc ≤ mF).trans (Nat.lt_pow_self (by omega)).le⟩, c5'_pos := hc5', B2'_nonneg := hB2', cw_pos := hcw, Cw_pos := hCw, walk := HWF, Cb_pos := hCb, md_le := by omega, Nw_le := (by omega : Nw ≤ mF).trans (Nat.lt_pow_self (by omega)).le
      stepParts := fun D d1 d2 d3 => HP D d1 d2 d3 (f4.trans ((min_le_left _ _).trans (min_le_left _ _))) (by omega)
      uncut := ⟨Cu, cu, fun D d1 d2 {e γF CD κ K₂ Cr cR β} z1 z2 z3 z4 z5 => HU D d1 d2 hFa.cGam'_pos hFa.cGam'_le hFa.cGam_le hFa.cE_le (hFa.ccube_le.trans (by norm_num)) z1 (by rw [hFa.β_eq]; norm_num) (zero_le_one.trans hFa.one_le_γr)
        (by rw [hFa.RX_eq]; omega) z2 (hexp _ (by omega)) z3 z4 z5⟩ }, hQK, n9, le_max_right _ _⟩

end CoreLean.WilsonLoop

end
