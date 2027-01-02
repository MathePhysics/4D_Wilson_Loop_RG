module

public import CoreLean.WilsonLoop.Core.ExplicitRepresentative
public import CoreLean.WilsonLoop.Core.FrameMinimiser
public import CoreLean.WilsonLoop.Core.StepBoundaryFamily
public import CoreLean.WilsonLoop.Core.StepRegionPolymers
public import CoreLean.WilsonLoop.Core.MinimiserOfBound
public import CoreLean.WilsonLoop.Core.StepClassHolds
public import CoreLean.WilsonLoop.Core.StepWalkFieldLinear
public import CoreLean.WilsonLoop.Core.RegionLengths
public import CoreLean.SmallFieldStep
public import CoreLean.GridGoodExists
public import CoreLean.RetainedLandauBox

@[expose] public section

/-!
# The Constants of the Step on Densities

The constants of `thm:step-density` in the order of the core, as four groups with the conditions which are used of them: `ActionStage` (the grid, the pair settings, the minimiser, the step for small fields, the walks,
and the radii of the pair spaces), `ThresholdStage` (the numbers which depend on the data of the thresholds), and for the numbers `P(X)` of a region `RegionAction` and `RegionStage`. None of them depends on `γ`.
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

/-- The parameters of the pair spaces with given numbers. -/
theorem exists_pairSpaceParams {G : GaugeGroup N} {hG : G.LieInput} {L₀ : ℕ} {C : CubeSystem} (hCL : L₀ = C.L) {P₀ : DerivedConstants hG L₀} (hP₀ : P₀.Good) (A : PairSettingNumbers P₀)
    (hA : A.layer.ϱb = P₀.ϱ) (h49 : 49 ≤ L₀) (hM : A.blockThreshold ≤ L₀ ^ C.eM) :
    ∃ Pd : PairSpaceParams N C G, Pd.setting.pair.P.SameNumbers P₀ ∧ Pd.setting.pair.βd = A.βd ∧ Pd.setting.pair.layer = A.layer ∧ Pd.setting.pair.block = A.block ∧
      Pd.setting.pair.mc = A.mc ∧ Pd.setting.pair.κ₁ = A.κ₁ ∧ Pd.setting.pair.Br = A.Br ∧ Pd.β = 1 / 4 := by
  subst hCL
  have hlt : A.mc < C.eM := A.mc_lt_of_blockThreshold_le hM
  have hle : C.eM ≤ C.mT := C.eM_le_mT
  obtain ⟨-, -, -, h0, -, h3, -⟩ := hP₀
  exact ⟨⟨⟨hG, A.toPairSetting C.seqDom hM, h0.le, zero_le_one.trans h3, hA, by
    calc 10 * C.L ^ A.mc < C.L * C.L ^ A.mc := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
      _ = C.L ^ (A.mc + 1) := (pow_succ' _ _).symm
      _ ≤ C.L ^ C.mT := Nat.pow_le_pow_right (by omega) (by omega)⟩, 1 / 4, by norm_num, by norm_num⟩, DerivedConstants.SameNumbers.refl P₀, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **The class of the pairs of the constructions does not depend on the domains of the reference sequence.** -/
theorem StepFrame.mem_orbitOver_withSeq {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {E : DomainSeq C.toScales C.eM C.eM_le_mT Φ.R₁} (hD : Φ.SeqAgree E) {j : ℕ} (hj : j ≤ C.k)
    {X : Set (Tor (ellT C.L C.mT))} {p : RetainedSmallField.PairOn (N := N) Φ.D₀.toSeqDom X × SupportedConfig Φ.D₀.toSeqDom (fineSet Φ.D₀.toSeqDom X) N}
    (hp : p ∈ orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots j Φ.c.ᾱ₀ Φ.c.ᾱ₁ X) :
    (show RetainedSmallField.PairOn (N := N) E.toSeqDom X × SupportedConfig E.toSeqDom (fineSet E.toSeqDom X) N from p) ∈
      orbitOver (Φ.withSeq E).Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD (Φ.withSeq E).roots (Φ.withSeq E).roots j Φ.c.ᾱ₀ Φ.c.ᾱ₁ X :=
  mem_orbitOver_changeDomains (S := Φ.D₀.toSeqDom) (R' := E.toSeqDom.R) (hR' := E.toSeqDom.one_le_R) (Ω' := E.toSeqDom.Ω) (h0 := E.toSeqDom.Ω_zero) (h1 := E.toSeqDom.Ω_succ) (h2 := E.toSeqDom.Ω_top)
    (h3 := E.toSeqDom.cubes) (h4 := E.toSeqDom.sep) (StepFrame.toSeq_mem_roots Φ E) (StepFrame.toSeq_mem_roots Φ E) hD.pos₀.le hD.pos₁ (hD.agree j hj) hp

theorem StepFrame.torusOver_withSeq {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G} {E : DomainSeq C.toScales C.eM C.eM_le_mT Φ.R₁} (hD : Φ.SeqAgree E) {j : ℕ} (hj : j ≤ C.k) :
    torusOver Φ.D₀ hj (orbitOver Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots j Φ.c.ᾱ₀ Φ.c.ᾱ₁) =
      torusOver E hj (orbitOver (Φ.withSeq E).Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD (Φ.withSeq E).roots (Φ.withSeq E).roots j Φ.c.ᾱ₀ Φ.c.ᾱ₁) :=
  funext fun _ => Set.ext fun _ => ⟨fun h => StepFrame.mem_orbitOver_withSeq hD hj h, fun h => StepFrame.mem_orbitOver_withSeq (Φ := Φ.withSeq E) hD.symm hj h⟩

/-- **The constants of the roots** (`exists_stepRoots`). -/
def RootsHold {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) (c K : ℝ) : Prop :=
  0 < c ∧ 1 ≤ K ∧ LayerCurrentHold (N := N) hG L c K ∧ ∀ (S : SeqDom), S.L = L → ∀ {α : ℕ → ℝ}, Monotone α → 0 ≤ α 0 → α S.k ≤ c → ∀ 𝔅 : RootBases (Tor (ellT S.L S.mT)) (Site (SequenceAverages.N0 S)) (Config N (SequenceAverages.N0 S)), 1 ≤ 𝔅.Kreg → (∀ l, K * α l ≤ 𝔅.reg l) →
      (∀ {R₁ m₁ : ℕ}, R₁ * S.L ^ m₁ ≤ 20 * S.L ^ S.mM →
        HasRegularRoots hG (stepRoots (N := N) hG S α 𝔅) (fun j => (R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j) fun l => 𝔅.Kreg * 𝔅.reg l) ∧
      (∀ r ∈ stepRoots (N := N) hG S α 𝔅, IsLayerRegular hG S 𝔅.Kreg 𝔅.reg r.P) ∧ (∀ r ∈ layerRoots (N := N) hG S α 𝔅, IsLayerRegular hG S 1 (fun l => K * α l) r.P) ∧
      ∀ {Q : PairSetting hG S} {ρ : StepRadii}, ρ.IsValid N S.L → (∀ l ≤ S.k, 16 * ρ.CJ * (𝔅.Kreg * 𝔅.reg l) ≤ ρ.ρ₀ l) → IsRootClass Q ρ (stepRoots hG S α 𝔅) ∅

/-- **The constant of the roots can be made larger.** -/
theorem RootsHold.mono {G : GaugeGroup N} {hG : G.LieInput} {L : ℕ} {c K K' : ℝ} (h : RootsHold (N := N) hG L c K) (hK : K ≤ K') : RootsHold (N := N) hG L c K' := by
  refine ⟨h.1, h.2.1.trans hK, h.2.2.1.mono hK, fun S hSL α hα hα₀ hαc 𝔅 hB hreg ↦ ?_⟩
  have hα' (l : ℕ) : K * α l ≤ K' * α l := mul_le_mul_of_nonneg_right hK (hα₀.trans (hα (Nat.zero_le l)))
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.2.2.2 S hSL hα hα₀ hαc 𝔅 hB fun l ↦ (hα' l).trans (hreg l)
  exact ⟨fun hR ↦ h₁ hR, h₂, fun r hr ↦ (h₃ r hr).mono fun l _ ↦ hα' l, fun hρ hβ ↦ h₄ hρ hβ⟩

/-- **The constants of the representatives of the gauge fields over themselves** (`exists_currentPair_rep`). -/
def RepHold {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) (P₀ : DerivedConstants hG L) (m₁ R₁ : ℕ) (c₅ cdl Crm c : ℝ) : Prop :=
  0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ 0 < c ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → m₁ ≤ S.mM →
      S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {X : Set (Tor (ellT S.L S.mT))} {t α₀ α₁ : ℝ}, 0 < t → 20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ → (S.L : ℝ) ^ S.mM * (t + t) ≤ cdl →
      Real.sqrt N * t ≤ 1 / 512 → t ≤ 1 / 512 → Crm * (t + t) ≤ α₀ → t ≤ α₀ → t ≤ α₁ → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
    ∀ {U : Config N (SequenceAverages.N0 S)}, (∀ μ x, U μ x ∈ G.carrier) → HasMargin hG S j X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k j) t U →
      PairSpaceRep Q j X α₀ α₁ α₀ (currentPair S hG X U) (restrictSupport S (RetainedSmallField.fineSet S X) U) 0

/-- The constants of the representatives may be made smaller, and the factor larger. -/
theorem RepHold.mono {G : GaugeGroup N} {hG : G.LieInput} {L : ℕ} {P₀ : DerivedConstants hG L} {m₁ R₁ : ℕ} {c₅ cdl Crm c c₅' cdl' Crm' c' : ℝ} (h : RepHold hG L P₀ m₁ R₁ c₅ cdl Crm c)
    (h₅ : 0 < c₅') (h₅' : c₅' ≤ c₅) (hd : 0 < cdl') (hd' : cdl' ≤ cdl) (hC : Crm ≤ Crm') (hc : 0 < c') (hc' : c' ≤ c) : RepHold hG L P₀ m₁ R₁ c₅' cdl' Crm' c' :=
  ⟨h₅, hd, h.2.2.1.trans_le hC, hc, fun S Q k1 k2 k3 k4 k5 k6 _ hj _ _ _ _ ht n1 n2 n3 n4 n5 n6 n7 n8 n9 _ hU hm =>
    h.2.2.2.2 S Q k1 k2 k3 k4 k5 k6 hj ht (n1.trans h₅') (n2.trans hd') n3 n4 ((mul_le_mul_of_nonneg_right hC (add_nonneg ht.le ht.le)).trans n5) n6 n7 (n8.trans hc') (n9.trans hc') hU hm⟩

/-- **The constants of the representatives of the pairs with the explicit conditions** (`exists_explicit_rep`). -/
def ExplicitRepHold {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ) (P₀ : DerivedConstants hG L) (m₁ R₁ : ℕ) (c₅ cdl Crm c : ℝ) : Prop :=
  0 < c₅ ∧ 0 < cdl ∧ 0 < Crm ∧ 0 < c ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → m₁ ≤ S.mM →
      S.L * (R₁ * S.L ^ m₁) ≤ S.L ^ S.mM →
    ∀ {P : PairData S N} {F : BaseForms N S} {d ρ₀ ρ₁ : ℕ → ℝ} {CJ : ℝ}, P.j ≤ S.k → 4 * (S.L ^ P.j + 2) < SequenceAverages.N0 S → P.IsInterior →
      ExplicitConditions S G Q.βd P.Ω P.j P.X d ρ₀ ρ₁ CJ P.Ub P.J P.U F.A F.K F.ψ F.p → d P.j ≤ 1 → 0 ≤ ρ₀ P.j / CJ →
    ∀ {t α₀ α₁ : ℝ}, 0 < t → 0 < ρ₁ P.j → 20 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ S.mM * t ≤ c₅ → (S.L : ℝ) ^ S.mM * (t + ρ₁ P.j) ≤ cdl →
      Real.sqrt N * t ≤ 1 / 512 → ρ₁ P.j ≤ 1 / 512 → Crm * (t + ρ₁ P.j) ≤ α₀ → ρ₀ P.j / CJ ≤ α₀ → ρ₁ P.j ≤ α₁ → (S.L : ℝ) ^ 2 * α₀ ≤ c → (S.L : ℝ) * α₁ ≤ c →
    HasMargin hG S P.j P.X ((R₁ * S.L ^ m₁ : ℕ) * sp S.L S.k P.j) t P.U →
      PairSpaceRep Q P.j P.X α₀ α₁ α₀ (innerPair (restrictPair S P.X P.Ub P.J)) (restrictSupport S (RetainedSmallField.fineSet S P.X) P.U) (restrictForm S P.X F.A)

theorem ExplicitRepHold.mono {G : GaugeGroup N} {hG : G.LieInput} {L : ℕ} {P₀ : DerivedConstants hG L} {m₁ R₁ : ℕ} {c₅ cdl Crm c c₅' cdl' Crm' c' : ℝ} (h : ExplicitRepHold hG L P₀ m₁ R₁ c₅ cdl Crm c)
    (h₅ : 0 < c₅') (h₅' : c₅' ≤ c₅) (hd : 0 < cdl') (hd' : cdl' ≤ cdl) (hC : Crm ≤ Crm') (hc : 0 < c') (hc' : c' ≤ c) : ExplicitRepHold hG L P₀ m₁ R₁ c₅' cdl' Crm' c' :=
  ⟨h₅, hd, h.2.2.1.trans_le hC, hc, fun S Q k1 k2 k3 k4 k5 k6 _ _ _ _ _ _ hj hN hint hE hd1 hρ₀ _ _ _ ht hρ₁ n1 n2 n3 n4 n5 n6 n7 n8 n9 hm =>
    h.2.2.2.2 S Q k1 k2 k3 k4 k5 k6 hj hN hint hE hd1 hρ₀ ht hρ₁ (n1.trans h₅') (n2.trans hd') n3 n4 ((mul_le_mul_of_nonneg_right hC (add_nonneg ht.le hρ₁.le)).trans n5) n6 n7 (n8.trans hc') (n9.trans hc') hm⟩

/-- **The constants of the gauges on the margin of a label** (`Label.exists_layerGauges_of_margin`), for the reference sequences of the step. -/
def MarginGaugesHold {G : GaugeGroup N} (hG : G.LieInput) (L m₁ R₁ : ℕ) (c₀ Cg : ℝ) : Prop :=
  0 < c₀ ∧ 0 ≤ Cg ∧ ∀ {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (D : DomainSeq C.toScales C.eM C.eM_le_mT 27), C.L = L → m₁ ≤ C.eM →
      C.L * (R₁ * C.L ^ m₁) ≤ C.L ^ C.eM → 1 ≤ C.k → ∀ {j : ℕ}, j ≤ n → j ≤ D.toSeqDom.k → ∀ (A : Finset (Site C.size)) {Ω : ℕ → Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))}
      {U : Config N (SequenceAverages.N0 D.toSeqDom)} {τ r : ℕ → ℝ} {Br : ℝ}, (∀ l ≤ j, Ω l = C.toScales.toTorus (ℓ.Ω l)) → (∀ μ x, U μ x ∈ G.carrier) →
      IsRegularIn hG D.toSeqDom τ j Ω (extSet D.toSeqDom (C.toScales.toTorus A) (24 * ((D.toSeqDom.L : ℝ) ^ D.toSeqDom.mM * sp D.toSeqDom.L D.toSeqDom.k j)) ∩
        WalkFamilies.latSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (ℓ.supportPlus : Set (Site C.size)))) U →
      (∀ l ≤ j, 0 ≤ τ l) → (∀ l ≤ j, (C.L : ℝ) ^ C.eM * τ (l - 1) ≤ c₀) → (∀ l ≤ j, Cg * τ (l - 1) ≤ Br * r l) →
      LayerGauges D.toSeqDom G Br Ω j (C.toScales.toTorus (A ∩ ℓ.support)) r U

/-- **The radius of the class** (`exists_hasClass`). -/
def ClassHolds {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} (L : ℕ) (P₀ : DerivedConstants hG L) (c : ℝ) : Prop :=
  0 < c ∧ ∀ {C : CubeSystem} (Φ : StepFrame C G), C.L = L → Φ.Pd.setting.pair.P.SameNumbers P₀ → Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb → 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM →
      (C.L : ℝ) ^ 2 * Φ.c.ᾱ₀ ≤ c → (C.L : ℝ) * Φ.c.ᾱ₁ ≤ c → ClassNums Φ → Φ.HasClass

/-- **The constants which do not depend on the thresholds**: those of the grid, of the minimisers, and of `thm:small-field-step`, for a group, a blocking factor, a rate, and a block size `L^e`. -/
structure ActionStage (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) (κ : ℝ) (e : ℕ) where
  hG : G.LieInput
  conn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)
  simple : G.IsSimple
  R₀ : SeqDom
  L_eq : L = R₀.L
  L49 : 49 ≤ R₀.L
  -- the derived configurations and the grid
  P₀ : DerivedConstants hG R₀.L
  good : P₀.Good
  one_le_hS : 1 ≤ hS R₀
  gridGood : GridGood G hG G.isClosed_mats conn (hS R₀) one_le_hS P₀
  hL : ℕ
  L_half : R₀.L = 2 * hL + 1
  one_le_hL : 1 ≤ hL
  pairGrid : PairGridGood G hG G.isClosed_mats conn hL one_le_hL P₀
  mB : ℕ
  box : RetainedBoxGaugeTheorem hG R₀.L mB (21 * R₀.L)
  mB_le : mB ≤ e
  box_lt : R₀.L * (21 * R₀.L * R₀.L ^ mB) < R₀.L ^ e
  -- the numbers of the setting
  ν : SettingNumbers
  A : PairSettingNumbers P₀
  A_eq : A.βd = ν.βd ∧ A.layer = ν.layer ∧ A.block = ν.block ∧ A.mc = ν.mc ∧ A.κ₁ = 2 ^ (10 : ℕ) * κ
  ϱ_eq : ν.layer.ϱb = P₀.ϱ
  threshold_le : A.blockThreshold ≤ R₀.L ^ e
  block_le : 2 * (27 + L) * L ^ ν.mc ≤ L ^ e
  βd_le : ν.βd ≤ P₀.βb
  -- the minimiser and the tests
  r : ℝ
  hr : G.IsLogRadius r
  K : MinimiserConstants G r L
  hK : K.IsMinimalOrbit hr hG
  eMc : ℕ
  eMc_le : eMc + 6 ≤ e
  L_mul_le : L * (K.R₂ + 1) * K.M₁ ≤ L ^ eMc
  O : OldTestsConstants
  B : BoundaryChangeConstants
  isOldTests : K.IsOldTestsConstants hr hG eMc O
  isBoundaryChange : K.IsBoundaryChangeConstants hr hG eMc O B
  C₁₂_pos : 0 < O.C₁₂
  fieldClose : ∀ (C : CubeSystem) (H : HistoryTests C G), C.L = L → ∀ heMc : eMc ≤ C.mT, H.cubeTest = K.cubeTestParams hr hG C eMc heMc → B.LocalisedFieldClose O H K.eM₁ K.R₂
  c_bc_le : B.c_bc ≤ r
  cb : ℝ
  Cb : ℝ
  δb : ℝ
  isBoundaryField : K.IsBoundaryFieldConstants hr hG eMc cb Cb δb
  cp : ℝ
  Cp : ℝ
  isLayerPlaq : K.IsLayerPlaqConstants hr hG eMc cp Cp
  cb_le : cb ≤ cp
  cr : ℝ
  cr_pos : 0 < cr
  isReference : K.IsStepReferenceConstant hr hG cr
  cd : ℝ
  cd_pos : 0 < cd
  isBoundaryDefined : K.IsBoundaryDefinedConst eMc cd
  -- the step for small fields
  B₃_eq : 1 ≤ K.B₃
  εBF : ℝ
  εBF_pos : 0 < εBF
  cloc : ℝ
  cloc_pos : 0 < cloc
  cs : ℝ
  cs_pos : 0 < cs
  cs_a₁v : 4 * K.B₃ * cs ≤ K.a₁v
  cs_avg : K.B₃ * cs ≤ regAvgSmallConst G r L
  cs_εBF : cs ≤ εBF
  cs_cloc : K.B₃ * cs ≤ cloc
  cs_cd : cs ≤ cd
  𝔫 : FluctNums
  εmax : ℝ
  εmax_pos : 0 < εmax
  ref : RefNumbers
  Ct_pos : 0 < ref.Ct
  Cs_ge : 1 ≤ ref.Cs
  reference : IsReferenceNumbers hG R₀ P₀ ref
  inv_M_le : ((L ^ e : ℕ) : ℝ)⁻¹ ≤ ref.δ₆
  stepData : StepDataExist hG R₀.L K.a₀v K.a₁v K.B₃ εBF
  rM_eq : 𝔫.rM = avgHoloRadius r L
  ᾱ₀ : ℝ
  ᾱ₁ : ℝ
  ᾱ₀_pos : 0 < ᾱ₀
  ᾱ₁_pos : 0 < ᾱ₁
  E₀ : ℝ
  one_le_E₀ : 1 ≤ E₀
  E' : ℝ
  E'_le : Real.exp (9 / 4 * κ) * E' ≤ E₀
  κ_ge : 10 * PolymerGrid.kappa2 ≤ κ
  κ_40 : 40 ≤ κ
  κ_L : kappaL ≤ κ
  pots : ∀ k n, LAFamily 𝔫 εmax hG R₀ P₀ ν κ ᾱ₀ K.a₀v K.a₁v K.B₃ εBF cloc k n e ref ᾱ₀ ᾱ₁ (2 * E₀)
  steps : ∀ k n, (pots k n).IsStepFamily A.Br E'
  ops : StepOpsExist hG R₀ 𝔫 e cloc
  cGam_le : 𝔫.F.cGam ≤ polymerConst hG conn hr R₀ ((by norm_num : 28 ≤ 49).trans L49) P₀ good one_le_hS gridGood
  γ_le : 𝔫.γ ≤ polymerGamma hG conn hr R₀ ((by norm_num : 28 ≤ 49).trans L49) P₀ good one_le_hS gridGood
  -- the radii of the spaces of pairs
  ᾱ_le_beta : ᾱ₀ ≤ betaRadius hG conn simple R₀ P₀ good ∧ ᾱ₁ ≤ betaRadius hG conn simple R₀ P₀ good
  ᾱ_le_collected : ᾱ₀ ≤ collectedRadius hG conn simple R₀ P₀ good ∧ ᾱ₁ ≤ collectedRadius hG conn simple R₀ P₀ good
  pair_le₀ : (L : ℝ) ^ 2 * ᾱ₀ ≤ pairRadius hG conn R₀ P₀ good L_half one_le_hL pairGrid
  pair_le₁ : (L : ℝ) * ᾱ₁ ≤ pairRadius hG conn R₀ P₀ good L_half one_le_hL pairGrid
  F : WalkNums
  croot : ℝ
  Kroot : ℝ
  roots : RootsHold hG R₀.L croot Kroot
  crep₅ : ℝ
  crepdl : ℝ
  Crep : ℝ
  crep : ℝ
  reps : RepHold hG R₀.L P₀ mB (21 * R₀.L) crep₅ crepdl Crep crep
  explicitReps : ExplicitRepHold hG R₀.L P₀ mB (21 * R₀.L) crep₅ crepdl Crep crep
  cgau : ℝ
  Cgau : ℝ
  margin : MarginGaugesHold hG R₀.L mB (21 * R₀.L) cgau Cgau
  ccls : ℝ
  hasClass : ClassHolds R₀.L P₀ ccls
  ᾱ_class : (L : ℝ) ^ 2 * ᾱ₀ ≤ min ccls crep ∧ (L : ℝ) * ᾱ₁ ≤ min ccls crep
  κ_rate : 2 * (2 ^ 9 * (6 * Real.log 2 + 1)) + 1 ≤ 17 / 20 * κ
  mw_block : (24 + 2 * ν.RW) * L ^ ν.mw * L ≤ L ^ e
  second : ∀ (S : SeqDom) (n : ℕ), S.L = L → S.mM = e → n < S.k → 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R → S.Ω (n + 2) = ∅ →
    ∀ (hmw' : 𝔫.mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) 𝔫.mw) (ΩD : Set (Tor (ellT S.L S.mT))), S.IsWide ΩD →
      (∀ hM hR, GridDirichlet (walkSeq S n 𝔫.mw hmw' hC) hM hR ΩD) → ∀ (W : Set (Site (SequenceAverages.N0 S))), IsWalkSupport S n 𝔫.mw F.RW ΩD W →
      ∀ (U : Config N (SequenceAverages.N0 S)), (∀ μ x, U μ x ∈ G.carrier) → (∀ μ, ∀ x ∉ SequenceOperators.bondsOf W μ, U μ x = 1) → RetainedBaseFieldBounds (S := S) hG W U cloc → CriticalField S hG U →
        retainedSecondProjectedGreen (S := walkSeq S n 𝔫.mw hmw' hC) hG ΩD U (current (PairConcrete.aC (walkSeq S n 𝔫.mw hmw' hC)) hG U)
          (current (PairConcrete.aC (walkSeq S n 𝔫.mw hmw' hC)) hG U) = 0
  pair_exp : Real.exp (20 * L * (L ^ e : ℕ) * A.Br * ᾱ₀) - 1 ≤ r
  agree : ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → S.mM = e → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → Q.mc = ν.mc →
      ∀ R' hR' Ω' h0 h1 h2 h3 h4 {j : ℕ}, j ≤ S.k → PairsAgreeAt Q R' hR' Ω' h0 h1 h2 h3 h4 j ᾱ₀ ᾱ₁
  -- the walks and the new `𝐑`-terms
  r₀R : ℝ
  γR : ℝ
  c₅ : ℝ
  cdl : ℝ
  Crm : ℝ
  newR : FluctStepRead.IsNewRConstants hG G.isClosed_mats R₀ P₀ good mB (21 * R₀.L) r₀R γR c₅ cdl Crm
  γR_le : 𝔫.γ ≤ γR
  -- the walks of the potentials
  h28 : 28 ≤ R₀.L
  rM_pos : 0 < 𝔫.rM
  γF_pos : 0 < 𝔫.γ
  RW_ge : 30 ≤ F.RW
  RW_le : F.RW ≤ 𝔫.F.RW
  RX_ge : 32 * R₀.L ≤ F.RX
  RW_ne : F.RW ≠ F.RX
  F_e : F.e = F.m' + 2
  F_β : A.βd = F.β
  /-- The exponent of the pairs. -/
  βd_eq : A.βd = 1 / 2
  ccube_le : F.ccube ≤ 1 / 256
  cGam_F : 𝔫.F.cGam' ≤ F.cE
  mw_ge : 3 ≤ 𝔫.mw
  RWM : (20 + 2 * F.RW) * L * L ^ 𝔫.mw ≤ L ^ e
  omega : (L : ℝ) ^ 12 * Real.exp (-(27 / 2 * (F.δ / 4 / 2) * (L ^ e : ℕ))) ≤ 1 / 2
  walk_low : (StepGrid.exists_walksCorr hG G.isClosed_mats conn R₀ h28 P₀ 𝔫.rM F.β F.β_pos F.β_lt F.RW F.hRW).choose ≤ F.m'
  walk_mw : (StepGrid.exists_walksCorr hG G.isClosed_mats conn R₀ h28 P₀ 𝔫.rM F.β F.β_pos F.β_lt F.RW F.hRW).choose_spec.choose ≤ 𝔫.mw
  walk_c : F.ccube ≤ (StepGrid.exists_walksCorr hG G.isClosed_mats conn R₀ h28 P₀ 𝔫.rM F.β F.β_pos F.β_lt F.RW F.hRW).choose_spec.choose_spec.choose
  sizes : ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → S.mM = e → n < S.k → 27 ≤ S.R → 10 * S.L ^ S.mM < S.L ^ S.mT → 32 * gridSide S (S.L ^ S.mM) n ≤ ellT S.L S.mT →
    ∀ (hmw' : 𝔫.mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) 𝔫.mw), StepSizes S n 𝔫.mw hmw' hC (F.δ / 4) 0 1 1 1
  Bv : ℝ
  κp : ℝ
  c₁₂ : ℝ
  C₁₉ : ℝ
  a₃ : ℝ
  a₅ : ℝ
  C₁₇ : ℝ
  C₁₉_pos : 0 < C₁₉
  objs : StepObjsAt hG R₀ P₀ 𝔫.rM F 𝔫.mw e 𝔫.γ Bv κp c₁₂ C₁₉ a₃ a₅ cloc C₁₇
  source_c : F.ccube ≤ (WalkFamilies.FluctStep.exists_stepSource G hG G.isClosed_mats R₀ h28 𝔫.rM rM_pos).choose
  κ_created : 5 * (kappaC + 7) ≤ κ
  κp_ge : 2 ^ 10 * κ ≤ κp
  cA_pos : 0 < 𝔫.cA
  C₁₀_pos : 0 < 𝔫.C₁₀
  C₁₈_pos : 0 < 𝔫.C₁₈
  c₁₂_pos : 0 < c₁₂
  gam_pos : 0 < gamF 𝔫.CA L ((L : ℝ) ^ e) 𝔫.F.cGam' 𝔫.γ 𝔫.csp
  space_sum : A.Br * ᾱ₀ + ᾱ₁ ≤ gamF 𝔫.CA L ((L : ℝ) ^ e) 𝔫.F.cGam' 𝔫.γ 𝔫.csp
  space_five : 5 * 𝔫.C₁₈ * (L : ℝ) ^ e * ᾱ₀ ≤ ᾱ₁
  rep_le₀ : (L : ℝ) ^ 3 * ᾱ₀ ≤ (rep_dev_lieC G hG G.isClosed_mats R₀ P₀ good).choose
  rep_le₁ : (L : ℝ) ^ 2 * ᾱ₁ ≤ (rep_dev_lieC G hG G.isClosed_mats R₀ P₀ good).choose

/-- **The constants which depend on the thresholds**, chosen before `γ`. -/
structure ThresholdStage {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ} {κ : ℝ} {e : ℕ} (S : ActionStage G L κ e) (D : ThresholdData) (κ₀ b : ℝ) where
  (E₀c cθ ch fR f cρ CJ Cα r₀ r₁ cD K₁ K₂ B₀ cmv Kα Kτ τ a₈ mv Kε bP cr : ℝ)
  (Da Rm : ℕ)
  E₀c_pos : 0 < E₀c
  cθ_pos : 0 < cθ
  ch_pos : 0 < ch
  f_pos : 0 < f
  cρ_pos : 0 < cρ
  r₀_pos : 0 < r₀
  r₁_pos : 0 < r₁
  cD_pos : 0 < cD
  one_le_CJ : 1 ≤ CJ
  -- the radii of the constructions
  valid_const : (⟨1 / 2, 1 / 8, CJ, 1, cD, fun _ => r₀, fun _ => r₁, 0, 1⟩ : StepRadii).IsValid N L
  ᾱ₀_le : S.ᾱ₀ ≤ r₀ / (4 * CJ)
  ᾱ₁_le : S.ᾱ₁ ≤ r₁ / 4
  ᾱ_min : min S.ᾱ₀ S.ᾱ₁ ≤ cD * r₀
  κ₀_gt : 8 < κ₀
  third₀ : 4 * (τ / f) ≤ r₀
  third₁ : 4 * (τ / f) ≤ r₁
  fR_pos : 0 < fR
  f_fR : 4 ≤ f * fR
  one_le_f : 1 ≤ f
  one_le_Cα : 1 ≤ Cα
  radii_step : (13 + 3 * (1024 * N)) * CJ * Cα * cρ ≤ 1 / 2 * (1 / 8) / 4
  Cα_le : D.Cα₀ ≤ Cα * D.Cα₁
  f_Crm : 8 * (S.Crm * D.Cα₁) ≤ f * fR * D.Cα₀
  fR_small : fR * τ ≤ min S.ᾱ₀ S.ᾱ₁
  Kτ_eq : Kτ = S.Kroot
  root_le : Kα * τ ≤ S.croot
  rep_le : 20 * (L : ℝ) ^ 4 * (L : ℝ) ^ e * (Kτ * (Kα * τ)) ≤ S.crep₅ ∧ (L : ℝ) ^ e * (Kτ * (Kα * τ) + Kτ * (Kα * τ)) ≤ S.crepdl ∧ Real.sqrt N * (Kτ * (Kα * τ)) ≤ 1 / 512 ∧
    Kτ * (Kα * τ) ≤ 1 / 512 ∧ S.Crep * (Kτ * (Kα * τ) + Kτ * (Kα * τ)) ≤ S.ᾱ₀ ∧ Kτ * (Kα * τ) ≤ min S.ᾱ₀ S.ᾱ₁ ∧ (L : ℝ) ^ e * (Kτ * (Kα * τ)) ≤ S.cgau
  explicitRep_le : (L : ℝ) ^ e * (Kτ * (Kα * τ) + τ) ≤ S.crepdl ∧ S.Crep * (Kτ * (Kα * τ) + τ) ≤ S.ᾱ₀
  -- the bound `crρ₀` of the currents of the gauge fields of the pairs, that of their plaquettes `crρ₀/(32K_τ)`, and that of the critical fields against it
  cr_pos : 0 < cr
  cr_CJ : 16 * CJ * cr ≤ 1
  cr_gau : S.Cgau * cr ≤ 1 / 2
  cr_Cα : Cα * cr ≤ 1
  cr_le : cr ≤ Kτ * Kα
  cr_k₁ : cr ≤ max 1 (Kτ * Kα * (D.A₀ / D.Cα₀))
  Kε_ge : 16 * (Kτ * Kα) * f * (32 * Kτ) ≤ cr * Kε
  /-- The same with room for the backgrounds in the layers. -/
  Kε_layers : 16 * (Kτ * Kα) * f * (32 * Kτ) * (128 * (L : ℝ) ^ 2) ≤ cr * Kε
  cmv_pos : 0 < cmv
  cρ_le : cρ ≤ 1
  -- the constants of the density
  E₀c_ge : 2 ^ 11 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * ((L : ℝ) * max 1 (max (L * (L ^ e : ℕ) * (2 * D.r / Real.exp 1) ^ D.r)
    (max (r₀ * f / (1 / 2 * D.Cα₀)) (max (r₁ * f / (1 / 2 * D.Cα₁)) (cD * r₀ * f / (cρ * D.Cα₀)))))) ^ 4 ≤ E₀c
  B₀_ge : bP + 2 ^ 9 * ((L : ℝ) ^ e) ^ 4 * (S.E₀ + 1 / 2) + 1 / 2 + 1 / 2 ≤ B₀
  Kα_pos : 0 < Kα
  Kα_ge : 4 * (L : ℝ) ^ 2 * S.K.B₃ + 8 * (S.Cp * S.O.C₁₂) ≤ Kα
  -- the bound of the thresholds and of the radii
  τ_pos : 0 < τ
  τ_le_c₈ : 2 * τ ≤ S.O.c₈
  τ_small : τ ≤ 1 / 64
  τ_εmax : (8 / 3 + 2 * K₂) * τ ≤ S.εmax
  τ_data : 5 / 2 * (L : ℝ) ^ 2 * τ ≤ min (min (min S.K.a₁v S.cb) (min S.cr S.cd)) S.cs
  τ_dev : S.O.C₁₂ * τ ≤ min S.cb (min (a₈ / 8) S.r)
  τ_mean : 5 / 2 * τ ≤ meanTransportConst G S.r L
  τ_cbc : τ ≤ S.B.c_bc
  a₈_le : (2 + 4 * (L : ℝ) ^ 3 * unitConst S.r L) * a₈ ≤ unitFixedRadius S.r L
  -- the quotient of the two thresholds
  A₁_le : D.A₁ ≤ min S.O.c₈ (Real.pi / 2 * S.O.C₁₂) * D.A₀
  K₁_nonneg : 0 ≤ K₁
  K₁_le : K₁ ≤ 1
  K₂_ge : 1 + Real.pi / 2 * S.O.C₁₂ * (D.A₀ / D.A₁) ≤ K₂
  B₀_pos : 0 < B₀
  Rm_ge : 50 ≤ Rm
  Rm_tail : 12 * S.O.C₁₂ * Real.exp (-(S.O.δ₂ * Rm) / 4) ≤ D.A₁ / D.A₀
  Rm_field : S.B.C₁₃ * S.B.C₁₃ * Real.exp (-(S.O.δ₂ * Rm)) ≤ D.A₁ / D.A₀
  Rm_const : S.O.C₁₂ * Real.exp (-(S.O.δ₂ * Rm) / 4) ≤ D.A₁ / D.A₀
  -- the moves of the fields at small fluctuations
  mv_ge : 7 / 6 * (1 + 2 * (L : ℝ) ^ 3 * unitConst S.r L) * ((8 / 3 + 2 * K₂) * τ) ≤ mv
  coord : (2 + 4 * (L : ℝ) ^ 3 * unitConst S.r L) * ((8 / 3 + 2 * K₂) * τ) ≤ unitFixedRadius S.r L
  mv_le : mv ≤ 1 / 16
  mv_lt : mv < (HistoryTests.BoundaryChangeStep.exists_fluctRemainder_add_eq (L := L) S.hr S.hG).choose
  mv_data : 2 * ((L : ℝ) ^ 2 * (S.K.B₃ * S.cs)) + 4 * mv ≤ (HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := L) S.hG S.hr).choose
  mv_min : (HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := L) S.hG S.hr).choose_spec.choose * (2 * ((L : ℝ) ^ 2 * (S.K.B₃ * S.cs)) + 4 * mv) ≤
    min (min S.K.a₁v (1 / 48 / Real.sqrt N)) (min (S.K.a₀v / (14 * N)) (min S.cb S.cd))
  mv_const : 0 ≤ (HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := L) S.hG S.hr).choose_spec.choose
  mv_mean : Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * (S.K.B₃ * S.cs) + 8 * mv)) ≤ GaugeGroup.meanRadiusOf S.r

namespace ActionStage

theorem L_pos {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ} {κ : ℝ} {e : ℕ} (S : ActionStage G L κ e) : 0 < L := by
  have h := S.L49
  rw [S.L_eq]; omega

end ActionStage

namespace ThresholdStage

section Created

variable {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ} {κ : ℝ} {e : ℕ} {S : ActionStage G L κ e} {D : ThresholdData} {κ₀ b : ℝ} (T : ThresholdStage S D κ₀ b)

/-- The constant `C_D` of the depths of the collection. -/
def KD : ℝ := (L : ℝ) * max 1 (max (L * (L ^ e : ℕ) * (2 * D.r / Real.exp 1) ^ D.r)
    (max (T.r₀ * T.f / (1 / 2 * D.Cα₀)) (max (T.r₁ * T.f / (1 / 2 * D.Cα₁)) (T.cD * T.r₀ * T.f / (T.cρ * D.Cα₀)))))

theorem one_le_KD : 1 ≤ T.KD :=
  one_le_mul_of_one_le_of_one_le (by exact_mod_cast S.L_pos) (le_max_left _ _)

/-- **The constants of the new `𝐑`-terms.** -/
def created : CreatedStage where
  F := S.F
  L := L
  mM := e
  q := S.𝔫.q
  κ := κ
  κp := S.κp
  κ₀ := κ₀
  E₀ := 2 * S.E₀
  cA := S.𝔫.cA
  CA := S.𝔫.CA
  C₁₀ := S.𝔫.C₁₀
  csp := S.𝔫.csp
  cG := S.𝔫.F.cGam'
  γF := S.𝔫.γ
  C₁₈ := S.𝔫.C₁₈
  α₀ := S.ᾱ₀
  α₁ := S.ᾱ₁
  fR := T.fR
  f := T.f
  c := T.cρ
  Br := S.A.Br
  C₁₉ := S.C₁₉
  c₁₂ := S.c₁₂
  CB := (WalkFamilies.FluctStep.exists_stepSource G S.hG G.isClosed_mats S.R₀ S.h28 S.𝔫.rM S.rM_pos).choose_spec.choose
  CΛ := 2 ^ 31 * Real.sqrt N * (L : ℝ) ^ 3 * T.CJ
  a := 2 + Real.log (2 * T.KD ^ 2)
  b := 1
  r₀ := S.r₀R
  rs := (WalkFamilies.FluctStep.exists_stepSource G S.hG G.isClosed_mats S.R₀ S.h28 S.𝔫.rM S.rM_pos).choose_spec.choose_spec.choose
  one_le_L := S.L_pos
  κ_ge := by have h := S.κ_created; linarith only [h]
  κp_ge := S.κp_ge
  κ₀_pos := by have h := T.κ₀_gt; linarith only [h]
  one_le_E₀ := by have h := S.one_le_E₀; linarith only [h]
  cA_pos := S.cA_pos
  C₁₀_pos := S.C₁₀_pos
  gam_pos := S.gam_pos
  C₁₈_pos := S.C₁₈_pos
  α₀_pos := S.ᾱ₀_pos
  α₁_pos := S.ᾱ₁_pos
  fR_pos := T.fR_pos
  f_pos := T.f_pos
  c_pos := T.cρ_pos
  one_le_Br := S.A.one_le_Br
  C₁₉_pos := S.C₁₉_pos
  c₁₂_pos := S.c₁₂_pos
  CB_pos := (WalkFamilies.FluctStep.exists_stepSource G S.hG G.isClosed_mats S.R₀ S.h28 S.𝔫.rM S.rM_pos).choose_spec.choose_spec.choose_spec.2.1
  CΛ_nonneg := mul_nonneg (by positivity) (zero_le_one.trans T.one_le_CJ)
  one_le_a := by
    have h1 : 0 ≤ Real.log (2 * T.KD ^ 2) := Real.log_nonneg (by have h := one_le_pow₀ T.one_le_KD (n := 2); linarith only [h])
    linarith only [h1]
  b_nonneg := zero_le_one
  r₀_pos := S.newR.1.pos
  rs_pos := (WalkFamilies.FluctStep.exists_stepSource G S.hG G.isClosed_mats S.R₀ S.h28 S.𝔫.rM S.rM_pos).choose_spec.choose_spec.choose_spec.2.2.1

end Created

end ThresholdStage

/-- The statement of `exists_stepWalkField_linear`. -/
def WalkFieldHolds {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {R₀ : SeqDom} (P₀ : DerivedConstants hG R₀.L) (rM aV0 aV1 B₃ εBF : ℝ) (md R₂ Nw : ℕ) (Cb : ℝ) : Prop :=
  ∀ {F : WalkNums} {γ κp c₁₂ C₁₉ a₃ a₅ : ℝ}, 0 < c₁₂ → 0 < a₃ → 0 < a₅ → 0 ≤ γ → 1 < κp →
    ∀ {ε : ℝ}, 0 < ε → ∃ εf₀ : ℝ, 0 < εf₀ ∧ ∀ εf ≤ εf₀,
    ∀ {ν : SettingNumbers} {κ mm cloc : ℝ} {k n mM : ℕ} (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)
      {hj : n < 𝒢.S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {B αb C₁₇ : ℝ}
      (O : StepObjs hG rM F hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {RW : ℕ},
      IsWalkSupport 𝒢.S n mw RW 𝒢.ΩD 𝒢.W → md ≤ mw → Nw ≤ 𝒢.S.L ^ mw → (∀ hm : md ≤ 𝒢.S.mM, R₂ ≤ (reblockOf 𝒢.S md hm).R) →
      𝒢.S.mM + n ≤ (walkSeq 𝒢.S n mw hmw' hC).mT + (walkSeq 𝒢.S n mw hmw' hC).k → (∀ l, 4 * hS 𝒢.S + 4 ≤ nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k l) →
      ∀ g : ℝ, 0 < g → ∃ ℋ, StepWalkField O g {A | 𝒢.IsRealField g εf A} (Cb * εf) ε ℋ

/-- **The numbers of a region which do not depend on the thresholds.** -/
structure RegionAction {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ} {κ : ℝ} {e : ℕ} (S : ActionStage G L κ e) where
  (c₀ C₀ Cb c5' B2' cw Cw : ℝ)
  (mP mW md R₂ Nw : ℕ)
  actGood : S.𝔫.F.IsGood L S.A.βd (jacFactorConst.{0, 0} S.hG S.R₀ ((by norm_num : 28 ≤ 49).trans S.L49))
  κM : 2 ^ 17 * (4 * κ + 1) ≤ S.𝔫.F.δI * (L : ℝ) ^ e
  block_act : (24 + 2 * S.𝔫.F.RW) * L ^ S.𝔫.mw * L ≤ L ^ e
  exp_adm : 6 * L * (21 * L) * L ^ admExp S.hG S.R₀ ((by norm_num : 28 ≤ 49).trans S.L49) ≤ L ^ S.𝔫.mw
  exp_parts : 6 * L * (21 * L) * L ^ mP ≤ L ^ S.𝔫.mw
  exp_weight : 6 * L * (21 * L) * L ^ mW ≤ L ^ S.𝔫.mw
  moves : MoveConst G (hS S.R₀) c₀ C₀
  c₀_le : c₀ ≤ 1 / 2
  c₀_log : 2 * c₀ ≤ S.r
  cloc_move : (L : ℝ) ^ 2 * S.cloc ≤ c₀
  cloc_le : Real.sqrt N * ((L : ℝ) ^ 2 * S.cloc) ≤ 1 / 512
  weight : WeightSumHolds S.hr S.hG S.K S.eMc c5' B2' mW cw Cw
  weight_low : WeightLowerHolds S.hr S.hG S.K S.eMc c5' B2' mW cw Cw
  gap : ∃ (Mc : ℕ) (M₁ a₉ : ℝ), WalkFamilies.IsGammaGap S.hG S.R₀ S.𝔫.rM (WalkFamilies.gammaGap S.hG S.R₀ S.𝔫.rM) Mc M₁ a₉ ∧ Mc ≤ L ^ S.𝔫.mw ∧ M₁ ≤ (L : ℝ) ^ e ∧ (L : ℝ) ^ e * S.cloc ≤ a₉
  c5'_pos : 0 < c5'
  B2'_nonneg : 0 ≤ B2'
  cw_pos : 0 < cw
  Cw_pos : 0 < Cw
  a₃_pos : 0 < S.a₃
  a₅_pos : 0 < S.a₅
  walk : WalkFieldHolds S.P₀ S.𝔫.rM S.K.a₀v S.K.a₁v S.K.B₃ S.εBF md R₂ Nw Cb
  Cb_pos : 0 < Cb
  md_le : md ≤ S.𝔫.mw
  Nw_le : Nw ≤ L ^ S.𝔫.mw
  R₂_le : R₂ ≤ 27 * L ^ (e - md)
  -- the conditions under which the numbers of the thresholds exist
  actConst : ActConst S.𝔫.F N (Module.finrank ℝ (HS S.hG)) S.𝔫.cA S.𝔫.CA S.𝔫.Cr
  cly_pos : 0 < S.𝔫.cly
  act_exp : S.𝔫.CA * Real.exp (32 * (4 * κ + 1)) * Real.exp (-S.𝔫.cA * (L : ℝ) ^ e) ≤ S.𝔫.cA * (((L : ℝ) ^ e) ^ (4 : ℕ))⁻¹
  stepParts : ∀ D : ThresholdData, 1 / 2 < D.p₀ → D.p₀ + 2 < D.q₀ → D.q₁ = D.q₀ → ∀ {K₂ κ₀ KD f cρ βw B₀ ct τ cζ : ℝ}, 0 < K₂ → 5 < κ₀ → 0 < f → 0 < cρ → 0 ≤ βw → 0 ≤ B₀ → 0 < ct → 0 < τ → 0 ≤ cζ →
    ∃ c₂ γ₅ : ℝ, 0 < c₂ ∧ 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → StepPartsHold G S.R₀ S.𝔫.rM mP D S.F e S.𝔫.mw S.𝔫.γ S.κp S.c₁₂ S.C₁₉ K₂ κ₀ KD f cρ βw B₀ ct τ cζ c₂ γ hγ
  uncut : ∃ Cu cu : ℝ, ∀ D : ThresholdData, 1 / 2 < D.p₀ → D.q₁ = D.q₀ → ∀ {K₂ Cr cR β : ℝ}, 0 < K₂ → 0 ≤ Cr → 0 < cR → 0 < β →
    ∃ ch₀ c₂ : ℝ, 0 < ch₀ ∧ 0 < c₂ ∧ ∀ {ch : ℝ}, 0 < ch → ch ≤ ch₀ → ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ →
      UncutTermsHold.{0, 0} S.hG S.K S.eMc Cu cu D S.𝔫.F e S.𝔫.mw S.𝔫.γ S.𝔫.CD κ K₂ Cr cR β ch c₂ γ hγ
  reads : ∃ c₃ : ℝ, 0 < c₃ ∧ StepReadHolds S.P₀ e S.ᾱ₀ S.ᾱ₁ c₃
  room₀ : S.ᾱ₀ ≤ 1 / (64 * (13 + 3 * (1024 * N))) * (1 / (1024 * Real.sqrt N * (L : ℝ) ^ 2))
  room₁ : S.ᾱ₁ ≤ 1 / (1024 * Real.sqrt N * (L : ℝ) ^ 2) / 4
  cs_data : 2 * ((L : ℝ) ^ 2 * (S.K.B₃ * S.cs)) ≤ (HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := L) S.hG S.hr).choose / 2
  cs_min : (HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := L) S.hG S.hr).choose_spec.choose * (2 * ((L : ℝ) ^ 2 * (S.K.B₃ * S.cs))) ≤
    min (min S.K.a₁v (1 / 48 / Real.sqrt N)) (min (S.K.a₀v / (14 * N)) (min S.cb S.cd)) / 2
  cs_mean : Real.sqrt N * (6 * (((L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * (S.K.B₃ * S.cs))) ≤ GaugeGroup.meanRadiusOf S.r / 2

theorem RegionAction.one_lt_κp {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ} {κ : ℝ} {e : ℕ} (S : ActionStage G L κ e) : 1 < S.κp := by
  have h1 := S.κp_ge
  have h2 := S.κ_40
  linarith only [h1, h2]

/-- The threshold below which the field of the fluctuation represents the minimal configurations. -/
def RegionAction.thr {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ} {κ : ℝ} {e : ℕ} {S : ActionStage G L κ e} (Z : RegionAction S) : ℝ :=
  (Z.walk (F := S.F) (C₁₉ := S.C₁₉) S.c₁₂_pos Z.a₃_pos Z.a₅_pos S.γF_pos.le (RegionAction.one_lt_κp S) one_pos).choose

/-- **The numbers of a region which depend on the thresholds**, chosen before `γ`. -/
structure RegionStage {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ} {κ : ℝ} {e : ℕ} {S : ActionStage G L κ e} {D : ThresholdData} {κ₀ b : ℝ} (T : ThresholdStage S D κ₀ b)
    (Z : RegionAction S) where
  (cA CA Cr cR Crr Kj c₂ β τ η ε' ct c₃ k₁ k₃ a : ℝ)
  cR_nonneg : 0 ≤ cR
  cR_le : cR ≤ S.𝔫.F.δI / 256
  Crr_ge : Real.exp (S.𝔫.F.δI / 16) ≤ Crr
  Kj_ge : 8 * ((L : ℝ) ^ (e + 1)) ^ 4 * (jacConst.{0, 0} * Module.finrank ℝ (GaugeGroup.LieSpace S.hG)) ≤ Kj
  bP_nonneg : 0 ≤ Real.exp (2 * κ) * stepE₀ S.𝔫.F (Module.finrank ℝ (JacReal.VR S.hG)) L e κ + 6 * β
  bP_le : Real.exp (2 * κ) * stepE₀ S.𝔫.F (Module.finrank ℝ (JacReal.VR S.hG)) L e κ + 6 * β ≤ T.bP
  τ_nonneg : 0 ≤ τ
  ct_pos : 0 < ct
  ct_le : 2 * ct ≤ T.cρ / T.f
  ct_half : ct * T.τ ≤ 1 / 2
  Da_le : T.Da ≤ 100
  reads : StepReadHolds S.P₀ e S.ᾱ₀ S.ᾱ₁ c₃
  -- the bound `a` of the radii of the arguments
  a_pos : 0 < a
  k₁_pos : 0 < k₁
  k₁_ge : max 1 (T.Kτ * T.Kα * (D.A₀ / D.Cα₀)) ≤ k₁
  k₃_ge : k₁ + 1 ≤ k₃
  a_c₃ : a ≤ c₃
  a_lt : a < 1 / 1024
  a_move : (L : ℝ) ^ 2 * a ≤ Z.c₀
  a_cw : a ≤ Z.cw
  a_reg : ((2 * S.𝔫.F.RW + 20) * L * (L : ℝ) ^ S.𝔫.mw + 2 * (L : ℝ) ^ Z.mW) * ((L : ℝ) ^ 3 * a) ≤ Z.c5'
  a_der : 2 * (L : ℝ) ^ 2 * Z.B2' * ((2 * S.𝔫.F.RW + 20) * L * (L : ℝ) ^ S.𝔫.mw + 2 * (L : ℝ) ^ Z.mW) * ((L : ℝ) ^ 3 * a) ≤ S.𝔫.F.cGam' / 2
  a_γ : 64 * (L : ℝ) ^ 6 * a ≤ S.𝔫.γ
  a_N : a ≤ 1 / (48 * Real.sqrt N)
  a_curr : Z.Cw * a < min (1 / (48 * Real.sqrt N)) (min (S.𝔫.F.cGam' / (8 * (L : ℝ) ^ 4)) (S.𝔫.γ / (64 * (L : ℝ) ^ 6 * (1 + 2560 * N))))
  a_gap : S.𝔫.F.gapFactor N S.R₀ S.𝔫.CD * CoreTerm.stayCost Z.Cw a (min (1 / (48 * Real.sqrt N)) (min (S.𝔫.F.cGam' / (8 * (L : ℝ) ^ 4)) (S.𝔫.γ / (64 * (L : ℝ) ^ 6 * (1 + 2560 * N))))) ≤ 1 / 4 * WalkFamilies.gammaGap S.hG S.R₀ S.𝔫.rM
  cut : S.𝔫.F.gapFactor N S.R₀ S.𝔫.CD * (S.𝔫.F.gapDiam S.R₀.L S.𝔫.mw * (Crr * Real.exp (-(cR * T.Rm)))) ≤ 1 / 4 * WalkFamilies.gammaGap S.hG S.R₀ S.𝔫.rM
  -- the bounds of the numbers `P(X)`, for small `γ`
  parts : ∃ γ₅ : ℝ, 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L → ∀ {n : ℕ}, n < C.k →
    ∀ {E A t₀ n' γ₀ θ δ y εf Rr : ℝ}, E = s.ϑ n / s.g n → A = s.α₀ (n + 1) + s.α₁ (n + 1) → t₀ = k₁ * A → n' = 2 * A + A → γ₀ = k₃ * A + A → θ = s.turnRadius C.k (2 * T.cθ) (n + 1) →
      δ = 2 * s.bdFieldRadius C.k T.ch (n + 1) → y = (1 + θ) * (T.K₂ * E + 5 * ((s.g n)⁻¹ * δ)) → εf = (8 / 3 + 2 * T.K₂) * s.ϑ n → Rr = E ^ 2 + CA * ((L : ℝ) ^ e) ^ (4 : ℕ) →
      PartsNums S.𝔫 N (Module.finrank ℝ (HS S.hG)) L e cA CA Cr κ (2 * S.E₀) T.K₁ T.K₂ cR Crr jacConst.{0, 0} Kj
        ((2 * S.𝔫.F.RW + 20) * L * (L : ℝ) ^ S.𝔫.mw + 2 * (L : ℝ) ^ admExp S.hG S.R₀ ((by norm_num : 28 ≤ 49).trans S.L49)) (admRad S.hG S.R₀ ((by norm_num : 28 ≤ 49).trans S.L49))
        (admDer S.hG S.R₀ ((by norm_num : 28 ≤ 49).trans S.L49)) c₂ β τ η ε' (s.g n) (s.ϑ n) E t₀ n' γ₀ θ δ y εf Rr (C.R (n + 1))
  stepParts : ∃ γ₅ : ℝ, 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → StepPartsHold G S.R₀ S.𝔫.rM Z.mP D S.F e S.𝔫.mw S.𝔫.γ S.κp S.c₁₂ S.C₁₉ T.K₂ κ₀ T.KD T.f T.cρ b T.B₀ ct τ stepZeta_bounds.choose c₂ γ hγ
  uncut : ∃ Cu cu γ₅ : ℝ, 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → UncutTermsHold.{0, 0} S.hG S.K S.eMc Cu cu D S.𝔫.F e S.𝔫.mw S.𝔫.γ S.𝔫.CD κ T.K₂ Crr cR β T.ch c₂ γ hγ

end CoreLean.WilsonLoop

end
