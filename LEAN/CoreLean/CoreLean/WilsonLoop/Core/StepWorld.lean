module

public import CoreLean.WilsonLoop.Core.BackgroundLayers
public import CoreLean.StepBeta
public import CoreLean.StepGain
public import CoreLean.SmallFieldStep
public import CoreLean.WilsonLoop.Core.BoundaryFieldBound
public import CoreLean.WilsonLoop.Core.PairGridGood
public import CoreLean.WilsonLoop.Core.RegularTermsLink
public import CoreLean.WilsonLoop.Core.NewRFamily
public import CoreLean.WilsonLoop.Core.RegularRealPart
public import CoreLean.WilsonLoop.Core.StepFamilies
public import CoreLean.WilsonLoop.Core.StepInnerPolymers
public import CoreLean.WilsonLoop.Core.StepRegionSupport
public import CoreLean.WilsonLoop.Core.StepRegionTerm
public import CoreLean.WilsonLoop.Core.StepClass
public import CoreLean.WilsonLoop.Core.StepPairNums
public import CoreLean.WilsonLoop.Core.StepRNumbers
public import CoreLean.WilsonLoop.Core.CollectedStep
public import CoreLean.WilsonLoop.Core.SmallMinConst

@[expose] public section

/-!
# The objects common to all the steps, and the step on the torus

Core (`BALABAN_CORE.tex`), `thm:step-density` and its proof. The new families `𝐄^{(n+1)}`, `𝐄^{(n+1)}_c`, `𝐑^{(n+1)}` of a step are formed on the torus and do not depend on the label, and the numbers `P(X)`
of every region are compared with them. Both refer to one system of numbers and of potentials.

* `StepWorld`: the numbers and the potentials of `prop:localised-action`, the same for all the steps of a frame.
* `TorusStep`: the step of the order `n` on the torus at the trivial background: the step `X₀` with the couplings of `𝐄^{(j)}`, and the step `X₁` with those of `𝐄^{(j)} + 𝐄_c^{(j)}`.
* `TorusStep.E`, `TorusStep.Eg`, `TorusStep.Ec`, `TorusStep.Rn`: **the new families**: the real parts of the terms of the fluctuation integral and of the gain, the sum of the gain and of the collected
  `𝐑`-terms, and the new `𝐑`-terms.
* `newRf`: the families of `𝐑`-terms with that of the new scale.
-/

open Set Finset Filter
open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages RetainedGauge RetainedUnit
  RetainedVariational RetainedSmallField GaugeGroup GaugeGroup.LieSpace WalkFamilies Cubes CubeGrid DomainSeq PairConcrete
open WalkFamilies.ActStep GridMaps

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-- A bound with a larger constant and a smaller rate. -/
theorem mul_exp_linSize_le {m : ℕ} [NeZero m] (π : CubeGrid m) {E₀ E₀' κ κ' : ℝ} (hE : E₀ ≤ E₀') (h0 : 0 ≤ E₀') (hκ : κ' ≤ κ) (X : Finset π.Idx) :
    E₀ * Real.exp (-κ * π.linSize X) ≤ E₀' * Real.exp (-κ' * π.linSize X) :=
  mul_le_mul hE (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le_neg hκ) (π.linSize_nonneg X))) (Real.exp_pos _).le h0

/-- A family of regular terms with a larger constant and a smaller rate. -/
theorem RegularFamily.IsRegular.weaken {m : ℕ} [NeZero m] {π c : CubeGrid m} {E : RegularFamily N π c} {𝔘 : PairSets N π} {E₀ E₀' κ κ' : ℝ} (h : E.IsRegular G 𝔘 E₀ κ) (hE : E₀ ≤ E₀') (h0 : 0 ≤ E₀')
    (hκ : κ' ≤ κ) : E.IsRegular G 𝔘 E₀' κ' :=
  { h with norm_le := fun X hX z hz q hq => (h.norm_le X hX z hz q hq).trans (mul_exp_linSize_le π hE h0 hκ X) }

/-- A family of regular terms along the families of the constructions, with a larger constant and a smaller rate. -/
theorem RegularFamily.IsRegularAlong.weaken {m : ℕ} [NeZero m] {π c : CubeGrid m} {E : RegularFamily N π c} {𝔒 : PairSetsOver N π}
    {E₀ E₀' κ κ' : ℝ} (h : E.IsRegularAlong G 𝔒 E₀ κ) (hE : E₀ ≤ E₀') (h0 : 0 ≤ E₀') (hκ : κ' ≤ κ) : E.IsRegularAlong G 𝔒 E₀' κ' :=
  { h with norm_le := fun X hX z hz q hq => (h.norm_le X hX z hz q hq).trans (mul_exp_linSize_le π hE h0 hκ X) }

/-- The radius below which the coefficients of a family with real sums are real (`beta_real_old`). -/
def betaRadius (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : G.IsSimple) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) : ℝ :=
  (beta_real_old G hG G.isClosed_mats hconn (hsimple.simpleLie hG) R₀ P₀ hP₀).choose

/-- The radius below which the regular terms of a density are regular terms over the reference sequence (`exists_regularTerms`), and the spaces over the reference sequence lie in the spaces of the
regular terms (`exists_mem_pairSpace_of_upstream`). -/
def pairRadius (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {h : ℕ} (hLh : R₀.L = 2 * h + 1)
    (hh : 1 ≤ h) (hpg : PairGridGood G hG G.isClosed_mats hconn h hh P₀) : ℝ :=
  min (exists_regularTerms G hG G.isClosed_mats hconn R₀ P₀ hP₀ hLh hh hpg).choose (exists_mem_pairSpace_of_upstream G hG G.isClosed_mats hconn R₀ P₀ hP₀ hLh hh hpg).choose

/-- **The numbers of the step of the order `n`** (`thm:step-identity`, `lem:step-term`): the constant `ε̂` of the data, the number `a_8` of the coordinates, and their conditions. The constant of the
regularity of the data, `2L²(1 + κ_s)ε̂`, is at least the bounds of the layers and at most the number `c`. -/
structure SplitNums (Φ : StepFrame C G) (O : OldTestsConstants) (B : BoundaryChangeConstants) (c : ℝ) (n : ℕ) where
  a₈ : ℝ
  ε : ℝ
  hyp : Φ.c.historyTests.StepIdentityHyp O n (Φ.s.g n) a₈
  ε_le : Φ.c.historyTests.ε n ≤ ENNReal.ofReal ε
  le_c₈ : ε ≤ O.c₈
  tail_le : ENNReal.ofReal (O.tailBound C (n + 1) * ε) ≤ Φ.c.historyTests.ϑ n
  numbers : Φ.c.historyTests.BoundaryChangeNumbers B O n ε
  threshold : Φ.c.historyTests.ϑ n ≤ ENNReal.ofReal (Φ.c.historyTests.stepRadius O n)
  data_le : Φ.c.historyTests.newDataConstant ε ≤ c
  bare_le : 2 * (Φ.c.historyTests.ε 0).toReal ≤ Φ.c.historyTests.newDataConstant ε
  layer_le : ∀ j ≤ n, Φ.δd j ≤ Φ.c.historyTests.newDataConstant ε
  le_layer : n = 0 → Φ.c.historyTests.newDataConstant ε ≤ Φ.δd 0
  /-- The threshold `K₁ϑ_n` of the region is at most the threshold of the second test. -/
  region_nonneg : 0 ≤ Φ.K₁ * Φ.s.ϑ n
  region_le : ENNReal.ofReal (Φ.K₁ * Φ.s.ϑ n) ≤ Φ.c.historyTests.ϑ n
  /-- The bound `K₂ϑ_n` of the class `𝔉` holds the domain of the fluctuations and the change of variables. -/
  outer_le : Φ.c.historyTests.stepRadius O n + (Φ.c.historyTests.ϑ n).toReal ≤ Φ.K₂ * Φ.s.ϑ n

/-- **The conclusions of `thm:small-field-step` for one system of potentials**, with the bound `E'` of the new terms: every setting with a region and every cut-off has a step, below the thresholds; and
for the torus settings the statements (i)–(vi), those on two regions, and, at the trivial background, the gain. -/
def _root_.CoreLean.WalkFamilies.LAFamily.IsStepFamily {G : GaugeGroup N} {hG : G.LieInput} {𝔫 : FluctNums} {ε₀ : ℝ} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ}
    {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} (𝒱 : LAFamily 𝔫 ε₀ hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM ρ α₀ α₁ E₀) (Br E' : ℝ) : Prop :=
  ∀ (εf : ℝ) (h0 : 0 < εf) (h1 : εf ≤ ε₀),
    (∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀),
      BgArgs 𝒢.OD 𝒞.T 𝒢.D.U → IsInner 𝒢.S n 𝒢.Λ → 𝒢.bs = bStarΛ 𝒢.S n 𝒢.Λ → ∀ cut : StepCut (Bd 𝒢.S n) εf,
      c11n 𝔫.cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) 𝔫.C₁₀ 𝔫.q * εf ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * κ)) →
      Real.exp (-(εf / 𝒞.g) ^ (2 : ℕ) / c11n 𝔫.cA E₀ κ R₀.L ((R₀.L : ℝ) ^ mM) 𝔫.C₁₀ 𝔫.q) ≤ εf →
      ∃ X : FluctStep (𝔫.withThreshold εf) 𝒢 𝒞, X.cut = cut) ∧
    ∀ (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀)
      (X : FluctStep (𝔫.withThreshold εf) 𝒢 𝒞), (∀ j, (𝒞.T j).IsFull) → 𝒢.IsTorus → 𝒢.Q.Br = Br → 𝒢.D.ε₁ = 0 → (∃ χ₀ : ℝ → ℝ, ∀ b, X.cut.χ b = χ₀) →
      X.E₀new 𝒢.Q.Br 𝒢.Q.one_le_Br = E' ∧ StepTheorem X (𝒱.pots h0 h1) ∧ GainRegion X (𝒱.pots h0 h1) ∧ GainCont 𝒢 (𝒱.pots h0 h1) ∧
        (𝒢.D.U = (fun _ _ => 1) → (∀ b, ∀ᵐ t ∂(MeasureTheory.volume : MeasureTheory.Measure ℝ), 0 < t → ContinuousAt (X.cut.χ b) t) →
          GainTheorem X (𝒱.pots h0 h1) ∧ SelfReps 𝒢 α₀ α₁)

/-- The bound of the radii in `thm:collected-step`. -/
def collectedRadius {G : GaugeGroup N} (hG : G.LieInput) [CompactSpace G.carrier] (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : G.IsSimple) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) : ℝ :=
  (collected_step G hG G.isClosed_mats hconn (hsimple.simpleLie hG) R₀ P₀ hP₀).choose

/-- The number `c₀` of the identification of the terms `P(X)` inside the new region with the new families (`exists_stepPolymer_eq_families`), and of the comparison of the new
regular terms along a map of the grids (`region_corr`). -/
def polymerConst (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {r : ℝ} (hr : G.IsLogRadius r) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hg : GridGood G hG G.isClosed_mats hconn (hS R₀) hh P₀) : ℝ :=
  haveI : ConnectedSpace G.carrier := isConnected_iff_connectedSpace.1 hconn
  min (HistoryTests.BoundaryChangeStep.exists_stepPolymer_eq_families hG hr R₀ hR₀ P₀ hP₀ hh hg).choose (region_corr hG G.isClosed_mats hconn NeZero.one_le R₀ hR₀ P₀ hP₀ hh hg).choose

/-- The number `γ₀` of the same identification and comparison, and of the transport of the representatives of the old terms (`old_rep_map`). -/
def polymerGamma (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {r : ℝ} (hr : G.IsLogRadius r) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hg : GridGood G hG G.isClosed_mats hconn (hS R₀) hh P₀) : ℝ :=
  haveI : ConnectedSpace G.carrier := isConnected_iff_connectedSpace.1 hconn
  min (HistoryTests.BoundaryChangeStep.exists_stepPolymer_eq_families hG hr R₀ hR₀ P₀ hP₀ hh hg).choose_spec.2.choose
    (min (region_corr hG G.isClosed_mats hconn NeZero.one_le R₀ hR₀ P₀ hP₀ hh hg).choose_spec.2.choose (old_rep_map hG G.isClosed_mats hconn R₀ P₀ hP₀ hh hg).choose)

theorem polymerConst_pos (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {r : ℝ} (hr : G.IsLogRadius r) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hg : GridGood G hG G.isClosed_mats hconn (hS R₀) hh P₀) : 0 < polymerConst hG hconn hr R₀ hR₀ P₀ hP₀ hh hg :=
  haveI : ConnectedSpace G.carrier := isConnected_iff_connectedSpace.1 hconn
  lt_min (HistoryTests.BoundaryChangeStep.exists_stepPolymer_eq_families hG hr R₀ hR₀ P₀ hP₀ hh hg).choose_spec.1 (region_corr hG G.isClosed_mats hconn NeZero.one_le R₀ hR₀ P₀ hP₀ hh hg).choose_spec.1

theorem polymerGamma_pos (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) {r : ℝ} (hr : G.IsLogRadius r) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L)
    (hP₀ : P₀.Good) (hh : 1 ≤ hS R₀) (hg : GridGood G hG G.isClosed_mats hconn (hS R₀) hh P₀) : 0 < polymerGamma hG hconn hr R₀ hR₀ P₀ hP₀ hh hg :=
  haveI : ConnectedSpace G.carrier := isConnected_iff_connectedSpace.1 hconn
  lt_min (HistoryTests.BoundaryChangeStep.exists_stepPolymer_eq_families hG hr R₀ hR₀ P₀ hP₀ hh hg).choose_spec.2.choose_spec.1
    (lt_min (region_corr hG G.isClosed_mats hconn NeZero.one_le R₀ hR₀ P₀ hP₀ hh hg).choose_spec.2.choose_spec.1 (old_rep_map hG G.isClosed_mats hconn R₀ P₀ hP₀ hh hg).choose_spec.1)

/-- The scales of the `𝐑`-terms which the steps before the step of the order `n` have not collected. -/
def StepFrame.oldScales (Φ : StepFrame C G) (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter fun j => 1 ≤ j ∧ n < j + Φ.c.collection.depth C j

/-- **The number `Λ`** of the weights of the coordinates of the old `𝐑`-terms at the trivial pair: the largest one of these scales. -/
def StepFrame.oldWeight (Φ : StepFrame C G) (n : ℕ) : ℝ :=
  if h : (Φ.oldScales n).Nonempty then
    (Φ.oldScales n).sup' h fun j => 2 ^ 31 * Real.sqrt N * (C.L : ℝ) ^ 3 * Φ.ρ.CJ / (Φ.ρ.c * min (Φ.ρ.ρ₀ j) (Φ.ρ.ρ₀ (j + 1)))
  else 1

/-- **The numbers `ref` are those of the reference coefficients** (Core, `def:reference-coefficient`): `prop:polarisation`, `lem:polarisation-covering` and `cor:infinite-volume-coefficient` hold at them,
with one number `C_*`. So the limit of the real moments along a chain of tori is a coefficient in the sense of `StepFrame.IsCoefficient`. -/
structure IsReferenceNumbers {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (ref : RefNumbers) : Prop where
  a₆_pos : 0 < ref.a₆
  C₂₀_pos : 0 < ref.C₂₀
  δ₆_pos : 0 < ref.δ₆
  Ct_pos : 0 < ref.Ct
  one_le_Cs : 1 ≤ ref.Cs
  polarisation : Cover.PolarisationProperty G hG R₀ P₀ ref.a₆ ref.C₂₀ ref.δ₆ ref.Ct
  covering : Cover.CoveringProperty G hG R₀ P₀ ref.a₆ ref.C₂₀ ref.δ₆ ref.Ct ref.Cs
  infiniteVolume : Cover.InfiniteVolumeProperty G hG R₀ P₀ ref.a₆ ref.C₂₀ ref.δ₆ ref.Ct ref.Cs

/-- **The numbers and the potentials common to all the steps of a frame.** -/
structure StepWorld (Φ : StepFrame C G) where
  /-- The sequence which carries the constants of the blocking factor. -/
  R₀ : SeqDom
  L_eq : C.L = R₀.L
  L49 : 49 ≤ R₀.L
  P₀ : DerivedConstants Φ.c.hG R₀.L
  good : P₀.Good
  ν : SettingNumbers
  numbers : Φ.Q₀.HasNumbers P₀ ν Φ.c.κ
  ϱ_le : P₀.ϱ ≤ ν.layer.ϱb
  /-- The group is connected, and the blocks are large with respect to the layers of the derived configurations. -/
  connected : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)
  block_le : 2 * (27 + C.L) * C.L ^ ν.mc ≤ C.L ^ C.eM
  βd_le : ν.βd ≤ P₀.βb
  B₃ : ℝ
  εBF : ℝ
  cloc : ℝ
  /-- The numbers of the fluctuation integral, and the largest threshold. -/
  𝔫 : FluctNums
  εmax : ℝ
  /-- The bound of the regular terms of both families together. -/
  E₁ : ℝ
  two_mul_le : 2 * Φ.c.E₀ ≤ E₁
  /-- **The potentials of `prop:localised-action`**, one system for all thresholds. -/
  pots : ∀ n, LAFamily 𝔫 εmax Φ.c.hG R₀ P₀ ν Φ.c.κ Φ.c.ᾱ₀ Φ.c.a₀v Φ.c.a₁v B₃ εBF cloc C.k n C.eM Φ.ref Φ.c.ᾱ₀ Φ.c.ᾱ₁ E₁
  /-- The thresholds `ε^f_n` of the inner integral are `(5/3)ϑ_n`. -/
  thr_pos : ∀ n < C.k, 0 < 5 / 3 * Φ.s.ϑ n
  thr_le : ∀ n < C.k, 5 / 3 * Φ.s.ϑ n ≤ εmax
  g_pos : ∀ n ≤ C.k, 0 < Φ.s.g n
  rM_eq : 𝔫.rM = avgHoloRadius Φ.c.r C.L
  /-- The numbers of the walks of the objects of a step. -/
  F : WalkNums
  Br_eq : 1 ≤ Φ.Q₀.Br
  /-- The numbers of the old tests and of the change of the boundary fields. -/
  O : OldTestsConstants
  B : BoundaryChangeConstants
  isBoundaryChange : Φ.c.minimiser.IsBoundaryChangeConstants Φ.c.hr Φ.c.hG Φ.c.eMc O B
  /-- The numbers of the bound of the boundary fields of a label at its background. -/
  cb : ℝ
  Cb : ℝ
  δb : ℝ
  isBoundaryField : Φ.c.minimiser.IsBoundaryFieldConstants Φ.c.hr Φ.c.hG Φ.c.eMc cb Cb δb
  oldTests₀ : 0 < C.k → Φ.c.historyTests.OldTestsNumbers O 0
  ε₀_le : 2 * (Φ.c.historyTests.ε 0).toReal ≤ cb
  R50 : ∀ i, 1 ≤ i → i ≤ C.k → 50 ≤ C.R i
  field_lt : ∀ i, 1 ≤ i → i ≤ C.k → Cb * (Real.exp (-(δb * (C.M₂ * C.R i))) * cb) < Φ.c.boundaryFieldRadius i / 2
  /-- The spaces of the pairs of several scales of a label lie in those of its step. -/
  spaces : Φ.Sp.HasLargerSpaces
  R24 : ∀ i ≤ C.k, 24 ≤ C.R i
  /-- The conditions on the classes of the second family. -/
  classes : Φ.HasClass
  /-- The numbers of the new `𝐑`-terms (`prop:step-r-family`), and the regularity of the roots. -/
  mB : ℕ
  RB : ℕ
  r₀R : ℝ
  γR : ℝ
  c₅ : ℝ
  cdl : ℝ
  Crm : ℝ
  newR : FluctStepRead.IsNewRConstants Φ.c.hG G.isClosed_mats R₀ P₀ good mB RB r₀R γR c₅ cdl Crm
  γR_le : 𝔫.γ ≤ γR
  αR : ℕ → ℝ
  regularRoots : HasRegularRoots Φ.c.hG Φ.roots (fun j => (RB * Φ.D₀.toSeqDom.L ^ mB : ℕ) * sp Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.k j) αR
  /-- The spaces over the reference sequence lie in the spaces of the densities. -/
  pairs_of : ∀ j ≤ C.k, 1 ≤ j → ∀ (X : Finset (Site C.size)),
    ∀ q ∈ RetainedSmallField.pairSpace Φ.Q₀ j (C.toTorus X) (Φ.c.fR * Φ.c.α₀ j) (Φ.c.fR * Φ.c.α₁ j) (Φ.c.fR * Φ.c.α₀ j),
      (pairOnEquiv (Φ.D₀.ef_preimage_toTorus X)).symm q ∈ Φ.Sp.pairs j X (Φ.c.fR * Φ.c.α₀ j) (Φ.c.fR * Φ.c.α₁ j)
  κ_ge : 10 * PolymerGrid.kappa2 ≤ Φ.c.κ
  κ_nonneg : 0 ≤ Φ.c.κ
  E₀_pos : 0 < Φ.c.E₀
  Ec_nonneg : ∀ j ≤ C.k, 0 ≤ Φ.c.Ec j
  /-- The bounds of the background of a term which a step has just formed are at most those of the class. -/
  layNew_le : ∀ j ≤ C.k, ∀ l ≤ j, Φ.layNew j l ≤ Φ.lay j l
  /-- The numbers of the comparison of the backgrounds of two labels, layer by layer. -/
  cp : ℝ
  Cp : ℝ
  isLayerPlaq : Φ.c.minimiser.IsLayerPlaqConstants Φ.c.hr Φ.c.hG Φ.c.eMc cp Cp
  cb_le : cb ≤ cp
  /-- The bounds of the data in the layers: small, and those of the new layer of a step. -/
  data_le : ∀ j ≤ C.k, Φ.δd j ≤ cp ∧ Φ.δd j ≤ Φ.c.cubeTest.a₁v
  data_new : ∀ n < C.k, 2 * ((1 + Φ.c.historyTests.κs) * (Φ.c.historyTests.ε (n + 1)).toReal) ≤ Φ.δd (n + 1)
  dev_le : ∀ n < C.k, O.C₁₂ * (Φ.c.historyTests.ε n).toReal ≤ cp
  /-- The bounds of the background in the layers along a step: a layer `l ≤ n` of the old label, the layer `0` in the first step, and the new layer. -/
  lay_step : ∀ n < C.k, 1 ≤ n → ∀ l ≤ n, Φ.lay n l + Cp * ((((C.L : ℝ) ^ 16) ^ (n - l - 1))⁻¹ * (O.C₁₂ * (Φ.c.historyTests.ε n).toReal)) ≤ Φ.layNew (n + 1) l
  lay_zero : 0 < C.k → Φ.c.minimiser.B₃ * Φ.δd 0 ≤ Φ.layNew 1 0
  lay_top : ∀ n < C.k, 2 * Φ.c.minimiser.B₃ * (Φ.c.historyTests.ε (n + 1)).toReal ≤ Φ.layNew (n + 1) (n + 1)
  /-- The bounds of the layers are, in the units of each layer, at most the numbers of the roots. -/
  lay_root : ∀ m ≤ C.k, ∀ l i, l ≤ i → i ≤ m → Φ.layNew m i * (C.spacing 0 / C.spacing i) ^ 2 ≤ Φ.αr l * (C.spacing 0 / C.spacing l) ^ 2
  αr_pos : ∀ l ≤ C.k, 0 < Φ.αr l
  /-- The conditions of the reference coefficients: the group is simple, the numbers of the coefficients, and the radii of the spaces of the regular terms. -/
  simple : G.IsSimple
  Ct_nonneg : 0 ≤ Φ.ref.Ct
  Cs_nonneg : 0 ≤ Φ.ref.Cs
  ℓr_le : Φ.ℓr ≤ Lattices.ellT Φ.D₀.toSeqDom.L Φ.D₀.toSeqDom.mT
  ᾱ₀_pos : 0 < Φ.c.ᾱ₀
  ᾱ₁_pos : 0 < Φ.c.ᾱ₁
  ᾱ_le_beta : Φ.c.ᾱ₀ ≤ betaRadius Φ.c.hG connected simple R₀ P₀ good ∧ Φ.c.ᾱ₁ ≤ betaRadius Φ.c.hG connected simple R₀ P₀ good
  /-- The spaces of the regular terms are the spaces `𝔘^c_j` of the parameters, and do not depend on the sequence of domains. -/
  hL : ℕ
  L_half : R₀.L = 2 * hL + 1
  one_le_hL : 1 ≤ hL
  pairGrid : PairGridGood G Φ.c.hG G.isClosed_mats connected hL one_le_hL P₀
  pair_le₀ : (C.L : ℝ) ^ 2 * Φ.c.ᾱ₀ ≤ pairRadius Φ.c.hG connected R₀ P₀ good L_half one_le_hL pairGrid
  pair_le₁ : (C.L : ℝ) * Φ.c.ᾱ₁ ≤ pairRadius Φ.c.hG connected R₀ P₀ good L_half one_le_hL pairGrid
  pair_exp : Real.exp (20 * C.L * C.M * Φ.Pd.Br * Φ.c.ᾱ₀) - 1 ≤ Φ.c.r
  regularPairs_eq : ∀ j (hj : j ≤ C.k), 1 ≤ j → ∀ F, Φ.Sp.regularPairs Φ.c j hj F = pairSpace Φ.Pd j ((C.pi j hj).unionSites F) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀
  Ec_pos : ∀ j ≤ C.k, 1 ≤ j → 0 < Φ.c.Ec j
  θr₀_pos : 0 < Φ.ρ.θ * Φ.r₀
  /-- The setting of `thm:minimiser` for the tests, with the mean transports, and the numbers of every step. -/
  setting : Φ.c.historyTests.MinimiserSetting Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc
  isOldTests : Φ.c.minimiser.IsOldTestsConstants Φ.c.hr Φ.c.hG Φ.c.eMc O
  mean : Φ.c.historyTests.UsesMeanTransports
  cr : ℝ
  isReference : Φ.c.minimiser.IsStepReferenceConstant Φ.c.hr Φ.c.hG cr
  cd : ℝ
  isBoundaryDefined : Φ.c.minimiser.IsBoundaryDefinedConst Φ.c.eMc cd
  /-- The bound `cs` of the constants of the data of a step in the support of its region, against the numbers of the geometry of a step. -/
  cs : ℝ
  cs_a₁v : 4 * B₃ * cs ≤ Φ.c.a₁v
  cs_avg : B₃ * cs ≤ regAvgSmallConst G Φ.c.r C.L
  cs_εBF : cs ≤ εBF
  cs_cloc : B₃ * cs ≤ cloc
  split : ∀ n < C.k, SplitNums Φ O B (min (min (min Φ.c.cubeTest.a₁v cb) (min cr cd)) cs) n
  /-- The threshold of the outer field is `(8/3 + 2K₂)ϑ_n`. -/
  thrO_pos : ∀ n < C.k, 0 < (8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n
  thrO_le : ∀ n < C.k, (8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n ≤ εmax
  thr_small : ∀ n < C.k, 0 < (Φ.c.historyTests.ϑ n).toReal ∧ (Φ.c.historyTests.ϑ n).toReal ≤ 1 / 64
  /-- The conditions of the identity of the integrand of a step with its weights and exponent (`exists_stepTermIntegrand_eq_weight_smul`). -/
  fieldClose : B.LocalisedFieldClose O Φ.c.historyTests Φ.c.minimiser.eM₁ Φ.c.minimiser.R₂
  c_bc_le : B.c_bc ≤ Φ.c.historyTests.cubeTest.r
  /-- The conditions of the identification of the terms `P(X)` inside the new region with the new families. -/
  one_le_hS : 1 ≤ hS R₀
  gridGood : GridGood G Φ.c.hG G.isClosed_mats connected (hS R₀) one_le_hS P₀
  cGam_le : 𝔫.F.cGam ≤ polymerConst Φ.c.hG connected Φ.c.hr R₀ ((by norm_num : 28 ≤ 49).trans L49) P₀ good one_le_hS gridGood
  γ_le : 𝔫.γ ≤ polymerGamma Φ.c.hG connected Φ.c.hr R₀ ((by norm_num : 28 ≤ 49).trans L49) P₀ good one_le_hS gridGood
  /-- The conditions of the step on the torus: the torus is wide, the reference sequence is separated as in `def:step-setting`, and the constants of the background contain those of `thm:minimiser`. -/
  wide : 10 * C.L ^ C.eM < C.L ^ C.mT
  R27 : 27 ≤ Φ.R₁
  minB₃ : Φ.c.minimiser.B₃ ≤ B₃
  εBF_nonneg : 0 ≤ εBF
  cloc_pos : 0 < cloc
  /-- The data of a step exist at these numbers. -/
  stepData : StepDataExist Φ.c.hG R₀.L Φ.c.a₀v Φ.c.a₁v B₃ εBF
  /-- **The conclusions of `thm:small-field-step`** for the potentials, and the bound of the new terms with the rate `(23/20)κ`. -/
  E' : ℝ
  steps : ∀ n, (pots n).IsStepFamily Φ.Q₀.Br E'
  E'_le : Real.exp (9 / 4 * Φ.c.κ) * E' ≤ Φ.c.E₀
  /-- The conditions on the thresholds: those of a step, of the gain with the rate `(5/4)κ`, and of the sharp cut-offs. -/
  thr_c11 : ∀ n < C.k, 5 * (c11n 𝔫.cA E₁ Φ.c.κ C.L ((C.L : ℝ) ^ C.eM) 𝔫.C₁₀ 𝔫.q * (5 / 3 * Φ.s.ϑ n)) ≤ PolymerGrid.c7 * Real.exp (-3 * (5 / 4 * Φ.c.κ))
  thr_exp : ∀ n < C.k, Real.exp (-(5 / 3 * Φ.s.ϑ n / Φ.s.g n) ^ (2 : ℕ) / c11n 𝔫.cA E₁ Φ.c.κ C.L ((C.L : ℝ) ^ C.eM) 𝔫.C₁₀ 𝔫.q) ≤ 5 / 3 * Φ.s.ϑ n
  thr_sharp : ∀ n < C.k, 2 ^ 11 * epsHm 𝔫.cA E₁ ((1 + 2 ^ 11 * ((C.L : ℝ) ^ C.eM) ^ (8 : ℕ) * (3 / 5 * (5 / 3 * Φ.s.ϑ n / Φ.s.g n)) ^ (2 : ℕ)) *
    (𝔫.C₁₀ * (5 / 3 * Φ.s.ϑ n) * ((C.L : ℝ) ^ C.eM) ^ 𝔫.q)) Φ.c.κ C.L ((C.L : ℝ) ^ C.eM) (3 / 5 * (5 / 3 * Φ.s.ϑ n / Φ.s.g n)) 0 ≤ PolymerGrid.c7 * Real.exp (-(15 / 4 * Φ.c.κ))
  /-- The torus of the reference coefficients is larger than a block. -/
  M_le_ℓr : ((C.L ^ C.eM : ℕ) : ℝ) ≤ Φ.ℓr
  /-- The numbers of the reference coefficients, and `M⁻¹ ≤ δ₆` (`def:block-size`), by which their rate `¼min{δ₆, M⁻¹}` is the rate `(4M)⁻¹` of the Core. -/
  reference : IsReferenceNumbers Φ.c.hG R₀ P₀ Φ.ref
  inv_M_le : ((C.L ^ C.eM : ℕ) : ℝ)⁻¹ ≤ Φ.ref.δ₆
  /-- The conditions of `thm:collected-step`: the radii, the rate, and the bounds of the second family. -/
  ᾱ_le_collected : Φ.c.ᾱ₀ ≤ collectedRadius Φ.c.hG connected simple R₀ P₀ good ∧ Φ.c.ᾱ₁ ≤ collectedRadius Φ.c.hG connected simple R₀ P₀ good
  /-- The numbers of the pairs of a step, with their conditions. -/
  pn : StepPairNums Φ
  /-- The numbers of the new `𝐑`-terms, with their conditions. -/
  rn : StepRNumbers Φ connected R₀ P₀ good 𝔫 F E₁ cloc r₀R c₅ cdl Crm mB RB αR
  gain_le : ∀ n < C.k, ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ (∀ j, 1 ≤ j → j ≤ n → Φ.c.Ec j ≤ a * Φ.c.E₀) ∧ a * Real.exp (-3 * Φ.c.κ) ≤ Φ.c.Ec (n + 1) / 2

namespace StepWorld

variable {Φ : StepFrame C G} (𝒲 : StepWorld Φ)

theorem cloc_nonneg : 0 ≤ 𝒲.cloc := 𝒲.cloc_pos.le

include 𝒲 in
theorem E₀_le : Φ.c.E₀ ≤ Real.exp (9 / 4 * Φ.c.κ) * Φ.c.E₀ :=
  le_mul_of_one_le_left 𝒲.E₀_pos.le (Real.one_le_exp (mul_nonneg (by norm_num) 𝒲.κ_nonneg))

include 𝒲 in
/-- **The minimal configurations for small data do not depend on the constant of their class.** -/
theorem smallMinimal_change {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ C.k) {a a' : ℝ} (ha : 0 < a) (ha' : 0 < a') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ≤ ε₀, ∀ U, IsSmallMinimal C.seqDom Φ.c.hG j hj a ε U → IsSmallMinimal C.seqDom Φ.c.hG j hj a' ε U := by
  have hs := 𝒲.numbers.P_eq
  have h1 : Φ.Q₀.P.ϱ ≤ Φ.Q₀.layer.ϱb := by
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, 𝒲.numbers.layer_eq]
    exact 𝒲.ϱ_le
  have h2 : Φ.Q₀.βd ≤ Φ.Q₀.P.βb := by
    rw [hs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, 𝒲.numbers.βd_eq]
    exact 𝒲.βd_le
  have h3 : 2 * (27 + C.L) * C.L ^ Φ.Q₀.mc ≤ C.L ^ C.eM := by
    rw [𝒲.numbers.mc_eq]
    exact 𝒲.block_le
  exact smallMin_change_const G Φ.c.hG G.isClosed_mats 𝒲.connected 𝒲.R₀ 𝒲.P₀ 𝒲.good Φ.D₀.toSeqDom Φ.Q₀ 𝒲.L_eq hs h1 h3 h2 hj1 hj ha ha'

include 𝒲 in
/-- The constant of the minimal configurations of the setting is positive. -/
theorem aV0_pos : 0 < Φ.Q₀.P.aV0 := by
  rw [𝒲.numbers.P_eq.2.2.2.1]
  exact 𝒲.good.2.2.2.1

/-- The potentials of the step of the order `n`, with its threshold. -/
abbrev pot {n : ℕ} (hk : n < C.k) :
    LAPots (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) Φ.c.hG 𝒲.R₀ 𝒲.P₀ 𝒲.ν Φ.c.κ Φ.c.ᾱ₀ Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF 𝒲.cloc C.k n C.eM Φ.ref Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ :=
  (𝒲.pots n).pots (𝒲.thr_pos n hk) (𝒲.thr_le n hk)

/-- The same potentials with the threshold of the outer field. -/
abbrev potO {n : ℕ} (hk : n < C.k) :
    LAPots (𝒲.𝔫.withThreshold ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n)) Φ.c.hG 𝒲.R₀ 𝒲.P₀ 𝒲.ν Φ.c.κ Φ.c.ᾱ₀ Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF 𝒲.cloc C.k n C.eM Φ.ref Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ :=
  (𝒲.pots n).pots (𝒲.thrO_pos n hk) (𝒲.thrO_le n hk)

/-- **The torus of a step**: the support and the data of the step of the order `n` over the reference sequence, whose domain of the scale `n + 1` is the torus, at the trivial background. -/
structure Torus (n : ℕ) where
  heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k
  W : Φ.D₀.Support Φ.c.minimiser.eM₁ heM₁ Φ.c.minimiser.R₂
  V : Data G C.toScales
  ε₁ : ℝ
  ΩD : Set (Tor (ellT C.L C.mT))
  isSupport : W.IsStepSupport Φ.c.hr Φ.c.hG Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF 𝒲.cloc V ε₁ n 𝒲.ν.mc 𝒲.ν.mw 𝒲.ν.RW ΩD
  OD : OldTermData Φ.D₀.toSeqDom n
  isLeast : IsLeast {m : ℕ | ((C.L : ℝ) ^ m)⁻¹ ≤ Φ.c.ᾱ₀} OD.Nt
  top : Φ.D₀.toSeqDom.Ω (n + 1) = Set.univ

variable {𝒲}

/-- The geometry of the step on the torus. -/
abbrev Torus.geo {n : ℕ} (𝒯 : 𝒲.Torus n) : StepGeometry Φ.c.hG 𝒲.R₀ 𝒲.P₀ 𝒲.ν Φ.c.κ Φ.c.ᾱ₀ Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF 𝒲.cloc C.k n C.eM :=
  𝒯.isSupport.toStepGeometry 𝒲.L_eq Φ.Q₀ 𝒲.numbers 𝒯.OD 𝒯.isLeast

@[simp]
theorem Torus.geo_S {n : ℕ} (𝒯 : 𝒲.Torus n) : 𝒯.geo.S = Φ.D₀.toSeqDom := rfl

end StepWorld

/-- **The step on the torus** with the regular terms and the coefficients of the couplings `Dc` and the `𝐑`-terms `Rf`. -/
structure TorusStep {Φ : StepFrame C G} (𝒲 : StepWorld Φ) {n : ℕ} (hk : n < C.k) (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (Dc : DensityCouplings N C) extends 𝒲.Torus n where
  trivial : toTorus.geo.D.U = fun _ _ => 1
  isTorus : toTorus.geo.IsTorus
  /-- The data are those of the trivial background, and the domain of the walks is the torus. -/
  ε₁_eq : toTorus.geo.D.ε₁ = 0
  ΩD_eq : toTorus.ΩD = Set.univ
  /-- The minimal configurations for small data are representatives over themselves (`prop:localised-action`, the last paragraph). -/
  selfReps : SelfReps toTorus.geo Φ.c.ᾱ₀ Φ.c.ᾱ₁
  /-- The couplings of the first family, and of the sum of the two families. -/
  𝒞₀ : StepCouplings Φ.ref toTorus.geo Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁
  𝒞₁ : StepCouplings Φ.ref toTorus.geo Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁
  g₀ : 𝒞₀.g = Φ.s.g n
  g₁ : 𝒞₁.g = Φ.s.g n
  β₀ : ∀ j, 1 ≤ j → j ≤ n → 𝒞₀.β j = Dc.β j
  β₁ : ∀ j, 1 ≤ j → j ≤ n → 𝒞₁.β j = Dc.β j + Dc.βc j
  T₀ : ∀ j, 1 ≤ j → j ≤ n → (𝒞₀.T j).E = regularTermFamily Φ.D₀ Dc.E j
  T₁ : ∀ j, 1 ≤ j → j ≤ n → (𝒞₁.T j).E = regularTermFamily Φ.D₀ (fun j hj =>
      (Dc.E j hj + Dc.Ec j hj)) j
  /-- The terms of the first family are defined on the full spaces, those of the sum on the moved pairs of the classes. -/
  full₀ : ∀ j, (𝒞₀.T j).IsFull
  args₁ : ∀ j, 1 ≤ j → j ≤ n → (fun X => (𝒞₁.T j).dom.arg X) = moveArgs Φ.Q₀ j (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) j)
  over₁ : ∀ j, 1 ≤ j → j ≤ n → (fun X => (𝒞₁.T j).dom.over X) = Φ.openOver Rf j
  set₁ : ∀ j, 1 ≤ j → j ≤ n → ∀ X, ∀ p ∈ (𝒞₁.T j).dom.set X, ∃ U, (p, U) ∈ (𝒞₁.T j).dom.over X
  X₀ : FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) toTorus.geo 𝒞₀
  X₁ : FluctStep (𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)) toTorus.geo 𝒞₁
  /-- The cut-off of the inner integral: the indicator of the numbers below `ϑ_n = g_n𝗍`, where the threshold of the potentials is `(5/3)ϑ_n`. -/
  cut₀ : ∀ b s, X₀.cut.χ b s = if s < Φ.s.ϑ n then 1 else 0
  cut₁ : ∀ b s, X₁.cut.χ b s = if s < Φ.s.ϑ n then 1 else 0
  cut_same : ∀ b b', X₁.cut.χ b = X₁.cut.χ b'
  /-- **The conclusions of `thm:small-field-step`** for the first family, among them the identity on the torus (iii) and the reality (iv), and of the gain for the sum of the two families. -/
  stepTheorem₀ : StepTheorem X₀ (𝒲.pot hk)
  gainTheorem₀ : GainTheorem X₀ (𝒲.pot hk)
  /-- **The new regular terms** of the step of the first family. -/
  terms₀ : StepTerms Φ.Q₀ (n + 1) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.E₀ (23 / 20 * Φ.c.κ) (X₀.newE (𝒲.pot hk) Φ.Q₀.Br 𝒲.Br_eq)
  /-- **The gain** on the open class of the new scale (`thm:collected-step`). -/
  Tg : TermsOn Φ.Q₀ (n + 1) (Φ.openOver Rf (n + 1)) (Φ.c.Ec (n + 1) / 2) (23 / 20 * Φ.c.κ)
  Tg_eq : ∀ Z, IsLocDomain Φ.D₀.toSeqDom (n + 1) Z → Z.Nonempty → ∀ q U, (q, U) ∈ Φ.openOver Rf (n + 1) Z → ∀ z,
    Tg.E Z q z = gain (𝒢 := toTorus.geo) X₀ X₁ (𝒲.pot hk) Φ.Q₀.Br 𝒲.Br_eq Z q z
  /-- The old `𝐑`-terms and the numbers of their fluctuation integral. -/
  obj : StepObjs Φ.c.hG 𝒲.𝔫.rM 𝒲.F toTorus.geo.step.lt_k X₁.hmw X₁.hC toTorus.geo.ΩD toTorus.geo.Q toTorus.geo.D.U 𝒲.𝔫.γ 𝒲.rn.Bv 𝒲.rn.κp 𝒲.rn.c₁₂ 𝒲.rn.C₁₉ 𝒲.rn.a₃ 𝒲.rn.a₅ 𝒲.cloc 𝒲.rn.C₁₇
  mv : MoveNums
  mv_eq : mv = createdMoves C.L ((C.L : ℝ) ^ C.eM) Φ.Q₀.Br (Φ.c.fR / 2 * Φ.c.α₀ (n + 1)) (Φ.c.fR / 2 * Φ.c.α₁ (n + 1)) (𝒲.rn.K.c * (Φ.s.α₀ n / 𝒲.rn.K.f)) (Φ.oldWeight n)
  Bb : ℝ
  cΓ : ℝ
  tb : ℝ
  tb_eq : tb = 3 / 5 * ((𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)).εf / 𝒞₁.g)
  Bb_eq : Bb = 𝒲.rn.K.CB * (5 / 3 * (3 / 5 * ((𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)).εf / 𝒞₁.g)) * |𝒞₁.g|)
  cΓ_eq : cΓ = 𝒲.F.cE
  rs_le : 5 / 3 * (3 / 5 * ((𝒲.𝔫.withThreshold (5 / 3 * Φ.s.ϑ n)).εf / 𝒞₁.g)) * |𝒞₁.g| ≤ 𝒲.rn.K.rs
  old : OldRTerms Φ.c.hG toTorus.geo.S toTorus.geo.step.lt_k.le 𝒲.F.β Φ.c.κ mv.Λ fun j => Φ.c.ϱ j
  /-- The old terms are those of the families `Rf` which the steps before this one have not collected: the scales `j` with `n < j + D_j` (`prop:step-r-family`, after `eq:step-r-bound`). -/
  old_R : ∀ j : Fin (n + 1), old.R j = (Rf j ((Nat.lt_succ_iff.1 j.2).trans hk.le)).castGrid Φ.D₀.size_eq_N0 (FinerIdx.grid toTorus.geo.step.lt_k.le j) rfl
  old_T : ∀ i : FinerIdx toTorus.geo.step.lt_k.le, i ∈ old.T ↔ IsConn i.2 ∧ i.2.Nonempty ∧ 1 ≤ (i.1 : ℕ) ∧ n < i.1 + Φ.c.collection.depth C i.1
  source : X₁.StepSource obj tb Bb cΓ
  nums : X₁.CreatedNums 𝒲.F 𝒲.rn.κp 𝒲.rn.c₁₂ 𝒲.rn.C₁₉ old.T mv Bb tb fun j => Φ.c.ϱ j
  /-- The conditions of `prop:step-r-family`: the grids, the walks of two regions which correspond, the radii of the new terms, and their bound. -/
  grid : StepMap.GridNums X₁ 𝒲.F 𝒲.𝔫.γ 𝒲.rn.C₁₉ G.isClosed_mats 𝒲.good
  walks : ∀ {Z Z' : Set toTorus.geo.Tr} (D' : StepGrid toTorus.geo toTorus.geo obj obj Z Z'), D'.WalksCorr cΓ
  old_side : old.side ∣ (C.r (n + 1) hk).side
  spaces_old : X₁.SpaceRadii Φ.Q₀.Br Φ.c.ᾱ₀ Φ.c.ᾱ₁
  spaces_new : X₁.SpaceRadii Φ.Q₀.Br (Φ.c.fR / 2 * Φ.c.α₀ (n + 1)) (Φ.c.fR / 2 * Φ.c.α₁ (n + 1))
  sets : SetsInSpaces N Φ.D₀.toSeqDom n 𝒲.mB 𝒲.RB 𝒲.c₅ 𝒲.cdl 𝒲.Crm Φ.ρ 𝒲.αR (Φ.c.fR / 4 * Φ.c.α₀ (n + 1)) (Φ.c.fR / 4 * Φ.c.α₁ (n + 1)) mv.ts
  radii : (FluctStep.createdInput old source nums).RadiiLe Φ.Q₀.Br (2 * (Φ.c.fR / 2 * Φ.c.α₀ (n + 1))) (2 * (Φ.c.fR / 2 * Φ.c.α₁ (n + 1)))
  exp_tA : Real.exp mv.tA - 1 ≤ 𝒲.rn.K.r₀
  lt_tJ : 4 * max (Φ.c.fR / 2 * Φ.c.α₁ (n + 1)) (Φ.c.fR / 2 * Φ.c.α₀ (n + 1)) < Φ.D₀.toSeqDom.L * mv.tJ
  b₀_eq : nums.b₀ = Φ.c.fR * Φ.c.α₀ (n + 1)
  b₁_eq : nums.b₁ = Φ.c.fR * Φ.c.α₁ (n + 1)
  κr_eq : nums.κr = 5 / 4 * Φ.c.κ
  bound_le : 2 ^ 13 * PolymerGrid.C7 * epsHm 𝒲.𝔫.cA 𝒲.E₁ nums.εV' Φ.c.κ Φ.D₀.toSeqDom.L ((Φ.D₀.toSeqDom.L : ℝ) ^ Φ.D₀.toSeqDom.mM) tb 0 * (nums.εW / nums.εV') ≤ Φ.c.ϱ (n + 1) / 2

namespace TorusStep

variable {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {Dc : DensityCouplings N C} (𝒯 : TorusStep 𝒲 hk Rf Dc)

/-- **The new regular terms `𝐄^{(n+1)}`**: the real parts of the terms of the fluctuation integral. -/
def E : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk) := (regularFamilyOf Φ.D₀ hk (𝒯.X₀.newE (𝒲.pot hk) Φ.Q₀.Br 𝒲.Br_eq)).realPart

/-- **The gain** of the second family. -/
def Eg : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk) := (regularFamilyOf Φ.D₀ hk (gain (𝒢 := 𝒯.geo) 𝒯.X₀ 𝒯.X₁ (𝒲.pot hk) Φ.Q₀.Br 𝒲.Br_eq)).realPart

/-- **The new regular terms `𝐄_c^{(n+1)}`**: the gain and the `𝐑`-terms which the step collects. -/
def Ec : RegularFamily N (C.pi (n + 1) hk) (C.cells (n + 1) hk) :=
  𝒯.Eg + RegularFamily.sum fun j : Fin n => if h : (j + 1 : ℕ) + Φ.c.collection.depth C
      (j + 1) = n + 1 then (Rf (j + 1) (j.2.trans hk)).collectedInto h hk else ⟨fun _ _ _ => 0⟩

include 𝒯 in
/-- The radii of the pairs of the constructions are half of the radii of the sets at which the new `𝐑`-terms are formed. -/
theorem radii_lt : 0 < Φ.c.fR / 4 * Φ.c.α₀ (n + 1) ∧ 0 < Φ.c.fR / 4 * Φ.c.α₁ (n + 1) ∧ Φ.c.fR / 4 * Φ.c.α₀ (n + 1) < Φ.c.fR / 2 * Φ.c.α₀ (n + 1) ∧
    Φ.c.fR / 4 * Φ.c.α₁ (n + 1) < Φ.c.fR / 2 * Φ.c.α₁ (n + 1) := by
  have h0 := 𝒯.spaces_new.pos₀
  have h1 := 𝒯.spaces_new.pos₁
  exact ⟨by linarith only [h0], by linarith only [h1], by linarith only [h0], by linarith only [h1]⟩

/-- **The new `𝐑`-terms**, formed at the pairs with radii less than `½f_Rα_{·,n+1}`. -/
def Rn : RTermFamily N (C.pi (n + 1) hk) := FluctStepRead.newR 𝒯.X₁ (𝒲.pot hk) hk (FluctStep.createdInput 𝒯.old 𝒯.source 𝒯.nums)
  Φ.Q₀.one_le_Br (Φ.c.fR / 2 * Φ.c.α₀ (n + 1)) (Φ.c.fR / 2 * Φ.c.α₁ (n + 1)) (C.r (n + 1) hk)

end TorusStep

/-- **The families of `𝐑`-terms with that of the scale `m`.** -/
def newRf (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) (m : ℕ) (hm : m ≤ C.k) (Rn : RTermFamily N (C.pi m hm)) : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj) :=
  fun j hj => if h : j = m then h ▸ Rn else Rf j hj

omit [NeZero N] in
theorem newRf_self (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) {m : ℕ} (hm : m ≤ C.k) (Rn : RTermFamily N (C.pi m hm)) : newRf Rf m hm Rn m hm = Rn := by
  simp [newRf]

omit [NeZero N] in
theorem newRf_of_ne (Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)) {m : ℕ} (hm : m ≤ C.k) (Rn : RTermFamily N (C.pi m hm)) {j : ℕ} (hj : j ≤ C.k) (h : j ≠ m) :
    newRf Rf m hm Rn j hj = Rf j hj := by
  simp [newRf, h]

end CoreLean.WilsonLoop

end
