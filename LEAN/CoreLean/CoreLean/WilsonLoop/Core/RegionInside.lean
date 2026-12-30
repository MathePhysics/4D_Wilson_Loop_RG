module

public import CoreLean.WilsonLoop.Core.StepDensityGaps
public import CoreLean.WilsonLoop.Core.RegionOutside
public import CoreLean.WilsonLoop.Core.RegionCreated
public import CoreLean.WilsonLoop.Core.RegionPotentials
public import CoreLean.WilsonLoop.Core.RegionIdentity
public import CoreLean.WilsonLoop.Core.RegionExponent
public import CoreLean.WilsonLoop.Core.RegionLocalised
public import CoreLean.WilsonLoop.Core.RegionCreated
public import CoreLean.WilsonLoop.Core.ObjsIndependence
public import CoreLean.WilsonLoop.Core.ObjsIndependence

@[expose] public section

/-!
# The numbers `P(X)` well inside the region

Core, the proof of `thm:step-density` (`BALABAN_CORE.tex`): for a set `X` in `Λ_{n+1}^{∼-1}` the number `P(X)` is the sum of the new regular terms and of the new `𝐑`-term.

* `IsRegionStep.pairArgs_background`: the background of a good field on a set in `Λ_{n+1}` consists of arguments of the old regular terms of the step on the torus.
* `exists_objs_cast`, `innerE_cast`: the objects and the inner term at equal numbers and backgrounds.
* `RegionObjs.Vb_inside`: the potentials of the localised action at the domains in `X` are those of the step on the inner region.
* `RegionObjs.Vr_inside`: the potentials of the old terms there are those of the `𝐑`-terms which are collected after the step.
* `RegionObjs.innerE_eq`: the inner integral at `X` is the sum of the regular terms and of the created `𝐑`-term of the step on the inner region.
* `RegionObjs.created_eq`: without the regular terms the inner integral is the new `𝐑`-term of the step on the torus.
* `RegionObjs.inside_eq`: well inside `Λ_{n+1}` the number `P(X)` is the sum of the new regular terms and of the new `𝐑`-term.
-/

open Set Filter MeasureTheory

open scoped Classical Matrix Matrix.Norms.L2Operator Topology ENNReal NNReal

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators BlockFormDirichlet BlockFormDirichlet.LayerBump
open Cubes CubeGrid Blocks
open DensityTerm.ComponentForm HistoryTests CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}

/-! ### Equal data -/

/-- The objects at equal numbers and backgrounds. -/
theorem exists_objs_cast {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
    {U U' : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ B' κp' c₁₂' C₁₉' a₃' a₅' αb' C₁₇' : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
    (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) (hU : U = U')
    (h : B = B' ∧ κp = κp' ∧ c₁₂ = c₁₂' ∧ C₁₉ = C₁₉' ∧ a₃ = a₃' ∧ a₅ = a₅' ∧ αb = αb' ∧ C₁₇ = C₁₇') :
    ∃ O' : StepObjs hG rM F hj hmw' hC ΩD Q U' γ B' κp' c₁₂' C₁₉' a₃' a₅' αb' C₁₇', ∀ q g A T Φ hT Y, layerPot O' q g A T Φ hT Y = layerPot O q g A T Φ hT Y := by
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
  subst hU
  exact ⟨O, fun _ _ _ _ _ _ _ => rfl⟩

/-- The domains of the terms at a domain `Y` whose cubes lie in `X` are among those of the terms in `X`. -/
theorem _root_.CoreLean.WalkFamilies.FluctStep.CreatedInput.mem_on_of_hat {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ} {ρ : RefNumbers} {α₀ α₁ E₀ : ℝ} {𝔫 : FluctNums}
    {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} {X : FluctStep 𝔫 𝒢 𝒞} {F : WalkNums} {Q : PairSetting hG 𝒢.S} {U₀ : Config N (SequenceAverages.N0 𝒢.S)} {γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
    {O : StepObjs hG 𝔫.rM F 𝒢.step.lt_k X.hmw X.hC 𝒢.ΩD Q U₀ γ Bv κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} (I : X.CreatedInput O) {Y : Finset (scaleGrid 𝒢.S n).Idx} {Z : Finset (scaleGrid 𝒢.S (n + 1)).Idx} (hY : coarseSet 𝒢.S 𝒢.step.lt_k Y ⊆ Z) {i : FinerIdx 𝒢.step.lt_k.le} (hi : i.hat ⊆ Y) :
    i ∈ I.on Z ↔ i ∈ I.T :=
  ⟨fun k => (FluctStep.CreatedInput.mem_on.1 k).1, fun k => FluctStep.CreatedInput.mem_on.2 ⟨k, (Contracted.Grid.prime_mono (Contracted.Grid.tilde_mono (Contracted.Grid.tilde_mono hi))).trans hY⟩⟩

/-- The inner term at equal sets of cubes, bonds, thresholds, and backgrounds. -/
theorem innerE_cast {hG : G.LieInput} {S : SeqDom} {n mw : ℕ} {rM γ CD : ℝ} {F : ActNums} {hj : n + 1 ≤ S.k} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Λ Λ₁ : Finset (scaleGrid S (n + 1)).Idx}
    {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {Sb Sb' : Set (Bd S n)} {r t t' κ E₀ ε : ℝ} {X₀ : Finset (scaleGrid S (n + 1)).Idx}
    {U U' : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))} {w : Pr → QuadCoord hG (S := walkSeq S n mw hmw hC)} {f : Pr → LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ}
    {V : Finset (scaleGrid S n).Idx → Pr → Fd N S n → ℂ} (e0 : Λ = Λ₁) (e1 : Sb = Sb') (e2 : t = t') (e3 : U = U') (ht : 0 < t) (ht' : 0 < t')
    (hP : IsPot G Λ Sb 𝓛 κ E₀ ε (5 / 3 * t) (A.innerV Sb r X₀ U w f V)) :
    ∃ hP' : IsPot G Λ₁ Sb' 𝓛 κ E₀ ε (5 / 3 * t') (A.innerV Sb' r X₀ U' w f V), ∀ l X', A.innerE Sb r X₀ U w f ht hP l X' = A.innerE Sb' r X₀ U' w f ht' hP' l X' := by
  subst e0 e1 e2 e3
  exact ⟨hP, fun _ _ => rfl⟩

/-- An inner system at equal bonds, thresholds, and backgrounds. -/
theorem isInnerSystem_cast {hG : G.LieInput} {S : SeqDom} {n mw : ℕ} {rM γ CD : ℝ} {F : ActNums} {hj : n + 1 ≤ S.k} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr} {Sb Sb' : Set (Bd S n)} {r CA t t' T₂ η : ℝ} {X₀ : Finset (scaleGrid S (n + 1)).Idx}
    {U U' : Config N (SequenceAverages.N0 (walkSeq S n mw hmw hC))} {w : Pr → QuadCoord hG (S := walkSeq S n mw hmw hC)} {f : Pr → LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ}
    (e1 : Sb = Sb') (e2 : t = t') (e3 : U = U') (h : A.IsInnerSystem Sb r X₀ 𝓛 CA t T₂ η U w f) : A.IsInnerSystem Sb' r X₀ 𝓛 CA t' T₂ η U' w f := by
  subst e1 e2 e3
  exact h

/-- The old terms of the couplings do not change with the form of the geometry. -/
theorem couplings_cast_T {hG : G.LieInput} {k n mM : ℕ} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc α₀ α₁ E₀ : ℝ} {ρ : RefNumbers}
    {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} (e : 𝒢 = 𝒢') (𝒞 : StepCouplings ρ 𝒢' α₀ α₁ E₀) :
    HEq (cast (congrArg (fun 𝒢 => StepCouplings ρ 𝒢 α₀ α₁ E₀) e.symm) 𝒞).T 𝒞.T := by
  subst e
  rfl

section Notation

set_option quotPrecheck false in
set_option hygiene false in
local notation "S₀" => refStep T Ω R Λ
set_option quotPrecheck false in
set_option hygiene false in
local notation "ℓn" => stepLabel T Ω R Λ
set_option quotPrecheck false in
set_option hygiene false in
local notation "eN" => (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0
set_option quotPrecheck false in
set_option hygiene false in
local notation "kR" => C.R (n + 1) / 8 + 1
set_option quotPrecheck false in
set_option hygiene false in
local notation "Sbn" => (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds

variable {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {D : DensityCouplings N C} {t : CoreTerm C G n} {f : t.ComponentForm}
  {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk}
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}

set_option quotPrecheck false in
set_option hygiene false in
local notation "𝒮" => fun y : goodFields f hT Ω R Λ t' Q => fieldStep hT y.1

/-- The backgrounds are arguments of equal families. -/
theorem bgArgs_congr {S : SeqDom} {hG : G.LieInput} {Q : PairSetting hG S} {n : ℕ} {α₀ α₁ E₀ κ : ℝ} {OD : OldTermData S n} {T T' : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ} (hT : ∀ j, T j = T' j)
    {U U' : Config N (SequenceAverages.N0 S)} (hU : U = U') (h : BgArgs OD T U) : BgArgs OD T' U' := by
  obtain rfl : T = T' := funext hT
  subst hU
  exact h

namespace IsRegionStep

variable {hn₀ : n ≤ Φ.D₀.toSeqDom.k} (h : IsRegionStep 𝒲 D f T t' Ω R Λ) {Q : Set (t.stepTermField Φ.c f T Ω R Λ)}
  (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (y : goodFields f h.split.reference Ω R Λ t' Q)

include hQ in
/-- **The background of a good field on a set in `Λ_{n+1}` consists of arguments of the old regular terms** of the step on the torus. -/
theorem pairArgs_background (ht : Φ.IsStepTerm hn₀ Rf D t) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)) {E₀ κ : ℝ} {T₁ : ∀ j : ℕ, OldFamily (S := Φ.D₀.toSeqDom) Φ.Q₀ j Φ.c.ᾱ₀ Φ.c.ᾱ₁ E₀ κ}
    (hT : ∀ j, 1 ≤ j → j ≤ n → (fun X => (T₁ j).dom.arg X) = moveArgs Φ.Q₀ j (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) j)) (OD : OldTermData Φ.D₀.toSeqDom n)
    {A : Finset (Site C.size)} (hA : A ⊆ (stepLabel T Ω R Λ).Λ (n + 1)) {Z : Set (Tor (ellT C.L C.mT))} (hZ : Z = C.toScales.toTorus A) {U : Config N (SequenceAverages.N0 Φ.D₀.toSeqDom)}
    (hU : U = (fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0) :
    PairArgs OD T₁ Z (currentPair Φ.D₀.toSeqDom Φ.c.hG Z U) (restrictSupport Φ.D₀.toSeqDom (RetainedSmallField.fineSet Φ.D₀.toSeqDom Z) U) := by
  subst hU hZ
  have h1 := (strict_below_of_isLayerCritical 𝒲 (h.isLayerCritical_supportBackground hQ y ht) (le_refl (n + 1)) A).1
  rw [Finset.inter_eq_left.2 (hA.trans ((stepLabel T Ω R Λ).Λ_subset_support (Nat.succ_pos n) le_rfl))] at h1
  have hsep := isSeparated_step (T := T) (R := R) (Λ := Λ) 𝒲 (le_refl (n + 1)) (P := ⟨n + 1, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω, C.toScales.toTorus A,
    (fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0, _root_.CoreLean.current (aC Φ.D₀.toSeqDom) Φ.c.hG ((fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0),
    (fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0⟩) rfl rfl
  exact (𝒲.classes.openClassData hk.le fun j hj h1 h2 => hRf j hj h1 h2.le).pairArgs_of_large 𝒲.classes.le_L 𝒲.classes.valid (fun i hi => 𝒲.classes.third₀ i (hi.trans hk.le))
    (fun i hi => 𝒲.classes.third₁ i (hi.trans hk.le)) hT OD (h1.large 𝒲.classes.valid hsep) (isInterior_step (T := T) (R := R) 𝒲 (le_refl (n + 1)) hA rfl rfl rfl) hsep rfl

end IsRegionStep

namespace RegionObjs

variable {h : IsRegionStep 𝒲 D f T t' Ω R Λ} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {ω₀ : goodFields f h.split.reference Ω R Λ t' Q}
  [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ} {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba h.split.reference t' Q ω₀)

local notation "𝗍" => Φ.s.ϑ n / Φ.s.g n

variable (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (y : goodFields f h.split.reference Ω R Λ t' Q)

include hQ in
/-- **The potentials of the localised action well inside the region** are those of the step on the inner region: the potential reads the field on the bonds of the domain, where the outer field
vanishes, and it is the same for the two steps. -/
theorem Vb_inside (i : o.Inner) (hi : o.IsGoodInner i) (hsp : (i.X y).SpaceRadii Φ.Q₀.Br Φ.c.ᾱ₀ Φ.c.ᾱ₁) {X : Finset (scaleGrid (S₀).seqDom (n + 1)).Idx} (hX : (scaleGrid (S₀).seqDom (n + 1)).Conn X) (hXF : X ⊆ (i.X y).ΛF)
    {Y : Finset (scaleGrid (S₀).seqDom n).Idx} (hYc : (scaleGrid (S₀).seqDom n).Conn Y) (hY : coarseSet (S₀).seqDom ba.hj Y ⊆ X)
    {U : SupportedConfig (S₀).seqDom (fineSet (S₀).seqDom ((i.X y).gs X)) N} {K : Form2 N (SequenceAverages.N0 (S₀).seqDom)} {ψ : Form0 N (SequenceAverages.N0 (S₀).seqDom)} {p : Form1 N (SequenceAverages.N0 (S₀).seqDom)}
    (hrep : ((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') i.inner).StepRep Φ.Q₀.Br Φ.Q₀.one_le_Br ((i.X y).gs X) Φ.c.ᾱ₀ Φ.c.ᾱ₁ (((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') i.inner).bg ((i.X y).gs X)) U 0 K ψ p)
    (ha : PairArgs o.OD o.𝒞.T ((i.X y).gs X) (((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') i.inner).bg ((i.X y).gs X)) U)
    {B : Fd N (S₀).seqDom n} (hB : B ∈ SmallFd G (WalkFamilies.S₀ (S₀).seqDom n (bStarΛ (S₀).seqDom n (gset (S₀).seqDom (n + 1) ba.Λ')) Y) (5 / 3 * 𝗍)) :
    o.Vb y Y (B + Ao y) = ((𝒲.pot hk).Vb ((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') i.inner) (i.𝒞' y) (gset (S₀).seqDom n Y)).V B := by
  have hu := ba.nums
  have hg0 := (𝒲.split n hk).hyp.g_pos
  obtain ⟨hargs, hcg⟩ := bgArgs_cast (o.geo_eq y) (o.𝒞.withBg (o.Dy y) (o.small y)) (o.args y)
  have hcg' : (o.coup y).g = Φ.s.g n := hcg.trans o.𝒞_g
  obtain ⟨hc₁, hc₂⟩ := couplings_cast (o.geo_eq y) (o.𝒞.withBg (o.Dy y) (o.small y))
  have hcT : @Eq (∀ j : ℕ, OldFamily (S := (S₀).seqDom) o.Qp j Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ Φ.c.κ) (o.coup y).T o.𝒞.T := eq_of_heq (α := ∀ j : ℕ, OldFamily (S := (S₀).seqDom) o.Qp j Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ Φ.c.κ) (couplings_cast_T (o.geo_eq y) (o.𝒞.withBg (o.Dy y) (o.small y)))
  have hiT : @Eq (∀ j : ℕ, OldFamily (S := (S₀).seqDom) o.Qp j Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ Φ.c.κ) (i.𝒞' y).T o.𝒞.T := funext fun j => hi.T_eq y j
  have e0 : o.Vb y Y (B + Ao y) = ((𝒲.potO hk).Vb (o.geo y) (o.coup y) (gset (S₀).seqDom n Y)).V (B + Ao y) :=
    (congrFun (congrFun (eq_of_heq (α := Finset (scaleGrid (S₀).seqDom n).Idx → Fd N (S₀).seqDom n → ℂ) (bgPotential_congr (𝒲.potO hk) (o.geo_eq y) (o.𝒞.withBg (o.Dy y) (o.small y)))) Y) (B + Ao y)).symm
  -- the outer field vanishes on the bonds of the domain
  have hiS := HistoryTests.BoundaryChangeStep.innerSet_eq (S := S₀) ba.mem_Λ'
  have hAo := o.outerField_mem (h := h) hQ y
  rw [hiS] at hAo
  have hz := (i.X y).zcond hXF hX
  have hYI := FluctStep.yIn_of_covers (X := i.X y) hYc subset_rfl hY
  have hYX : gset (S₀).seqDom n Y ⊆ (i.X y).gs X := Set.subset_union_left.trans hYI.2
  have hYF : gset (S₀).seqDom n Y ⊆ gset (S₀).seqDom (n + 1) ba.Λ' := hYX.trans hz.1
  have hB' : B ∈ SmallFd G (bStarΛ (S₀).seqDom n (gset (S₀).seqDom (n + 1) ba.Λ')) (5 / 3 * 𝗍) := ⟨hB.1, fun μ x hx => hB.2.1 μ x fun h' => hx h'.1, hB.2.2⟩
  have hreal : (o.geo y).IsRealField (o.coup y).g ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) (B + Ao y) :=
    isRealField_add (𝒢 := o.geo y) (𝒞 := o.coup y) (𝔫 := 𝒲.𝔫.withThreshold ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n)) (Λ' := ba.Λ') rfl hu.parts.εf_pos (by rw [hcg']; exact hu.parts.in_le) (by rw [hcg']; exact hu.parts.out_le) hAo hB'
  have hgt : Φ.s.g n * (5 / 3 * 𝗍) = 5 / 3 * Φ.s.ϑ n := by field_simp
  have hbd : Φ.s.g n * ‖B‖ < 5 / 3 * Φ.s.ϑ n := by
    rw [← hgt]
    have h0 : 0 < 5 / 3 * 𝗍 := mul_pos (by norm_num) i.t_pos
    exact mul_lt_mul_of_pos_left ((pi_norm_lt_iff h0).2 fun μ => (pi_norm_lt_iff h0).2 fun x => hB'.2.2 μ x) hg0
  have hB₀ : (o.geo y).IsRealField (o.coup y).g (5 / 3 * Φ.s.ϑ n) B := by
    rw [hcg']
    exact ⟨⟨fun μ x hx => hB'.2.1 μ x fun h' => hx h'.1, fun μ x => G.lie_subset_lieC (hB'.1 μ x), hbd⟩, hB'.1⟩
  have hrealB : (o.geo y).IsRealField (o.coup y).g ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) B := ⟨⟨hB₀.1.supp, hB₀.1.lieC, by rw [hcg']; exact hbd.trans_le (hgt.symm.trans_le hu.parts.in_le)⟩, hB₀.2⟩
  have hB₁ : ((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') i.inner).IsRealField (i.𝒞' y).g (5 / 3 * Φ.s.ϑ n) B := by
    rw [hi.g_eq y]
    exact ⟨⟨fun μ x hx => hB'.2.1 μ x hx, fun μ x => G.lie_subset_lieC (hB'.1 μ x), hbd⟩, hB'.1⟩
  have hne : (gset (S₀).seqDom n Y).Nonempty := by
    obtain ⟨c, hc⟩ := hYc.nonempty
    exact ⟨_, Set.mem_iUnion₂.2 ⟨c, hc, refSite_mem_cell (S₀).seqDom n c⟩⟩
  have e1 := (𝒲.pots n).Vb_congr (𝒲.thrO_pos n hk) (𝒲.thrO_le n hk) (𝒢 := o.geo y) (𝒞 := o.coup y) hargs (Y := gset (S₀).seqDom n Y) ⟨hYI.1, hne.mono fun x hx => ⟨hx, i.inner.sub (hYF hx)⟩⟩ hreal hrealB (fun μ x hx hx' => (congrArg (B μ x + ·) (hAo.2.1 μ x fun h' => h'.2 ⟨h'.1, hYF hx, hYF hx'⟩)).trans (add_zero _))
  have e2 := (𝒲.pots n).Vb_onRegion (𝒲.thr_pos n hk) (𝒲.thr_le n hk) (hst := o.hst y) (hL := 𝒲.L_eq) (hQ := o.hQp) (hNt := o.hNt) (hin := i.inner) (𝒞 := i.𝒞' y) (𝒞' := o.coup y) (hcg'.trans (hi.g_eq y).symm)
    (fun j h1 h2 => (congrFun hc₂ j).trans ((o.𝒞_β j h1 h2).trans (hi.β_eq y j h1 h2).symm)) (fun j h1 h2 => (congrArg OldFamily.E (hi.T_eq y j)).trans (o.𝒞_T j h1 h2)) (fun j h1 h2 => (congrFun (eq_of_heq (α := ℕ → TermFamily (N := N) (S₀).seqDom) hc₁) j).trans (o.𝒞_T j h1 h2)) Φ.Q₀.one_le_Br o.Qp_Br.ge ((hsp.radii_of Φ.Q₀.one_le_Br).loc Φ.Q₀.one_le_Br) hz (⟨hz.1.trans i.inner.sub, hz.2.1, hz.2.2⟩) hYI hrep ((congrArg (fun 𝒯 : (∀ j : ℕ, OldFamily (S := (S₀).seqDom) o.Qp j Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ Φ.c.κ) => PairArgs o.OD 𝒯 (gset (S₀).seqDom n Y) (((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') i.inner).bg ((i.X y).gs X)) U) hiT).mpr (ha.anti hYX)) ((congrArg (fun 𝒯 : (∀ j : ℕ, OldFamily (S := (S₀).seqDom) o.Qp j Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ Φ.c.κ) => PairArgs o.OD 𝒯 (gset (S₀).seqDom n Y) (((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') i.inner).bg ((i.X y).gs X)) U) hcT).mpr (ha.anti hYX)) hB₁ hB₀
  exact e0.trans (e1.trans e2)

/-- **The potentials of the old terms well inside the region** are those of the `𝐑`-terms which are collected after the step, at the pair of the background. -/
theorem Vr_inside (i : o.Inner) (hi : o.IsGoodInner i) {X : Finset (C.pi (n + 1) hk).Idx} (hXΩ : (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).Ω (n + 1)) {Y : Finset (scaleGrid (S₀).seqDom n).Idx}
    (hY : coarseSet (S₀).seqDom ba.hj Y ⊆ (X : Finset (stepGrid (S₀).seqDom ba.hj).Idx)) {T' : Finset (FinerIdx (S := (S₀).seqDom) (Nat.le_of_succ_le ba.hj))}
    (hmem : ∀ j : FinerIdx (S := (S₀).seqDom) (Nat.le_of_succ_le ba.hj), j.hat ⊆ Y → (j ∈ T' ↔ IsConn j.2 ∧ 1 ≤ (j.1 : ℕ) ∧ n < j.1 + Φ.c.collection.depth C j.1))
    {f' : FinerIdx (S := (S₀).seqDom) (Nat.le_of_succ_le ba.hj) → Form1 N (SequenceAverages.N0 (S₀).seqDom) → ℂ}
    (hf : f' = fun j => pairFn (S₀).P.hG (WilsonLoop.quadPair (S := (S₀).seqDom) (i.X y).qBg) ((t.action.rFam (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) j).onPairs j.2))
    (hT' : ∀ j ∈ T', Cubes.IsConn j.2 ∧ FormReads j.dom (f' j)) (A : Fd N (S₀).seqDom n) : o.Vr i y Y A = layerPot (i.O y) (i.X y).qBg (i.𝒞' y).g A T' f' hT' Y := by
  have hU₀ : (o.geo y).D.U = (o.Dy y).U := eq_of_heq (stepGeometry_U_heq (o.geo_eq y))
  have hq : (i.X y).qBg = (⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ : Quad ba.walk N) := hU₀ ▸ pt_bgW (T := ba.walk) (S₀).P.hG (o.geo y).D.U_G
  have hg : o.𝒞.g = (i.𝒞' y).g := o.𝒞_g.trans (hi.g_eq y).symm
  exact (HistoryTests.BoundaryChangeStep.densityRest_inside (S := fieldStep h.split.reference ω₀.1) (hj := ba.hj) (hmw' := ba.hmw) (hC := ba.hC) (o.hst ω₀) 𝒲.L_eq o.Qp o.hQp o.OD o.hNt o.𝒞 ht.isTerm ba.fifteen_le ba.eleven_le ba.hΩ ba.lam ba.Ωb (i.O y)
    ht.nested hXΩ hY (Fl y) (t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) (hb y) A hmem hq hf hT').trans (congrArg (fun g => layerPot (i.O y) (i.X y).qBg g A T' f' hT' Y) hg)

variable (hba : ba.IsGood)

include hQ hba in
/-- **The inner integral well inside the region** is the sum of the regular terms and of the created `𝐑`-term of the step on the inner region, for every input with the `𝐑`-terms which are
collected after the step (`prop:inner-exponent`, at a pair of the space). -/
theorem innerE_eq (i : o.Inner) (hi : o.IsGoodInner i) (hP : ∀ y, o.IsInnerPot i y) (hsp : (i.X y).SpaceRadii Φ.Q₀.Br Φ.c.ᾱ₀ Φ.c.ᾱ₁) {X : Finset (C.pi (n + 1) hk).Idx} (hX : IsConn X)
    (hXΛ : (C.pi (n + 1) hk).unionSites X ⊆ (C.r (n + 1) hk).unionSites (shrink 1 Λ)) (hXF : (X : Finset (scaleGrid (S₀).seqDom (n + 1)).Idx) ⊆ (i.X y).ΛF) {Bv' κp' c₁₂' C₁₉' a₃' a₅' αb' C₁₇' : ℝ}
    {O₂ : StepObjs (S₀).P.hG 𝒲.𝔫.rM 𝒲.F (S := (S₀).seqDom) ba.hj ba.hmw ba.hC (S₀).seqDom.collarDomain o.Qp (o.geo y).D.U 𝒲.𝔫.γ Bv' κp' c₁₂' C₁₉' a₃' a₅' αb' C₁₇'}
    (hO₂ : ∀ q g A T Φ hT Y, layerPot O₂ q g A T Φ hT Y = layerPot (i.O y) q g A T Φ hT Y) (I : (i.X y).CreatedInput O₂) (htI : I.t = 𝗍)
    (hIf : ∀ j ∈ I.T, I.f j = (t.action.rFam (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) j).onPairs j.2)
    (hIT : ∀ j, j ∈ I.T ↔ IsConn j.2 ∧ 1 ≤ (j.1 : ℕ) ∧ n < j.1 + Φ.c.collection.depth C j.1)
    (ha : PairArgs o.OD o.𝒞.T ((i.X y).gs X) (((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') i.inner).bg ((i.X y).gs X)) (restrictSupport (S₀).seqDom (fineSet (S₀).seqDom ((i.X y).gs X)) (o.geo y).D.U))
    (hdom : ((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') i.inner).bg ((i.X y).gs X) ∈ FluctStep.createdDom I X) :
    ba.A.innerE ((S₀).innerSet Λ) ba.u.rr Finset.univ (o.Dy y).U (i.w y) (i.fd y) i.t_pos (hP y) (i.l y) (X : Finset (stepGrid (S₀).seqDom ba.hj).Idx) =
      (i.X y).E (𝒲.pot hk) X + FluctStep.createdR (𝒲.pot hk) I hXF hX (((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') i.inner).bg ((i.X y).gs X)) := by
  have hu := ba.nums
  have hU₀ : (o.geo y).D.U = (o.Dy y).U := eq_of_heq (stepGeometry_U_heq (o.geo_eq y))
  have hq : (i.X y).qBg = (⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ : Quad ba.walk N) := hU₀ ▸ pt_bgW (T := ba.walk) (S₀).P.hG (o.geo y).D.U_G
  have hbs : (S₀).innerSet Λ = bStarΛ (S₀).seqDom n (gset (S₀).seqDom (n + 1) ba.Λ') := HistoryTests.BoundaryChangeStep.innerSet_eq (S := S₀) ba.mem_Λ'
  have hΛF : ba.Λ' = (i.X y).ΛF := (cubesIn_gset (S := (S₀).seqDom) ba.hj ba.Λ').symm
  obtain ⟨hP', e⟩ := innerE_cast (S := (S₀).seqDom) ba.A hΛF hbs htI.symm hU₀.symm i.t_pos I.t_pos (hP y)
  refine (e _ _).trans ?_
  have hz := (i.X y).zcond hXF hX
  -- the background is a representative
  obtain ⟨K, ψ, p, hrep⟩ := hsp.exists_stepRep Φ.Q₀.one_le_Br 𝒲.newR.1 (𝒲.γR_le.trans 𝒲.newR.2.2.2.2.2.1)
    (((𝒲.pot hk).clauses ((o.geo y).onRegion (gset (S₀).seqDom (n + 1) ba.Λ') i.inner)).2.2.2.2.2.1 (n + 1) (Nat.succ_pos n) le_rfl ((i.X y).gs X) hz.2.1 (hz.1.trans i.inner.sub) Φ.Q₀.Br Φ.Q₀.one_le_Br Φ.c.ᾱ₀ Φ.c.ᾱ₁
      (half_le_self hsp.pos₀.le) hsp.pos₁)
  -- the constants of the inner systems
  obtain ⟨J, -, -⟩ := hu.parts.inner (S := (S₀).seqDom) (T := ba.walk) (Dd := ba.u.Dd) (rr := ba.u.rr) rfl rfl rfl rfl hu.Dd_ge hu.rr_ge
  -- the outer field vanishes near `X`
  have hfd : ∀ c, WalkFamilies.cm c ∈ ba.A.nearX (bStarΛ (S₀).seqDom n (gset (S₀).seqDom (n + 1) ba.Λ')) ba.u.rr X → i.fd y (i.l y) c = 0 := fun c hc => by
    rw [hi.fd_l y]
    refine HistoryTests.BoundaryChangeStep.dataOf_eq_zero_of_mem_nearX (S := S₀) ba.A h.Λ_sub_shrink hXΛ (hu.diam_le ba.walk rfl rfl) ?_ _ hc
    have h1 := hu.tt_le
    have h2 := ba.eleven_le
    calc ba.u.tt + 1 ≤ (C.R (n + 1) / 8 + 1) * (C.M * C.L) := h1
      _ ≤ C.R (n + 1) * (C.M * C.L) := Nat.mul_le_mul_right _ (by omega)
      _ = C.M * C.R (n + 1) * C.L := by ring
  refine FluctStep.innerE_eq_E_add_createdR (X := i.X y) (𝒱 := 𝒲.pot hk) (I := I) (isInnerSystem_cast ba.A hbs htI.symm hU₀.symm (hi.sys y)) (Finset.subset_univ _) hXF hX J.CA_ge hP' (hi.l_mem y)
    ((congrArg (fun U => @WalkFamilies.pt N G (S₀).P.hG ba.walk U (i.w y (i.l y))) hU₀).trans ((hi.pt_l y).trans hq.symm)) hfd Φ.Q₀.one_le_Br o.Qp_Br.ge (hsp.radii_of Φ.Q₀.one_le_Br) hrep hdom rfl fun Y hYc hY B hB => ?_
  rw [htI] at hB
  have hXΩ : (C.pi (n + 1) hk).unionSites X ⊆ (ℓn).Ω (n + 1) := by
    refine (hXΛ.trans (unionSites_mono (shrink_subset 1 Λ))).trans (Subset.trans ?_ ((ℓn).Λ_subset_Ω (n + 1)))
    rw [Label.step_Λ_succ, h.newΛ_eq]
  have hAo := o.outerField_mem (h := h) hQ y
  rw [hbs] at hAo
  have hYF : gset (S₀).seqDom n Y ⊆ gset (S₀).seqDom (n + 1) ba.Λ' := (Set.subset_union_left.trans (FluctStep.yIn_of_covers (X := i.X y) hYc subset_rfl hY).2).trans hz.1
  have hL := ba.fifteen_le
  have h3L : 3 * C.L ≤ C.L ^ 𝒲.𝔫.mw := by
    have h1 : C.L * C.L ≤ C.L ^ 𝒲.𝔫.mw := by rw [← pow_two]; exact Nat.pow_le_pow_right C.L_pos (le_trans (by norm_num) hu.mw_ge)
    exact (Nat.mul_le_mul_right C.L (le_trans (by norm_num) hL)).trans h1
  have hlev : ∀ l, 4 * hS (S₀).seqDom + 4 ≤ nn (hS (S₀).seqDom) (S₀).seqDom.mT (S₀).seqDom.k l := fun l => by
    have h1 : 2 * hS (S₀).seqDom + 1 = C.L := (SequenceAverages.L_eq (S₀).seqDom).symm
    have h2 : C.L ^ C.mT ≤ C.L ^ ((S₀).seqDom.mT + ((S₀).seqDom.k - l)) := Nat.pow_le_pow_right C.L_pos (Nat.le_add_right _ _)
    have h3 := 𝒲.wide
    have h4 : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (Nat.ne_zero_of_lt hu.mw_lt) _
    unfold nn
    rw [h1]
    omega
  have hF : ∀ j ∈ I.on (X : Finset (scaleGrid (S₀).seqDom (n + 1)).Idx),
      FluctStep.bgFn (i.X y) I j = pairFn (S₀).P.hG (WilsonLoop.quadPair (S := (S₀).seqDom) (i.X y).qBg) ((t.action.rFam (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) j).onPairs j.2) :=
    fun j hj => congrArg (pairFn (S₀).P.hG (WilsonLoop.quadPair (S := (S₀).seqDom) (i.X y).qBg)) (hIf j (FluctStep.CreatedInput.mem_on.1 hj).1)
  have hTr : ∀ j ∈ I.on (X : Finset (scaleGrid (S₀).seqDom (n + 1)).Idx),
      Cubes.IsConn j.2 ∧ FormReads j.dom (pairFn (S₀).P.hG (WilsonLoop.quadPair (S := (S₀).seqDom) (i.X y).qBg) ((t.action.rFam (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) j).onPairs j.2)) :=
    fun j hj => ⟨(FluctStep.bg_reads (X := i.X y) (I := I) _ j hj).1, hF j hj ▸ (FluctStep.bg_reads (X := i.X y) (I := I) _ j hj).2⟩
  have hVr : ∀ B : Fd N (S₀).seqDom n, o.Vr i y Y (B + Ao y) = layerPot O₂ (i.X y).qBg (i.𝒞' y).g B (I.on (X : Finset (scaleGrid (S₀).seqDom (n + 1)).Idx)) (FluctStep.bgFn (i.X y) I) (FluctStep.bg_reads (X := i.X y) (I := I) _) Y := fun B =>
    (o.Vr_inside (h := h) y i hi hXΩ hY (fun j hj => (I.mem_on_of_hat hY hj).trans (hIT j)) rfl hTr (B + Ao y)).trans
      (((hO₂ _ _ _ _ _ _ _).symm.trans (layerPot_congr_on (S := (S₀).seqDom) _ _ _ _ (fun j hj => (hF j hj).symm) _ _ _)).trans (layerPot_congr_data (S := (S₀).seqDom) h3L (by norm_num : 8 ≤ 27) hlev _
        (fun μ x hx hx' => (congrArg (B μ x + ·) (hAo.2.1 μ x fun h' => h'.2 ⟨h'.1, hYF hx, hYF hx'⟩)).trans (add_zero _)) _ _ _))
  exact congrArg₂ (fun a b : ℂ => a + b) (o.Vb_inside (h := h) hQ y i hi hsp hX hXF hYc hY hrep ha hB) (hVr B)

include hQ hba in
/-- **The created `𝐑`-term well inside the region**: the inner integral without the regular terms is the new `𝐑`-term of the step on the torus at the pair of the background. -/
theorem created_eq (𝒯 : TorusStep 𝒲 hk Rf D) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)) (i : o.Inner) (hi : o.IsGoodInner i) (hP : ∀ y, o.IsInnerPot i y)
    {X : Finset (C.pi (n + 1) hk).Idx} (hX : IsConn X) (hXΛ : (C.pi (n + 1) hk).unionSites X ⊆ (C.r (n + 1) hk).unionSites (shrink 1 Λ)) :
    ((ba.A.innerE ((S₀).innerSet Λ) ba.u.rr Finset.univ (o.Dy y).U (i.w y) (i.fd y) i.t_pos (hP y) (i.l y) (X : Finset (stepGrid (S₀).seqDom ba.hj).Idx) - (i.X y).E (𝒲.pot hk) X).re : ℂ) =
      𝒯.Rn X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ (fieldStep h.split.reference y.1).background.toConfig) := by
  classical
  have hU₀ : (o.geo y).D.U = (o.Dy y).U := eq_of_heq (stepGeometry_U_heq (o.geo_eq y))
  have hU : (o.geo y).D.U = (fieldStep h.split.reference y.1).supportBackground.toConfig.cast eN := hU₀.trans (o.Dy_U y)
  have hU₁ : (o.Dy y).U = (o.geo y).D.U := hU₀.symm
  have O₀ : {O₀ : StepObjs (S₀).P.hG 𝒲.𝔫.rM 𝒲.F (S := (S₀).seqDom) ba.hj ba.hmw ba.hC (S₀).seqDom.collarDomain o.Qp (o.Dy y).U 𝒲.𝔫.γ ba.u.Bv ba.u.κp ba.u.c₁₂ ba.u.C₁₉ ba.u.a₃ ba.u.a₅ ba.u.αb ba.u.C₁₇ //
      ∀ q g A T Φ hT Y, layerPot O₀ q g A T Φ hT Y = layerPot (i.O y) q g A T Φ hT Y} := ⟨i.O y, fun _ _ _ _ _ _ _ => rfl⟩
  obtain ⟨O₂, hO₂⟩ := exists_objs_cast O₀.1 hU₁ ba.nums.objs_eq
  have hg : 𝒯.𝒞₁.g = (i.𝒞' y).g := 𝒯.g₁.trans (hi.g_eq y).symm
  have hχ : ∀ b b', 𝒯.X₁.cut.χ b' = (i.X y).cut.χ b := fun b b' => funext fun s => (𝒯.cut₁ b' s).trans (hi.cut y b s).symm
  have hβ : ∀ j, 1 ≤ j → j ≤ n → 𝒯.𝒞₁.β j = (i.𝒞' y).β j := fun j h1 h2 => (𝒯.β₁ j h1 h2).trans (hi.β_eq y j h1 h2).symm
  have hT : ∀ j, 1 ≤ j → j ≤ n → ((i.𝒞' y).T j).E = regularTermFamily (ℓn).toDomainSeq (fun j hj =>
      (D.E j hj + D.Ec j hj)) j := fun j h1 h2 =>
    (congrArg OldFamily.E (hi.T_eq y j)).trans (o.𝒞_T j h1 h2)
  have hΛF : (i.X y).ΛF = ba.Λ' := cubesIn_gset (S := (S₀).seqDom) ba.hj ba.Λ'
  have hXF : (X : Finset (scaleGrid (S₀).seqDom (n + 1)).Idx) ⊆ (i.X y).ΛF := by
    rw [hΛF]
    exact (gset_subset_iff ba.hj).1 (HistoryTests.BoundaryChangeStep.gset_subset_of_unionSites_subset (S := S₀) ba.hj ba.mem_Λ' (hXΛ.trans (unionSites_mono (shrink_subset 1 Λ))))
  have hXF' : (X : Finset (scaleGrid Φ.D₀.toSeqDom (n + 1)).Idx) ⊆ 𝒯.X₁.ΛF := fun c _ => (gset_subset_iff (S := Φ.D₀.toSeqDom) hk).1
    ((subset_univ _).trans (𝒯.X₁.gset_ΛF.trans 𝒯.isTorus.Λ).superset) (Finset.mem_singleton_self c)
  have hsrc : (i.X y).StepSource O₂ 𝒯.tb 𝒯.Bb 𝒯.cΓ := by
    have hsz := ba.nums.sizes (S₀).seqDom rfl rfl ba.hj le_rfl 𝒲.wide (ba.nums.size_ge _ rfl rfl rfl rfl) ba.hmw ba.hC
    have ht0 := 𝒯.nums.t_pos
    have hrs := 𝒯.rs_le
    rw [𝒯.tb_eq] at ht0
    rw [𝒯.Bb_eq, 𝒯.cΓ_eq, 𝒯.tb_eq, 𝒲.rn.CB_eq]
    rw [hg] at ht0 hrs ⊢
    exact (FluctStep.exists_stepSource G Φ.c.hG G.isClosed_mats 𝒲.R₀ 𝒲.rn.h28 𝒲.𝔫.rM 𝒲.rn.rM_pos).choose_spec.choose_spec.choose_spec.2.2.2 (i.X y) O₂ rfl
      hsz le_rfl 𝒲.rn.C₁₉_nonneg 𝒲.rn.source_c (𝒲.rn.ccube_le.trans (by norm_num)) 𝒲.rn.RW_le 𝒲.rn.γ_pos
      (𝒲.rn.β_eq.ge.trans o.Qp_βd.ge) 𝒲.rn.cGam_le le_rfl ht0 (hrs.trans 𝒲.rn.rs_eq.le)
  let old₂ : OldRTerms Φ.c.hG (S₀).seqDom hk.le 𝒲.F.β Φ.c.κ 𝒯.mv.Λ fun j => Φ.c.ϱ j := OldRTerms.region (D' := Φ.D₀) (D := (ℓn).toDomainSeq) (hn := hk.le) 𝒯.old
  have hω : (C.L : ℝ) ^ 4 * layerOmega (S₀).seqDom 𝒲.F ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast C.L_pos) (by norm_num)) (Real.exp_pos _).le).trans (ba.nums.omega_le (S₀).seqDom rfl rfl le_rfl)
  let ν₁ : (i.X y).CreatedNums 𝒲.F 𝒲.rn.κp 𝒲.rn.c₁₂ 𝒲.rn.C₁₉ old₂.T 𝒯.mv 𝒯.Bb 𝒯.tb fun j => Φ.c.ϱ j :=
    createdNumsRegion (X := i.X y) (X' := 𝒯.X₁) hω hg hχ o.Qp_βd 𝒯.nums
  let I := FluctStep.createdInput old₂ hsrc ν₁
  have hZΩ : gset (S₀).seqDom (n + 1) X ⊆ Φ.D₀.toSeqDom.Ω (n + 1) := 𝒯.top ▸ Set.subset_univ _
  have hcorr : (regionStepMap (i.X y) 𝒯.X₁ (𝒲.pot hk) o.Qp_Br.symm hg hβ hχ hT 𝒯.T₁ hXF hZΩ).InputCorr I (FluctStep.createdInput 𝒯.old 𝒯.source 𝒯.nums) :=
    regionStepMap_inputCorr (hn := hk) (i.X y) 𝒯.X₁ (𝒲.pot hk) o.Qp_Br.symm hg hβ hχ hT 𝒯.T₁ hXF hZΩ old₂ 𝒯.old hsrc 𝒯.source ν₁ 𝒯.nums (fun _ => rfl) fun _ _ => Iff.rfl
  have hgrid : StepMap.GridNums (i.X y) 𝒲.F 𝒲.𝔫.γ 𝒲.rn.C₁₉ G.isClosed_mats 𝒲.good :=
    { ϱ_le := by
        change o.Qp.P.ϱ ≤ o.Qp.layer.ϱb
        rw [o.hQp.P_eq.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, o.hQp.layer_eq]
        exact 𝒲.ϱ_le
      mc_le := by
        change 2 * (27 + C.L) * C.L ^ o.Qp.mc ≤ C.L ^ C.eM
        rw [o.hQp.mc_eq]
        exact 𝒲.block_le
      radii := fun Br b₀ b₁ hB hr => 𝒯.grid.radii Br b₀ b₁ hB { hr with }
      RW_ge := 𝒲.rn.RW_ge
      RWM := 𝒲.rn.RWM
      γ_nonneg := 𝒲.rn.γ_pos.le
      ccube_le := 𝒲.rn.ccube_le
      C₁₉_nonneg := 𝒲.rn.C₁₉_nonneg }
  have hXΛ' : (C.pi (n + 1) hk).unionSites X ⊆ (stepLabel T Ω R Λ).Λ (n + 1) := by
    rw [Label.step_Λ_succ, h.newΛ_eq]
    exact hXΛ.trans (unionSites_mono (shrink_subset 1 Λ))
  have hcls : ∀ j, 1 ≤ j → j ≤ n → (fun X : Set (Tor (ellT C.L C.mT)) => ((i.𝒞' y).T j).dom.arg X) = fun X => (𝒯.𝒞₁.T j).dom.arg X := fun j h1 h2 =>
    (congrArg (fun F : OldFamily (S := (S₀).seqDom) o.Qp j Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ Φ.c.κ => fun X : Set (Tor (ellT C.L C.mT)) => F.dom.arg X) (hi.T_eq y j)).trans ((o.𝒞_arg j h1 h2).trans (Eq.trans
      ((congrArg (fun 𝒪 : RealPairSets Φ.D₀.toSeqDom N => (moveArgs (S := (S₀).seqDom) o.Qp j (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) 𝒪 : RealPairSets Φ.D₀.toSeqDom N))
        (pairClass_setDomains (S := Φ.D₀.toSeqDom) (R' := (S₀).seqDom.R) (hR' := (S₀).seqDom.one_le_R) (Ω' := (S₀).seqDom.Ω) (h0 := (S₀).seqDom.Ω_zero) (h1 := (S₀).seqDom.Ω_succ) (h2 := (S₀).seqDom.Ω_top)
          (h3 := (S₀).seqDom.cubes) (h4 := (S₀).seqDom.sep) Φ.Q₀ o.Qp o.Qp_βd (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) j)).trans
        (moveArgs_setDomains (S := Φ.D₀.toSeqDom) (R' := (S₀).seqDom.R) (hR' := (S₀).seqDom.one_le_R) (Ω' := (S₀).seqDom.Ω) (h0 := (S₀).seqDom.Ω_zero) (h1 := (S₀).seqDom.Ω_succ) (h2 := (S₀).seqDom.Ω_top)
          (h3 := (S₀).seqDom.cubes) (h4 := (S₀).seqDom.sep) Φ.Q₀ o.Qp o.Qp_βd j (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) _)) (𝒯.args₁ j h1 h2).symm))
  have hZΩ' : gset (S₀).seqDom (n + 1) X ⊆ (S₀).seqDom.Ω (n + 1) := ((gset_subset_iff ba.hj).2 (hXF.trans_eq hΛF)).trans i.inner.sub
  have hcar : ∀ (q : RetainedSmallField.PairOn (N := N) (S₀).seqDom ((i.X y).gs X)) (U : SupportedConfig (S₀).seqDom (RetainedSmallField.fineSet (S₀).seqDom ((i.X y).gs X)) N),
      PairArgs o.OD (i.𝒞' y).T ((i.X y).gs X) q U →
      ArgsCarried 𝒯.𝒞₁ (regionStepMap (i.X y) 𝒯.X₁ (𝒲.pot hk) o.Qp_Br.symm hg hβ hχ hT 𝒯.T₁ hXF hZΩ).τ
        (𝒯.X₁.gs ((regionStepMap (i.X y) 𝒯.X₁ (𝒲.pot hk) o.Qp_Br.symm hg hβ hχ hT 𝒯.T₁ hXF hZΩ).im X)) q U :=
    argsCarried_region (i.X y) 𝒯.X₁ (𝒲.pot hk) o.Qp_Br.symm hg hβ hχ hT 𝒯.T₁ hXF hZΩ hZΩ' fun j h1 h2 X p hp => (congrArg (fun 𝒪 : RealPairSets Φ.D₀.toSeqDom N => p ∈ 𝒪 X) (hcls j h1 h2)).mp hp
  have harg := pairArgs_of_torus (D := (ℓn).toDomainSeq) (D' := Φ.D₀) (OD := o.OD) (T := (i.𝒞' y).T) 𝒯.isTorus.OD (fun j h1 h2 X p hp => (congrArg (fun 𝒪 : RealPairSets Φ.D₀.toSeqDom N => p ∈ 𝒪 X) (hcls j h1 h2)).mpr hp)
    (h.pairArgs_background hQ y ht hRf 𝒯.args₁ 𝒯.OD hXΛ' (gset_eq_toTorus Φ.D₀ hk X) rfl)
  have hdom : currentPair (S₀).seqDom Φ.c.hG ((i.X y).gs X) (o.geo y).D.U ∈ FluctStep.createdDom I X := by
    have hcd := 𝒲.classes.openClassData hk.le fun j hj h1 h2 => hRf j hj h1 h2.le
    have h1 := (strict_below_of_isLayerCritical 𝒲 (h.isLayerCritical_supportBackground hQ y ht) (le_refl (n + 1)) ((C.pi (n + 1) hk).unionSites X)).1
    rw [Finset.inter_eq_left.2 (hXΛ'.trans ((stepLabel T Ω R Λ).Λ_subset_support (Nat.succ_pos n) le_rfl)), ← gset_eq_toTorus Φ.D₀ hk X] at h1
    have hsep := isSeparated_step (T := T) (R := R) (Λ := Λ) 𝒲 (le_refl (n + 1)) (P := ⟨n + 1, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω, gset Φ.D₀.toSeqDom (n + 1) X,
      (fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0, _root_.CoreLean.current (aC Φ.D₀.toSeqDom) Φ.c.hG ((fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0),
      (fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0⟩) rfl rfl
    have hintr := isInterior_step (T := T) (R := R) 𝒲 (le_refl (n + 1)) (P := ⟨n + 1, (stepLabel T Ω R Λ).toDomainSeq.toSeqDom.Ω, gset Φ.D₀.toSeqDom (n + 1) X,
      (fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0, _root_.CoreLean.current (aC Φ.D₀.toSeqDom) Φ.c.hG ((fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0),
      (fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0⟩) hXΛ' rfl rfl (gset_eq_toTorus Φ.D₀ hk X)
    have hregion : ∀ j, 1 ≤ j → j ≤ n → IsPairClass (S := (S₀).seqDom) G fun X => ((i.𝒞' y).T j).dom.arg X := fun j h1 h2 => by
      have k := (congrArg (fun 𝒪 : RealPairSets Φ.D₀.toSeqDom N => IsPairClass (S := Φ.D₀.toSeqDom) G 𝒪) (hcls j h1 h2)).mpr (hcd.isPairClass_arg 𝒯.args₁ j h1 h2)
      exact ⟨k.nhds, k.gauge, k.interior⟩
    refine Set.mem_of_eq_of_mem (congrArg (fun U => currentPair (S₀).seqDom Φ.c.hG (gset (S₀).seqDom (n + 1) X) U) hU) ?_
    exact mem_createdDom_region (i.X y) 𝒲.newR.2.2.2.2.2.2.1 𝒯.old hsrc ν₁ 𝒲.γR_le hgrid.ϱ_le hgrid.mc_le hregion o.Qp_βd o.Qp_Br (ρs := Φ.ρ) (α := Φ.αr)
      (rg := fun j => Φ.rGrid j ((Nat.lt_succ_iff.1 j.2).trans hk.le))
      (fun i hi => by rw [𝒯.old_R i.1]; exact (hRf i.1 _ ((𝒯.old_T i).1 hi).2.2.1 (Nat.lt_succ_iff.1 i.1.2)).defined)
      𝒲.regularRoots Φ.Q₀.one_le_Br o.Qp_Br.ge ⟨𝒯.spaces_new.pos₀, 𝒯.spaces_new.pos₁, 𝒯.spaces_new.sum, 𝒯.spaces_new.seven, 𝒯.spaces_new.three, 𝒯.spaces_new.five⟩ 𝒯.radii_lt 𝒯.sets
      ⟨𝒯.radii.tJ₀, 𝒯.radii.tJ₁, 𝒯.radii.α₀, 𝒯.radii.α₁, 𝒯.radii.b₀, 𝒯.radii.b₁, 𝒯.radii.tA⟩ (𝒯.exp_tA.trans 𝒲.rn.r₀_le) 𝒯.lt_tJ hXF
      (h1.large 𝒲.classes.valid hsep) hintr hsep rfl rfl harg
  have hdom' : PairOn.ofCurrent (PairConcrete.aC Φ.D₀.toSeqDom) Φ.c.hG _ (fieldStep h.split.reference y.1).background.toConfig ∈ 𝒯.Rn.domain X := by
    refine mem_rTerm_fieldStep (Ro := 𝒯.Rn) h.split ht h.stateLocal h.R_sub h.support h.le_a₁v h.le_cb h.le_zero (h.hasOldField hQ y) (Nat.succ_pos n) le_rfl
      (RTermFamily.IsDefinedOnJoined.deep Φ.D₀ hk ((𝒯.Rn_isBounded hRf hk).2.2.of_large 𝒲.classes.valid .strict)) (Nat.zero_le 3) hX ?_
    change _ ⊆ (C.r (n + 1) hk).shrinkSites ((stepLabel T Ω R Λ).Λ (n + 1)) 1
    rw [Label.step_Λ_succ, h.newΛ_eq, shrinkSites, inner_unionSites]
    exact hXΛ
  have he : ∀ a : ℂ, PairOn.ofCurrent a Φ.c.hG ((C.pi (n + 1) hk).unionSites X) (fieldStep h.split.reference y.1).supportBackground.toConfig = PairOn.ofCurrent a Φ.c.hG _ (fieldStep h.split.reference y.1).background.toConfig := fun a =>
    (fieldStep h.split.reference y.1).ofCurrent_supportBackground (o.hst y).near a Φ.c.hG (hXΛ'.trans (((stepLabel T Ω R Λ).Λ_subset_Ω (n + 1)).trans ((stepLabel T Ω R Λ).toDomainSeq.Ω_anti (Nat.succ_pos n))))
  have k1 := newR_ofCurrent (i.X y) 𝒯.X₁ (𝒲.pot hk) hgrid 𝒲.connected 𝒲.one_le_hS 𝒲.gridGood o.Qp_Br.symm hg hβ hχ hT 𝒯.T₁ hXF hZΩ hcorr hcar
    (fun D₀ => (congrArg (fun c => D₀.WalksCorr c) 𝒯.cΓ_eq).mpr ((StepGrid.exists_walksCorr Φ.c.hG G.isClosed_mats 𝒲.connected 𝒲.R₀ 𝒲.rn.h28 𝒲.P₀ 𝒲.𝔫.rM 𝒲.F.β 𝒲.F.β_pos 𝒲.F.β_lt 𝒲.F.RW 𝒲.F.hRW).choose_spec.choose_spec.choose_spec.2 rfl rfl
      𝒲.L_eq 𝒲.L_eq le_rfl 𝒲.R27 𝒲.rn.RWM 𝒲.rn.walk_mw 𝒲.rn.e_eq 𝒲.rn.walk_low 𝒲.rn.RX_ge 𝒲.rn.RW_ne 𝒲.rn.γ_pos 𝒲.rn.walk_c D₀)) hXF' hX (𝒯.localDom_sub hRf hXF') (ρ₁ := C.r (n + 1) hk)
    (U := (fieldStep h.split.reference y.1).supportBackground.toConfig) (fun μ x => ((fieldStep h.split.reference y.1).supportBackground μ x).2) (hU ▸ hdom) (Set.mem_of_eq_of_mem (he _) hdom')
  have hspc : PairConcrete.aC Φ.D₀.toSeqDom = ((C.spacing 0 : ℝ) : ℂ) := congrArg Complex.ofReal Φ.D₀.a0_toSeqDom
  refine Eq.trans ?_ ((k1.symm.trans (congrArg (fun a : ℂ => 𝒯.Rn X (PairOn.ofCurrent a Φ.c.hG _ (fieldStep h.split.reference y.1).supportBackground.toConfig)) hspc)).trans (congrArg (𝒯.Rn X) (he _)))
  refine congrArg (fun z : ℂ => (z.re : ℂ)) (sub_eq_iff_eq_add'.2 ?_)
  have htI : 𝒯.tb = 𝗍 := by
    rw [𝒯.tb_eq, 𝒯.g₁]
    change 3 / 5 * (5 / 3 * Φ.s.ϑ n / Φ.s.g n) = _
    ring
  have hsp : (i.X y).SpaceRadii Φ.Q₀.Br Φ.c.ᾱ₀ Φ.c.ᾱ₁ := ⟨𝒯.spaces_old.pos₀, 𝒯.spaces_old.pos₁, 𝒯.spaces_old.sum, 𝒯.spaces_old.seven, 𝒯.spaces_old.three, 𝒯.spaces_old.five⟩
  have ha' : PairArgs o.OD o.𝒞.T ((i.X y).gs X) (currentPair (S₀).seqDom Φ.c.hG ((i.X y).gs X) (o.geo y).D.U) (restrictSupport (S₀).seqDom (fineSet (S₀).seqDom ((i.X y).gs X)) (o.geo y).D.U) := by
    have hiT : @Eq (∀ j : ℕ, OldFamily (S := (S₀).seqDom) o.Qp j Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ Φ.c.κ) (i.𝒞' y).T o.𝒞.T := funext fun j => hi.T_eq y j
    have k := (congrArg (fun 𝒪 : (∀ j : ℕ, OldFamily (S := (S₀).seqDom) o.Qp j Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ Φ.c.κ) => PairArgs o.OD 𝒪 (gset (S₀).seqDom (n + 1) X)
      (currentPair (S₀).seqDom Φ.c.hG (gset (S₀).seqDom (n + 1) X) ((fieldStep h.split.reference y.1).supportBackground.toConfig.cast eN)) (restrictSupport (S₀).seqDom (fineSet (S₀).seqDom (gset (S₀).seqDom (n + 1) X)) ((fieldStep h.split.reference y.1).supportBackground.toConfig.cast eN))) hiT).mp harg
    exact (congrArg (fun U => PairArgs o.OD o.𝒞.T (gset (S₀).seqDom (n + 1) X) (currentPair (S₀).seqDom Φ.c.hG (gset (S₀).seqDom (n + 1) X) U) (restrictSupport (S₀).seqDom (fineSet (S₀).seqDom (gset (S₀).seqDom (n + 1) X)) U)) hU).mpr k
  have hO₂' : ∀ q g A T Φ hT Y, layerPot O₂ q g A T Φ hT Y = layerPot (i.O y) q g A T Φ hT Y := fun q g A T Φ hT Y =>
    (hO₂ q g A T Φ hT Y).trans (O₀.2 q g A T Φ hT Y)
  have hIT : ∀ j : FinerIdx (S := (S₀).seqDom) (Nat.le_of_succ_le ba.hj), j ∈ I.T ↔ IsConn j.2 ∧ 1 ≤ (j.1 : ℕ) ∧ n < j.1 + Φ.c.collection.depth C j.1 := fun j =>
    (𝒯.old_T j).trans ⟨fun k => ⟨k.1, k.2.2⟩, fun k => ⟨k.1, k.1.nonempty, k.2⟩⟩
  have hIf : ∀ j ∈ I.T, I.f j = (t.action.rFam (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) j).onPairs j.2 := fun j hj => by
    have e : 𝒯.old.R j.1 = t.action.rFam (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) j := (𝒯.old_R j.1).trans
      (congrArg (fun ℛ => RTermFamily.castGrid ℛ Φ.D₀.size_eq_N0 (FinerIdx.grid (S := Φ.D₀.toSeqDom) hk.le j.1) rfl) (ht.rTerms_eq j.1 _ ((hIT j).1 hj).2.1 (Nat.lt_succ_iff.1 j.1.2)).symm)
    exact congrArg (fun ℛ => RTermFamily.onPairs ℛ j.2) e
  exact (o.innerE_eq (h := h) hQ y hba i hi hP hsp hX hXΛ hXF hO₂' I htI hIf hIT ha' hdom).trans
    (congrArg (fun U => (i.X y).E (𝒲.pot hk) X + FluctStep.createdR (𝒲.pot hk) I hXF hX (currentPair (S₀).seqDom Φ.c.hG ((i.X y).gs X) U)) hU)

include hQ hba in
theorem inside_eq (𝒯 : TorusStep 𝒲 hk Rf D) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)) (hR : R ⊆ t.label.regionInnerCubes Ω) (hΛc : Λ ⊆ C.cascadeStart hk Ω R) (i : o.Inner) (hi : o.IsGoodInner i) (hP : ∀ y, o.IsInnerPot i y)
    {X : Finset (C.pi (n + 1) hk).Idx} (hX : IsConn X) (hXΛ : (C.pi (n + 1) hk).unionSites X ⊆ (C.r (n + 1) hk).unionSites (shrink 1 Λ)) :
    ((o.polymer i hP y X).re : ℂ) = ∑ z ∈ (C.cells (n + 1) hk).pointsIn ((C.pi (n + 1) hk).unionSites X),
        (𝒯.E + 𝒯.Eg) X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ (fieldStep h.split.reference
            y.1).background.toConfig) z +
      𝒯.Rn X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ (fieldStep h.split.reference y.1).background.toConfig) := by
  classical
  have hXΛ' : (C.pi (n + 1) hk).unionSites X ⊆ (stepLabel T Ω R Λ).Λ (n + 1) := by
    rw [Label.step_Λ_succ, h.newΛ_eq]
    exact hXΛ.trans (unionSites_mono (shrink_subset 1 Λ))
  have hU₀ : (o.geo y).D.U = (o.Dy y).U := eq_of_heq (stepGeometry_U_heq (o.geo_eq y))
  have hU : (o.geo y).D.U = (fieldStep h.split.reference y.1).supportBackground.toConfig.cast eN := hU₀.trans (o.Dy_U y)
  have hargs : BgArgs o.OD (i.𝒞' y).T ((o.hst y).toStepGeometry 𝒲.L_eq o.Qp o.hQp o.OD o.hNt).D.U :=
    bgArgs_congr (S := (S₀).seqDom) (T := o.𝒞.T) (T' := (i.𝒞' y).T) (fun j => (hi.T_eq y j).symm) hU₀.symm (o.args y)
  have hsp : (i.X y).SpaceRadii Φ.Q₀.Br Φ.c.ᾱ₀ Φ.c.ᾱ₁ := ⟨𝒯.spaces_old.pos₀, 𝒯.spaces_old.pos₁, 𝒯.spaces_old.sum, 𝒯.spaces_old.seven, 𝒯.spaces_old.three, 𝒯.spaces_old.five⟩
  have hR₀ : 28 ≤ 𝒲.R₀.L := (by norm_num : 28 ≤ 49).trans 𝒲.L49
  obtain ⟨τ, hτ, hτc, hτl⟩ := hi.coordinate y
  obtain ⟨-, H⟩ := (HistoryTests.BoundaryChangeStep.exists_stepPolymer_eq_families (G := G) Φ.c.hG Φ.c.hr 𝒲.R₀ hR₀ 𝒲.P₀ 𝒲.good 𝒲.one_le_hS 𝒲.gridGood).choose_spec.2.choose_spec
  have k0 := H (fieldStep h.split.reference y.1) (Λ := Λ) rfl 𝒲.mean (o.hst y) 𝒲.L_eq o.Qp o.hQp o.OD o.hNt 𝒯.isSupport Φ.Q₀ 𝒲.numbers 𝒯.OD 𝒯.isLeast i.inner (i.X y) 𝒯.X₀ 𝒯.X₁ (𝒲.pot hk) (𝒲.cGam_le.trans (min_le_left _ _)) (𝒲.γ_le.trans (min_le_left _ _)) 𝒲.rM_eq 𝒲.ϱ_le
    (𝒲.L_eq ▸ 𝒲.block_le) (Br := Φ.Q₀.Br) 𝒲.Br_eq o.Qp_Br.ge (a₀ := Φ.c.ᾱ₀) (a₁ := Φ.c.ᾱ₁) hsp (by linarith only [𝒲.ᾱ₀_pos]) ba.mem_Λ' hτ hτc hτl o.Qp_Br.symm (𝒯.g₁.trans (hi.g_eq y).symm)
    (fun j h1 h2 => (𝒯.β₁ j h1 h2).trans (hi.β_eq y j h1 h2).symm) (fun b b' => funext fun s =>
        (𝒯.cut₁ b' s).trans (hi.cut y b s).symm) (fun j hj => (D.E j hj + D.Ec j hj))
        (fun j h1 h2 => (congrArg OldFamily.E (hi.T_eq y j)).trans
        (o.𝒞_T j h1 h2)) 𝒯.T₁ hargs 𝒯.top h.Λ_sub_shrink
    ((Label.StepChoice.ofCascade_R_of_subset (Λ := Λ) hR).symm ▸ hΛc) hX hXΛ (h.pairArgs_background hQ y ht hRf 𝒯.args₁ 𝒯.OD hXΛ' (gset_eq_toTorus Φ.D₀ hk X) hU) (hj := ba.hj) (hmw := ba.hmw) (hC := ba.hC) (ΩD := (S₀).seqDom.collarDomain) ba.A
    (fun X => ba.A.innerE ((S₀).innerSet Λ) ba.u.rr Finset.univ (o.Dy y).U (i.w y) (i.fd y) i.t_pos (hP y) (i.l y) (X : Finset (stepGrid (S₀).seqDom ba.hj).Idx)) (Λ₀ := ba.Λ₀)
    (fun Y => o.Vb y Y (Ao y)) (fun Y => o.Vr i y Y (Ao y))
    (T := fun Y => ba.A.tailOuterPot ((S₀).innerSet Λ) ba.u.rr Y ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩
      (ba.A.dataOf (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) ((fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1))))
    (vR := i.vR y) (vW := i.vW y) (stepTermAout y.1) (fun Y hY _ hd => ⟨ba.A.tailOuterPot_eq_zero ba.γr_nonneg ba.innerSet_subset ((hi.bg y _ ba.innerSet_subset).good.1.mono (Set.subset_univ _)) (hd _), hi.zero y Y hY hd⟩)
  have k1 : ((ba.A.innerE ((S₀).innerSet Λ) ba.u.rr Finset.univ (o.Dy y).U (i.w y) (i.fd y) i.t_pos (hP y) (i.l y) (X : Finset (stepGrid (S₀).seqDom ba.hj).Idx) - (i.X y).E (𝒲.pot hk) X).re : ℂ) =
      𝒯.Rn X (PairOn.ofCurrent (C.spacing 0) Φ.c.hG _ (fieldStep h.split.reference y.1).background.toConfig) :=
    o.created_eq (h := h) hQ y hba 𝒯 hRf i hi hP hX hXΛ
  have hreal : (PairOn.ofCurrent (N := N) (C.spacing 0) Φ.c.hG ((C.pi (n + 1) hk).unionSites X) (fieldStep h.split.reference y.1).background.toConfig).IsReal G := PairOn.isReal_ofCurrent Φ.c.hG (Complex.ofReal_im _) fun μ x => ((fieldStep h.split.reference y.1).background μ x).2
  refine (congrArg (fun z : ℂ => (z.re : ℂ)) k0).trans ?_
  rw [Complex.add_re, Complex.ofReal_add]
  refine congrArg₂ (fun a b : ℂ => a + b) ?_ k1
  rw [Complex.re_sum, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun z _ => (congrArg Complex.ofReal (Complex.add_re _ _)).trans ((Complex.ofReal_add _ _).trans
    (congrArg₂ (fun a b : ℂ => a + b) (RegularFamily.realPart_of_isReal _ hreal z).symm (RegularFamily.realPart_of_isReal _ hreal z).symm))

end RegionObjs

end Notation

end CoreLean.WilsonLoop

end
