module

public import CoreLean.WilsonLoop.Core.OldTermSum
public import CoreLean.WilsonLoop.Core.OldBackgroundFields
public import CoreLean.WilsonLoop.Core.RegionIdentity
public import CoreLean.WilsonLoop.Core.StepFinerPart
public import CoreLean.WilsonLoop.Core.StepBoundaryPartAt

@[expose] public section

/-!
# The sum of the potentials of a region

Core, the proof of `prop:inner-exponent`: the exponent of the inner integral of a step at a small field `B` is the sum of the potentials of the localised action, of the old `𝐑`-terms, of the coupling
weight, and of the old boundary and relic terms. The three last kinds are the potentials `V°` which enter the numbers `P(X)`.

* `RegionWalkNums`: the conditions on the walk field and on the numbers of the potentials.
* `RegionObjs.isBoundaryDefined`: the boundary fields of the old label at the two backgrounds of the step.
* `RegionObjs.exists_exponentPart`: **the exponent of the inner integral is the sum of the potentials.**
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

/-- **The conditions on the walks and the numbers of the potentials `V₀`** for the sum of the potentials at a small real field: the walk field with the bounds `B_𝔟` and `ε_b`, and the bound `η` of its form. -/
structure RegionWalkNums (𝒲 : StepWorld Φ) (n : ℕ) (u : RegionNums) (Bb εb η : ℝ) : Prop where
  walk : ∀ (𝒢 : StepGeometry Φ.c.hG 𝒲.R₀ 𝒲.P₀ 𝒲.ν Φ.c.κ Φ.c.ᾱ₀ Φ.c.historyTests.cubeTest.a₀v Φ.c.historyTests.cubeTest.a₁v 𝒲.B₃ 𝒲.εBF 𝒲.cloc C.k n C.eM)
    {hj : n < 𝒢.S.k} {hmw : 𝒲.𝔫.mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) 𝒲.𝔫.mw}
    (O : StepObjs Φ.c.hG 𝒲.𝔫.rM 𝒲.F hj hmw hC 𝒢.ΩD 𝒢.Q 𝒢.D.U 𝒲.𝔫.γ u.Bv u.κp u.c₁₂ u.C₁₉ u.a₃ u.a₅ u.αb u.C₁₇),
    𝒢.S.L = C.L → 𝒢.S.mT = C.mT → 𝒢.S.R = 27 → IsWalkSupport 𝒢.S n 𝒲.𝔫.mw 𝒲.F.RW 𝒢.ΩD 𝒢.W →
      ∃ ℋ, StepWalkField O (Φ.s.g n) {A | 𝒢.IsRealField (Φ.s.g n) ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) A} Bb εb ℋ
  η_pos : 0 < η
  η_le : 2 * η ≤ u.ts
  η₀_le : ∀ (S : SeqDom), S.L = C.L → S.mM = C.eM → 27 ≤ S.R → ∀ (hmw : 𝒲.𝔫.mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) 𝒲.𝔫.mw),
    2 * (C.L : ℝ) ^ 3 * FieldNums.η₀ hmw hC 𝒲.F u.κp u.C₁₉ Bb ≤ η ∧ (2 + u.cζ) * (1 / 5 * (C.L : ℝ) ^ 2 * FieldNums.η₀ hmw hC 𝒲.F u.κp u.C₁₉ Bb) ≤ 1 / 512
  ts_le : u.ts ≤ 1 / 2
  η_move : η ≤ u.c₀
  cloc_move : (C.L : ℝ) ^ 2 * 𝒲.cloc ≤ u.c₀
  cloc_nonneg : 0 ≤ 𝒲.cloc
  cloc_le : Real.sqrt N * ((C.L : ℝ) ^ 2 * 𝒲.cloc) ≤ 1 / 512
  C₁₉_nonneg : 0 ≤ u.C₁₉
  cζ_nonneg : 0 ≤ u.cζ
  -- the localised minimisers of the boundary fields
  a₀v_nonneg : 0 ≤ Φ.c.a₀v
  a₀v_le : Φ.c.a₀v ≤ regAvgSmallConst G Φ.c.r C.L
  cs_cd : 𝒲.cs ≤ 𝒲.cd
  L_le : 2 * C.L ≤ 27 * C.L ^ Φ.c.eMc
  eR_le : ∀ m, m + 2 ≤ n → C.eR m ≤ C.eR (m + 2) + 1
  B₀_nonneg : 0 ≤ Φ.c.B₀

/-- The old terms and the coefficients of the couplings over equal geometries. -/
theorem couplings_cast {k n mM : ℕ} {R₀ : SeqDom} {hG : G.LieInput} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc α₀ α₁ E₀ : ℝ} {ρ : RefNumbers}
    {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} (e : 𝒢 = 𝒢') (𝒞 : StepCouplings ρ 𝒢' α₀ α₁ E₀) :
    HEq (fun j => ((cast (congrArg (fun 𝒢 => StepCouplings ρ 𝒢 α₀ α₁ E₀) e.symm) 𝒞).T j).E) (fun j => (𝒞.T j).E) ∧
      (cast (congrArg (fun 𝒢 => StepCouplings ρ 𝒢 α₀ α₁ E₀) e.symm) 𝒞).β = 𝒞.β := by
  subst e
  exact ⟨HEq.rfl, rfl⟩

/-- The index of an old term does not depend on the fields, and the term depends on them by its function only. -/
theorem HistoryTests.BoundaryChangeStep.oldBoundaryTerm_congr {H : HistoryTests C G} {n : ℕ} {hk : n < C.k} {eM₁ R₂ : ℕ} {t : CoreTerm C G n} {σ : t.label.StepChoice hk} {S : H.BoundaryChangeStep eM₁ R₂ σ}
    {c : DensityConstants C G} {Dc : DensityCouplings N C} {Sp : DensitySpaces N C} {hj : n < S.seqDom.k} {hG : G.LieInput} {h : t.IsDensityTerm c Dc Sp} {hL : 15 ≤ C.L} {hRn : 11 ≤ C.R (n + 1)}
    {hΩ : DistGE (8 * (C.M * C.R (n + 1) * C.L ^ (n + 1))) ((t.label.step σ S.hLR).toDomainSeq.Ω (n + 1)) (t.label.Z n)}
    {lam : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics} → ℝ} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S.seqDom))} (fl fl' : ScaleForms N (SequenceAverages.N0 S.seqDom))
    (p : t.Pending) (x x' : RepArgs N (SequenceAverages.N0 S.seqDom) (n + 1)) (i : FinerIdx (S := S.seqDom) (Nat.le_of_succ_le hj) ⊕ {r // r ∈ t.label.relics}) :
    (S.oldBoundaryTerm (hj := hj) hG h hL hRn hΩ lam Ωb fl p x i).idx = (S.oldBoundaryTerm (hj := hj) hG h hL hRn hΩ lam Ωb fl' p x' i).idx ∧
      ((t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).fn hG (oldTerm_scale_le (hj := hj) i) fl p (h.bdTerm hj hL hRn hΩ i).dom x =
          (t.oldTerm c (t.label.step σ S.hLR).toDomainSeq (Nat.le_of_succ_le hj) (lam i) Ωb i).fn hG (oldTerm_scale_le (hj := hj) i) fl' p (h.bdTerm hj hL hRn hΩ i).dom x' →
        S.oldBoundaryTerm (hj := hj) hG h hL hRn hΩ lam Ωb fl p x i = S.oldBoundaryTerm (hj := hj) hG h hL hRn hΩ lam Ωb fl' p x' i) := by
  have hτ : ∀ {τ : BoundaryTerm N S.seqDom n (Nat.le_of_succ_le hj)} {Φ₁ Φ₂ : Form1 N (SequenceAverages.N0 S.seqDom) → ℂ} (h₁ : FormReads τ.dom Φ₁) (h₂ : FormReads τ.dom Φ₂),
      Φ₁ = Φ₂ → (τ.withΦ Φ₁ h₁).idx = (τ.withΦ Φ₂ h₂).idx ∧ τ.withΦ Φ₁ h₁ = τ.withΦ Φ₂ h₂ := by
    rintro τ Φ₁ _ _ _ rfl
    exact ⟨rfl, rfl⟩
  have hidx : ∀ fl x, (S.oldBoundaryTerm (hj := hj) hG h hL hRn hΩ lam Ωb fl p x i).idx = (h.bdTerm hj hL hRn hΩ i).idx := fun _ _ => rfl
  exact ⟨(hidx _ _).trans (hidx _ _).symm, fun e => (hτ _ _ e).2⟩

/-- A function of a background and of operators over it, at equal backgrounds. -/
theorem stepObjs_congr {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
    {Q : PairSetting hG S} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] {U U' : Config N (SequenceAverages.N0 S)}
    {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {O₁ : StepObjs hG rM F hj hmw' hC ΩD Q U' γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} (e : U' = U) (h : HEq O₁ O)
    (E : ∀ U, StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ → ℂ) : E U' O₁ = E U O := by
  subst e
  rw [eq_of_heq h]

namespace RegionObjs

variable {h : IsRegionStep 𝒲 D f T t' Ω R Λ} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {ω₀ : goodFields f h.split.reference Ω R Λ t' Q}
  [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ} {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba h.split.reference t' Q ω₀)

local notation "𝗍" => Φ.s.ϑ n / Φ.s.g n

variable (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (y : goodFields f h.split.reference Ω R Λ t' Q)

include hQ in
/-- **The bare plaquettes near `Ω_1`** in the set `𝖸` of the first step of the old label are at most `2ε_0`, at the data of the step. -/
theorem _root_.CoreLean.WilsonLoop.IsRegionStep.plaqDev_bare_le (ht : Φ.IsStepTerm hn₀ Rf D t) (hn : n ≠ 0) {p : Site (C.cellNum 0) × Fin 4 × Fin 4} (hp : p.2.1 ≠ p.2.2)
    (h1 : ∃ y ∈ DomainSeq.plaqCornerSites 0 (Nat.zero_le C.k) p, y ∈ t.formation.stepSets 1) (h2 : ∀ y ∈ DomainSeq.plaqCornerSites 0 (Nat.zero_le C.k) p, y ∉ t.label.Ω 1) :
    (plaqDev ((fieldStep h.split.reference y.1).V 0) p : ℝ) ≤ 2 * (Φ.c.historyTests.ε 0).toReal := by
  have hhist := hasHistory_stepTermData (hT := h.split.reference) ht.isTerm h.stateLocal h.split.isBoundaryChange h.split.numbers (h.split.outer Ω) h.R_sub h.split.threshold (h.hasOldField hQ y)
  have e1 : (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).stepSets 1 = t.formation.stepSets 1 := Function.update_of_ne (by omega) ..
  have e2 : (t.label.step (.ofCascade Ω R Λ) T.hLR).Ω 1 = t.label.Ω 1 := t.label.step_Ω_of_ne _ _ (by omega)
  have k := Label.Formation.HasHistory.plaqDev_zero_le (𝒲.setting.holds 𝒲.isOldTests
      𝒲.mean.usesAxialOrMeanTransports) (𝒲.oldTests₀ ((Nat.zero_le n).trans_lt hk)) Φ.c.M₁_le
      Φ.c.minimiser.a₀v_pos.le Φ.c.minimiser.a₀v_le_regAvgSmallConst _ hhist hp
    (e1.symm ▸ h1) (e2.symm ▸ h2)
  rw [stepTermData_of_lt y.1 (Nat.pos_of_ne_zero hn)] at k
  exact k

include hQ o in
/-- **The boundary fields of the old label at the backgrounds of the step**: they are defined at the background of the step and at the old background for every small real field `B`, and at the
latter they have their values in `𝔤`. -/
theorem isBoundaryDefined (ht : Φ.IsStepTerm hn₀ Rf D t) (hcs : 𝒲.cs ≤ 𝒲.cd) (hf : RegionFieldNums 𝒲 n) :
    t.formation.IsBoundaryDefined Φ.c.boundaryParams (fieldStep h.split.reference y.1).background ∧
      ∀ B : (S₀).unitBonds → GaugeGroup.LieSpace (S₀).P.hG, IsRegularData Φ.c.historyTests.cubeTest.hr t.label.toDomainSeq (T.W Ω).sites ((fieldStep h.split.reference y.1).fieldData B)
          ((HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := C.L) Φ.c.hG Φ.c.hr).choose_spec.choose * (2 * ((C.L : ℝ) ^ 2 * (𝒲.B₃ * 𝒲.cs)) + 4 * fieldMove Φ n)) →
        t.formation.IsBoundaryDefined Φ.c.boundaryParams ((fieldStep h.split.reference y.1).oldBackground B) ∧ ∀ i μ z, t.formation.boundaryFields Φ.c.boundaryParams ((fieldStep h.split.reference y.1).oldBackground B) i μ z ∈ G.lie := by
  have h𝔱 : Φ.c.historyTests.𝔱 = TransportRule.mean C.toScales Φ.c.historyTests.cubeTest.hr Φ.c.historyTests.cubeTest.hG := 𝒲.mean
  have hb0 : 2 * (Φ.c.historyTests.ε 0).toReal ≤ 𝒲.cd := (𝒲.split n hk).bare_le.trans ((𝒲.split n hk).data_le.trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have h0 : 0 ≤ 2 * (Φ.c.historyTests.ε 0).toReal := by positivity
  refine ⟨?_, fun B hB => ⟨?_, ?_⟩⟩
  · rcases eq_or_ne n 0 with hn | hn
    · exact t.formation.isBoundaryDefined_of_ord_eq_zero _ _ hn
    have e1 : (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).stepSets 1 = t.formation.stepSets 1 := Function.update_of_ne (by omega) ..
    have e2 : (t.label.step (.ofCascade Ω R Λ) T.hLR).Ω 1 = t.label.Ω 1 := t.label.step_Ω_of_ne _ _ (by omega)
    refine (fieldStep h.split.reference y.1).isBoundaryDefined_background 𝒲.setting h𝔱 𝒲.isBoundaryDefined t.formation (h0.trans hb0) le_rfl ((o.hst y).isRegularData.mono (h.le_cs.trans hcs))
      (plaqDev_background_le_of_corners fun p hp h1 h2 => ?_)
    rw [Data.afterStep_of_lt (Nat.pos_of_ne_zero hn)]
    exact (h.plaqDev_bare_le hQ y ht hn hp (e1 ▸ h1) (e2 ▸ h2)).trans hb0
  · exact HistoryTests.BoundaryChangeStep.isBoundaryDefined_oldBackground (S := (fieldStep h.split.reference y.1)) 𝒲.setting h𝔱 (fun hn => h.sites_eq hn) 𝒲.isBoundaryDefined t.formation (h0.trans hb0) le_rfl (hB.mono hf.le_cd)
      fun hn => plaqDev_background_le_of_corners fun p hp h1 h2 => by
        rw [(fieldStep h.split.reference y.1).fieldData_of_ne B hn.symm]
        exact (h.plaqDev_bare_le hQ y ht hn hp h1 h2).trans hb0
  · exact HistoryTests.BoundaryChangeStep.boundaryFields_oldBackground_mem (S := (fieldStep h.split.reference y.1)) 𝒲.setting h𝔱 (fun hn => h.sites_eq hn) 𝒲.isBoundaryField h.split.numbers.M_le 𝒲.R50 t.formation (h0.trans 𝒲.ε₀_le) le_rfl
      (hB.mono hf.le_cb) fun hn p hp h1 h2 => by
        rw [(fieldStep h.split.reference y.1).fieldData_of_ne B hn.symm]
        exact (h.plaqDev_bare_le hQ y ht hn hp h1 h2).trans 𝒲.ε₀_le

include hQ in
/-- **The sum of the potentials.** -/
theorem exists_exponentPart (hba : ba.IsGood) (hcb : ∀ j < n, |(D.coupling j ^ 2)⁻¹ - (D.coupling (j + 1) ^ 2)⁻¹| ≤ b) (hf : RegionFieldNums 𝒲 n) {Bb εb η : ℝ} (hw : RegionWalkNums 𝒲 n ba.u Bb εb η)
    (i : o.Inner) (hi : o.IsGoodInner i) : ∃ ε : ℝ, IsExponentPart {B | (o.geo y).IsRealField (o.coup y).g ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) B} Φ.c.κ ε
    (fun B => (fieldStep h.split.reference y.1).innerExponent t Φ.c D (f.fibrePoint (stepTermFibre y.1) 1) ((fieldStep h.split.reference y.1).ofForm B) -
      ∑ᶠ (Y : Set (o.geo y).Tr) (_ : (o.geo y).YMeets Y), ((𝒲.potO hk).Vb (o.geo y) (o.coup y) Y).V B) (o.Vr i y) := by
  have hu := ba.nums
  obtain ⟨hargs, hcg⟩ := bgArgs_cast (o.geo_eq y) (o.𝒞.withBg (o.Dy y) (o.small y)) (o.args y)
  have hcg' : (o.coup y).g = Φ.s.g n := hcg.trans o.𝒞_g
  have h𝔱 : Φ.c.historyTests.𝔱 = TransportRule.mean C.toScales Φ.c.historyTests.cubeTest.hr Φ.c.historyTests.cubeTest.hG := (T.oldTestsParams (.ofCascade Ω R Λ)).usesMeanTransports
  have hU : (o.geo y).D.U = (o.Dy y).U := eq_of_heq (stepGeometry_U_heq (o.geo_eq y))
  have hL49 : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49
  -- the operators over the background of the geometry
  have O₀ : {O₀ : StepObjs (S₀).P.hG 𝒲.𝔫.rM 𝒲.F (S := (S₀).seqDom) ba.hj ba.hmw ba.hC (S₀).seqDom.collarDomain o.Qp (o.Dy y).U 𝒲.𝔫.γ ba.u.Bv ba.u.κp ba.u.c₁₂ ba.u.C₁₉ ba.u.a₃ ba.u.a₅ ba.u.αb ba.u.C₁₇ // O₀ = i.O y} := ⟨i.O y, rfl⟩
  obtain ⟨O₁, hO₁⟩ : ∃ O₁ : StepObjs (S₀).P.hG 𝒲.𝔫.rM 𝒲.F (S := (S₀).seqDom) ba.hj ba.hmw ba.hC (S₀).seqDom.collarDomain o.Qp (o.geo y).D.U 𝒲.𝔫.γ ba.u.Bv ba.u.κp ba.u.c₁₂ ba.u.C₁₉ ba.u.a₃ ba.u.a₅ ba.u.αb ba.u.C₁₇, HEq O₁ O₀.1 :=
    ⟨cast (congrArg (fun U => StepObjs (S₀).P.hG 𝒲.𝔫.rM 𝒲.F (S := (S₀).seqDom) ba.hj ba.hmw ba.hC (S₀).seqDom.collarDomain o.Qp U 𝒲.𝔫.γ ba.u.Bv ba.u.κp ba.u.c₁₂ ba.u.C₁₉ ba.u.a₃ ba.u.a₅ ba.u.αb ba.u.C₁₇) hU.symm) O₀.1, cast_heq _ _⟩
  -- the walk field
  have hle : n ≤ C.k := hk.le
  obtain ⟨ℋ, hℋ⟩ := hw.walk (o.geo y) O₁ rfl rfl rfl
    (DomainSeq.Support.collarDomain_conditions hle hu.block_walk fun x z hz hxz => (o.hst y).near x z hz hxz).2
  have hset : {B | (o.geo y).IsRealField (o.coup y).g ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) B} = {B | (o.geo y).IsRealField (Φ.s.g n) ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) B} := by rw [hcg']
  rw [hset]
  have hid := fun B (hB : B ∈ {B | (o.geo y).IsRealField (Φ.s.g n) ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) B}) => o.identity (h := h) y hf i hi (B := B) (by rw [hcg']; exact hB)
  have hmin : ∀ B ∈ {B | (o.geo y).IsRealField (Φ.s.g n) ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) B}, SupportedMinimalField (oldSeq (o.geo y).S n) (S₀).P.hG (o.geo y).W Φ.c.historyTests.cubeTest.a₀v
      (movedData (o.geo y).S n (o.geo y).D.U (Bprime O₁.σ ((Φ.s.g n : ℂ) • B))) (restrictSupport (oldSeq (o.geo y).S n) (o.geo y).W ((fieldStep h.split.reference y.1).oldField B)) := fun B hB => by
    have H : ∀ {rM : ℝ}, rM = avgHoloRadius Φ.c.historyTests.cubeTest.r C.L → ∀ τ : CoordSetting G (r0 (hS (S₀).seqDom) rM) (hS (S₀).seqDom) (S₀).seqDom.mT (S₀).seqDom.k n,
        τ.Vref = (o.geo y).D.Vn n → (∀ c, c ∈ τ.cset ↔ c ∈ cO (S₀).seqDom n) → (∀ b, b ∈ τ.bset ↔ b ∈ bO (S₀).seqDom n) →
          SupportedMinimalField (oldSeq (o.geo y).S n) (S₀).P.hG (o.geo y).W Φ.c.historyTests.cubeTest.a₀v (movedData (o.geo y).S n (o.geo y).D.U (Bprime τ (((o.coup y).g : ℂ) • B)))
            (restrictSupport (oldSeq (o.geo y).S n) (o.geo y).W ((fieldStep h.split.reference y.1).oldField B)) := by
      rintro _ rfl τ h1 h2 h3
      exact (hid B hB).2.1 τ h1 h2 h3
    have k := H 𝒲.rM_eq O₁.σ O₁.σ_ref O₁.σ_c O₁.σ_b
    rwa [hcg'] at k
  -- the numbers
  have hsz := hu.sizes (S₀).seqDom rfl rfl ba.hj le_rfl 𝒲.wide (hu.size_ge _ rfl rfl rfl rfl) ba.hmw ba.hC
  have hβ : 0 ≤ 𝒲.F.β := by rw [hu.F_β]; exact hu.β_pos.le.trans hu.β_le
  have hβ1 : 𝒲.F.β ≤ 1 := by rw [hu.F_β]; exact hu.βd_lt.le
  have hζ := hu.zeta (S₀).seqDom rfl rfl ba.hj
  have hη₀ := hw.η₀_le (S₀).seqDom rfl rfl le_rfl ba.hmw ba.hC
  have hκc : (0 : ℝ) ≤ kappaC := by unfold kappaC; positivity
  have hZ : 1 ≤ n → ∀ z ∈ t.label.support, (z.cast eN : Site (SequenceAverages.N0 (S₀).seqDom)) ∈ (o.geo y).W := fun hn z hz =>
    ⟨z, Finset.mem_coe.2 ((h.sites_eq (Nat.one_le_iff_ne_zero.1 hn)).symm ▸ t.label.support_subset_supportPlus hz), rfl⟩
  -- the old terms at the arguments of the background
  have hold : RepArgs.ofBackground (S₀).P.hG (PairConcrete.aC (S₀).seqDom) (o.geo y).D.U (hb y) ∈ ba.oldDom (ba.𝒜r Finset.univ) Finset.univ (Fl y) (t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) := by
    have kr := (o.stepBg (h := h) hQ hba Finset.univ).rep y
    have k := kr.near.self_of_nhds
    rw [RepArgs.ofCoords_coords kr.forms.1 kr.forms.2 kr.field_mem] at k
    exact Set.mem_of_eq_of_mem (congrArg (fun U => RepArgs.ofBackground (S₀).P.hG (PairConcrete.aC (S₀).seqDom) U (hb y)) hU) k.2.1
  obtain ⟨ε₁, k₁⟩ := HistoryTests.BoundaryChangeStep.exists_isExponentPart_finerPot (S := (fieldStep h.split.reference y.1)) (o.hst y) 𝒲.L_eq o.Qp o.hQp h𝔱 o.OD o.hNt ht.isTerm (hj1 := ba.hj) (hj := ba.hj) (O := O₁) (g := Φ.s.g n) hℋ hmin 𝒲.simple hsz
    hw.C₁₉_nonneg hβ hβ1 (by omega) (by norm_num : 8 ≤ 27) (by linarith only [hu.κ_ge, hκc]) hu.κp_ge hw.cζ_nonneg hζ hw.η_pos hw.η_le hw.ts_le hη₀.1 (fun j => (hu.ϱ_le j (Nat.lt_succ_iff.1 j.2)).1)
    (fun j hj => 𝒲.R24 j (hj.trans hk.le)) 𝒲.classes.complex hZ (b := hb y) (fun i hi => hold.1.2 i (Finset.mem_filter.2 ⟨hi, Finset.subset_univ _⟩))
  have k₂ := HistoryTests.BoundaryChangeStep.isExponentPart_couplingWeight (S := (fieldStep h.split.reference y.1)) (hst := o.hst y) (hL := 𝒲.L_eq) (Q := o.Qp) (hQ := o.hQp) (OD := o.OD) (hNt := o.hNt) (O := O₁) (g := Φ.s.g n) (Dc := D) h𝔱 ht.nested ht.isTerm.cutoff hℋ hmin hsz
    hw.C₁₉_nonneg hβ (by omega) (by norm_num : 8 ≤ 27) (κ' := Φ.c.κ) (by linarith only [hu.κ_ge, hκc]) hu.κp_ge hw.cζ_nonneg hζ hw.cloc_nonneg hw.cloc_le hη₀.2 (le_max_right b 0) (fun j hj => (hcb j hj).trans (le_max_left b 0))
  -- the old terms read the fields of the old label
  have hFl : ∀ l ≤ n, Fl y l = (fun l => Form1.cast eN (t.fluct (t.stepTermBase Φ.c f T Ω R Λ y.1) l)) l := fun l hl => congrArg (Form1.cast eN) ((cutForms_of_le (hl.trans n.le_succ)).trans (stepFluct_of_ne y.1 (by omega)))
  have hHb : ∀ l : Fin (n + 1), (l : ℕ) < n → hb y l = (fun l : Fin (n + 1) => Form1.cast eN (t.formation.boundaryFields (fieldStep h.split.reference y.1).P (fieldStep h.split.reference y.1).background (l + 1))) l := fun l hl => congrArg (Form1.cast eN)
    (Label.Formation.boundaryFields_step_of_ne t.formation hk (.ofCascade Ω R Λ) T.hLR (fieldStep h.split.reference y.1).background (by omega))
  have hsc : ∀ i ∈ TermAction.bdSet t.label (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj), _ := fun i hi => OldTerm.congr_scales (hG := (S₀).P.hG) (S := (S₀).seqDom) (hba.shape i hi) (HistoryTests.BoundaryChangeStep.oldTerm_scale_le (S := S₀) (hj := ba.hj) i)
    (F := Fl y) (F' := (fun l => Form1.cast eN (t.fluct (t.stepTermBase Φ.c f T Ω R Λ y.1) l))) (fun l hl => hFl l (hl.trans (Nat.lt_succ_iff.1 (t.action.bdIdx t.label (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) i).1.2))) (U := (o.geo y).D.U) (b := hb y) (b' := (fun l : Fin (n + 1) => Form1.cast eN (t.formation.boundaryFields (fieldStep h.split.reference y.1).P (fieldStep h.split.reference y.1).background (l + 1))))
    (fun l hl => hHb l (hl.trans_le (Nat.lt_succ_iff.1 (t.action.bdIdx t.label (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) i).1.2))) (t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) (ht.isTerm.bdTerm ba.hj ba.fifteen_le ba.eleven_le ba.hΩ i).dom
  have hmem : ∀ i ∈ TermAction.bdSet t.label (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj), i ∈ (S₀).oldIn ba.hj (Finset.univ : Finset (C.pi (n + 1) hk).Idx) := fun i hi => Finset.mem_filter.2 ⟨hi, Finset.subset_univ _⟩
  have hMS : MoveSeq (hS 𝒲.R₀) (oldSeq (S₀).seqDom n) := by
    have h1 : 1 ≤ C.L ^ C.eM := Nat.one_le_pow _ _ C.L_pos
    refine ⟨congrArg (fun m => (m - 1) / 2) 𝒲.L_eq, (by omega : 11 ≤ C.L), ?_, le_trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _)) 𝒲.three_mul_L_le⟩
    show 2 ≤ C.mT
    by_contra hm
    have h2 : C.mT ≤ 1 := by omega
    have h4 : C.L ^ C.mT ≤ C.L := (Nat.pow_le_pow_right C.L_pos h2).trans_eq (pow_one _)
    have h5 : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (Nat.ne_zero_of_lt hu.mw_lt) _
    have h6 := 𝒲.wide
    omega
  have hfl : ∀ i μ z, t.fluct (t.stepTermBase Φ.c f T Ω R Λ y.1) i μ z ∈ G.lie := fun i μ z => by
    obtain ⟨x, hx, hx'⟩ := exists_fluct_stepTermBase h.stateLocal h.split.isBoundaryChange h.split.numbers (h.split.outer Ω) h.R_sub h.split.threshold (h.hasOldField hQ y)
    rw [← hx']
    exact ht.isTerm.fluct_mem x hx i μ z
  obtain ⟨hdef, hdef'⟩ := o.isBoundaryDefined (h := h) hQ y ht hw.cs_cd hf
  obtain ⟨ε₃, k₃⟩ := HistoryTests.BoundaryChangeStep.exists_isExponentPart_oldBoundary (S := (fieldStep h.split.reference y.1)) (o.hst y) 𝒲.L_eq o.Qp o.hQp h𝔱 o.OD o.hNt ht.isTerm (hj := ba.hj) (O := O₁) (g := Φ.s.g n) hℋ hmin hsz
    hw.C₁₉_nonneg hβ hβ1 (by omega) (by norm_num : 8 ≤ 27) hu.κ_ge hu.κp_ge hw.cζ_nonneg hζ hw.η_pos hw.η_le hη₀.1 hu.moveConst hMS hw.η_move (αm := ba.u.t₀) hw.cloc_move hw.cloc_nonneg rfl
    (fun B hB => (hid B hB).2.2.2.1) (fun B hB => (hid B hB).2.2.1.1.1) (fun B hB => (hid B hB).2.2.1.1.2) (fun hn => h.sites_eq hn) hw.L_le ((o.hst y).nonneg.trans h.le_a₁v) hw.a₀v_nonneg hw.a₀v_le
    ((mul_le_mul_of_nonneg_left h.le_cs (zero_le_one.trans (o.hst y).one_le_B₃)).trans 𝒲.cs_avg) hu.M₂_le hdef (fun B hB => (hdef' _ (hid B hB).2.2.2.2).1) 𝒲.classes.complex ht.countable hw.B₀_nonneg (fun i hi => (by norm_num : 11 ≤ 24).trans (𝒲.R24 i (hi.trans hk))) hw.eR_le
    (h15 := ba.fifteen_le) (h11 := ba.eleven_le) (hΩ := ba.hΩ) hZ (t.stepTermBase Φ.c f T Ω R Λ y.1) hfl (fun B hB => (hdef' _ (hid B hB).2.2.2.2).2) (fun hm μ z hz => h.localFields_close hQ y ht hm hz)
    (lam := ba.lam) (Ωb := ba.Ωb) (Kb := ba.u.Kb) hu.Kb_nonneg hba.shape (fun i hi => (hsc i hi).2 (hold.1.1.1 i (hmem i hi)))
    (fun r hr H hH s hs h1 h2 => (congrArg norm (congrFun (hsc _ hr).1 H)).symm.trans_le (hold.1.1.2 r (hmem _ hr) H hH s hs h1 h2))
  -- the potentials are those of `P(X)`
  haveI hWd : Fact ((o.geo y).S.IsWide (S₀).seqDom.collarDomain) := (inferInstance : Fact ((S₀).seqDom.IsWide (S₀).seqDom.collarDomain))
  let E : ∀ (Y : Finset (scaleGrid (S₀).seqDom n).Idx) (A : Fd N (S₀).seqDom n) (U : Config N (SequenceAverages.N0 (S₀).seqDom)), StepObjs (S₀).P.hG 𝒲.𝔫.rM 𝒲.F (S := (S₀).seqDom) ba.hj ba.hmw ba.hC (S₀).seqDom.collarDomain o.Qp U 𝒲.𝔫.γ ba.u.Bv ba.u.κp ba.u.c₁₂ ba.u.C₁₉ ba.u.a₃ ba.u.a₅ ba.u.αb ba.u.C₁₇ → ℂ := fun Y A U O =>
    finerPot O (Quad.move U (bgV (S₀).P.hG (WalkFamilies.walkSeq (S₀).seqDom n 𝒲.𝔫.mw ba.hmw ba.hC) U)) (Φ.s.g n) A U (t.action.rIdx t.label (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj)) (fun i => (t.action.rFam (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj) i).onPairs i.2) ht.isTerm.rIdx_reads Y +
        weightedPot O (Quad.move U (bgV (S₀).P.hG (WalkFamilies.walkSeq (S₀).seqDom n 𝒲.𝔫.mw ba.hmw ba.hC) U)) (Φ.s.g n) A (fun x => nearWeight ((ℓn).toDomainSeq.Ω 1) (couplingWeight D.coupling t.action.cutoff n) (x.cast (eN).symm)) Y +
        boundaryPot O (Quad.move U (bgV (S₀).P.hG (WalkFamilies.walkSeq (S₀).seqDom n 𝒲.𝔫.mw ba.hmw ba.hC) U)) (Φ.s.g n) A (TermAction.bdSet t.label (ℓn).toDomainSeq (Nat.le_of_succ_le ba.hj)) ((S₀).oldBoundaryTerm (hj := ba.hj) (S₀).P.hG ht.isTerm ba.fifteen_le ba.eleven_le ba.hΩ ba.lam ba.Ωb (Fl y) (t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) (RepArgs.ofBackground (S₀).P.hG (PairConcrete.aC (S₀).seqDom) U (hb y))) Y
  have hVr : ∀ (O : StepObjs (S₀).P.hG 𝒲.𝔫.rM 𝒲.F (S := (S₀).seqDom) ba.hj ba.hmw ba.hC (S₀).seqDom.collarDomain o.Qp (o.Dy y).U 𝒲.𝔫.γ ba.u.Bv ba.u.κp ba.u.c₁₂ ba.u.C₁₉ ba.u.a₃ ba.u.a₅ ba.u.αb ba.u.C₁₇), O = i.O y → ∀ Y A, E Y A (o.Dy y).U O = o.Vr i y Y A := by
    intro O hO Y A
    subst hO
    unfold Vr HistoryTests.BoundaryChangeStep.densityRest
    rw [o.𝒞_g]
    rfl
  have hV : ∀ (Y : Finset (scaleGrid (S₀).seqDom n).Idx) (A : Fd N (S₀).seqDom n), _ + _ + _ = o.Vr i y Y A := fun Y A =>
    (congrArg₂ (fun a b : ℂ => a + b) rfl (boundaryPot_congr_terms (O := O₁) (Quad.move (o.geo y).D.U (bgV (S₀).P.hG (WalkFamilies.walkSeq (S₀).seqDom n 𝒲.𝔫.mw ba.hmw ba.hC) (o.geo y).D.U)) (Φ.s.g n) A
      (τ := ((S₀).oldBoundaryTerm (hj := ba.hj) (S₀).P.hG ht.isTerm ba.fifteen_le ba.eleven_le ba.hΩ ba.lam ba.Ωb (fun l => Form1.cast eN (t.fluct (t.stepTermBase Φ.c f T Ω R Λ y.1) l)) (t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) (RepArgs.ofBackground (S₀).P.hG (PairConcrete.aC (S₀).seqDom) (o.geo y).D.U (fun l : Fin (n + 1) => Form1.cast eN (t.formation.boundaryFields (fieldStep h.split.reference y.1).P (fieldStep h.split.reference y.1).background (l + 1)))))) (τ' := ((S₀).oldBoundaryTerm (hj := ba.hj) (S₀).P.hG ht.isTerm ba.fifteen_le ba.eleven_le ba.hΩ ba.lam ba.Ωb (Fl y) (t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) (RepArgs.ofBackground (S₀).P.hG (PairConcrete.aC (S₀).seqDom) (o.geo y).D.U (hb y)))) (fun i => (HistoryTests.BoundaryChangeStep.oldBoundaryTerm_congr (S := S₀) _ _ _ _ _ i).1) fun i hi _ => (HistoryTests.BoundaryChangeStep.oldBoundaryTerm_congr (S := S₀) _ _ _ _ _ i).2 (hsc i hi).1.symm)).trans
      ((stepObjs_congr (S := (S₀).seqDom) hU hO₁ (E Y A)).trans (hVr O₀.1 O₀.2 Y A))
  refine ⟨ε₁ + _ + ε₃, IsExponentPart.sum_congr_pot ⟨fun B hB => ((((k₁.add k₂).add k₃).sum B hB).trans ?_), ((k₁.add k₂).add k₃).bound, ((k₁.add k₂).add k₃).cont, ((k₁.add k₂).add k₃).congr⟩ hV⟩
  obtain ⟨hc₁, hc₂⟩ := couplings_cast (o.geo_eq y) (o.𝒞.withBg (o.Dy y) (o.small y))
  have hT₁ : ∀ j, @Eq (TermFamily (N := N) (S₀).seqDom) ((o.coup y).T j).E (o.𝒞.T j).E := fun j => congrFun (eq_of_heq (α := ℕ → TermFamily (N := N) (S₀).seqDom) hc₁) j
  have hT₀ : ∀ j, 1 ≤ j → j ≤ n → @Eq (TermFamily (N := N) (S₀).seqDom) (o.𝒞.T j).E
      (regularTermFamily (ℓn).toDomainSeq (fun j hj => (D.E j hj + D.Ec j hj)) j) := o.𝒞_T
  have hb₁ := HistoryTests.BoundaryChangeStep.innerExponent_eq_sum_of (fieldStep h.split.reference y.1) Φ.c D ht.nested ht.isTerm.cutoff (Nt := o.OD.Nt)
    ((fieldStep h.split.reference y.1).W.supportCollar ((o.hst y).two_le_R₂.trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _)))) (t.stepTermBase Φ.c f T Ω R Λ y.1) (A := (fieldStep h.split.reference y.1).ofForm B)
    (fun μ x => (fieldStep h.split.reference y.1).oldBackground_eq_background_of_notMem (fun hn => h.sites_eq hn) ((fieldStep h.split.reference y.1).background_facts h𝔱 (o.hst y)).2.1.1.2 (hid B hB).2.2.1.1.2) (OD := o.OD) o.OD_eq
    (E := fun j => ((o.coup y).T j).E) (β := (o.coup y).β) (fun j h1 h2 => (hT₁ j).trans (hT₀ j h1 h2)) (fun j h1 h2 => (congrFun hc₂ j).trans (o.𝒞_β j h1 h2))
  rw [(hid B hB).1] at hb₁
  refine Eq.trans ?_ (congrArg (fun z : ℂ => z - _) hb₁.symm)
  ring

end RegionObjs

end Notation

end CoreLean.WilsonLoop

end

end
