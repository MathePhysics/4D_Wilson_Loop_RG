module

public import CoreLean.WilsonLoop.Core.RegionInner
public import CoreLean.WilsonLoop.Core.OuterFieldBoundary
public import CoreLean.WilsonLoop.Core.StepFieldRegular
public import CoreLean.WilsonLoop.Core.StepFormReal
public import CoreLean.WilsonLoop.Core.StepIdentityLink
public import CoreLean.WilsonLoop.Core.StepExponentLink

@[expose] public section

/-!
# The identity of the localised action at the good fields of a region

Core, the proof of `lem:step-term`, "The inner integral": at a good field of a region and a small real field `B` the old background is minimal for the data `V_n(B)`, and the remainder of the fluctuation with
the differences of the old terms is the sum of the potentials of `prop:localised-action`.

* `RegionFieldNums`: the conditions on the threshold `ε^f` and on the constant of the data.
* `RegionObjs.identity`: the identity, the minimality of the old background for every coordinate setting, and its axial gauge.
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

/-- The support of the step of a region is that of the old label, at the orders `n ≥ 1`. -/
theorem IsRegionStep.sites_eq (h : IsRegionStep 𝒲 D f T t' Ω R Λ) (hn : n ≠ 0) : (T.W Ω).sites = t.label.supportPlus :=
  (h.split.support Ω).antisymm ((Label.step_supportPlus (.ofCascade Ω R Λ) T.hLR (Nat.one_le_iff_ne_zero.2 hn)).symm.subset.trans h.support)

/-- The bound of `B'(A)` for `g‖A‖ < ε^f = (8/3 + 2K₂)ϑ_n`. -/
def fieldMove (Φ : StepFrame C G) (n : ℕ) : ℝ := 7 / 6 * (1 + 2 * C.L ^ 3 * unitConst Φ.c.historyTests.cubeTest.r C.L) * ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n)

/-- **The conditions on the threshold `ε^f` and on the constant `cs` of the data**, for the identity of the localised action at small fields. -/
structure RegionFieldNums (𝒲 : StepWorld Φ) (n : ℕ) : Prop where
  coord : (2 + 4 * C.L ^ 3 * unitConst Φ.c.historyTests.cubeTest.r C.L) * ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) ≤ unitFixedRadius Φ.c.historyTests.cubeTest.r C.L
  move_le : fieldMove Φ n ≤ 1 / 16
  move_lt : fieldMove Φ n < (HistoryTests.BoundaryChangeStep.exists_fluctRemainder_add_eq (L := C.L) Φ.c.hr Φ.c.hG).choose
  data_le : 2 * ((C.L : ℝ) ^ 2 * (𝒲.B₃ * 𝒲.cs)) + 4 * fieldMove Φ n ≤ (HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := C.L) Φ.c.hG Φ.c.hr).choose
  le_a₁v : (HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := C.L) Φ.c.hG Φ.c.hr).choose_spec.choose * (2 * ((C.L : ℝ) ^ 2 * (𝒲.B₃ * 𝒲.cs)) + 4 * fieldMove Φ n) ≤ Φ.c.historyTests.cubeTest.a₁v
  le_curr : Real.sqrt N * ((HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := C.L) Φ.c.hG Φ.c.hr).choose_spec.choose * (2 * ((C.L : ℝ) ^ 2 * (𝒲.B₃ * 𝒲.cs)) + 4 * fieldMove Φ n)) ≤ 1 / 48
  le_a₀v : 14 * N * ((HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := C.L) Φ.c.hG Φ.c.hr).choose_spec.choose * (2 * ((C.L : ℝ) ^ 2 * (𝒲.B₃ * 𝒲.cs)) + 4 * fieldMove Φ n)) ≤
    Φ.c.historyTests.cubeTest.a₀v
  /-- The data `V_n(A)` are regular enough for the boundary fields of the old label. -/
  le_cb : (HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := C.L) Φ.c.hG Φ.c.hr).choose_spec.choose * (2 * ((C.L : ℝ) ^ 2 * (𝒲.B₃ * 𝒲.cs)) + 4 * fieldMove Φ n) ≤ 𝒲.cb
  le_cd : (HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := C.L) Φ.c.hG Φ.c.hr).choose_spec.choose * (2 * ((C.L : ℝ) ^ 2 * (𝒲.B₃ * 𝒲.cs)) + 4 * fieldMove Φ n) ≤ 𝒲.cd
  mean : Real.sqrt N * (6 * (((C.L - 1) / 2 : ℕ) : ℝ) ^ 2 * (2 * (𝒲.B₃ * 𝒲.cs) + 8 * fieldMove Φ n)) ≤ GaugeGroup.meanRadiusOf Φ.c.historyTests.cubeTest.r
  /-- The boundary fields are smaller than the threshold of the tests. -/
  weight_le : exists_stepTermIntegrand_eq_weight_smul.choose * (Φ.c.boundaryFieldRadius (n + 1) / 2) ≤ (Φ.c.historyTests.ϑ n).toReal

namespace RegionObjs

section Couplings

variable {hT : T.HasReferenceFamilies} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {ω₀ : goodFields f hT Ω R Λ t' Q}
  [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ} {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba hT t' Q ω₀)

/-- The couplings of the step of a field, over its own geometry. -/
def coup (y : goodFields f hT Ω R Λ t' Q) : StepCouplings Φ.ref (o.geo y) Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁ :=
  cast (congrArg (fun 𝒢 => StepCouplings Φ.ref 𝒢 Φ.c.ᾱ₀ Φ.c.ᾱ₁ 𝒲.E₁) (o.geo_eq y).symm) (o.𝒞.withBg (o.Dy y) (o.small y))

end Couplings

variable {h : IsRegionStep 𝒲 D f T t' Ω R Λ} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {ω₀ : goodFields f h.split.reference Ω R Λ t' Q}
  [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ} {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba h.split.reference t' Q ω₀)

local notation "𝗍" => Φ.s.ϑ n / Φ.s.g n

variable (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (y : goodFields f h.split.reference Ω R Λ t' Q)

/-- The second entry of a quadruple without `K` and `ψ` is its last component. -/
theorem _root_.CoreLean.WilsonLoop.quad_J_of_zero {N : ℕ} [NeZero N] {S : SeqDom} (U : Config N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) : (⟨U, 0, 0, p⟩ : Quad S N).J = p := by
  change Ds2 (PairConcrete.aC S) U 0 + D0 (PairConcrete.aC S) U 0 + p = p
  rw [WalkFamilies.Ds2_zero, WalkFamilies.D0_zero, zero_add, zero_add]

/-- The coupling constant and the arguments of the old terms do not change with the form of the geometry. -/
theorem _root_.CoreLean.WilsonLoop.bgArgs_cast {k n mM : ℕ} {R₀ : SeqDom} {hG : G.LieInput} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc α₀ α₁ E₀ : ℝ} {ρ : RefNumbers}
    {𝒢 𝒢' : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} (e : 𝒢 = 𝒢') (𝒞 : StepCouplings ρ 𝒢' α₀ α₁ E₀) (h : BgArgs 𝒢'.OD 𝒞.T 𝒢'.D.U) :
    BgArgs 𝒢.OD (cast (congrArg (fun 𝒢 => StepCouplings ρ 𝒢 α₀ α₁ E₀) e.symm) 𝒞).T 𝒢.D.U ∧ (cast (congrArg (fun 𝒢 => StepCouplings ρ 𝒢 α₀ α₁ E₀) e.symm) 𝒞).g = 𝒞.g := by
  subst e
  exact ⟨h, rfl⟩

/-- **The identity of the localised action at a good field and a small real field `B`**, with the minimality of the old background for every coordinate setting of the background, its axial gauge, and the regularity of its data. -/
theorem identity (hf : RegionFieldNums 𝒲 n) (i : o.Inner) (hi : o.IsGoodInner i) {B : (o.geo y).Fld} (hB : (o.geo y).IsRealField (o.coup y).g ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) B) :
    ((fieldStep h.split.reference y.1).fluctRemainder ((fieldStep h.split.reference y.1).ofForm B) + ∑ᶠ (τ : RetainedSmallField.OldTerm (S₀).seqDom) (_ : τ.Mem o.OD),
        (τ.value (S₀).P.hG o.OD (fun j => ((o.coup y).T j).E) (o.coup y).β (((fieldStep h.split.reference y.1).oldBackground ((fieldStep h.split.reference y.1).ofForm B)).toConfig.cast eN) -
          τ.value (S₀).P.hG o.OD (fun j => ((o.coup y).T j).E) (o.coup y).β ((fieldStep h.split.reference y.1).supportBackground.toConfig.cast eN)) =
      ∑ᶠ (Y : Set (o.geo y).Tr) (_ : (o.geo y).YMeets Y), ((𝒲.potO hk).Vb (o.geo y) (o.coup y) Y).V B) ∧
    (∀ τ : CoordSetting G (r0 (hS (S₀).seqDom) (avgHoloRadius Φ.c.historyTests.cubeTest.r C.L)) (hS (S₀).seqDom) (S₀).seqDom.mT (S₀).seqDom.k n,
      τ.Vref = (o.geo y).D.Vn n → (∀ c, c ∈ τ.cset ↔ c ∈ cO (S₀).seqDom n) → (∀ b, b ∈ τ.bset ↔ b ∈ bO (S₀).seqDom n) →
      SupportedMinimalField (oldSeq (o.geo y).S n) (S₀).P.hG (o.geo y).W Φ.c.historyTests.cubeTest.a₀v
        (movedData (o.geo y).S n (o.geo y).D.U (Bprime τ (((o.coup y).g : ℂ) • B)))
        (restrictSupport (oldSeq (o.geo y).S n) (o.geo y).W (((fieldStep h.split.reference y.1).oldBackground ((fieldStep h.split.reference y.1).ofForm B)).toConfig.cast eN))) ∧
    IsMinimal Φ.c.historyTests.cubeTest.hr t.label.toDomainSeq (T.W Ω).sites Φ.c.historyTests.cubeTest.hG Φ.c.historyTests.cubeTest.a₀v
        ((fieldStep h.split.reference y.1).fieldData ((fieldStep h.split.reference y.1).ofForm B))
        (SupportField.restrict (T.W Ω).sites ((fieldStep h.split.reference y.1).oldBackground ((fieldStep h.split.reference y.1).ofForm B))) ∧
      t.label.toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales Φ.c.historyTests.cubeTest.hr Φ.c.historyTests.cubeTest.hG) Φ.c.historyTests.cubeTest.hr
        ((fieldStep h.split.reference y.1).oldBackground ((fieldStep h.split.reference y.1).ofForm B)) ∧
      IsRegularData Φ.c.historyTests.cubeTest.hr t.label.toDomainSeq (T.W Ω).sites ((fieldStep h.split.reference y.1).fieldData ((fieldStep h.split.reference y.1).ofForm B))
        ((HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := C.L) Φ.c.hG Φ.c.hr).choose_spec.choose * (2 * ((C.L : ℝ) ^ 2 * (𝒲.B₃ * 𝒲.cs)) + 4 * fieldMove Φ n)) := by
  classical
  have hu := ba.nums
  have hg0 := (𝒲.split n hk).hyp.g_pos
  have hg : (fieldStep h.split.reference y.1).g = Φ.s.g n := h.g_eq
  obtain ⟨hargs, hcg⟩ := bgArgs_cast (o.geo_eq y) (o.𝒞.withBg (o.Dy y) (o.small y)) (o.args y)
  have hcg' : (o.coup y).g = Φ.s.g n := hcg.trans o.𝒞_g
  have hεf : 0 < (8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n := hu.parts.εf_pos
  have h𝔱 : Φ.c.historyTests.𝔱 = TransportRule.mean C.toScales Φ.c.historyTests.cubeTest.hr Φ.c.historyTests.cubeTest.hG := (T.oldTestsParams (.ofCascade Ω R Λ)).usesMeanTransports
  have hU : (o.geo y).D.U = (o.Dy y).U := eq_of_heq (stepGeometry_U_heq (o.geo_eq y))
  have hA0 : (fieldStep h.split.reference y.1).fieldForm ((fieldStep h.split.reference y.1).ofForm B) = B := (fieldStep h.split.reference y.1).fieldForm_ofForm hB.2 hB.1.supp
  have hw : stepTermW y.1 ∈ (T.componentFibre h.split.reference f (stepTermFibre y.1)).regularSet Ω (stepTermVout y.1) := y.2.2.1.1
  -- the step is in the coordinate setting at `ε^f`
  have hp0 : (fieldStep h.split.reference y.1).IsCoordinateStep T.ε T.a₈ := (T.componentFibre h.split.reference f (stepTermFibre y.1)).isCoordinateStep_fibreStep hw
  have hp : (fieldStep h.split.reference y.1).IsCoordinateStep T.ε ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) := ⟨hp0.1, hp0.2, hf.coord⟩
  have hsm : (fieldStep h.split.reference y.1).g * ‖B‖ < (8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n := by rw [hg, ← hcg']; exact hB.1.small
  have hgn : 0 ≤ (fieldStep h.split.reference y.1).g := by rw [hg]; exact hg0.le
  have hform : ‖lieForm (S₀).P.hG (S₀).unitBonds ((fieldStep h.split.reference y.1).ofForm B)‖ = ‖B‖ := by
    rw [← Form1.norm_cast (S₀).size_eq.symm]
    exact congrArg _ hA0
  have hA : (fieldStep h.split.reference y.1).ofForm B ∈ fluctDomain (S₀).P.hG (fieldStep h.split.reference y.1).g ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) := fun b => by
    refine (mul_le_mul_of_nonneg_left ?_ hgn).trans hsm.le
    rw [← hform, ← lieForm_apply_of_mem _ b.2]
    exact (norm_le_pi_norm (lieForm (S₀).P.hG (S₀).unitBonds ((fieldStep h.split.reference y.1).ofForm B) b.1.1) b.1.2).trans (norm_le_pi_norm (lieForm (S₀).P.hG (S₀).unitBonds ((fieldStep h.split.reference y.1).ofForm B)) b.1.1)
  have hb : ‖(fieldStep h.split.reference y.1).moveField ((fieldStep h.split.reference y.1).ofForm B)‖ ≤ fieldMove Φ n := (fieldStep h.split.reference y.1).norm_moveField_le hp hgn hεf.le le_rfl hA
  have hb0 : 0 ≤ fieldMove Φ n := (norm_nonneg _).trans hb
  -- the old background is minimal
  have hB₃ : (0 : ℝ) ≤ 𝒲.B₃ := zero_le_one.trans (o.hst y).one_le_B₃
  have hdat : 𝒲.B₃ * Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.B₃ * 𝒲.cs := mul_le_mul_of_nonneg_left h.le_cs hB₃
  have hdat0 : 0 ≤ 𝒲.B₃ * Φ.c.historyTests.newDataConstant T.ε := mul_nonneg hB₃ (o.hst y).nonneg
  obtain ⟨hmin, hax, hdr⟩ := (HistoryTests.BoundaryChangeStep.exists_isMinimal_oldBackground (L := C.L) Φ.c.hG Φ.c.hr).choose_spec.choose_spec.2.2 T.minimiserSetting rfl h𝔱 (fieldStep h.split.reference y.1)
    (o.hst y) (fun hn => h.sites_eq hn) hb hf.move_le (ε := 2 * ((C.L : ℝ) ^ 2 * (𝒲.B₃ * 𝒲.cs)) + 4 * fieldMove Φ n)
    (by have := mul_le_mul_of_nonneg_left hdat (by positivity : (0 : ℝ) ≤ 2 * (C.L : ℝ) ^ 2); linarith only [this, hb0])
    (by have : 0 ≤ (C.L : ℝ) ^ 2 * (𝒲.B₃ * 𝒲.cs) := mul_nonneg (by positivity) (hdat0.trans hdat); linarith only [this]) hf.data_le hf.le_a₁v hf.le_curr hf.le_a₀v
  -- the identity of the localised action
  have hid : IdentityAt (o.geo y) (o.coup y) (avgHoloRadius Φ.c.historyTests.cubeTest.r C.L) 𝒲.𝔫.a₈ ((8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n) ((𝒲.potO hk).Vb (o.geo y) (o.coup y)) :=
    𝒲.rM_eq ▸ (((𝒲.potO hk).clauses (o.geo y)).1 (o.coup y) hargs).1
  have hreal : ∀ {rM : ℝ}, rM = 𝒲.𝔫.rM → ∀ U₁ : Config N (SequenceAverages.N0 (S₀).seqDom), U₁ = (o.Dy y).U →
      ∀ τ : CoordSetting G (r0 (hS (S₀).seqDom) rM) (hS (S₀).seqDom) (S₀).seqDom.mT (S₀).seqDom.k n, τ.Vref = averaged (S₀).seqDom U₁ n → (∀ c, c ∈ τ.cset ↔ c ∈ cO (S₀).seqDom n) →
        (∀ b, b ∈ τ.bset ↔ b ∈ bO (S₀).seqDom n) →
        (RetainedUnit.unitForm (S₀).P.hG (S₀).seqDom n (S₀).seqDom.collarDomain U₁ (_root_.CoreLean.current (aC (oldSeq (S₀).seqDom n)) (S₀).P.hG U₁) τ
          (τ.Cmap ((fieldStep h.split.reference y.1).fluctForm ((fieldStep h.split.reference y.1).ofForm B)))).im = 0 := by
    rintro rM - U₁ rfl τ hτV hτc hτb
    have hbg := hi.bg y (bondsOf (S := (S₀).seqDom) (S₀).size_eq (S₀).unitBonds) (S₀).bondsOf_unitBonds.subset
    have k := ba.A.im_unitForm_formOf (S₀).size_eq (S₀).bondsOf_unitBonds.subset hbg (hτV.trans hbg.st.1.symm) hτc (fun b hb => (hτb b).2 hb)
      ((fieldStep h.split.reference y.1).g • (fieldStep h.split.reference y.1).ofForm B)
    have k := Eq.mp (congrArg (fun J => (RetainedUnit.unitForm (S₀).P.hG (S₀).seqDom n (S₀).seqDom.collarDomain (o.Dy y).U J τ
      (τ.Cmap (ActStep.formOf (S := (S₀).seqDom) (S₀).size_eq (S₀).unitBonds ((fieldStep h.split.reference y.1).g • (fieldStep h.split.reference y.1).ofForm B)))).im = 0) (quad_J_of_zero (S := ba.walk) (o.Dy y).U _)) k
    unfold HistoryTests.BoundaryChangeStep.fluctForm
    rw [HistoryTests.BoundaryChangeStep.lieForm_stepScaledFluct]
    exact k
  have hsc : ‖lieForm Φ.c.historyTests.cubeTest.hG _ (Φ.c.historyTests.stepScaledFluct t.label T.hLR Ω (fieldStep h.split.reference y.1).g ((fieldStep h.split.reference y.1).ofForm B))‖ ≤ (8 / 3 + 2 * Φ.K₂) * Φ.s.ϑ n := by
    refine (congrArg norm ((fieldStep h.split.reference y.1).lieForm_stepScaledFluct ((fieldStep h.split.reference y.1).ofForm B))).trans_le ?_
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hgn]
    exact (congrArg (fun r => (fieldStep h.split.reference y.1).g * r) hform).trans_le hsm.le
  have k0 := (HistoryTests.BoundaryChangeStep.exists_fluctRemainder_add_eq (L := C.L) Φ.c.hr Φ.c.hG).choose_spec.2 (fieldStep h.split.reference y.1) T.minimiserSetting rfl h.le_a₁v hp h𝔱 h.domain.symm (o.hst y) 𝒲.L_eq o.Qp o.hQp o.OD o.hNt
    (ρ₀ := Φ.ref) (α₀ := Φ.c.ᾱ₀) (α₁ := Φ.c.ᾱ₁) (E₀ := 𝒲.E₁) (o.coup y) (hcg'.trans hg.symm) hid (fun hn => h.sites_eq hn) ((fieldStep h.split.reference y.1).ofForm B) hmin
  have hU' : (fieldStep h.split.reference y.1).supportBackground.toConfig.cast eN = (o.Dy y).U :=
    ((fieldStep h.split.reference y.1).toStepGeometry_U h𝔱 (o.hst y) 𝒲.L_eq o.Qp o.hQp o.OD o.hNt).symm.trans hU
  have k := k0 (fun τ h1 _ h3 h4 => hreal (rM := avgHoloRadius Φ.c.historyTests.cubeTest.r C.L) 𝒲.rM_eq.symm ((fieldStep h.split.reference y.1).supportBackground.toConfig.cast eN) hU' τ h1 h3 h4) hsc (by rw [hA0]; exact hsm) hb hf.move_lt
    (le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by have := hdat; linarith only [this]) (by positivity)) (Real.sqrt_nonneg _)) hf.mean)
  rw [hA0] at k
  exact ⟨k.1, k.2.2, hmin, hax, hdr⟩

end RegionObjs

end Notation

end CoreLean.WilsonLoop

end
