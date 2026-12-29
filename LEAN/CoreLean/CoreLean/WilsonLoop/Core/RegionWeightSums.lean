module

public import CoreLean.WilsonLoop.Core.RegionStepInner
public import CoreLean.WilsonLoop.Core.ComponentMatch
public import CoreLean.WilsonLoop.Core.DensityStepUncut
public import CoreLean.WilsonLoop.Core.StepAxialGauge
public import CoreLean.WilsonLoop.Core.StepRemainderSum
public import CoreLean.WilsonLoop.Core.BackgroundGap

@[expose] public section

/-!
# The Terms of the Weights in a Region

* `IsRegularIn.baseFieldBounds`: the bounds of a regular gauge field in the units of the layers.
* `RegionWeightNums`: the conditions on the numbers for the terms of the weights.
* `IsRegionStep.regular_outerRegion`, `IsRegionStep.isAxialGauge_supportBackground`: the background on the region which the walks of the weights read.
* `RegionObjs.exists_weightPots`: **the potentials of the weights of a region**: their terms sum up to `ℜ` and to `𝔚`, are parts of a boundary term, are
  holomorphic in the outer field, and vanish off the outer field.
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
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {hn₀ : n ≤ Φ.D₀.toSeqDom.k}


omit [NeZero N] [CompactSpace G.carrier] in
/-- The value of a quadratic form on fields with values in the Lie algebra does not depend on the proof that `G` has one. -/
theorem quadraticForm_apply_lieInput [NeZero N] {ι : Type*} (h₁ h₂ : G.LieInput) (q : QuadraticForm ℝ (ι → GaugeGroup.LieSpace h₁)) (A : ι → GaugeGroup.LieSpace h₁) (A' : ι → GaugeGroup.LieSpace h₂) (hA : A = A') :
    q A = @DFunLike.coe (QuadraticForm ℝ (ι → GaugeGroup.LieSpace h₂)) (ι → GaugeGroup.LieSpace h₂) (fun _ => ℝ) _ q A' := congrArg (fun B => q B) hA

/-- **The bounds of a gauge field which is regular on a set of sites**, in the units of the layers. -/
theorem IsRegularIn.baseFieldBounds {S : SeqDom} {hG : G.LieInput} {τ : ℕ → ℝ} {j : ℕ} {W : Set (Site (SequenceAverages.N0 S))} {U : Config N (SequenceAverages.N0 S)} {α : ℝ} (hα : 0 ≤ α)
    (h : IsRegularIn hG S τ j S.Ω (latSupport S W) U) (hτ : ∀ l ≤ j, τ l ≤ α) (hΩ : ∀ l, j < l → S.Ω l = ∅) : RetainedBaseFieldBounds (S := S) hG W U α := fun l _ => by
  by_cases hlj : l ≤ j
  · refine ⟨fun μ ν x hP => ?_, fun μ x hx hx' h6 => ?_⟩
    · by_cases hμν : μ = ν
      · subst hμν
        rw [LatticePaths.plaq_self, Units.val_one, sub_self, SupportCont.hs_zero]
        exact mul_nonneg hα (sq_nonneg _)
      · exact (h.plaq l hlj μ ν x hμν (S.mem_toDomSeq_Ω.1 hP.1.2) ⟨ef_mem_latSupport.2 hP.1.1, ef_mem_latSupport.2 hP.2.1.1, ef_mem_latSupport.2 hP.2.2.1.1, ef_mem_latSupport.2 hP.2.2.2.1⟩).trans
          (mul_le_mul_of_nonneg_right (hτ l hlj) (sq_nonneg _))
    · have hswap : ∀ {ν : Fin 4} {z : Site (SequenceAverages.N0 S)}, PlaqIn W ν μ z → PlaqIn (RetainedSmallField.fineSet S (latSupport S W)) μ ν z := fun {ν z} hP =>
        ⟨ef_mem_latSupport.2 hP.1, ef_mem_latSupport.2 hP.2.2.1, ef_mem_latSupport.2 hP.2.1, ef_mem_latSupport.2 (by rw [add_right_comm]; exact hP.2.2.2)⟩
      have k := h.current l hlj μ x (S.mem_toDomSeq_Ω.1 hx.2) ⟨⟨ef_mem_latSupport.2 hx.1, ef_mem_latSupport.2 hx'.1⟩, fun ν hν => ⟨hswap (h6 ν hν).1, hswap (h6 ν hν).2⟩⟩
      rw [le_div_iff₀ (pow_pos (Lattices.sp_pos S.Lpos l) 3), mul_comm]
      exact k.trans (hτ l hlj)
  · have h0 : ∀ x : Site (SequenceAverages.N0 S), x ∉ S.toDomSeq.Ω l := fun x hx => by
      have h1 := S.mem_toDomSeq_Ω.1 hx
      rw [hΩ l (not_le.1 hlj)] at h1
      exact h1
    exact ⟨fun μ ν x hP => absurd hP.1.2 (h0 x), fun μ x hx _ _ => absurd hx.2 (h0 x)⟩

/-- **The conditions on the numbers for the sums of the terms of the weights and for their lower bound**: the constants of `exists_weightHolds` at the radius `t₀` of the arguments, the bound of the background at the order `0`, and
the conditions under which the form of the unit lattice is at least `γ₀` (`IsGammaGap`) and the walks which are cut and the moves are small with respect to `γ₀`. -/
structure RegionWeightNums [ConnectedSpace G.carrier] {Φ : StepFrame C G} (𝒲 : StepWorld Φ) (n : ℕ) (u : RegionNums) : Prop where
  zero_le : n = 0 → 𝒲.B₃ * Φ.δd 0 ≤ u.t₀
  hold : ∃ (c5' B2' : ℝ) (m₁ : ℕ) (c₀ C₀ : ℝ), CoreTerm.WeightSumHolds Φ.c.hr Φ.c.hG Φ.c.minimiser Φ.c.eMc c5' B2' m₁ c₀ C₀ ∧ CoreTerm.WeightLowerHolds Φ.c.hr Φ.c.hG Φ.c.minimiser Φ.c.eMc c5' B2' m₁ c₀ C₀ ∧ Φ.c.eMc + 5 ≤ C.eM ∧ 6 * C.L * (21 * C.L) * C.L ^ m₁ ≤ C.L ^ 𝒲.𝔫.mw ∧ u.t₀ ≤ c₀ ∧
    ((2 * 𝒲.𝔫.F.RW + 20) * C.L * (C.L : ℝ) ^ 𝒲.𝔫.mw + 2 * (C.L : ℝ) ^ m₁) * ((C.L : ℝ) ^ 3 * u.t₀) ≤ c5' ∧
    2 * (C.L : ℝ) ^ 2 * B2' * ((2 * 𝒲.𝔫.F.RW + 20) * C.L * (C.L : ℝ) ^ 𝒲.𝔫.mw + 2 * (C.L : ℝ) ^ m₁) * ((C.L : ℝ) ^ 3 * u.t₀) ≤ 𝒲.𝔫.F.cGam' / 2 ∧
    64 * (C.L : ℝ) ^ 6 * u.t₀ ≤ 𝒲.𝔫.γ ∧ u.t₀ ≤ 1 / (48 * Real.sqrt N) ∧
    C₀ * u.t₀ < min (1 / (48 * Real.sqrt N)) (min (𝒲.𝔫.F.cGam' / (8 * (C.L : ℝ) ^ 4)) (𝒲.𝔫.γ / (64 * (C.L : ℝ) ^ 6 * (1 + 2560 * N)))) ∧
    𝒲.𝔫.F.gapFactor N 𝒲.R₀ 𝒲.𝔫.CD * CoreTerm.stayCost C₀ u.t₀ (min (1 / (48 * Real.sqrt N)) (min (𝒲.𝔫.F.cGam' / (8 * (C.L : ℝ) ^ 4)) (𝒲.𝔫.γ / (64 * (C.L : ℝ) ^ 6 * (1 + 2560 * N))))) ≤
      1 / 4 * WalkFamilies.gammaGap Φ.c.hG 𝒲.R₀ 𝒲.𝔫.rM ∧ 0 ≤ C₀
  cut : 𝒲.𝔫.F.gapFactor N 𝒲.R₀ 𝒲.𝔫.CD * (𝒲.𝔫.F.gapDiam 𝒲.R₀.L 𝒲.𝔫.mw * (u.Crr * Real.exp (-(u.cR * C.R (n + 1))))) ≤ 1 / 4 * WalkFamilies.gammaGap Φ.c.hG 𝒲.R₀ 𝒲.𝔫.rM
  gap : ∃ (Mc : ℕ) (M₁ a₉ : ℝ), WalkFamilies.IsGammaGap Φ.c.hG 𝒲.R₀ 𝒲.𝔫.rM (WalkFamilies.gammaGap Φ.c.hG 𝒲.R₀ 𝒲.𝔫.rM) Mc M₁ a₉ ∧ Mc ≤ C.L ^ 𝒲.𝔫.mw ∧ M₁ ≤ (C.L : ℝ) ^ C.eM ∧ (C.L : ℝ) ^ C.eM * 𝒲.cloc ≤ a₉ ∧ 0 < 𝒲.cloc

variable [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ}

namespace RegionObjs

variable {h : IsRegionStep 𝒲 D f T t' Ω R Λ} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {ω₀ : goodFields f h.split.reference Ω R Λ t' Q}
  {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba h.split.reference t' Q ω₀)

local notation "𝗍" => Φ.s.ϑ n / Φ.s.g n

omit [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] in
/-- The hypotheses of the boundary change at a good field. -/
theorem hyp_fieldStep (y : goodFields f h.split.reference Ω R Λ t' Q) : (fieldStep h.split.reference y.1).Hyp 𝒲.B 𝒲.O :=
  (T.componentFibre h.split.reference f (stepTermFibre y.1)).hyp_toBoundaryChangeStep
      (.ofCascade Ω R Λ) ((T.componentFibre h.split.reference f
      (stepTermFibre y.1)).boundaryChangeParams h.split.numbers _
    (((T.componentFibre h.split.reference f
        (stepTermFibre y.1)).containsBoundaryHull_iff_stepOuter_subset _).2 (h.split.outer Ω)))
    y.2.2.1.1 y.2.2.1.2.1

omit [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] in
include T Ω R Λ in
/-- The averages of the tests are the block averages of the constructions. -/
theorem usesMean : Φ.c.historyTests.𝔱 = TransportRule.mean C.toScales Φ.c.historyTests.cubeTest.hr Φ.c.historyTests.cubeTest.hG := (T.oldTestsParams (.ofCascade Ω R Λ)).usesMeanTransports

include o in
/-- **The background on the support is in the axial gauge.** -/
theorem isAxialGauge_supportBackground (y : goodFields f h.split.reference Ω R Λ t' Q) :
    (ℓn).toDomainSeq.IsAxialGauge (TransportRule.mean C.toScales Φ.c.historyTests.cubeTest.hr Φ.c.historyTests.cubeTest.hG) Φ.c.historyTests.cubeTest.hr (fieldStep h.split.reference y.1).supportBackground := by
  obtain ⟨-, -, h1, -⟩ := (fieldStep h.split.reference y.1).background_facts (usesMean (T := T) (Ω := Ω) (R := R) (Λ := Λ)) (o.hst y)
  exact (DomainSeq.isAxialGauge_congr (fieldStep h.split.reference y.1).W.Ω_one_subset
    fun b hb => (((fieldStep h.split.reference y.1).supportBackground_apply (mem_bondsIn.1 hb).1 (mem_bondsIn.1 hb).2).symm : (fieldStep h.split.reference y.1).background b.1 b.2 = _)).1 h1

variable (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (hba : ba.IsGood)

include o hQ in
/-- **The background is regular on the region which the walks of the weights read**, with the radius `t₀` of the arguments. -/
theorem regular_outerRegion (hw : RegionWeightNums 𝒲 n ba.u) (y : goodFields f h.split.reference Ω R Λ t' Q) :
    SupportField.restrict ((ℓn).outerRegion n) (fieldStep h.split.reference y.1).supportBackground ∈ regularFields (ℓn).toDomainSeq ((ℓn).outerRegion n) Φ.c.hG ba.u.t₀ := by
  have hu := ba.nums
  have ht₀ : 0 < ba.u.t₀ := hu.parts.t₀_pos
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · -- the bound of the minimiser on its support
    obtain ⟨-, -, -, h2⟩ := (fieldStep h.split.reference y.1).background_facts (usesMean (T := T) (Ω := Ω) (R := R) (Λ := Λ)) (o.hst y)
    have hB : 𝒲.B₃ * Φ.c.historyTests.newDataConstant T.ε ≤ ba.u.t₀ := (mul_le_mul_of_nonneg_left (h.le_zero h0) (zero_le_one.trans (o.hst y).one_le_B₃)).trans (hw.zero_le h0)
    have h3 := SupportField.restrict_mem_regularFields_of_subset
        ((Label.outerRegion_step_eq_boundaryHull _ _).trans_subset (hyp_fieldStep (h :=
        h) y).boundaryHull_subset) (regularFields_mono hB h2)
    rwa [show SupportField.restrict ((ℓn).outerRegion n) (fieldStep h.split.reference y.1).background = SupportField.restrict ((ℓn).outerRegion n) (fieldStep h.split.reference y.1).supportBackground from
      funext fun b => ((fieldStep h.split.reference y.1).supportBackground_apply
          (((Label.outerRegion_step_eq_boundaryHull _ _).trans_subset (hyp_fieldStep (h :=
          h) y).boundaryHull_subset) (mem_bondsIn.1 b.2).1)
          (((Label.outerRegion_step_eq_boundaryHull _ _).trans_subset (hyp_fieldStep (h :=
          h) y).boundaryHull_subset) (mem_bondsIn.1 b.2).2)).symm] at h3
  · have k := isRegularIn_of_isLayerCritical 𝒲 (h.isLayerCritical_supportBackground hQ y ht)
    have k1 : RetainedBaseFieldBounds (S := (ℓn).toDomainSeq.toSeqDom) Φ.c.hG (Site.cast eN '' ((ℓn).supportPlus : Set (Site C.size))) ((fieldStep h.split.reference y.1).supportBackground.toConfig.cast eN) ba.u.t₀ :=
      IsRegularIn.baseFieldBounds (S := (ℓn).toDomainSeq.toSeqDom) (τ := Φ.τr) (j := n + 1) ht₀.le ⟨k.plaq, k.current⟩ hu.τr_le ((o.geo ω₀).step.empty)
    refine DomainSeq.restrict_mem_regularFields k1 fun x hx => ⟨x, ?_, rfl⟩
    exact (ℓn).support_subset_supportPlus ((ℓn).Λ_subset_support hn (Nat.le_succ n) ((ℓn).outerRegion_subset n hx))

/-- The outer field vanishes off the outer bonds. -/
theorem dataOf_eq_zero_of_notMem (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → GaugeGroup.LieSpace (S₀).P.hG) {c : LBond ba.walk} (hc : c ∉ ba.A.outerSet ((S₀).innerSet Λ)) :
    ba.A.dataOf (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) A c = 0 := by
  have h1 := congrFun ((mem_realOn (S₀).P.hG).1 (ba.A.dataOf_mem (S₀).size_eq A)).1 c
  rw [← h1]
  refine (restr_apply _ _ _).trans (ite_eq_right fun h2 => hc ?_)
  rwa [HistoryTests.BoundaryChangeStep.bondsOf_outerBonds (S := S₀) (Λ := Λ)] at h2

include hQ hba in
/-- **The potentials of the weights of a region**: their terms sum up to the remainder `ℜ` and to the change `𝔚` of the weights, they are parts of a boundary term, they are holomorphic
in the outer field, and they vanish off the outer field. -/
theorem exists_weightPots (hw : RegionWeightNums 𝒲 n ba.u) {σs : goodFields f h.split.reference Ω R Λ t' Q → CoordSetting G (r0 (hS (S₀).seqDom) 𝒲.𝔫.rM) (hS (S₀).seqDom) (S₀).seqDom.mT (S₀).seqDom.k n}
    (hl : ∀ y, IsFormLink (S₀).P.hG (S₀).size_eq (S₀).seqDom.collarDomain (fieldStep h.split.reference y.1).unitForms (o.Dy y).U (_root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U) (σs y))
    (hσ : ∀ y, ∀ Sb ⊆ bStarO (S₀).seqDom n, ba.A.Bg Sb ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ (σs y)) :
    ∃ vR vW : goodFields f h.split.reference Ω R Λ t' Q → Finset ba.A.cubes.Idx → ℂ,
      (∀ y : goodFields f h.split.reference Ω R Λ t' Q, ((weightRemainder (unitComp T Ω R Λ) ((fieldStep h.split.reference y.1).totalOuterForm Λ) (compQuad ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m (t.stepTermToBlock Φ.c f T Ω R Λ y.1) (stepTermFibre y.1) (stepTermVout y.1))
        ((fieldStep h.split.reference y.1).change ((fieldStep h.split.reference y.1).outerVariable Λ (stepTermAout y.1))) : ℝ) : ℂ) = ∑ X ∈ domains (C.pi (n + 1) hk).num, ba.A.remainderTerm (stepGrid (S₀).seqDom ba.hj) (vR y) X) ∧
      (∀ y : goodFields f h.split.reference Ω R Λ t' Q, ((weightChange (unitComp T Ω R Λ) (compQuad ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m (t.stepTermToBlock Φ.c f T Ω R Λ y.1) (stepTermFibre y.1) (stepTermVout y.1))
        ((fieldStep h.split.reference y.1).outerVariable Λ (stepTermAout y.1)) ((fieldStep h.split.reference y.1).change ((fieldStep h.split.reference y.1).outerVariable Λ (stepTermAout y.1))) : ℝ) : ℂ) =
          ∑ X ∈ domains (C.pi (n + 1) hk).num, ba.A.remainderTerm (stepGrid (S₀).seqDom ba.hj) (vW y) X) ∧
      (∀ X : Finset (C.pi (n + 1) hk).Idx, IsConn X → o.IsPart X (fun y => ba.A.remainderTerm (stepGrid (S₀).seqDom ba.hj) (vR y) X) (ba.u.β * Real.exp (-(23 / 20 * Φ.c.κ * (C.pi (n + 1) hk).linSize X)))) ∧
      (∀ X : Finset (C.pi (n + 1) hk).Idx, IsConn X → o.IsPart X (fun y => ba.A.remainderTerm (stepGrid (S₀).seqDom ba.hj) (vW y) X) (ba.u.β * Real.exp (-(23 / 20 * Φ.c.κ * (C.pi (n + 1) hk).linSize X)))) ∧
      o.IsWeightForms vR vW ∧ ∀ y (Y : Finset ba.A.cubes.Idx), (∀ (B : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → GaugeGroup.LieSpace (S₀).P.hG) (c : LBond ba.walk),
        WalkFamilies.cm c ∈ cubeSet ba.A.cubes Y → ba.A.dataOf (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) B c = 0) → vR y Y = 0 ∧ vW y Y = 0 := by
  have hu := ba.nums
  have hP := hu.parts
  have hs := T.minimiserSetting
  have hg : ∀ y : goodFields f h.split.reference Ω R Λ t' Q, (fieldStep h.split.reference y.1).g = Φ.s.g n := fun _ => h.g_eq
  have hL49 : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49
  have hmT : 2 ≤ C.mT := by
    by_contra hm
    have h2 : C.mT ≤ 1 := by omega
    have h4 : C.L ^ C.mT ≤ C.L := (Nat.pow_le_pow_right C.L_pos h2).trans_eq (pow_one _)
    have h5 := 𝒲.wide
    have h6 : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (by have := hu.mw_lt; omega) _
    omega
  have hLe : 2 * C.L ≤ C.L ^ C.eM := by
    have h1 : C.L ^ 2 ≤ C.L ^ C.eM := Nat.pow_le_pow_right C.L_pos (by have := hu.mw_lt; have := hu.mw_ge; omega)
    rw [pow_two] at h1
    exact (Nat.mul_le_mul_right _ ((by norm_num : 2 ≤ 49).trans hL49)).trans h1
  have hmR : ba.u.m + 2 ≤ C.R (n + 1) := (Nat.le_mul_of_pos_left _ (by norm_num)).trans hu.m_le
  have hPt : T.minimiserSetting.boundaryParams.toBoundaryNumbers.𝔱 = TransportRule.mean C.toScales T.minimiserSetting.boundaryParams.toBoundaryNumbers.hr T.minimiserSetting.boundaryParams.toBoundaryNumbers.hG :=
    usesMean (T := T) (Ω := Ω) (R := R) (Λ := Λ)
  have hreg := o.regular_outerRegion (h := h) hQ hw
  have hax := o.isAxialGauge_supportBackground (h := h)
  -- the terms as parts
  obtain ⟨𝒜, w, hmv, HP⟩ := exists_uncutParts (HW := hu.uncut) (s := Φ.s) hu.admissible rfl rfl (S := fun y : goodFields f h.split.reference Ω R Λ t' Q => fieldStep h.split.reference y.1) ω₀ (hj := ba.hj) (hmw := ba.hmw) (hC := ba.hC) ba.A
    (βd := Φ.Q₀.βd) hu.β_le hu.βd_lt T.minimiserSetting.boundaryParams.toBoundaryNumbers (congrArg CubeTestParams.r hs.cubeTest_eq) (congrArg CubeTestParams.eMc hs.cubeTest_eq) hPt
    (congrArg CubeTestParams.M₁ hs.cubeTest_eq) (congrArg CubeTestParams.a₀v hs.cubeTest_eq) (congrArg CubeTestParams.a₁v hs.cubeTest_eq) hs.eM₁_le 𝒲.wide
    (t₀ := ba.u.t₀) (n' := 2 * ba.u.ν₁ + ba.u.ε) (γ₀ := ba.u.γ₀ + ba.u.ε) (E := 𝗍) (R := ba.u.Rr) (θ := ba.u.θ) (g := Φ.s.g n) (φ₁ := Φ.K₁ * 𝗍) (rr := ba.u.rr) (δ := fun l => 2 * Φ.c.boundaryFieldRadius (l + 1))
    hP.t₀_pos hP.n'_pos.le hP.γ₀_pos.le rfl hP.mul_le hP.R_ge (congrArg (2 * ·) hu.field_eq) hP.δ_lt.le hP.δ_pos.le rfl hg rfl hP.θ_pos.le hP.θ_le (Λ := Λ) h.Λ_sub_choice h.Λ_sub_shrink h.newΛ_eq ba.innerSet_subset
    (m := ba.u.m) (q := ba.u.q) (tt := ba.u.tt) hu.q_le hu.q_le_m hu.q_ge hu.Crr_ge (hu.diam_le _ rfl rfl) hu.tt_ge hu.tt_le hmR (Nat.add_le_add C.eM_le_mT hk.le) hu.block_act ((by norm_num : 6 ≤ 49).trans hL49) hLe
    (Sbb := (t.formation.step hk (.ofCascade Ω R Λ) T.hLR).boundaryBonds) (Label.Formation.boundaryBonds_step_self t.formation hk (.ofCascade Ω R Λ) T.hLR)
    (Fg := fun y => (fieldStep h.split.reference y.1).supportBackground)
    (fun y ι X' hX' => by
      have hsub := (fieldStep h.split.reference ω₀.1).walkSupport_subset_outerRegion hmR hX' (Nat.add_le_add C.eM_le_mT hk.le)
      exact ⟨hsub.trans (((ℓn).outerRegion_subset n).trans ((ℓn).Λ_subset_Ω n)), SupportField.restrict_mem_regularFields_of_subset hsub (hreg y), fun x _ l hl => by rw [hPt]; exact hax y x l hl⟩)
    (pa := fun y => t.pending (t.stepTermBase Φ.c f T Ω R Λ y.1)) (Nb := (S₀).nearRecs Λ ba.hmw ba.hC)
    (𝒟 := fun X => boundedArgs Φ.c.hG (S₀).seqDom ((S₀).fieldZone kR X) ((S₀).formZone kR X) Φ.Q₀.βd ba.u.t₀ (2 * ba.u.ν₁ + ba.u.ε) (ba.u.γ₀ + ba.u.ε) ba.u.θ ((S₀).outerRecs Λ ba.hmw ba.hC)
        (fun l => 2 * Φ.c.boundaryFieldRadius (l + 1)) (Φ.s.g n) (Φ.K₁ * 𝗍) (Φ.K₂ * 𝗍) (Fin.last n) ((S₀).nearRecs Λ ba.hmw ba.hC) (ba.oldDom (ba.𝒜r X) X))
    (An := fun X => ((ℓn).bdRelics (Fin.last n) X).biUnion C.relicAnchors |>.image (Site.cast eN)) (free := fun X => (ℓn).bdRelics (Fin.last n) X = ∅)
    (Fl := Fl) (U := fun y => (o.Dy y).U) (h := hb) (A' := fun y => stepTermAout y.1)
    (fun X => o.stepBg (h := h) hQ hba X)
    (fun X => PartsNums.stepAdm ((by norm_num : 28 ≤ 49).trans 𝒲.L49) hP (fieldStep h.split.reference ω₀.1) ba.A 𝒲.L_eq 𝒲.wide hu.exp_adm hu.block_act hu.cGam'_pos hu.cGam'_le hu.cGam_le hu.cE_le hu.ccube_le hu.γ_pos hu.β_pos hu.β_le hu.βd_lt kR X)
    (fun y => o.outerArgs (h := h) hQ y) (fun y => o.Dy_U y)
  -- the sums
  obtain ⟨c5', B2', m₁, c₀, C₀, H, -, n0, n1, n2, n3, n4, n5, n6, n7, -⟩ := hw.hold
  have hsum := fun y : goodFields f h.split.reference Ω R Λ t' Q => H.sum (T := T) (Ω := Ω) (R := R) (Λ := Λ) hmT n0 𝒲.wide (hj := ba.hj) (hmw := ba.hmw) (hC := ba.hC) ba.A n1 hu.cGam'_pos hu.cGam'_le hu.cGam_le hu.cE_le hu.ccube_le
    hu.γ_pos hu.β_pos (hu.β_le.trans_lt hu.βd_lt) (α := ba.u.t₀) hP.t₀_pos n2 n3 n4 n5 n6 n7 ba.γr_nonneg ba.innerSet_subset h.split.reference (φ := stepTermFibre y.1) (v := stepTermVout y.1) (w := stepTermW y.1) y.2.2.1.1
    (B := 𝒲.B) 𝒲.fieldClose (hyp_fieldStep (h := h) y) (Fb := (fieldStep h.split.reference y.1).supportBackground) (fun μ x hx hx' => (fieldStep h.split.reference y.1).supportBackground_apply hx hx') h.newΛ_eq (m := ba.u.m) hu.m_le
    (hreg y) (hax y) (𝒜 := 𝒜 y) (u := w y) (c₁ := ba.u.cu) (C₂ := ba.u.Cu) (fun ι X hX => hmv y ι _ hX) (stepGrid (S₀).seqDom ba.hj) (pow_dvd_pow _ (Nat.add_le_add_left n.le_succ _)) (σ := σs y)
    (by
      have k := hl y
      rw [o.Dy_U y] at k
      exact Eq.mpr (congrArg (fun J => IsFormLink (S₀).P.hG (S₀).size_eq (S₀).seqDom.collarDomain (fieldStep h.split.reference y.1).unitForms
        (Config.cast eN (fieldStep h.split.reference y.1).supportBackground.toConfig) J (σs y)) (quad_J_of_zero (S := ba.walk) (Config.cast eN (fieldStep h.split.reference y.1).supportBackground.toConfig) _)) k) (by have k := hσ y _ ba.innerSet_subset; rw [o.Dy_U y] at k; exact k) (by have k := hσ y _ subset_rfl; rw [o.Dy_U y] at k; exact k)
  -- the two descriptions of the components
  have hcomp : ∀ c ∈ ba.A.outerSet ((S₀).innerSet Λ), ∀ c' ∈ ba.A.outerSet ((S₀).innerSet Λ), (outerComp T Ω R Λ c' = outerComp T Ω R Λ c ↔ (S₀).bondComp Λ c' = (S₀).bondComp Λ c) :=
    fun c hc c' hc' => outerComp_eq_iff h.newΛ_eq h.Λ_sub_shrink hc hc'
  have hY : ∀ c ∈ ba.A.outerSet ((S₀).innerSet Λ), outerRegion (hmw := ba.hmw) (hC := ba.hC) T Ω R Λ ba.u.m (outerComp T Ω R Λ c) = (S₀).compRegion ba.u.m ((S₀).bondComp Λ c) :=
    fun c hc => congrArg (fun X => (S₀).compRegion (hmw := ba.hmw) (hC := ba.hC) ba.u.m X) (compCubes_outerComp h.newΛ_eq h.Λ_sub_shrink hc)
  have hf := fun (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → GaugeGroup.LieSpace (S₀).P.hG) (c : LBond ba.walk) (hc : c ∉ ba.A.outerSet ((S₀).innerSet Λ)) => dataOf_eq_zero_of_notMem (ba := ba) A hc
  refine ⟨_, _, fun y => ?_, fun y => ?_, fun X hX => (HP (fun _ => univ) X hX).1, fun X hX => (HP (fun _ => univ) X hX).2.1,
    ⟨_, _, fun _ => rfl, fun _ => rfl, fun X hX => (HP (fun _ => univ) X hX).2.2⟩, fun y Y hY0 => ?_⟩
  · have hA := (fieldStep h.split.reference y.1).change_extendFluct_outer h.Λ_sub_choice (stepTermAout y.1)
    have a2 := ((hsum y).1 ((fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1))).1
    rw [hA]
    delta fieldStep
    rw [show t.stepTermToBlock Φ.c f T Ω R Λ y.1 = newFieldAt T (stepTermFibre y.1) (stepTermVout y.1) (stepTermW y.1) from rfl]
    refine Eq.trans (congrArg (fun a : ℝ => (a : ℂ)) ?_) (a2.trans ?_)
    · refine (weightRemainder_apply _ _ _ _).trans (Eq.trans ?_ (weightRemainder_apply _ _ _ _).symm)
      exact congrArg₂ (· - ·) (congrArg (fun v : ℝ => 2⁻¹ * v) (Finset.sum_congr rfl fun X _ => rfl)) (congrArg (fun v : ℝ => 2⁻¹ * v) (quadraticForm_apply_lieInput _ _ _ _ _ rfl))
    refine Finset.sum_congr rfl fun X _ => congrArg (fun v => ba.A.remainderTerm (stepGrid (S₀).seqDom ba.hj) v X) (funext fun Y => ?_)
    rw [o.Dy_U y]
    exact congrArg₂ (· + ·) (ba.A.cutPot_comp hcomp hY (hf _) Y _) (ba.A.uncutPot_comp hcomp hY (hf _) Y _ _ _)
  · have a1 := congrArg (fun A => ((weightChange (unitComp T Ω R Λ) (compQuad ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m (t.stepTermToBlock Φ.c f T Ω R Λ y.1) (stepTermFibre y.1) (stepTermVout y.1)) ((fieldStep h.split.reference y.1).outerVariable Λ (stepTermAout y.1)) A : ℝ) : ℂ))
      ((fieldStep h.split.reference y.1).change_extendFluct_outer h.Λ_sub_choice (stepTermAout y.1))
    have a2 := ((hsum y).1 (stepTermAout y.1)).2 ((fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1))
    refine a1.trans (a2.trans ?_)
    refine Finset.sum_congr rfl fun X _ => congrArg (fun v => ba.A.remainderTerm (stepGrid (S₀).seqDom ba.hj) v X) (funext fun Y => ?_)
    exact ba.A.changePot_comp hcomp hY (hf _) (fun c hc => (congrArg₂ (· - ·) (hf _ c hc) (hf _ c hc)).trans (sub_zero 0)) Y _ _
  · have k := (hsum y).2 Y
    have k1 := (k ((fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1)) 0 (hY0 _) (hY0 _)).1
    have k2 := (k (stepTermAout y.1) ((fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1)) (hY0 _) (hY0 _)).2
    refine ⟨Eq.trans ?_ k1, Eq.trans ?_ k2⟩
    · beta_reduce
      rw [o.Dy_U y]
      exact (congrArg₂ (· + ·) (ba.A.cutPot_comp hcomp hY (hf _) Y _) (ba.A.uncutPot_comp hcomp hY (hf _) Y _ _ _)).symm
    · exact (ba.A.changePot_comp hcomp hY (hf _) (fun c hc => (congrArg₂ (· - ·) (hf _ c hc) (hf _ c hc)).trans (sub_zero 0)) Y _ _).symm

end RegionObjs

end Notation

end CoreLean.WilsonLoop

end
