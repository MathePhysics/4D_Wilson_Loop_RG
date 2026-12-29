module

public import CoreLean.WilsonLoop.Core.RegionInner
public import CoreLean.WilsonLoop.Core.RegionReal
public import CoreLean.WilsonLoop.Core.RegionValue
public import CoreLean.WilsonLoop.Core.RegionWeightLower
public import CoreLean.WilsonLoop.Core.StepNewPolymers

@[expose] public section

/-!
# The new term as its weight times an exponential

Core, the proof of `thm:step-density` (`BALABAN_CORE.tex`): at a good field the integrand of the new term is the product of the local weights and of the exponential of the old exponent at the new background, of the
sum of the numbers `P(X)`, and of a constant; at the other fields of the set the weights vanish. The integrand is a nonnegative real number, so that the numbers `P(X)` can be replaced by their real parts.

* `IsRegionStep.ae_mem`: at almost every field the old term has a history at almost every inner variable.
* `IsRegionStep.weight_eq_zero`: the weights vanish at the fields which are not good.
* `RegionObjs.exists_cd`: the logarithm of the Gaussian integral is a constant and the sum of the terms of the determinant.
* `RegionObjs.integrand_eq`: **the integrand of the new term with the real parts of the numbers `P(X)`.**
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

/-- The background quadruple of a step consists of the background and its current. -/
theorem _root_.CoreLean.WalkFamilies.FluctStep.qBg_eq {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc α₀ α₁ E₀ : ℝ} {k n mM : ℕ} {ρ : RefNumbers}
    {𝔫 : FluctNums} {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀} (X : FluctStep 𝔫 𝒢 𝒞) :
    X.qBg.U = 𝒢.D.U ∧ X.qBg.J = _root_.CoreLean.current (aC (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) hG 𝒢.D.U := by
  have e : X.qBg = ⟨𝒢.D.U, 0, 0, _root_.CoreLean.current (aC (walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC)) hG 𝒢.D.U⟩ := pt_bgW (T := walkSeq 𝒢.S n 𝔫.mw X.hmw X.hC) hG 𝒢.D.U_G
  rw [e]
  exact ⟨rfl, quad_J_of_zero _ _⟩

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

namespace IsRegionStep

variable {h : IsRegionStep 𝒲 D f T t' Ω R Λ} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} {ht : Φ.IsStepTerm hn₀ Rf D t} [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ}
  (ba : RegionBase (T := T) ht Ω R Λ b) {Q : Set (t.stepTermField Φ.c f T Ω R Λ)}

omit [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] in
/-- **At almost every field the old term has a history at almost every inner variable.** -/
theorem ae_mem (h : IsRegionStep 𝒲 D f T t' Ω R Λ) (ht : Φ.IsStepTerm hn₀ Rf D t) : ∀ᵐ y ∂t.stepTermMeasure Φ.c f T Ω R Λ, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ :=
  ht.isTerm.ae_mem_history h.split.reference h.split.isBoundaryChange h.split.numbers (h.split.outer Ω) h.R_sub h.Λ_sub

/-- **The weights vanish at the fields which are not good.** -/
theorem weight_eq_zero {y : t.stepTermField Φ.c f T Ω R Λ} (hy : y ∈ Q) (hy' : y ∉ goodFields f h.split.reference Ω R Λ t' Q) :
    Φ.c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock Φ.c f T Ω R Λ y) *
      (((stepLocalWeights ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m 𝒲.gap h.split.numbers.M_le h.newΛ_eq h.stateLocal t').toStepWeights h.newΛ_eq).total h.newΛ_eq y : ℝ≥0) = 0 := by
  have hs := h.split
  by_cases hχ : Φ.c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock Φ.c f T Ω R Λ y) = 0
  · rw [hχ, zero_mul]
  refine mul_eq_zero_of_right _ ?_
  by_cases hs' : y ∈ t.stepTermSupport Φ.c f T hs.reference Ω R Λ
  swap
  · exact total_stepLocalWeights_eq_zero ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m 𝒲.gap hs.reference hs.isBoundaryChange 𝒲.fieldClose 𝒲.c_bc_le hs.numbers (hs.outer Ω) hs.threshold hs.threshold_le h.R_sub h.newΛ_eq h.Λ_sub h.stateLocal hχ hs'
  have k := total_stepLocalWeights_eq_zero_of ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m 𝒲.gap hs.reference hs.isBoundaryChange 𝒲.fieldClose 𝒲.c_bc_le hs.numbers (hs.outer Ω) hs.threshold hs.threshold_le h.R_sub h.newΛ_eq h.Λ_sub h.stateLocal y hχ
  have hw : stepTermW y ∈ (T.componentFibre hs.reference f (stepTermFibre y)).regularSet Ω (stepTermVout y) := hs'.1
  have hA : stepTermAout y ∈ (fieldStep hs.reference y).outerPreDomain Λ := hs'.2.2
  rw [Set.indicator_of_mem hw, Set.indicator_of_mem hA] at k
  by_cases ha : f.totalWeight (stepTermFibre y) (stepTermOutField y) = 0
  · exact k (by rw [ha, NNReal.coe_zero, zero_mul, zero_mul])
  by_cases ho : (fieldStep hs.reference y).outerTests Λ (Φ.c.historyTests.ϑ n) t' (t.label.regionInnerCubes Ω \ R) R (Φ.c.historyTests.stepRadius 𝒲.O n) (stepTermAout y) = 0
  · exact k (by rw [ho, zero_mul, mul_zero, zero_mul])
  by_cases hz : (T.componentFibre hs.reference f (stepTermFibre y)).zetaTestWeight (.ofCascade Ω R Λ) (stepTermW y) (stepTermVout y) (stepInnerFluct hs.reference y 0) = 0
  · exact k (mul_eq_zero_of_left (mul_eq_zero_of_right _ (mul_eq_zero_of_right _ hz)) _)
  exact absurd ⟨hy, hs', hχ, ha, ho, hz⟩ hy'

end IsRegionStep

namespace RegionObjs

variable {h : IsRegionStep 𝒲 D f T t' Ω R Λ} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {ω₀ : goodFields f h.split.reference Ω R Λ t' Q}
  [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ} {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba h.split.reference t' Q ω₀)

local notation "𝗍" => Φ.s.ϑ n / Φ.s.g n

variable (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (y : goodFields f h.split.reference Ω R Λ t' Q)

/-- The tail potentials vanish at sets which are not connected. -/
theorem tail_eq_zero (i : o.Inner) (hi : o.IsGoodInner i) (Y : Finset (scaleGrid (S₀).seqDom n).Idx) (hY : ¬ IsConn Y) :
    ba.A.tailOuterPot ((S₀).innerSet Λ) ba.u.rr Y ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩
      (ba.A.dataOf (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) ((fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1))) = 0 :=
  ba.A.tailOuterPot_of_not_isConn ba.γr_nonneg ba.innerSet_subset ((hi.bg y _ ba.innerSet_subset).good.1.mono (Set.subset_univ _)) hY _

/-- **The logarithm of the Gaussian integral** is a constant, the same for all fields, and the sum of the terms of the determinant. -/
theorem exists_cd (i : o.Inner) (hi : o.IsGoodInner i) : ∃ cd : ℝ, ∀ y : goodFields f h.split.reference Ω R Λ t' Q, ((Real.log (∫ Z, Real.exp (-(fieldStep h.split.reference y.1).innerGaussForm Λ Z / 2)) : ℝ) : ℂ) =
    cd + ∑ X ∈ domains (C.pi (n + 1) hk).num, (i.X y).detPolymer 𝒲.Br_eq X := by
  refine ⟨((Module.finrank ℝ (JacReal.VR (S₀).P.hG) * (Finset.univ.filter fun c : LBond (walkSeq (S₀).seqDom n 𝒲.𝔫.mw ba.hmw ba.hC) => c ∈ sBondSet (S₀).seqDom n (bStarΛ (S₀).seqDom n (gset (S₀).seqDom (n + 1) ba.Λ'))).card : ℕ) : ℝ) / 2 * Real.log (2 * Real.pi / 𝒲.𝔫.F.γr), fun y => ?_⟩
  have eU : (o.geo y).D.U = (o.Dy y).U := eq_of_heq (stepGeometry_U_heq (o.geo_eq y))
  have k : IsFormLink (S₀).P.hG (S₀).size_eq (S₀).seqDom.collarDomain (fieldStep h.split.reference y.1).unitForms (o.geo y).D.U (_root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.geo y).D.U) (i.X y).σ := by
    rw [eU]
    exact hi.link y
  obtain ⟨e1, e2⟩ := (i.X y).qBg_eq
  have hl : IsFormLink (S₀).P.hG (S₀).size_eq (S₀).seqDom.collarDomain (fieldStep h.split.reference y.1).unitForms (i.X y).qBg.U (i.X y).qBg.J (i.X y).σ := by
    rw [e1, e2]
    exact k
  exact (HistoryTests.BoundaryChangeStep.log_integral_innerGaussForm (fieldStep h.split.reference y.1) (Λ := Λ) (o.hst y) 𝒲.L_eq o.Qp o.hQp o.OD o.hNt ba.mem_Λ' i.inner (i.X y) hl 𝒲.Br_eq).2

/-- **The exponential of a good field**: the exponent of the old term at the new background, the sum of the numbers `P(X)`, and a constant. -/
theorem exp_eq (i : o.Inner) (hi : o.IsGoodInner i) (hP : ∀ y, o.IsInnerPot i y) {cd : ℝ}
    (hcd : ((Real.log (∫ Z, Real.exp (-(fieldStep h.split.reference y.1).innerGaussForm Λ Z / 2)) : ℝ) : ℂ) = cd + ∑ X ∈ domains (C.pi (n + 1) hk).num, (i.X y).detPolymer 𝒲.Br_eq X) :
    stepTermConstant h.split.reference y.1 • Complex.exp (stepTermExponentAt ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m D h.split.reference (o.innerExp i hP y) y.1) =
      Complex.exp (t.exponentAt Φ.c D (t.stepTermBase Φ.c f T Ω R Λ y.1) (fieldStep h.split.reference y.1).background + ∑ X ∈ domains (C.pi (n + 1) hk).num, o.polymer i hP y X + (stepExponentConstant T Ω cd : ℝ)) :=
  stepTermConstant_smul_exp_eq (D := D) (y := y.1) (cd := cd) (Λ₀ := ba.Λ₀) (Λ' := ba.Λ') (q := Real.log (∫ Z, Real.exp (-(fieldStep h.split.reference y.1).innerGaussForm Λ Z / 2)))
    (Ea := fun X => ba.A.innerE ((S₀).innerSet Λ) ba.u.rr Finset.univ (o.Dy y).U (i.w y) (i.fd y) i.t_pos (hP y) (i.l y) (X : Finset (stepGrid (S₀).seqDom ba.hj).Idx))
    (Ed := fun X => (i.X y).detPolymer 𝒲.Br_eq X) (b := fun Y => o.Vb y Y (Ao y)) (V := fun Y => o.Vr i y Y (Ao y))
    (Tl := fun Y => ba.A.tailOuterPot ((S₀).innerSet Λ) ba.u.rr Y ⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩
      (ba.A.dataOf (S₀).size_eq ((Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ) ((fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1))))
    (vR := i.vR y) (vW := i.vW y) (𝒥 := o.innerExp i hP y) ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m h.split.reference (isRealUnitAverage (h := h) y) (o.tail_eq_zero (h := h) y i hi) hcd (hi.weightR y) (hi.weightW y) (by
      unfold innerExp
      refine congrArg₂ (fun a b : ℂ => a + b) ?_ ?_
      · refine congrArg₂ (fun a b : ℂ => a + b) ?_ ?_
        · rfl
        · rfl
      · rfl)

include hQ in
/-- **The integrand of the new term at a good field** (`thm:step-density`): the product of the local weights times the exponential of the old exponent at the new background, of the real parts of the numbers `P(X)`, and
of a constant. The integrand is real and nonnegative, and so is the product of the weights. -/
theorem integrand_eq (hwn : RegionWeightNums 𝒲 n ba.u) (i : o.Inner) (hba : ba.IsGood) (hcb : ∀ j < n, |(D.coupling j ^ 2)⁻¹ - (D.coupling (j + 1) ^ 2)⁻¹| ≤ b) (hD : D.IsRealOnReal G (Φ.Sp.regularPairs Φ.c) Φ.Sp.derived n)
    (hgD : Φ.s.g n ^ 2 = D.coupling n ^ 2) (hf : RegionFieldNums 𝒲 n) {Bb εb η : ℝ} (hw' : RegionWalkNums 𝒲 n ba.u Bb εb η) (hi : o.IsGoodInner i) (hP : ∀ y, o.IsInnerPot i y) {cd : ℝ}
    (hcd : ((Real.log (∫ Z, Real.exp (-(fieldStep h.split.reference y.1).innerGaussForm Λ Z / 2)) : ℝ) : ℂ) = cd + ∑ X ∈ domains (C.pi (n + 1) hk).num, (i.X y).detPolymer 𝒲.Br_eq X) :
    t.stepTermIntegrand Φ.c D f T h.split.reference Ω R t' Λ y.1 =
      (Φ.c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock Φ.c f T Ω R Λ y.1) *
        (((stepLocalWeights ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m 𝒲.gap h.split.numbers.M_le h.newΛ_eq h.stateLocal t').toStepWeights h.newΛ_eq).total h.newΛ_eq y.1 : ℝ≥0) : ℝ) •
          Complex.exp (t.exponentAt Φ.c D (t.stepTermBase Φ.c f T Ω R Λ y.1) (fieldStep h.split.reference y.1).background +
            ∑ X ∈ domains (C.pi (n + 1) hk).num, ((o.polymer i hP y X).re : ℂ) + (stepExponentConstant T Ω cd : ℝ)) := by
  have hg0 := (𝒲.split n hk).hyp.g_pos
  have hl : IsFormLink (S₀).P.hG (S₀).size_eq (S₀).seqDom.collarDomain (fieldStep h.split.reference y.1).unitForms (⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ : Quad ba.walk N).U
      (⟨(o.Dy y).U, 0, 0, _root_.CoreLean.current (aC ba.walk) (S₀).P.hG (o.Dy y).U⟩ : Quad ba.walk N).J (i.X y).σ :=
    Eq.mpr (congrArg (fun J => IsFormLink (S₀).P.hG (S₀).size_eq (S₀).seqDom.collarDomain (fieldStep h.split.reference y.1).unitForms (o.Dy y).U J (i.X y).σ) (quad_J_of_zero (S := ba.walk) (o.Dy y).U _)) (hi.link y)
  have k := exists_stepTermIntegrand_eq_weight_smul.choose_spec.2 ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m 𝒲.gap ht.isTerm ht.axial h.stateLocal h.split.reference h.split.isBoundaryChange 𝒲.fieldClose 𝒲.c_bc_le h.split.numbers
    (h.split.outer Ω) h.split.threshold h.split.threshold_le h.R_sub h.newΛ_eq h.Λ_sub (D := D) (by rw [h.g_eq, hgD]) (𝒲.thr_small n hk).1 (𝒲.thr_small n hk).2 (hQ y.1 y.2.1)
    (fun _ _ _ _ _ => ba.A.posDef_unitRealForm (S₀).size_eq hl ba.innerSet_subset (hi.bg y _ ba.innerSet_subset))
    (fun _ _ _ _ _ b _ => (mul_le_mul_of_nonneg_left (h.boundaryField_lt hQ y ht b).le exists_stepTermIntegrand_eq_weight_smul.choose_spec.1.le).trans hf.weight_le)
    (fun _ _ _ _ _ X => o.weight_lower (h := h) hQ hwn y (hi.bg y) (stepTermAout y.1) X)
    (𝒥 := o.innerExp i hP y) (fun _ _ _ _ _ => o.innerIntegral_eq (h := h) hQ y i hba hcb hf hw' hi hP)
  rw [mul_comm (stepTermConstant h.split.reference y.1), mul_smul, o.exp_eq (h := h) y i hi hP hcd] at k
  obtain ⟨q, hq, hq'⟩ := stepTermIntegrand_eq_ofReal h.split.reference (R := R) (t' := t') (Λ := Λ) ht.isTerm (ht.isTerm.isPositive hD) y.1
  have hw0 : 0 ≤ Φ.c.historyTests.regionTest (n + 1) hk ((C.r (n + 1) hk).unionSites Ω) (t.stepTermToBlock Φ.c f T Ω R Λ y.1) *
      (((stepLocalWeights ba.A ba.γr_nonneg ba.innerSet_subset ba.u.m 𝒲.gap h.split.numbers.M_le h.newΛ_eq h.stateLocal t').toStepWeights h.newΛ_eq).total h.newΛ_eq y.1 : ℝ≥0) :=
    mul_nonneg (regionTest_mem_Icc ..).1 (NNReal.coe_nonneg _)
  rw [hq'] at k ⊢
  refine (smul_exp_eq_smul_exp_re hw0 hq k).trans (congrArg _ (congrArg Complex.exp ?_))
  rw [Complex.add_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_add, Complex.ofReal_add, Complex.re_sum, Complex.ofReal_sum]
  exact congrArg (fun z : ℂ => z + _ + _) (Complex.ext (Complex.ofReal_re _) ((Complex.ofReal_im _).trans (h.im_exponentAt hQ y ht hD).symm))

end RegionObjs

end Notation

end CoreLean.WilsonLoop

end
