module

public import CoreLean.WilsonLoop.Core.RegionInner
public import CoreLean.WilsonLoop.Core.OuterFieldBoundary
public import CoreLean.WilsonLoop.Core.RegionExponent

@[expose] public section

/-!
# The inner integral of a region

Core, the proof of `prop:inner-exponent`.

* `RegionObjs.isRealUnitAverage`, `RegionObjs.centralFactorIn_pos`: the average at the reference field of a good field is real and invertible, so the factor `z^in` is positive.
* `RegionObjs.innerIntegral_eq`: **the inner integral of a good field is the exponential of `RegionObjs.innerExp`.**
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

namespace RegionObjs

variable {h : IsRegionStep 𝒲 D f T t' Ω R Λ} {hn₀ : n ≤ Φ.D₀.toSeqDom.k} {ht : Φ.IsStepTerm hn₀ Rf D t} {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} {ω₀ : goodFields f h.split.reference Ω R Λ t' Q}
  [ConnectedSpace G.carrier] [Fact ((refStep T Ω R Λ).seqDom.IsWide (refStep T Ω R Λ).seqDom.collarDomain)] {b : ℝ} {ba : RegionBase (T := T) ht Ω R Λ b} (o : RegionObjs ba h.split.reference t' Q ω₀)

local notation "𝗍" => Φ.s.ϑ n / Φ.s.g n

variable (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (y : goodFields f h.split.reference Ω R Λ t' Q)

/-- **The average at the reference field of a good field is real and invertible.** -/
theorem isRealUnitAverage : IsRealUnitAverage G Φ.c.historyTests.cubeTest.r C.L (fieldStep h.split.reference y.1).stepReference.toConfig (t.label.stepCoordinateSets T.hLR Ω).coarse := by
  have hw := y.2.2.1.1
  have hp := (T.componentFibre h.split.reference f (stepTermFibre y.1)).isStepCoordinatePoint hw
  have k := (IsRealCoordinateSetting.of_gField hp.isCoordinateSetting).isRealUnitAverage Φ.c.historyTests.cubeTest.hG Φ.c.historyTests.cubeTest.hr C.odd_L (C.two_le_cellNum (n + 1))
  have e := (T.componentFibre h.split.reference f (stepTermFibre y.1)).stepReference_fibreStep (σ := .ofCascade Ω R Λ) hw
  exact (congrArg (fun V : GField G _ => IsRealUnitAverage G Φ.c.historyTests.cubeTest.r C.L V.toConfig (t.label.stepCoordinateSets T.hLR Ω).coarse) e).mpr k

/-- **The factor `z^in` of a good field is positive.** -/
theorem centralFactorIn_pos : 0 < (fieldStep h.split.reference y.1).centralFactorIn Λ := by
  have hz := (isRealUnitAverage (h := h) y).centralFactor_pos Φ.c.historyTests.cubeTest.hG
  have e := (fieldStep h.split.reference y.1).centralFactorIn_mul_centralFactorOut (Λ := Λ)
  have h0 : (fieldStep h.split.reference y.1).centralFactorIn Λ ≠ 0 := left_ne_zero_of_mul (e.trans_ne hz.ne')
  exact lt_of_le_of_ne (Finset.prod_nonneg fun _ _ => inv_nonneg.2 (abs_nonneg _)) h0.symm

variable (i : o.Inner) (hba : ba.IsGood) (hcb : ∀ j < n, |(D.coupling j ^ 2)⁻¹ - (D.coupling (j + 1) ^ 2)⁻¹| ≤ b)

include hQ hba hcb in
/-- **The inner integral of a good field is an exponential.** -/
theorem innerIntegral_eq (hf : RegionFieldNums 𝒲 n) {Bb εb η : ℝ} (hw' : RegionWalkNums 𝒲 n ba.u Bb εb η) (hi : o.IsGoodInner i) (hP : ∀ y, o.IsInnerPot i y) :
    (fieldStep h.split.reference y.1).innerIntegral Λ (Φ.c.historyTests.ϑ n) ((fieldStep h.split.reference y.1).innerExponent t Φ.c D (f.fibrePoint (stepTermFibre y.1) 1))
      ((fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1)) = Complex.exp (o.innerExp i hP y) := by
  classical
  have hu := ba.nums
  have hg0 := (𝒲.split n hk).hyp.g_pos
  have hg : (fieldStep h.split.reference y.1).g = Φ.s.g n := h.g_eq
  have h15 : (32768 : ℝ) ≤ Φ.c.κ := le_trans (by unfold kappaL; norm_num) hu.κ_kappaL
  obtain ⟨hargs, hcg⟩ := bgArgs_cast (o.geo_eq y) (o.𝒞.withBg (o.Dy y) (o.small y)) (o.args y)
  have hcg' : (o.coup y).g = Φ.s.g n := hcg.trans o.𝒞_g
  have kb : bgPotential (𝒲.potO hk) (o.geo y) (o.coup y) = o.Vb y := eq_of_heq (bgPotential_congr (𝒲.potO hk) (o.geo_eq y) (o.𝒞.withBg (o.Dy y) (o.small y)))
  obtain ⟨I, -, -⟩ := hu.parts.inner (S := (S₀).seqDom) (T := ba.walk) (Dd := ba.u.Dd) (rr := ba.u.rr) rfl rfl rfl rfl hu.Dd_ge hu.rr_ge
  obtain ⟨ε', hp⟩ := o.exists_exponentPart (h := h) hQ y hba hcb hf hw' i hi
  have hl : IsFormLink (S₀).P.hG (S₀).size_eq (S₀).seqDom.collarDomain (fieldStep h.split.reference y.1).unitForms (@WalkFamilies.pt N G (S₀).P.hG ba.walk (o.Dy y).U (i.w y (i.l y))).U
      (@WalkFamilies.pt N G (S₀).P.hG ba.walk (o.Dy y).U (i.w y (i.l y))).J (i.X y).σ := by
    rw [hi.pt_l y]
    exact Eq.mpr (congrArg (fun J => IsFormLink (S₀).P.hG (S₀).size_eq (S₀).seqDom.collarDomain (fieldStep h.split.reference y.1).unitForms (o.Dy y).U J (i.X y).σ)
      (quad_J_of_zero (S := ba.walk) (o.Dy y).U _)) (hi.link y)
  have hbg : ∀ Sb ⊆ bStarO (S₀).seqDom n, ba.A.Bg Sb (@WalkFamilies.pt N G (S₀).P.hG ba.walk (o.Dy y).U (i.w y (i.l y))) (i.X y).σ := fun Sb hSb => by
    rw [hi.pt_l y]
    exact hi.bg y Sb hSb
  have hAo := o.outerField_mem (h := h) hQ y
  have hw : stepTermW y.1 ∈ (T.componentFibre h.split.reference f (stepTermFibre y.1)).regularSet Ω (stepTermVout y.1) := y.2.2.1.1
  have hout : ∀ b ∈ C.bondsAtBoundary hk (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).region Λ,
      fluctMagnitude (fieldStep h.split.reference y.1).g (C.fluctOnBonds n hk _ ((fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1))) b < Φ.c.historyTests.ϑ n := fun b hb =>
    HistoryTests.StepIdentitySetting.outerField_lt_of_mem_bondsAtBoundary (T := T.componentFibre h.split.reference f (stepTermFibre y.1)) h.split.isBoundaryChange h.split.numbers (h.split.outer Ω) hw y.2.2.1.2.1 y.2.2.1.2.2
      h.Λ_sub_choice h.split.threshold_le y.2.2.2.2.2.1 hb
  have H := HistoryTests.BoundaryChangeStep.innerIntegral_eq_exp_of_isPot (S := fieldStep h.split.reference y.1) (Λ := Λ) (hst := o.hst y) (hL := 𝒲.L_eq) (Q := o.Qp) (hQ := o.hQp) (OD := o.OD) (hNt := o.hNt)
    (𝒱 := 𝒲.potO hk) (𝒞 := o.coup y) (A := ba.A) (Pr := RepCoords (S₀).P.hG (SequenceAverages.N0 ba.walk) (n + 1))
    (Θ := (fieldStep h.split.reference y.1).innerExponent t Φ.c D (f.fibrePoint (stepTermFibre y.1) 1)) (Aout := (fieldStep h.split.reference y.1).outerField Λ (stepTermAout y.1)) (ϑ := Φ.c.historyTests.ϑ n)
    (Λ₀ := ba.Λ₀) (Λ' := ba.Λ') (t := 𝗍) (tout := ba.u.y₀) (ε := ε') (V := o.Vr i y) (CA := ba.u.CA) (T₂ := 2 * Φ.K₂ * 𝗍 + 1) (η := ba.u.η) (r := ba.u.rr) (U := (o.Dy y).U) (w := i.w y) (f := i.fd y) (cA := ba.u.cA) (Cr := ba.u.Cr)
    (εV' := ba.u.ε') (l := i.l y) (𝓛 := i.𝓛 y) (s := (i.X y).σ) (hargs := hargs) (hbs := rfl) (hΛ₀ := ba.gset_Λ₀) (hΛ' := ba.Λ'_subset) (hset := ba.mem_Λ') (hεf := hu.parts.εf_pos) (ht := i.t_pos) (htout := hu.parts.y_pos)
    (hin := by rw [hcg']; exact hu.parts.in_le) (hgout := by rw [hcg']; exact hu.parts.out_le) (hp := hp) (h := hi.sys y) (hγr := ba.γr_nonneg) (hc := I.const) (hη := I.η_nonneg) (hcond := I.cond) (hθ := I.thM_le)
    (hκ₂ := by unfold PolymerGrid.kappa2; have := Real.log_two_lt_d9; linarith only [h15, this])
    (hε := I.epsHm_le.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith only [h15])) PolymerGrid.c7_pos.le)) (hl := hi.l_mem y) (hB := hbg _ ba.innerSet_subset) (hB' := hbg _ subset_rfl) (hLk := hl)
    (hg := hg.symm ▸ hg0) (hϑ := by rw [hg, mul_div_cancel₀ _ hg0.ne']; exact hu.ϑ_eq)
    (hAout := fun u => by
      obtain ⟨⟨μ, z⟩, hz⟩ := u
      obtain ⟨z, rfl⟩ := Site.cast_surjective (S₀).size_eq z
      have k := hAo.2.2 μ z
      rwa [Ao, WalkFamilies.ActStep.formOf_of_mem (S := (S₀).seqDom) (S₀).size_eq _ (b := (μ, z)) hz] at k)
    (hout := hout)
    (hf := (hi.fd_l y).trans (ba.A.dataOf_extendFluct (S₀).size_eq _ _).symm) (hz := centralFactorIn_pos (h := h) y)
    (hΓ := ba.A.posDef_unitRealForm (S₀).size_eq hl ba.innerSet_subset (hbg _ ba.innerSet_subset)) (hV₀ := kb.symm) (hP := hP y)
    (hsh := fun μ h1 h2 => o.shiftBd (h := h) hQ y i hba hcb hi (hP y) h1 h2)
  refine H.trans (congrArg Complex.exp ?_)
  unfold innerExp
  refine congrArg₂ (fun a b : ℂ => a + b) ?_ (congrArg₂ (fun a b : ℂ => a + b) ?_ (congrArg₂ (fun a b : ℂ => a + b) ?_ ?_))
  · refine congrArg₂ (fun a b : ℂ => a + b) ?_ ?_
    · rfl
    · rfl
  · rfl
  on_goal 2 => rfl
  refine Finset.sum_congr rfl fun Y _ => ?_
  exact congrArg₂ (fun q g => ba.A.tailOuterPot ((S₀).innerSet Λ) ba.u.rr Y q g) (hi.pt_l y) (hi.fd_l y)

end RegionObjs

end Notation

end CoreLean.WilsonLoop

end
