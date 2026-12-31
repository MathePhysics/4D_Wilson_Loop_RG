module

public import CoreLean.WilsonLoop.Core.RegionExist
public import CoreLean.WilsonLoop.Core.RegionInside
public import CoreLean.WilsonLoop.Core.StepBackgroundPair
public import CoreLean.LAStepSecond

@[expose] public section

/-!
# The Geometry of a Step in a Region of the Density

The support of a step in a region is a support of a step for the geometry (`IsRegionStep.isStepSupport`), the operators of the walks exist for every geometry over a sequence with the numbers of the
density (`RegionNums.IsGood.exists_objs`), and the background of a good field is an argument of the old regular terms (`IsRegionStep.background_mem_moveArgs`).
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

/-- **The conditions of the objects of a step in a region** on the constants: the spaces of pairs do not depend on the domains of the sequence (`exists_agreeAt`), the walks of the setting fit into the
blocks, and the projected second current vanishes at the backgrounds (`step_second_zero`). -/
structure RegionObjsNums {Φ : StepFrame C G} (𝒲 : StepWorld Φ) : Prop where
  agree : ∀ (D : DomainSeq C.toScales C.eM C.eM_le_mT 27), ∀ j ≤ C.k, PairsAgreeAt Φ.Q₀ D.toSeqDom.R D.toSeqDom.one_le_R D.toSeqDom.Ω D.toSeqDom.Ω_zero D.toSeqDom.Ω_succ D.toSeqDom.Ω_top
    D.toSeqDom.cubes D.toSeqDom.sep j Φ.c.ᾱ₀ Φ.c.ᾱ₁
  block : (24 + 2 * 𝒲.ν.RW) * C.L ^ 𝒲.ν.mw * C.L ≤ C.L ^ C.eM
  second : ∀ (S : SeqDom) (n : ℕ), S.L = C.L → S.mM = C.eM → n < S.k → 10 * S.L ^ S.mM < S.L ^ S.mT → 27 ≤ S.R → S.Ω (n + 2) = ∅ →
    ∀ (hmw' : 𝒲.𝔫.mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) 𝒲.𝔫.mw) (ΩD : Set (Tor (ellT S.L S.mT))),
      S.IsWide ΩD → (∀ hM hR, GridDirichlet (walkSeq S n 𝒲.𝔫.mw hmw' hC) hM hR ΩD) →
    ∀ W : Set (Site (SequenceAverages.N0 S)), IsWalkSupport S n 𝒲.𝔫.mw 𝒲.F.RW ΩD W →
    ∀ U : Config N (SequenceAverages.N0 S), (∀ μ x, U μ x ∈ G.carrier) →
      (∀ μ x, x ∉ bondsOf W μ → U μ x = 1) → RetainedBaseFieldBounds (S := S) Φ.c.hG W U 𝒲.cloc → CriticalField S Φ.c.hG U →
      retainedSecondProjectedGreen (S := walkSeq S n 𝒲.𝔫.mw hmw' hC) Φ.c.hG ΩD U
        (current (PairConcrete.aC (walkSeq S n 𝒲.𝔫.mw hmw' hC)) Φ.c.hG U)
        (current (PairConcrete.aC (walkSeq S n 𝒲.𝔫.mw hmw' hC)) Φ.c.hG U) = 0

/-- **The operators of the walks exist for every geometry of a step** over a sequence with the numbers of the density and a Dirichlet domain which is a support of the walks. -/
theorem RegionNums.IsGood.exists_objs {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} [ConnectedSpace G.carrier] {b : ℝ} {u : RegionNums} (hu : u.IsGood 𝒲 hk b) (hon : RegionObjsNums 𝒲)
    (𝒢 : StepGeometry Φ.c.hG 𝒲.R₀ 𝒲.P₀ 𝒲.ν Φ.c.κ Φ.c.ᾱ₀ Φ.c.a₀v Φ.c.a₁v 𝒲.B₃ 𝒲.εBF 𝒲.cloc C.k n C.eM) (hS : 𝒢.S.L = C.L) (hmT : 𝒢.S.mT = C.mT) (hj : n < 𝒢.S.k) (hmw : 𝒲.𝔫.mw ≤ (oldSeq 𝒢.S n).mM)
    (hC : RetainedBaseCells (oldSeq 𝒢.S n) 𝒲.𝔫.mw) (hgrid : ∀ hM hR, GridDirichlet (walkSeq 𝒢.S n 𝒲.𝔫.mw hmw hC) hM hR 𝒢.ΩD) (hW : IsWalkSupport 𝒢.S n 𝒲.𝔫.mw 𝒲.F.RW 𝒢.ΩD 𝒢.W) :
    Nonempty (StepObjs Φ.c.hG 𝒲.𝔫.rM 𝒲.F hj hmw hC 𝒢.ΩD 𝒢.Q 𝒢.D.U 𝒲.𝔫.γ u.Bv u.κp u.c₁₂ u.C₁₉ u.a₃ u.a₅ u.αb u.C₁₇) := by
  obtain ⟨e_P, e_β, e_layer, e_block, e_mc, -⟩ := 𝒢.numbers
  have hL49 : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49
  have hm := 𝒢.mM_eq
  have hϱ : 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb := by
    rw [e_P.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e_layer]
    exact 𝒲.ϱ_le
  have hmc : 2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM := by
    rw [e_mc, hS, hm]
    exact 𝒲.block_le
  have hLM : 𝒢.S.L ≤ 𝒢.S.L ^ 𝒢.S.mM :=
    ((by omega : 𝒢.S.L ≤ 2 * (27 + 𝒢.S.L)).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ 𝒢.S.Lpos))).trans hmc
  have hM3 : 3 ≤ 𝒢.S.L ^ 𝒢.S.mM := (by omega : 3 ≤ 𝒢.S.L).trans hLM
  have hcrit : CriticalField 𝒢.S Φ.c.hG 𝒢.D.U := 𝒢.critical hM3 (Nat.mul_le_mul ((by norm_num : 2 ≤ 27).trans 𝒢.step.sep) hLM)
  have hreg : RetainedBaseFieldBounds (S := 𝒢.S) Φ.c.hG 𝒢.W 𝒢.D.U 𝒲.cloc := 𝒢.field_bounds
  have hz := hon.second 𝒢.S n hS hm hj 𝒢.wide 𝒢.step.sep (𝒢.step.empty _ (Nat.lt_succ_self _)) hmw hC 𝒢.ΩD 𝒢.isWide hgrid 𝒢.W hW 𝒢.D.U 𝒢.D.U_G 𝒢.D.U_outside hreg hcrit
  haveI : Fact (𝒢.S.IsWide 𝒢.ΩD) := ⟨𝒢.isWide⟩
  have hαb : u.αb = 𝒲.cloc := hu.objs_eq.2.2.2.2.2.2.1
  exact hu.objs 𝒢.S hS hm hj 𝒢.wide 𝒢.step.sep 𝒢.step.empty hmw hC 𝒢.ΩD hgrid 𝒢.Q e_P hϱ hmc (e_β.trans 𝒲.numbers.βd_eq.symm) 𝒢.W hW (𝒢.near_three hM3) 𝒢.D.U 𝒢.D.U_G (hαb.symm ▸ hreg) hcrit hz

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

variable {Φ : StepFrame C G} {𝒲 : StepWorld Φ} {n : ℕ} {hk : n < C.k} {Rf : ∀ j (hj : j ≤ C.k), RTermFamily N (C.pi j hj)} {D : DensityCouplings N C} {t : CoreTerm C G n} {f : t.ComponentForm}
  {T : Φ.c.historyTests.StepIdentitySetting 𝒲.O Φ.c.minimiser Φ.c.hr Φ.c.hG Φ.c.eMc t.label hk}
  {t' : ℝ≥0∞} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {hn₀ : n ≤ Φ.D₀.toSeqDom.k}

namespace IsRegionStep

variable (h : IsRegionStep 𝒲 D f T t' Ω R Λ)

include h in
/-- **The support of the step is a support of a step for the geometry**, at every field whose data are regular. -/
theorem isStepSupport (hon : RegionObjsNums 𝒲) {y : t.stepTermField Φ.c f T Ω R Λ} (hy : stepTermW y ∈ (T.componentFibre h.split.reference f (stepTermFibre y)).regularSet Ω (stepTermVout y)) :
    (fieldStep h.split.reference y).W.IsStepSupport Φ.c.historyTests.cubeTest.hr Φ.c.hG Φ.c.historyTests.cubeTest.a₀v Φ.c.historyTests.cubeTest.a₁v 𝒲.B₃ 𝒲.εBF 𝒲.cloc
      (Data.afterStep Φ.c.historyTests.cubeTest.hr n hk (fieldStep h.split.reference y).V (fieldStep h.split.reference y).Vn) (Φ.c.historyTests.newDataConstant T.ε) n 𝒲.ν.mc 𝒲.ν.mw 𝒲.ν.RW
      (S₀).seqDom.collarDomain := by
  have hst := 𝒲.setting
  have hL49 : 49 ≤ C.L := 𝒲.L_eq ▸ 𝒲.L49
  have hL49' : (49 : ℝ) ≤ C.L := by exact_mod_cast hL49
  have hB₃ : 1 ≤ 𝒲.B₃ := Φ.c.minimiser.one_le_B₃.trans 𝒲.minB₃
  have hB₃0 : 0 ≤ 𝒲.B₃ := zero_le_one.trans hB₃
  have hε0 := Φ.c.historyTests.newDataConstant_nonneg (by linarith only [T.hyp.numbers.κs_pos]) ((T.oldTestsParams (.ofCascade Ω R Λ)).pos T.hyp.numbers).le
  have hnear : ∀ x y : Site C.size, y ∈ (ℓn).toDomainSeq.Ω 1 → dinf x y ≤ C.L ^ C.eM * C.L → x ∈ (T.W Ω).sites := fun x y hy hxy =>
    h.support ((ℓn).support_subset_supportPlus ((ℓn).mem_support_of_dinf_le (Nat.succ_pos n) hy hxy))
  have hLM : C.L ≤ C.L ^ C.eM :=
    calc C.L ≤ 2 * (27 + C.L) * C.L ^ 𝒲.ν.mc := (by omega : C.L ≤ 2 * (27 + C.L)).trans (Nat.le_mul_of_pos_right _ (Nat.one_le_pow _ _ C.L_pos))
      _ ≤ C.L ^ C.eM := 𝒲.block_le
  have hcs : 𝒲.B₃ * Φ.c.historyTests.newDataConstant T.ε ≤ 𝒲.B₃ * 𝒲.cs := mul_le_mul_of_nonneg_left h.le_cs hB₃0
  have h7 := ((T.componentFibre h.split.reference f (stepTermFibre y)).oldTestsNewRegular_fibreField (.ofCascade Ω R Λ) hy).isRegularData
  exact
    { step := ⟨hk, fun j hj => (congrArg C.toScales.toTorus ((ℓn).Ω_of_lt j hj)).trans Scales.toTorus_empty,
        (Nat.le_mul_of_pos_left _ (by omega)).trans 𝒲.block_le, le_rfl⟩
      torus := by
        have h1 := (S₀).seqDom.L_mul_sp_le_one hk
        have h3 : 49 * sp C.L C.k n ≤ 1 := (mul_le_mul_of_nonneg_right hL49' (Lattices.sp_pos C.L_pos n).le).trans h1
        have h4 : (0 : ℝ) ≤ ((C.L ^ C.eM : ℕ) : ℝ) := Nat.cast_nonneg _
        have h5 : (10 : ℝ) * ((C.L ^ C.eM : ℕ) : ℝ) ≤ (C.L : ℝ) ^ C.mT := by exact_mod_cast 𝒲.wide.le
        show 32 * (((C.L ^ C.eM : ℕ) : ℝ) * sp C.L C.k n) ≤ 2 * (C.L : ℝ) ^ C.mT
        have h6 : ((C.L ^ C.eM : ℕ) : ℝ) * (49 * sp C.L C.k n) ≤ ((C.L ^ C.eM : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left h3 h4
        have h7 : 0 ≤ ((C.L ^ C.eM : ℕ) : ℝ) * sp C.L C.k n := mul_nonneg h4 (Lattices.sp_pos C.L_pos n).le
        linarith only [h4, h5, h6, h7]
      wide := 𝒲.wide
      isWide := (DomainSeq.Support.collarDomain_conditions (D := (ℓn).toDomainSeq) (n := n) hk.le hon.block hnear).1
      cells := collarDomain_cells
      support := DomainSeq.Support.isWalkSupport_pairSupport (D := (ℓn).toDomainSeq) hk.le hon.block
      near := hnear
      one_le_eM₁ := (by norm_num : 1 ≤ 2).trans Φ.c.minimiser.two_le_eM₁
      two_le_R₂ := (by omega : 2 ≤ 21 * C.L).trans Φ.c.minimiser.twentyOne_mul_le_R₂
      two_mul_L_le := Nat.mul_le_mul (by norm_num) hLM
      minimalOrbit := (hst.minimalOrbit_cubeTest (T.W Ω)).1.mono le_rfl 𝒲.minB₃
      isRegularData := h7
      nonneg := hε0
      le_a₁v := h.le_a₁v
      four_mul_le := (by linarith only [hcs] : 4 * 𝒲.B₃ * Φ.c.historyTests.newDataConstant T.ε ≤ 4 * 𝒲.B₃ * 𝒲.cs).trans 𝒲.cs_a₁v
      one_le_B₃ := hB₃
      B₃_mul_le := hcs.trans 𝒲.cs_avg
      a₀v_nonneg := Φ.c.minimiser.a₀v_pos.le
      a₀v_le := Φ.c.minimiser.a₀v_le_regAvgSmallConst
      le_εBF := h.le_cs.trans 𝒲.cs_εBF
      B₃_mul_le_cloc := hcs.trans 𝒲.cs_cloc }

variable {Q : Set (t.stepTermField Φ.c f T Ω R Λ)} (hQ : ∀ y ∈ Q, ∀ᵐ Ain, (y, Ain) ∉ badInner f h.split.reference Ω R Λ) (y : goodFields f h.split.reference Ω R Λ t' Q)

include hQ in
/-- **The background of a good field on a set in the region `Λ_j` of the old label is an argument of the old regular terms** of the scale `j ≤ n`, with every move. -/
theorem background_mem_moveArgs (ht : Φ.IsStepTerm hn₀ Rf D t) (hRf : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n → Φ.IsRFamily hj (Rf j hj)) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ n) {A : Finset (Site C.size)}
    (hA : A ⊆ t.label.Λ j) :
    ((currentPair Φ.D₀.toSeqDom Φ.c.hG (C.toScales.toTorus A) ((fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0),
      restrictSupport Φ.D₀.toSeqDom (RetainedSmallField.fineSet Φ.D₀.toSeqDom (C.toScales.toTorus A)) ((fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0)) :
        RetainedSmallField.PairOn (N := N) Φ.D₀.toSeqDom (C.toScales.toTorus A) × SupportedConfig Φ.D₀.toSeqDom (RetainedSmallField.fineSet Φ.D₀.toSeqDom (C.toScales.toTorus A)) N) ∈
      moveArgs Φ.Q₀ j (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (pairClass Φ.Q₀ (min Φ.c.ᾱ₀ Φ.c.ᾱ₁) (Φ.collected Rf) j) (C.toScales.toTorus A) := by
  have hO : OpenClassData Φ.Q₀ Φ.ρ Φ.r₀ Φ.r₁ Φ.cD Φ.roots Φ.roots (Φ.collected Rf) n Φ.c.ᾱ₀ Φ.c.ᾱ₁ :=
    𝒲.classes.openClassData hk.le fun j hj h1 h2 => hRf j hj h1 h2.le
  have hAW : A ⊆ (ℓn).support := by
    rw [Label.step_support _ _ (hj1.trans hj)]
    exact hA.trans ((t.label.Λ_subset_Ω j).trans ((t.label.toDomainSeq.Ω_anti hj1).trans (t.label.Ω_one_subset_support (hj1.trans hj))))
  have hA' : A ⊆ (ℓn).Λ j := by
    rw [Label.step_Λ_of_ne _ _ (by omega : j ≠ n + 1)]
    exact hA
  have hb := fun i (hi : i ≤ n + 1) => (strict_below_of_isLayerCritical 𝒲 (h.isLayerCritical_supportBackground hQ y ht) hi A).1
  rw [Finset.inter_eq_left.2 hAW] at hb
  have hsep := isSeparated_step (T := T) (R := R) (Λ := Λ) 𝒲 (le_refl (n + 1)) (P := ⟨n + 1, (ℓn).toDomainSeq.toSeqDom.Ω, C.toScales.toTorus A,
    (fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0, _root_.CoreLean.current (aC Φ.D₀.toSeqDom) Φ.c.hG ((fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0),
    (fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0⟩) rfl rfl
  have hB := ((hb (n + 1) le_rfl).large 𝒲.classes.valid hsep).isMoveBase_third (r₀ := Φ.r₀) (r₁ := Φ.r₁) (c := Φ.cD) (𝓡₀ := Φ.roots) 𝒲.classes.le_L 𝒲.classes.valid hsep (Nat.lt_succ_of_le hj) subset_rfl
    (isInterior_step (T := T) (R := R) (Λ := Λ) 𝒲 (hj.trans (Nat.le_succ n)) hA' (P := ⟨j, (ℓn).toDomainSeq.toSeqDom.Ω, C.toScales.toTorus A,
      (fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0, _root_.CoreLean.current (aC Φ.D₀.toSeqDom) Φ.c.hG ((fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0),
      (fieldStep h.split.reference y.1).supportBackground.toConfig.cast Φ.D₀.size_eq_N0⟩) rfl rfl rfl)
    (by
      obtain ⟨⟨_, _, _, hin, -⟩, -⟩ := (hb j (hj.trans (Nat.le_succ n))).mem
      exact hin.explicit.1) (fun i hi => 𝒲.classes.third₀ i (hi.trans (hj.trans hk.le))) fun i hi => 𝒲.classes.third₁ i (hi.trans (hj.trans hk.le))
  exact hO.base_mem hj hB

end IsRegionStep

end Notation

end CoreLean.WilsonLoop

end
