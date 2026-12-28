module

public import CoreLean.WilsonLoop.Core.StepZetaFactors
public import CoreLean.WilsonLoop.Core.TermFibre

@[expose] public section

/-!
# The factor `𝟏_reg` over the components

The operation of a step contains the indicator `𝟏_reg` of the set of the fields at which the data of the layers of the old label below `n`, together with
`V^{out}_n` on the layer `n` of the new sequence, are regular on the support of the step (Core, `def:step-operation`). It is a product over the
components of `Z_{n+1}` of local factors, since every plaquette of the data of these layers lies in one component.

* `CoreTerm.lowerData`: the data of the layers `j ≤ n`, and `CoreTerm.lowerData_congr`, their locality.
* `CoreTerm.LocalWeights.regular`, `CoreTerm.LocalWeights.prod_regular`: the factors and their product.
-/

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx}
  {Λ : Finset (C.r (n + 1) hk).Idx}

variable (f Ω) in
/-- **The data of the layers `j ≤ n` after the step**: the data of the old label below `n`, and `V^{out}_n` on the layer `n`. -/
def lowerData (φ : f.Fields) (v : t.label.stepOutBonds Ω → G.carrier) : Data G C.toScales := Function.update (f.fibreData φ) n (outAt f Ω φ v)

theorem measurable_lowerData (j : ℕ) : Measurable fun p : StepArg c f Ω R Λ => lowerData f Ω p.2.1 p.2.2.1 j := by
  unfold lowerData
  rcases eq_or_ne j n with rfl | hj
  · simp only [Function.update_self]
    exact measurable_outAt
  · simp only [Function.update_of_ne hj]
    exact (measurable_pi_apply j).comp (f.measurable_fibreData.comp (measurable_fst.comp measurable_snd))

section Local

variable {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) {φ φ' : f.Fields}
  {v v' : t.label.stepOutBonds Ω → G.carrier}
include hX

/-- **The data of the layers `j ≤ n` in a component read the fields of the component**, at the bonds with no end in the next domain. -/
theorem lowerData_congr (hf : f.StateLocal) (hφ : ∀ Y, stepComp T Ω R Λ (.inl Y) = X → φ Y = φ' Y)
    (hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X → v b = v' b) {j : ℕ} (hj : j ≤ n) {b : Fin 4 × Site (C.cellNum j)}
    (h1 : (C.cells j (hj.trans hk.le)).centre b.2 ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X \ (t.label.stepSeq T.hLR Ω).Ω (j + 1))
    (h2 : (C.cells j (hj.trans hk.le)).centre (b.2 + unit _ b.1) ∈
      (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X \ (t.label.stepSeq T.hLR Ω).Ω (j + 1)) :
    lowerData f Ω φ v j b.1 b.2 = lowerData f Ω φ' v' j b.1 b.2 := by
  unfold lowerData
  rcases hj.eq_or_lt with rfl | hjn
  · rw [Function.update_self, Function.update_self]
    rw [Label.stepSeq_Ω_succ] at h1 h2
    exact glue_rest_congr T hX hφ hv h1 h2
  · rw [Function.update_of_ne hjn.ne, Function.update_of_ne hjn.ne]
    rw [Label.stepSeq_Ω_of_ne _ (by omega)] at h1 h2
    have hZ : ∀ {x : Site C.size}, x ∉ t.label.Ω (j + 1) → x ∈ t.label.Z n := fun hx =>
      mem_compl.2 fun h => hx (t.label.toDomainSeq.Ω_anti hjn (t.label.Λ_subset_Ω n h))
    have hZ1 := hZ (mem_sdiff.1 h1).2
    have hZ2 := hZ (mem_sdiff.1 h2).2
    have hd : Blocks.dinf ((C.cells j (hj.trans hk.le)).centre b.2) ((C.cells j (hj.trans hk.le)).centre (b.2 + unit _ b.1)) ≤ (C.pi n t.label.ord_le).side := by
      refine ((C.cells j (hj.trans hk.le)).dinf_centre_add_unit_le b.2 b.1).trans ?_
      rw [C.cells_side, C.pi_side]
      exact (Nat.pow_le_pow_right C.L_pos hj).trans (Nat.le_mul_of_pos_left _ (pow_pos C.L_pos _))
    have hY := Label.compAt_mem_largeComponents hZ1
    have hm1 := Label.mem_unionSites_compAt hZ1
    have hm2 : (C.cells j (hj.trans hk.le)).centre (b.2 + unit _ b.1) ∈ (C.pi n t.label.ord_le).unionSites
        (t.label.compAt ((C.cells j (hj.trans hk.le)).centre b.2)) := by
      rw [← Label.compAt_eq_of_dinf_le hZ1 hZ2 hd]
      exact Label.mem_unionSites_compAt hZ2
    have hYX : stepComp T Ω R Λ (.inl ⟨_, hY⟩) = X :=
      (stepComp_inl T (X := ⟨_, hY⟩) hm1).trans (Label.compAt_eq_of_mem hX (mem_sdiff.1 h1).1)
    exact hf.data_congr ⟨_, hY⟩ _ _ (by rw [split_fibrePoint, split_fibrePoint]; exact hφ _ hYX) j hjn b
      (mem_sdiff.2 ⟨hm1, (mem_sdiff.1 h1).2⟩) (mem_sdiff.2 ⟨hm2, (mem_sdiff.1 h2).2⟩)

/-- The data on a plaquette of a layer `j ≤ n` in a component read the fields of the component. -/
theorem dataPlaqField_lowerData_congr (hf : f.StateLocal) (hφ : ∀ Y, stepComp T Ω R Λ (.inl Y) = X → φ Y = φ' Y)
    (hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X → v b = v' b) {j : ℕ} (hj : j ≤ n) {b : Fin 4 × Site (C.cellNum j)}
    (h1 : (C.cells j (hj.trans hk.le)).centre b.2 ∈ (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X \ (t.label.stepSeq T.hLR Ω).Ω (j + 1))
    (h2 : (C.cells j (hj.trans hk.le)).centre (b.2 + unit _ b.1) ∈
      (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X \ (t.label.stepSeq T.hLR Ω).Ω (j + 1)) :
    dataPlaqField c.historyTests.cubeTest.hr (t.label.stepSeq T.hLR Ω) (lowerData f Ω φ v) j (hj.trans hk.le) b.1 b.2 =
      dataPlaqField c.historyTests.cubeTest.hr (t.label.stepSeq T.hLR Ω) (lowerData f Ω φ' v') j (hj.trans hk.le) b.1 b.2 := by
  cases j with
  | zero => exact lowerData_congr hX hf hφ hv hj h1 h2
  | succ i =>
    by_cases hΩ : (C.cells (i + 1) (hj.trans hk.le)).centre b.2 ∈ (t.label.stepSeq T.hLR Ω).Ω (i + 1) ∨
        (C.cells (i + 1) (hj.trans hk.le)).centre (b.2 + unit _ b.1) ∈ (t.label.stepSeq T.hLR Ω).Ω (i + 1)
    · rw [dataPlaqField_apply_of_mem _ _ _ _ hΩ, dataPlaqField_apply_of_mem _ _ _ _ hΩ]
      exact lowerData_congr hX hf hφ hv hj h1 h2
    · have hXu : (C.cells (i + 1) (hj.trans hk.le)).IsUnion ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X) :=
        (isUnion_unionSites _).of_dvd ((Scales.cells_side_dvd_cells _ hk.le hj).trans (C.cells_side_dvd_pi_succ hk))
      refine dataPlaqField_succ_apply_congr_of_notMem _ _ _ (hXu.sdiff ((t.label.stepSeq T.hLR Ω).isUnion_cells _)) hΩ
        (mem_sdiff.2 ⟨(mem_sdiff.1 h1).1, fun h => hΩ (Or.inl h)⟩) (mem_sdiff.2 ⟨(mem_sdiff.1 h2).1, fun h => hΩ (Or.inr h)⟩) ?_
      refine eqOnBondsIn_toConfig_iff.2 fun b' hb' => ?_
      exact lowerData_congr hX hf hφ hv ((Nat.le_succ i).trans hj) (mem_pointsIn.1 (mem_bondsIn.1 hb').1) (mem_pointsIn.1 (mem_bondsIn.1 hb').2)

end Local

variable (T) in
/-- **The regularity of the data of the layers `j ≤ n` on a set** (`𝟏_reg` of Core, `def:step-operation`). -/
def IsLowerRegular (φ : f.Fields) (v : t.label.stepOutBonds Ω → G.carrier) (Y : Finset (Site C.size)) : Prop :=
  ∀ j (hj : j ≤ n), ∀ p ∈ (t.label.stepSeq T.hLR Ω).layerPlaquettes j (hj.trans hk.le),
    DomainSeq.plaqCornerSites j (hj.trans hk.le) p ⊆ (T.W Ω).sites → DomainSeq.plaqCornerSites j (hj.trans hk.le) p ⊆ Y →
      (plaqDev (dataPlaqField c.historyTests.cubeTest.hr (t.label.stepSeq T.hLR Ω) (lowerData f Ω φ v) j (hj.trans hk.le)) p : ℝ) ≤
        c.historyTests.newDataConstant T.ε

theorem measurableSet_isLowerRegular (Y : Finset (Site C.size)) : MeasurableSet {p : StepArg c f Ω R Λ | IsLowerRegular T p.2.1 p.2.2.1 Y} := by
  simp only [IsLowerRegular, Set.ofPred_forall]
  refine MeasurableSet.iInter fun j => MeasurableSet.iInter fun hj => MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le (NNReal.continuous_coe.measurable.comp ((continuous_plaqDev p).measurable.comp
    (measurable_dataPlaqField c.historyTests.cubeTest.hr (t.label.stepSeq T.hLR Ω) measurable_lowerData j (hj.trans hk.le)))) measurable_const

/-- **The regularity in a component reads the fields of the component.** -/
theorem isLowerRegular_congr {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx} (hX : X ∈ (stepLabel T Ω R Λ).largeComponents) {φ φ' : f.Fields}
    {v v' : t.label.stepOutBonds Ω → G.carrier} (hf : f.StateLocal) (hφ : ∀ Y, stepComp T Ω R Λ (.inl Y) = X → φ Y = φ' Y)
    (hv : ∀ b, stepComp T Ω R Λ (.inr (.inl b)) = X → v b = v' b) :
    IsLowerRegular T φ v ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X) ↔
      IsLowerRegular T φ' v' ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X) := by
  refine forall₂_congr fun j hj => forall₂_congr fun p hp => imp_congr_right fun _ => imp_congr_right fun hpX => ?_
  have hn := ((t.label.stepSeq T.hLR Ω).mem_layerPlaquettes.1 hp).2.2
  rw [plaqDev_congr (eqOnBondsIn_toConfig_iff.2 fun b hb => dataPlaqField_lowerData_congr hX hf hφ hv hj ?_ ?_)]
  all_goals
    have hs : plaqCorners p.1 p.2.1 p.2.2 ⊆ (C.cells j (hj.trans hk.le)).pointsIn
        ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X \ (t.label.stepSeq T.hLR Ω).Ω (j + 1)) :=
      Scales.plaqCorners_subset_pointsIn_iff.2 fun x hx => mem_sdiff.2 ⟨hpX hx, hn x hx⟩
  · exact mem_pointsIn.1 (hs (mem_bondsIn.1 hb).1)
  · exact mem_pointsIn.1 (hs (mem_bondsIn.1 hb).2)

/-- **The data are regular on the support if and only if they are in every component of `Z_{n+1}`.** -/
theorem isLowerRegular_univ_iff {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier} : IsLowerRegular T φ v univ ↔
    ∀ X ∈ (stepLabel T Ω R Λ).largeComponents, IsLowerRegular T φ v ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X) := by
  refine ⟨fun h X _ j hj p hp hpW _ => h j hj p hp hpW (subset_univ _), fun h j hj p hp hpW _ => ?_⟩
  have hn := ((t.label.stepSeq T.hLR Ω).mem_layerPlaquettes.1 hp).2.2
  have hZ : ∀ x ∈ DomainSeq.plaqCornerSites j (hj.trans hk.le) p, x ∈ (stepLabel T Ω R Λ).Z (n + 1) := fun x hx =>
    Label.mem_step_Z_of_notMem_region (.ofCascade Ω R Λ) T.hLR fun h1 => hn x hx ((t.label.stepSeq T.hLR Ω).Ω_anti (Nat.succ_le_succ hj) (by
      rw [Label.stepSeq_Ω_succ]
      exact h1))
  have hs : ∀ (y : Site (C.cellNum j)) μ, Blocks.dinf ((C.cells j (hj.trans hk.le)).centre y) ((C.cells j (hj.trans hk.le)).centre (y + unit _ μ)) ≤ C.L ^ j :=
    fun y μ => ((C.cells j (hj.trans hk.le)).dinf_centre_add_unit_le y μ).trans_eq (C.cells_side j (hj.trans hk.le))
  have hside : 2 * C.L ^ j ≤ (C.r (n + 1) hk).side := by
    rw [C.r_side (j := n + 1) hk]
    have h1 : C.L ^ (n + 1) ≤ C.M * C.R (n + 1) * C.L ^ (n + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _))
    have h2 : C.L ^ j * 3 ≤ C.L ^ n * C.L := Nat.mul_le_mul (Nat.pow_le_pow_right C.L_pos hj) C.three_le_L
    rw [← pow_succ] at h2
    omega
  have h0 : (C.cells j (hj.trans hk.le)).centre p.1 ∈ DomainSeq.plaqCornerSites j (hj.trans hk.le) p := by simp [DomainSeq.plaqCornerSites]
  refine h _ (Label.compAt_mem_largeComponents (hZ _ h0)) j hj p hp hpW fun x hx => ?_
  rw [← Label.compAt_step_eq_of_dinf_le (hZ _ h0) (hZ x hx) (le_trans ?_ hside)]
  · exact Label.mem_unionSites_compAt (hZ x hx)
  · simp only [DomainSeq.plaqCornerSites, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · rw [Blocks.dinf_self]
      exact Nat.zero_le _
    · exact (hs _ _).trans (by omega)
    · exact (hs _ _).trans (by omega)
    · have h3 := hs p.1 p.2.1
      have h4 := hs (p.1 + unit _ p.2.1) p.2.2
      have h5 := Blocks.dinf_triangle ((C.cells j (hj.trans hk.le)).centre p.1) ((C.cells j (hj.trans hk.le)).centre (p.1 + unit _ p.2.1))
        ((C.cells j (hj.trans hk.le)).centre (p.1 + unit _ p.2.1 + unit _ p.2.2))
      omega

namespace LocalWeights

open Classical in
/-- **The factors of `𝟏_reg`** as local factors. -/
def regular (hf : f.StateLocal) : LocalWeights f T Ω R Λ :=
  ofReal (fun X _ φ v _ => if IsLowerRegular T φ v ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X.1) then 1 else 0)
    (fun _ => Measurable.ite (measurableSet_isLowerRegular _) measurable_const measurable_const) (fun _ _ _ _ => ⟨_, fun _ => le_rfl⟩)
    fun X _ _ _ _ _ _ _ _ _ hφ hv _ => if_congr (isLowerRegular_congr X.2 hf hφ hv) rfl rfl

open Classical in
/-- **The product of the factors of `𝟏_reg`.** -/
theorem prod_regular (hf : f.StateLocal) {V : GField G (C.cellNum (n + 1))} {φ : f.Fields} {v : t.label.stepOutBonds Ω → G.carrier}
    {A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG} :
    ((∏ X, (regular hf : LocalWeights f T Ω R Λ).val X V φ v A : ℝ≥0) : ℝ) = if IsLowerRegular T φ v univ then 1 else 0 := by
  rw [NNReal.coe_prod]
  by_cases h : IsLowerRegular T φ v univ
  · rw [ite_eq_left h]
    refine prod_eq_one fun X _ => ?_
    simp only [regular, ofReal, ite_eq_left (isLowerRegular_univ_iff.1 h X.1 X.2), Real.toNNReal_one, NNReal.coe_one]
  · rw [ite_eq_right h]
    obtain ⟨X, hX, hX'⟩ : ∃ X ∈ (stepLabel T Ω R Λ).largeComponents, ¬IsLowerRegular T φ v ((C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).unionSites X) := by
      by_contra h1
      exact h (isLowerRegular_univ_iff.2 fun X hX => not_not.1 fun h2 => h1 ⟨X, hX, h2⟩)
    refine prod_eq_zero (mem_univ ⟨X, hX⟩) ?_
    simp only [regular, ofReal, ite_eq_right hX', Real.toNNReal_zero, NNReal.coe_zero]

end LocalWeights

end CoreTerm

end WilsonLoop

end CoreLean

end
