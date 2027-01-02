module

public import CoreLean.WilsonLoop.Core.OperationRowPoint
public import CoreLean.WilsonLoop.Core.OperationSecondCharts
public import CoreLean.WilsonLoop.Core.OuterOperationCharts

/-!
# The points of an operation are close to the real centre

Core, `prop:second-configuration`, `prop:third-configuration`: at the members of the family and at the real centre the data of the second and of the third link are within a small number of those of the centre, and the second configuration is a small move of the gauge field of the centre.

* `OperationFamily.PointValues.IsCloseSecond`, `OperationFamily.PointValues.IsClose`: these bounds at one point, with the number `ϑ`, for the second link and for both links.
* `OperationFamily.PointValues.HasThirdBound`: the bound of the third field near the boundary of `Y₁`.
* `OperationFamily.forSmall_isCloseSecond_member`, `OperationFamily.forSmall_isClose_member`, `OperationFamily.forSmall_isClose_centre`: they hold at the members and at the centre.
-/

@[expose] public section

open Filter Topology Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Label Cubes Lattices SeqDom PairConcrete SequenceAverages RetainedVariational ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ}

namespace OperationFamily

variable {S : OperationFamily G K T f c ϖ a C n}

/-- **The second link at a point is close to the real centre** (Core, `prop:second-configuration`), with the number `ϑ`. -/
structure PointValues.IsCloseSecond (V : S.PointValues) (ϑ : ℝ) : Prop where
  /-- The data of the second link. -/
  second : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((S.A.h𝒳.outerSeqOn S.A.𝔫.toBoundaryParams S.A.hL S.Y₂).layerBonds i hi ∩ C.bondsWithin i hi (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport))) ((S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL S.centre).data.toComplex i) ϑ
    (outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].linkData (S.ℓ.pairCutData S.ops S.ξ.treated V.args.cutReference V.args.config) V.args.form₂ (S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre V.args) i)
  /-- The second configuration, in the whole domain of the second link away from its boundary. -/
  chart_far : ∀ T' : Finset (Site C.size), T' ⊆ S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport) → (∀ x ∈ T', ∀ w ∉ S.Y₂, 6 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ S.n) + 3 * C.L ^ S.n < dinf x w) →
    ∃ F : Form1 N C.size, ∀ j ≤ C.k, IsComplexMoveOn (S := C.toScales) G ϑ ϑ (C.spacing j) (T' ∩ S.ℓ.toDomainSeq.Ω j) S.centre.base F 0 V.k₂ V.config₂

theorem PointValues.IsCloseSecond.mono {V : S.PointValues} {ϑ ϑ' : ℝ} (h : V.IsCloseSecond ϑ) (hϑ : ϑ ≤ ϑ') : V.IsCloseSecond ϑ' where
  second i hi := (h.second i hi).mono subset_rfl hϑ
  chart_far T' hT' hfar := by
    obtain ⟨F, hF⟩ := h.chart_far T' hT' hfar
    exact ⟨F, fun j hj ↦ (hF j hj).mono subset_rfl hϑ hϑ⟩

/-- **The values at a point are close to the real centre** (Core, `prop:second-configuration`, `prop:third-configuration`), with the number `ϑ`. -/
structure PointValues.IsClose (V : S.PointValues) (ϑ : ℝ) : Prop extends V.IsCloseSecond ϑ where
  /-- The data of the third link. -/
  third : ∀ i (hi : i ≤ C.k), G.IsMoveOn (S.seq.layerBonds i hi ∩ C.bondsWithin i hi S.sites) (S.link.data.toComplex i) ϑ (S.ℓ.toDomainSeq.linkData (S.centre.pairLabelData S.ops S.ξ.treated V.args S.D.Y₁) V.args.form₁ V.config₂ i)
  /-- The second configuration with the third field, in `Y₁`. -/
  chart : ∃ F : Form1 N C.size, ∀ j ≤ C.k, IsComplexMoveOn (S := C.toScales) G ϑ ϑ (C.spacing j) (S.outerSites ∩ S.ℓ.toDomainSeq.Ω j) S.centre.base F V.args.form₁ V.k₂ V.config₂

theorem PointValues.IsClose.mono {V : S.PointValues} {ϑ ϑ' : ℝ} (h : V.IsClose ϑ) (hϑ : ϑ ≤ ϑ') : V.IsClose ϑ' where
  toIsCloseSecond := h.toIsCloseSecond.mono hϑ
  third i hi := (h.third i hi).mono subset_rfl hϑ
  chart := by
    obtain ⟨F, hF⟩ := h.chart
    exact ⟨F, fun j hj ↦ (hF j hj).mono subset_rfl hϑ hϑ⟩

/-- **The bound of the third field near the boundary of `Y₁`** (Core, `eq:boundary-field-condition`, `lem:boundary-field-third`), in the gauge of the second link. -/
def PointValues.HasThirdBound (V : S.PointValues) : Prop :=
  ∀ x ∈ S.setting₂.Y, x ∈ siteNbhd S.D.Y₁ 1 → x ∈ siteNbhd S.D.Y₁ᶜ (7 * (C.L ^ S.A.𝔫.toBoundaryParams.eMc * C.L ^ n)) →
    unitNorm ((SupportField.restrict S.setting₂.X S.centre.base).extend 1).toConfig (AdF1 (fun x ↦ (V.k₂ x)⁻¹) V.args.form₁) ((S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁).D.spacingAt x) x +
      (S.A.h𝒳.thirdSetting S.A.𝔫.toBoundaryParams S.A.hL S.D.Y₁).unitHolder K.ν.βd ((SupportField.restrict S.setting₂.X S.centre.base).extend 1).toConfig (AdF1 (fun x ↦ (V.k₂ x)⁻¹) V.args.form₁) x ≤ K.cb * S.A.h𝒳.layerProfile S.A.hL S.Φ.ρ.ρ₀ x

/-- The third field of a member has the bound near the boundary of `Y₁`. -/
theorem ThirdLink.hasThirdBound_member (L : S.ThirdLink) {y : ℝ} (hy : y ∈ Set.Icc (-1 : ℝ) 1) : (L.toSecondLink.member (y * Complex.I)).HasThirdBound :=
  L.third_le y hy

/-- The third field vanishes at the centre. -/
theorem SecondLink.hasThirdBound_centre (L : S.SecondLink) : L.centreValues.HasThirdBound := fun x _ _ _ ↦ by
  have h₀ : AdF1 (fun x ↦ (L.centreValues.k₂ x)⁻¹) L.centreValues.args.form₁ = 0 := AdF1_zero _
  rw [h₀, unitNorm_zero, LocalisedSetting.unitHolder_zero, add_zero]
  exact mul_nonneg K.hcb.le (S.A.h𝒳.layerProfile_nonneg S.A.hL S.hΦ.valid.ρ₀_nonneg x)

/-- **The second link at the members is close to the centre.** -/
theorem forSmall_isCloseSecond_member (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ ∀ L : S.SecondLink, ∀ y ∈ Set.Icc (-1 : ℝ) 1, (L.member (y * Complex.I)).IsCloseSecond (ϑ K) :=
  (forSmall_secondCharts B hϑ).mono fun _ H L y hy ↦ { second := (H L).1 y hy, chart_far := fun T' hT' hfar ↦ ((H L).2 T' hT' hfar).1 y hy }

/-- **The members are close to the centre.** -/
theorem forSmall_isClose_member (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ ∀ L : S.ThirdLink, ∀ y ∈ Set.Icc (-1 : ℝ) 1, (L.toSecondLink.member (y * Complex.I)).IsClose (ϑ K) := by
  refine ((forSmall_secondCharts B hϑ).and (forSmall_linkCharts B (rF := 1) one_pos hϑ)).mono ?_
  intro K T f c ϖ a C n S ⟨H₂, H⟩ L y hy
  obtain ⟨-, -, -, -, h₁, -⟩ := H L.toSecondLink (fun i ↦ C.toScales.toTorus (S.ℓ.Ω i)) (fun _ ↦ rfl) (C.toScales.toTorus S.pairSites₂) rfl
  have hF : ∀ b ∈ bondsIn (S.Y₂ ∩ (S.ℓ.chainOuterRegion S.ops S.ξ.treated ∩ S.ℓ.linkSupport)), (S.args (y * Complex.I)).form₁ b.1 b.2 ∈ G.lieC ∧ S.ℓ.toDomainSeq.spacingAt b.2 * ‖(S.args (y * Complex.I)).form₁ b.1 b.2‖ ≤ S.t₁ :=
    ((L.third.form S.D S.hD S.s S.hs_mem).1 y hy).2.self_of_nhds
  exact {
    second := (H₂ L.toSecondLink).1 y hy
    third := (h₁ y hy hF).1
    chart := (h₁ y hy hF).2.2
    chart_far := fun T' hT' hfar ↦ ((H₂ L.toSecondLink).2 T' hT' hfar).1 y hy }

/-- **The values at the real centre are close to its gauge field**: the data of both links are those of the centre. -/
theorem forSmall_isClose_centre (B : OperationBase G) {ϑ : OperationConstants G B → ℝ} (hϑ : ∀ K, 0 < ϑ K) : ForSmallOperations B fun {K _ _ _ _ _ _ _} S ↦ ∀ L : S.ThirdLink, L.toSecondLink.centreValues.IsClose (ϑ K) := by
  refine ((forSmall_secondCharts B hϑ).and (forSmall_linkCharts B (rF := 1) one_pos hϑ)).mono ?_
  intro K T f c ϖ a C n S ⟨H₂, H⟩ L
  obtain ⟨-, -, -, -, -, -, -, -, q, Fc, -, hFc, -⟩ := H L.toSecondLink (fun i ↦ C.toScales.toTorus (S.ℓ.Ω i)) (fun _ ↦ rfl) (C.toScales.toTorus S.pairSites₂) rfl
  have hcen : S.A.h𝒳.IsChainCentre S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.D.Y₁ S.Y₂ S.Y₃ S.centre := (S.hcentre S.D S.hD).1.isChainCentre
  have hc₃ : S.A.h𝒳.firstConfig S.A.𝔫.toBoundaryParams S.A.hL S.ℓ.linkSupport S.Y₃ S.centre S.centre.arguments = S.centre.field₃.toConfig := Label.AreSmallOld.firstConfig_centre hcen
  have hc₂ : L.toSecondLink.centreValues.config₂ = S.centre.field₂.toConfig := Label.AreSmallOld.secondConfig_centre hcen
  -- equal data are a move by zero
  have hself {i : ℕ} {T₀ : Finset (Fin 4 × Site (C.cellNum i))} {V W : Config N (C.cellNum i)} (h : ∀ b ∈ T₀, W b.1 b.2 = V b.1 b.2) : G.IsMoveOn T₀ V (ϑ K) W := fun b hb ↦
    ⟨0, (G.lieCSubmodule B.hG).zero_mem, norm_zero.trans_le (hϑ K).le, by rw [smul_zero, expU_zero, one_mul]; exact h b hb⟩
  exact {
    second := fun i hi ↦ hself fun b hb ↦ by
      have h : outerSeq[S.A.h𝒳, S.A.hL, S.A.𝔫.toBoundaryParams].linkData (S.ℓ.pairCutData S.ops S.ξ.treated S.centre.arguments.cutReference S.centre.arguments.config) 0 S.centre.field₃.toConfig i b.1 b.2 = ((S.A.h𝒳.secondLink S.A.𝔫.toBoundaryParams S.A.hL S.centre).data.toComplex i) b.1 b.2 :=
        DomainSeq.linkData_zero_eq_realLinkData hcen.averages_field₃.outer (fun i hi b hb hbY _ ↦ pairCutData_toConfig_apply _ (hcen.averages₂ i hi b hb hbY)) i hi b (Finset.mem_inter.1 hb).1 (Finset.mem_inter.1 hb).2
      rw [← hc₃] at h
      exact h
    third := fun i hi ↦ hself fun b hb ↦ by
      have h : S.ℓ.toDomainSeq.linkData (S.centre.pairLabelData S.ops S.ξ.treated S.centre.arguments S.D.Y₁) 0 S.centre.field₂.toConfig i b.1 b.2 = (S.link.data.toComplex i) b.1 b.2 :=
        DomainSeq.linkData_zero_eq_realLinkData hcen.averages_field₂ (fun i hi b hb hbY _ ↦ S.centre.pairLabelData_arguments_apply (hcen.averages₁ i hi b hb hbY)) i hi b (Finset.mem_inter.1 hb).1 (Finset.mem_inter.1 hb).2
      rw [← hc₂] at h
      exact h
    chart := ⟨Fc, fun j hj ↦ by rw [hc₂]; exact hFc j hj⟩
    chart_far := fun T' hT' hfar ↦ ((H₂ L.toSecondLink).2 T' hT' hfar).2 }

end OperationFamily

end CoreLean.WilsonLoop
