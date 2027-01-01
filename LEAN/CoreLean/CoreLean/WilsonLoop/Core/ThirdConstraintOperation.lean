module

public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.GluedConfigOperation
public import CoreLean.WilsonLoop.Core.ThirdConstraintMoves

/-!
# The constraint field of the third field of an operation

Core, `eq:third-constraint`: for small couplings the constraint field of the third field, at a point of the family of an operation and at the glued configuration, lies in `𝔤^c` and is at most a multiple of `ε_n + ρ_{0,n}` in the unit of its layer, on all bonds which start in `Y₂`.

## Main statements

* `forSmall_isNearMoves`: in the blocks of a bond in a component in `Y₂` the data of the label and the averages of the glued configuration are moves of the real data, and close to each other.
* `forSmall_thirdConstraint`: **the bound of the constraint field**.

## References

* Core, `eq:third-constraint`, `lem:boundary-field-third`, `lem:landau-constraint`(ii).
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Label Cubes Blocks Lattices SeqDom AverageHolo OperationFamily SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The data of the label on `Y₂` are those of the component** (Core, `def:chain-pair`(i)), on the bonds of the layers of the label in `X^{∼-1}` for a component `X ⊆ Y₂`, at every member of the family. -/
theorem OperationFamily.pairLabelData_eq_labelData {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationFamily G K T f c ϖ a C n) (z : ℂ) {X : Finset (C.pi S.n S.ℓ.ord_le).Idx} (hX : X ∈ S.ξ.treated) (hXY : (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂)
    {j : ℕ} (hj : j ≤ C.k) {d : Fin 4 × Site (C.cellNum j)} (hd : d ∈ S.ℓ.toDomainSeq.layerBonds j hj ∩ C.bondsWithin j hj (S.ℓ.componentInterior X)) : S.centre.pairLabelData S.ops S.ξ.treated (S.args z) S.Y₂ j d.1 d.2 = (S.args z).labelData X j d.1 d.2 := by
  have hXs' := S.A.h𝒳 X hX
  have hold : (S.v z).f = (S.v Complex.I).f := (S.hv.fields z).1
  have hF : ∀ j (hj : j ≤ C.k), j ≤ n → ∀ d ∈ C.bondsMeeting j hj (S.ℓ.oldNbhd X S.old 1), ((S.v z).f X).old j d.1 d.2 = S.centre.oldField j d.1 d.2 := fun j hj hjn d hd ↦ by
    rw [hold]
    exact (BodyCentre.chainOf_oldField S.A.h𝒳 hX hjn (hi := hj) (Scales.bondsMeeting_mono (hXs'.oldNbhd_subset_unionSites le_rfl hXs'.oldOrder_lt (by norm_num)) hd)).symm
  have hlab : (S.args z).labelData X = hXs'.pairLabelData S.A.hL S.A.𝔫 (S.A.centre.label X) (hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages (S.v z).F.pairConfig n) (S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v z).F.pairConfig n)) ((S.v z).f X).box ((S.v z).f X).old.toComplex)
      (((S.v z).f X).starForms S.ℓ X) 0 := dite_eq_left hX
  obtain ⟨hdℓ, hdI⟩ := mem_inter.1 hd
  obtain ⟨hJ₁, hJ₂⟩ := Scales.mem_bondsWithin.1 hdI
  have hjn : j ≤ n := DomainSeq.le_of_mem_layerBonds (S.ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hdℓ
  rw [ChainCentre.pairLabelData]
  by_cases hW : d ∈ C.bondsMeeting j hj (S.ℓ.chainNbhd S.ops (S.ℓ.componentsIn S.ξ.treated S.Y₂) 1)
  swap
  · exact S.A.h𝒳.gluedLabelData_of_mem_componentInterior (mem_componentsIn.2 ⟨hX, hXY⟩) hW hdI
  have hend {x : Site C.size} (hx : x ∈ S.ℓ.componentInterior X) (hxW : x ∈ S.ℓ.chainNbhd S.ops (S.ℓ.componentsIn S.ξ.treated S.Y₂) 1) : x ∈ S.ℓ.oldNbhd X S.old 1 := by
    obtain ⟨X', hX', hxX⟩ := mem_chainNbhd.1 hxW
    exact (S.A.h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) (componentInterior_subset X hx)).1 (mem_chainNbhd.2 ⟨X', (mem_componentsIn.1 hX').1, hxX⟩)
  have hW' : d ∈ C.bondsMeeting j hj (S.ℓ.oldNbhd X S.old 1) := Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hW).imp (hend hJ₁) (hend hJ₂))
  have hst : d ∈ (hXs'.stageLocalSeq S.A.hL S.A.𝔫 0).layerBonds j hj := by
    obtain ⟨k₀, k₁, k₂⟩ := (DomainSeq.mem_layerBonds _).1 hdℓ
    have hΩ (k : ℕ) (x : Site C.size) : x ∈ (hXs'.stageSeq S.A.hL 0).Ω k ↔ x ∈ S.ℓ.Ω k := by rw [IsSmallOld.stageSeq_Ω, stageΩ_zero]
    have hloc {x : Site C.size} (hx : x ∈ S.ℓ.componentInterior X) (hxj : x ∈ S.ℓ.Ω j) : x ∈ (hXs'.stageLocalSeq S.A.hL S.A.𝔫 0).Ω j :=
      mem_inter.2 ⟨(hΩ j x).2 hxj, (minimalΩ_of_le hjn).ge (componentInterior_subset_minimalDomain S.A.hL S.A.𝔫.M₁_le S.A.𝔫.eMc_add_two_le hjn hx)⟩
    exact (DomainSeq.mem_layerBonds _).2 ⟨k₀.imp (hloc hJ₁) (hloc hJ₂), fun h ↦ k₁ ((hΩ (j + 1) _).1 (DomainSeq.localisedSeq_Ω_subset (j + 1) h)), fun h ↦ k₂ ((hΩ (j + 1) _).1 (DomainSeq.localisedSeq_Ω_subset (j + 1) h))⟩
  obtain ⟨hstN, e⟩ := hXs'.pairLabelData_apply_of_mem_oldNbhd S.A.hL S.A.𝔫 (S.A.centre.label X) (hXs'.lastStageData S.A.hL S.A.𝔫 (C.complexAverages (S.v z).F.pairConfig n) (S.ℓ.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.v z).F.pairConfig n)) ((S.v z).f X).box ((S.v z).f X).old.toComplex)
    (((S.v z).f X).starForms S.ℓ X) (Nat.zero_le _) hj hst hW'
  have hnB : d ∉ hXs'.boxBonds S.A.hL j hj := fun h ↦ ((hXs'.mem_boxBonds S.A.hL).1 h).2.2 hW'
  rw [gluedLabelData_of_mem_chainNbhd hW, hlab, e, IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hj (mem_inter.2 ⟨hstN, Scales.bondsWithin_mono (componentInterior_subset X) hdI⟩), ComplexData.piecewise_apply_of_notMem hj hnB, ComplexData.piecewise_apply_of_mem hj hW']
  exact (congrArg Subtype.val (hF j hj hjn d hW')).symm

/-- **The data of the label and the averages of the glued configuration in the blocks of a bond** (Core, `eq:third-constraint`): for small couplings, in every component `X` in `Y₂` and in the blocks of every bond of a layer of the label in `X^{∼-1}`, the data of the label on `Y₂` and the averages of the glued configuration are moves by at most
`c₀` of the real data of the centre, which are regular there with the constant `c₀`, and they are within `D(ε_n + ρ_{0,n})` of each other. -/
theorem forSmall_isNearMoves [ConnectedSpace G.carrier] (B : OperationBase G) {c₀ : ℝ} (hc₀ : 0 < c₀) : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ S.SecondLink → ∀ U₂ : Config N C.size, S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField U₂ →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X ∈ S.ξ.treated, (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ → ∀ i (hi : i ≤ C.k), ∀ b ∈ S.ℓ.toDomainSeq.layerBonds i hi ∩ C.bondsWithin i hi (S.ℓ.componentInterior X),
      S.ℓ.IsNearMoves (C.bondCells hi b) (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.Y₂) (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ (y * Complex.I)) U₂) (S.A.centre.chain.labelData X) c₀ (D K * (a.ε n + S.Φ.ρ.ρ₀ n)) := by
  obtain ⟨D₁, hD₁, Hrow⟩ := forSmall_gluedRows B
  obtain ⟨u, hu₀, hu₁, hu₂⟩ : ∃ u : ℝ, 0 < u ∧ u ≤ c₀ / 4 ∧ u ≤ 1 / 64 := ⟨min (c₀ / 4) (1 / 64), lt_min (by linarith only [hc₀]) (by norm_num), min_le_left _ _, min_le_right _ _⟩
  have hbase : ForSmallOperations B fun {_ _ _ _ _ _ _ _} S ↦ S.aStar ≤ c₀ / 2 := by
    refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, c₀ / 2, le_rfl, one_pos, half_pos hc₀, fun T f c' ϖ _ _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
    exact (forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ one_pos 0).mono fun a C _ n S _ _ ha ↦ ha
  refine ⟨fun K ↦ 2 * D₁ K, fun K ↦ mul_pos two_pos (hD₁ K), ((((Hrow.and (forSmall_labelMoves B (ϑ := fun _ ↦ u) fun _ ↦ hu₀)).and hbase).and (forSmall_sizes B fun K ↦ div_pos hu₀ (mul_pos two_pos (hD₁ K)))).and (forSmall_threshold_pos B)).mono ?_⟩
  intro K T f c' ϖ' a C n S ⟨⟨⟨⟨Hrow, Hlm⟩, haS⟩, _, hεn, hρn⟩, hε₀⟩ L U₂ hU₂ y hy X hX hXY i hi b hb
  have hcomp := S.hv.component S.D S.hD y hy X (mem_componentsIn.2 ⟨hX, hXY⟩) hX
  have hold : (S.v (y * Complex.I)).f = (S.v Complex.I).f := (S.hv.fields (y * Complex.I)).1
  have hXs' := S.A.h𝒳 X hX
  have hG := B.hG
  have hD₁K := hD₁ K
  have hρ₀ : 0 ≤ S.Φ.ρ.ρ₀ n := S.hΦ.valid.ρ₀_nonneg n
  have hε₀' : 0 < a.ε n := hε₀
  have hF : ∀ j (hj : j ≤ C.k), j ≤ n → ∀ d ∈ C.bondsMeeting j hj (S.ℓ.oldNbhd X S.old 1), ((S.v (y * Complex.I)).f X).old j d.1 d.2 = S.centre.oldField j d.1 d.2 := fun j hj hjn d hd ↦ by
    rw [hold]
    exact (BodyCentre.chainOf_oldField S.A.h𝒳 hX hjn (hi := hj) (Scales.bondsMeeting_mono (hXs'.oldNbhd_subset_unionSites le_rfl hXs'.oldOrder_lt (by norm_num)) hd)).symm
  have hrow := Hrow L S.centre.oldField U₂ hU₂ y hy X hX hXY hF
  have hlm := Hlm L y hy X hX hXY
  obtain ⟨z, hz⟩ : ∃ z : ℂ, z = y * Complex.I := ⟨_, rfl⟩
  rw [← hz] at hcomp hrow hlm hF ⊢
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n) := ⟨_, rfl⟩
  have hs₀ : 0 ≤ s := hs ▸ mul_nonneg hD₁K.le (add_nonneg hε₀'.le hρ₀)
  have hsu : s ≤ u := by
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add hεn (hρn n le_rfl).1.2) hD₁K.le
    have h₂ : D₁ K * (u / (2 * D₁ K) + u / (2 * D₁ K)) = u := by field_simp; norm_num
    rw [hs]
    exact h₁.trans h₂.le
  rw [← hs] at hrow
  obtain ⟨hbℓ, hbI⟩ := mem_inter.1 hb
  obtain ⟨hI₁, hI₂⟩ := Scales.mem_bondsWithin.1 hbI
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (S.ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hbℓ
  have hcI : C.bondCells hi b ⊆ S.ℓ.componentInterior X := C.bondCells_subset hi ((isUnion_cells_componentInterior X 1).of_dvd (Scales.cells_side_dvd_cells hi S.ℓ.ord_le hin)) hI₁ hI₂
  have hsub {j : ℕ} {hj : j ≤ C.k} {d : Fin 4 × Site (C.cellNum j)} (hd : d ∈ S.ℓ.toDomainSeq.layerBonds j hj ∩ C.bondsWithin j hj (C.bondCells hi b)) : d ∈ S.ℓ.toDomainSeq.layerBonds j hj ∩ C.bondsWithin j hj (S.ℓ.componentInterior X) :=
    mem_inter.2 ⟨(mem_inter.1 hd).1, Scales.bondsWithin_mono hcI (mem_inter.1 hd).2⟩
  have hglue {j : ℕ} (hj : j ≤ C.k) {d : Fin 4 × Site (C.cellNum j)} (hd : d ∈ S.ℓ.toDomainSeq.layerBonds j hj ∩ C.bondsWithin j hj (S.ℓ.componentInterior X)) : S.centre.pairLabelData S.ops S.ξ.treated (S.args z) S.Y₂ j d.1 d.2 = (S.args z).labelData X j d.1 d.2 :=
    S.pairLabelData_eq_labelData z hX hXY hj hd
  have hregular : IsRegularData S.A.𝔫.cubeTest.hr (hXs'.stageLocalSeq S.A.hL S.A.𝔫 0) (S.ℓ.componentSupport X) (S.A.centre.chain.labelData X) (2 * (S.op n).aStar) := by
    rw [hcomp.labelData_eq]
    exact hcomp.regular 0 S.lt.le
  have haS' : 2 * (S.op n).aStar ≤ c₀ := by
    have h := (S.hop.aStar_eq n).trans_le haS
    linarith only [h]
  refine ⟨(hXs'.isInteriorRegular_bondCells S.A.hL S.A.𝔫 (mul_nonneg two_pos.le (S.op n).aStar_pos.le) hregular hbℓ hbI).mono subset_rfl haS', fun j hj d hd ↦ ?_, fun j hj d hd ↦ ?_, fun j hj d hd ↦ ?_⟩
  · obtain ⟨Y, hY, hYn, e⟩ := hlm j hj d (hsub hd)
    exact ⟨Y, hY, hYn.trans (by linarith only [hu₁, hc₀]), (hglue hj (hsub hd)).trans e⟩
  · obtain ⟨l, hl, hln, e⟩ := hrow j hj d (hsub hd)
    have h₁ : G.IsMoveOn {d} ((S.A.centre.chain.labelData X).toComplex j) u ((S.args z).labelData X j) := (hlm j hj).mono (singleton_subset_iff.2 (hsub hd)) le_rfl
    have h₂ : G.IsMoveOn {d} ((S.args z).labelData X j) s (C.complexAverages (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ z) U₂) j) := fun d' hd' ↦ by
      rw [mem_singleton.1 hd']
      refine ⟨-l, (G.lieCSubmodule hG).neg_mem hl, by rw [norm_neg]; exact hln, ?_⟩
      rw [e, smul_neg, ← expU_inv, inv_mul_cancel_left]
    obtain ⟨Y, hY, hYn, e'⟩ := h₁.trans hG h₂ (by linarith only [hsu, hu₂]) d (mem_singleton_self d)
    exact ⟨Y, hY, hYn.trans (by linarith only [hsu, hu₁, hc₀]), e'⟩
  · obtain ⟨l, hl, hln, e⟩ := hrow j hj d (hsub hd)
    rw [hglue hj (hsub hd), e, mul_inv_cancel_right]
    refine (norm_expU_I_smul_sub_one_le_two_mul (hln.trans (by linarith only [hsu, hu₂]))).trans ?_
    rw [mul_assoc, ← hs]
    linarith only [hln]

/-- **The constraint field of the third field of an operation** (Core, `eq:third-constraint`): for small couplings and at every point of the segment, the constraint field of `𝐇₁` at the data of the label on `Y₂` and at the configuration which is `c₂` outside `𝒲₂` and the configuration of the inner problem in it lies in `𝔤^c`, and
`a_j‖𝔟₁(c)‖ ≤ D(ε_n + ρ_{0,n})` at every bond `c` of a layer `j` of the label which starts in `Y₂`. -/
theorem forSmall_thirdConstraint [ConnectedSpace G.carrier] (B : OperationBase G) : ∃ D : OperationConstants G B → ℝ, (∀ K, 0 < D K) ∧ ForSmallOperations B fun {K _ _ _ _ a C n} S ↦ S.SecondLink → ∀ U₂ : Config N C.size, S.A.h𝒳.IsInnerConfig S.A.𝔫 S.A.hL S.centre.oldField U₂ →
    ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ (eW : ℕ) (hw : eW ≤ C.eM) (c : LBond (S.ℓ.toDomainSeq.reblock eW hw).toSeqDom), (C.cells c.scale c.2.1).centre ((S.ℓ.toDomainSeq.reblock eW hw).lbondSite c) ∈ S.Y₂ →
      S.ℓ.thirdFieldRows hw S.ξ.treated (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.Y₂) (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ (y * Complex.I)) U₂) c ∈ G.lieC ∧
        c.ac * ‖S.ℓ.thirdFieldRows hw S.ξ.treated (S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.Y₂) (S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ (y * Complex.I)) U₂) c‖ ≤ D K * (a.ε n + S.Φ.ρ.ρ₀ n) := by
  obtain ⟨c₀, hc₀, K₀, hK₀, H⟩ := Label.exists_thirdFieldRows_le_of_moves G B.L
  obtain ⟨D₁, hD₁, Hnear⟩ := forSmall_isNearMoves B hc₀
  have hK₀' : 0 < K₀ := one_pos.trans_le hK₀
  refine ⟨fun K ↦ K₀ * D₁ K, fun K ↦ mul_pos hK₀' (hD₁ K), ((Hnear.and (forSmall_sizes B fun K ↦ div_pos hc₀ (mul_pos two_pos (hD₁ K)))).and (forSmall_threshold_pos B)).mono ?_⟩
  intro K T f c' ϖ' a C n S ⟨⟨Hnear, _, hεn, hρn⟩, hε₀⟩ L U₂ hU₂ y hy eW hw c hc
  have hD₁K := hD₁ K
  have hρ₀ : 0 ≤ S.Φ.ρ.ρ₀ n := S.hΦ.valid.ρ₀_nonneg n
  have hε₀' : 0 < a.ε n := hε₀
  have hα : D₁ K * (a.ε n + S.Φ.ρ.ρ₀ n) ≤ c₀ := by
    have h₁ := mul_le_mul_of_nonneg_left (add_le_add hεn (hρn n le_rfl).1.2) hD₁K.le
    have h₂ : D₁ K * (c₀ / (2 * D₁ K) + c₀ / (2 * D₁ K)) = c₀ := by field_simp; norm_num
    exact h₁.trans h₂.le
  have hg : S.A.IsPieceGeometry := S.hv.geometry
  obtain ⟨-, -, -, -, hY₂c, -, -⟩ := hg.outerStageDomains (D := S.D) (S.h𝒟 S.D S.hD).1
  have h := H S.hCL (hw := hw) (𝒳 := S.ξ.treated) (V₀ := S.centre.pairLabelData S.ops S.ξ.treated (S.args (y * Complex.I)) S.Y₂) (U₂ := S.ℓ.cutPairConfig S.ops S.ξ.treated (S.config₂ (y * Complex.I)) U₂) (mul_nonneg hD₁K.le (add_nonneg hε₀'.le hρ₀)) hα c fun X hX hcX ↦ by
    have hXY : (C.pi S.n S.ℓ.ord_le).unionSites X ⊆ S.Y₂ := by
      refine CubeGrid.unionSites_mono (hY₂c X hX ⟨(C.pi S.n S.ℓ.ord_le).cubeOf ((C.cells c.scale c.2.1).centre ((S.ℓ.toDomainSeq.reblock eW hw).lbondSite c)), mem_inter.2 ⟨?_, CubeGrid.mem_unionSites.1 hc⟩⟩)
      exact CubeGrid.mem_unionSites.1 (componentInterior_subset X (Scales.mem_bondsWithin.1 hcX).1)
    exact ⟨S.A.centre.chain.labelData X, Hnear L U₂ hU₂ y hy X hX hXY c.scale c.2.1 (c.1.2.2, (S.ℓ.toDomainSeq.reblock eW hw).lbondSite c) (mem_inter.2 ⟨(S.ℓ.toDomainSeq.reblock eW hw).mem_layerBonds_lbondSite c, hcX⟩)⟩
  exact ⟨h.1, h.2.trans_eq (mul_assoc _ _ _).symm⟩

end CoreLean.WilsonLoop

end
