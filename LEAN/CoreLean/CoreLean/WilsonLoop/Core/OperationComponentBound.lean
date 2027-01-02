module

public import CoreLean.WilsonLoop.Core.ComponentRealData
public import CoreLean.WilsonLoop.Core.LabelDataSmall
public import CoreLean.WilsonLoop.Core.OperationBoxesDefined
public import CoreLean.WilsonLoop.Core.OperationPointData
public import CoreLean.WilsonLoop.Core.OperationStagePoints
public import CoreLean.WilsonLoop.Core.PointRealFields
public import CoreLean.WilsonLoop.Core.RotatedDatum
public import CoreLean.WilsonLoop.Core.WilsonCentreNewBackground

/-!
# The data of a treated component along a family of an argument

Core, `lem:label-data-background`, `lem:label-data-real`(i), `lem:label-data-complex`: at the pairs of an argument of an operation the data of the label in a treated component are defined, and every stage is close to the stage of the centre, which is that of the new background.

* `Label.TermPieceChain.isComponentBounded_of_dataBounds`: the clause at one pair from the bounds of the data.
* `forSmall_componentBounded`: **the clause `component` of a family of points holds for small couplings**.
-/

@[expose] public section

open Finset Metric Function Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom Cubes Label Label.TermPieceChain PairConcrete SequenceAverages SequenceIndex RetainedSmallField Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The clause of a component from the bounds of its data** (Core, `def:label-data`, `lem:label-data-real`, `lem:label-data-complex`): let the fields of the component be real fields for `V`, and the centre be formed with them. If the bounds `ComponentDataBounds` hold at the averages of the pair and at `V`, with a number `t ≤ ς`, and the thresholds `δ'_j` are at most `dc j`, then the component has all the bounds of a family of points. -/
theorem Label.TermPieceChain.isComponentBounded_of_dataBounds {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {A : TermPieceChain ℓ G P 𝒳} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers} {c₉ B₈ ε e t ς K₁ δ₁ : ℝ} {dc : ℕ → ℝ} {V : GField G (C.cellNum n)} {U : Config N C.size} {φ : ComponentFields C n P.toOperationParams G}
    (hsize : A.size = c₉ * (C.M : ℝ)⁻¹ ^ 10) (hbox : A.centre.box X = ℓ.boxPairCentreAt P X A.𝔫 (A.R X) c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V)
    (hF : (A.h𝒳 X hX).IsRealFields A.hL A.𝔫 ε V φ.old φ.box (A.centre.label X).coord) (hstar : φ.starForms ℓ X = (A.centre.label X).coord.toForms)
    (hlab : A.centre.chain.labelData X = (A.h𝒳 X hX).realLabelData A.hL A.𝔫 (A.centre.label X).data (A.centre.label X).coord 0)
    (hdata : (A.centre.label X).data.toComplex = (A.h𝒳 X hX).lastStageDataAt A.hL A.𝔫 K Kd c₉ B₈ ε (A.R X) V V.toConfig φ.box φ.old.toComplex)
    (H : (A.h𝒳 X hX).ComponentDataBounds A.hL A.𝔫 K Kd c₉ B₈ ε e t K₁ (A.R X) V φ.old.toComplex φ.box (A.centre.label X) (C.complexAverages U n))
    (H₀ : (A.h𝒳 X hX).ComponentDataBounds A.hL A.𝔫 K Kd c₉ B₈ ε e t K₁ (A.R X) V φ.old.toComplex φ.box (A.centre.label X) V.toConfig)
    (ht₀ : 0 ≤ t) (ht : t ≤ 1 / 8) (htς : t ≤ ς) (ha : P.aStar ≤ A.𝔫.cubeTest.a₁v) (hδ₀ : 0 ≤ δ₁) (hδ₁ : δ₁ ≤ 1 / 8) (hδ : ∀ j ≤ n, P.δ' j ≤ δ₁) (hdc : ∀ j ≤ n, P.δ' j ≤ dc j) (hdcn : K₁ * P.depth * δ₁ ≤ dc n) :
    A.IsComponentBounded hX Kd e ς ς dc U φ := by
  have hX' : ℓ.IsSmallOld P.toOperationParams X := A.h𝒳 X hX
  have hlast : (A.h𝒳 X hX).lastStageData A.hL A.𝔫 (C.complexAverages U n) (ℓ.boxPairReferenceAt P X A.𝔫 (A.R X) A.size (A.centre.box X) (C.complexAverages U n)) φ.box φ.old.toComplex =
      (A.h𝒳 X hX).lastStageDataAt A.hL A.𝔫 K Kd c₉ B₈ ε (A.R X) V (C.complexAverages U n) φ.box φ.old.toComplex := by
    rw [hsize, hbox]
    rfl
  have hq {i : ℕ} : 0 ≤ C.spacing i / C.spacing n := div_nonneg (C.spacing_pos i).le (C.spacing_pos n).le
  -- the bonds near the old region on which the data are those of the label
  have hnear : ∀ i (hi : i ≤ C.k), ∀ b ∈ ((A.h𝒳 X hX).stageLocalSeq A.hL A.𝔫 P.depth).layerBonds i hi, b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → b ∈ (A.h𝒳 X hX).stageDataBonds A.hL A.𝔫 P.depth i hi := fun i hi b hb hW ↦ by
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
    have hbox' : b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X) := Scales.bondsMeeting_mono ((hX'.oldNbhd_subset_oldNbhd le_rfl
      hX'.isActive.oldOrder_lt_baseOrder (by have := hX'.isActive.baseOrder_add_one_lt; omega) (by norm_num)).trans (oldNbhd_mono (Nat.zero_le 4))) hW
    exact mem_inter.2 ⟨hb, hX'.bondsMeeting_treatedBox_subset_bondsWithin hi hin hbox'⟩
  have hcentre : ∀ i (hi : i ≤ C.k), ∀ b ∈ ((A.h𝒳 X hX).stageLocalSeq A.hL A.𝔫 P.depth).layerBonds i hi, b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → (A.centre.label X).data.toComplex i b.1 b.2 = φ.old.toComplex i b.1 b.2 := fun i hi b hb hW ↦
    (congrFun₂ (congrFun hdata i) b.1 b.2).trans ((A.h𝒳 X hX).lastStageData_apply_of_mem A.hL A.𝔫 (hnear i hi b hb hW) hW)
  exact {
    regularCentre := H.regularCentre
    labelData_eq := hlab
    regular := H.regular
    halfRegular := ⟨hF.isRegularData, hF.isRegularData.mono ha⟩
    centre_eq := fun i hi b hb hW ↦ Subtype.ext (hcentre i hi b hb hW)
    centre_le := fun i hi hin b hb ↦ by
      -- the datum is `e^{iB'}V₀` with `V₀ = e^{iY}`
      obtain ⟨Y, -, hYn, hYe⟩ : ∃ Y ∈ G.lieC, ‖Y‖ ≤ t * (C.spacing i / C.spacing n) ∧ ℓ.boxPairReferenceAt P X A.𝔫 (A.R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X A.𝔫 (A.R X) c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig i b.1 b.2 = expU (Complex.I • Y) * 1 :=
        H₀.reference_one i hi hin b hb b (mem_singleton_self b)
      have hval : (((A.centre.label X).data i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = (expU (Complex.I • φ.box i b) : Matrix (Fin N) (Fin N) ℂ) * (expU (Complex.I • Y) : Matrix (Fin N) (Fin N) ℂ) := by
        have h₁ : ((A.centre.label X).data i b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) = expU (Complex.I • φ.box i b) * ℓ.boxPairReferenceAt P X A.𝔫 (A.R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X A.𝔫 (A.R X) c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig i b.1 b.2 := by
          refine (congrFun₂ (congrFun hdata i) b.1 b.2).trans ?_
          rw [Label.IsSmallOld.lastStageDataAt, Label.IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi (hX'.boxBonds_subset_stageDataBonds A.hL A.𝔫 i hi hb), ComplexData.piecewise_apply_of_mem hi hb]
        rw [h₁, hYe, mul_one, Units.val_mul]
      obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = ‖φ.box i b‖ := ⟨_, rfl⟩
      obtain ⟨η, hη⟩ : ∃ η : ℝ, η = ‖Y‖ := ⟨_, rfl⟩
      have hβ₀ : 0 ≤ β := hβ ▸ norm_nonneg _
      have hη₀ : 0 ≤ η := hη ▸ norm_nonneg _
      have hβ₁ : β ≤ P.δ' n := hβ ▸ (hF.box i hi b hb).2
      have hη₁ : η ≤ t * (C.spacing i / C.spacing n) := hη ▸ hYn
      have hq₁ : C.spacing i / C.spacing n ≤ 1 := (div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hin.le)
      have hsum : β + η ≤ 1 := by linarith only [hβ₁, hδ n le_rfl, hδ₁, hη₁, mul_le_of_le_one_right ht₀ hq₁, ht]
      have hnI (Z : Matrix (Fin N) (Fin N) ℂ) : ‖Complex.I • Z‖ = ‖Z‖ := by rw [norm_smul, Complex.norm_I, one_mul]
      have e₁ : ‖((expU (Complex.I • φ.box i b) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ Real.exp β - 1 := by rw [hβ, ← hnI (φ.box i b)]; exact (norm_expU_sub_one_le (Complex.I • φ.box i b)).1
      have e₂ : ‖((expU (Complex.I • Y) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ Real.exp η - 1 := by rw [hη, ← hnI Y]; exact (norm_expU_sub_one_le (Complex.I • Y)).1
      have e₃ : Real.exp (β + η) - 1 ≤ 2 * (β + η) := exp_sub_one_le_two_mul' (add_nonneg hβ₀ hη₀) hsum
      rw [hval]
      calc _ ≤ (Real.exp β - 1) + (Real.exp η - 1) + (Real.exp β - 1) * (Real.exp η - 1) := CoreLean.WilsonLoop.norm_mul_sub_one_le (sub_nonneg.2 (Real.one_le_exp hβ₀)) e₁ e₂
        _ = Real.exp (β + η) - 1 := by rw [Real.exp_add]; ring
        _ ≤ 2 * (β + η) := e₃
        _ ≤ 2 * (ς * (C.spacing i / C.spacing n) + dc n) := by linarith only [hβ₁, hdc n le_rfl, hη₁, mul_le_mul_of_nonneg_right htς (hq (i := i))]
    defined := by rw [hlast, hstar]; exact H.defined
    last_move := fun i hi ↦ by rw [hlast]; exact (H.last_move i hi).mono subset_rfl htς
    last_eq := fun i hi b hb hW ↦ ((A.h𝒳 X hX).lastStageData_apply_of_mem A.hL A.𝔫 (hnear i hi b hb hW) hW).trans (hcentre i hi b hb hW).symm
    reference_move := fun i hi hin b hb ↦ by
      rw [hsize, hbox]
      exact (H.reference_one i hi hin b hb).mono subset_rfl (mul_le_mul_of_nonneg_right htς hq)
    box_le := fun i hi b hb ↦ ⟨(hF.box i hi b hb).1, (hF.box i hi b hb).2.trans (hdc n le_rfl)⟩
    coord_le := fun m hm ↦ (hF.norm_coord_le m hm).trans (hdc _ hm.le)
    coord_move := fun m hm ↦ by
      rw [hlast, hstar]
      have hmd : m ≤ P.depth := by
        have h₁ : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX'.isActive.depth_lt.le
        omega
      exact (H.coord_move δ₁ hδ₀ (fun m hm ↦ (hF.norm_coord_le m hm).trans (hδ _ hm.le)) m hmd (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le).mono subset_rfl hdcn }

/-- **The fields of a component at a point of an operation** (Core, `def:box-fluctuation`(iv), (v), `lem:label-data-background`): if the box of the component has its centre at a field `V₁` with small plaquettes, which is the average of the new background on the bonds with no end in the box, then the fields of the component are real fields for `V₁`, and the centre of the component is formed with them at `V₁`. -/
theorem OperationSetting.isRealFields_of_isComponentPoint {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n) (hMc : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc) (hg : ∀ j ≤ n, 0 < a.g j)
    (hδr : ∀ j ≤ n, (S.op n).δ' j ≤ B.r) (hδf : ∀ j ≤ n, (S.op n).δ' j ≤ fluctCoordRadius B.r B.L / (5 * Real.pi)) {X : Finset (C.pi n S.t.1.label.ord_le).Idx} {hX : X ∈ S.ξ.treated} {x : S.t.1.Field} {V : GField G (C.cellNum n)} {w : Site C.size → G.carrier}
    {φ : ComponentFields C n (S.op n).toOperationParams G} (h : S.IsComponentPoint hX x V w φ) {ε B₃ : ℝ} {V₁ : GField G (C.cellNum n)}
    (hbox : S.A.centre.box X = S.t.1.label.boxPairCentreAt (S.op n) X S.A.𝔫 (S.A.R X) K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ ε V₁)
    (HB : S.t.1.label.IsBoxPairCentreAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) B₃) (Hu : S.t.1.label.IsBoxGaugeAt (S.op n) X S.A.𝔫 (S.A.centre.box X)) (hplaq : C.PlaqSmallOn n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) ε V₁)
    (hav : ∀ b ∈ C.outerBonds n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (S.t.1.label.treatedBox (S.op n).toOperationParams X),
      C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n b.1 b.2 = (S.t.1.label.stageData (S.op n).toOperationParams X S.A.𝔫.cubeTest.hr (S.t.1.data x) (S.op n).depth n b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hV₁ : ∀ b ∈ C.outerBonds n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (S.t.1.label.treatedBox (S.op n).toOperationParams X),
      V₁.toConfig b.1 b.2 = C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n b.1 b.2) :
    (S.A.h𝒳 X hX).IsRealFields S.A.hL S.A.𝔫 ε V₁ φ.old φ.box (S.A.centre.label X).coord ∧ φ.starForms S.t.1.label X = (S.A.centre.label X).coord.toForms ∧
      (S.A.centre.label X).data.toComplex = (S.A.h𝒳 X hX).lastStageDataAt (P := S.op n) S.A.hL S.A.𝔫 B.Kₘ B.Kd K.c₉ K.B₈ ε (S.A.R X) V₁ V₁.toConfig φ.box φ.old.toComplex := by
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hrB : S.Φ.c.r = B.r := congrArg (fun p : Σ q : ℝ × ℕ, MinimiserConstants G q.1 q.2 ↦ p.1.1) S.hmin.isSame
  have houter : (S.A.centre.box X).outer = V₁ := by rw [hbox]; rfl
  have hM : C.L * S.Φ.c.minimiser.R₂ * S.Φ.c.minimiser.M₁ ≤ C.L ^ S.Φ.c.eMc := by
    rw [S.hmin.isSame.numbers.1, S.hmin.eMc_eq, S.hCL]
    exact hMc
  -- the numbers of the stages
  obtain ⟨K', c', hO⟩ : ∃ (K' : MinimiserConstants G S.A.𝔫.cubeTest.r C.L) (c' : ℝ), K'.IsStageNumbers S.A.𝔫.cubeTest.hr S.A.𝔫.cubeTest.hG S.Φ.c.eMc c' S.A.𝔫 (S.op n) n := by
    rw [S.h𝔫]
    have hu : (S.Φ.c.stageNumbers S.Φ.s.g).UsesMinimiserConstants S.Φ.c.minimiser S.Φ.c.hr S.Φ.c.hG S.Φ.c.eMc := ⟨rfl, S.Φ.c.heMc, rfl⟩
    exact ⟨S.Φ.c.minimiser, max (2 * (S.op n).aStar) B.r, {
      minimiserSetting := { hu with isMinimalOrbit := S.hmin.isMinimalOrbit B.hKₘ, R₂_mul_M₁_le := (Nat.le_mul_of_pos_left _ C.L_pos).trans (by rw [← mul_assoc]; exact hM), eMc_le_eM₂ := by rw [S.hmin.eMc_eq]; exact S.heMc }
      usesMeanTransports := S.hmean
      κs_pos := S.hκs.1
      κs_le := S.hκs.2
      two_mul_aStar_le := le_max_left _ _
      δ'_le := fun {m} hm ↦ (hδr _ hm.le).trans (le_max_right _ _)
      δ'_le_radius := fun {m} hm ↦ by
        change (S.op n).δ' ((S.op n).oldOrder n + m) ≤ fluctCoordRadius S.Φ.c.r C.L / (5 * Real.pi)
        rw [hrB, S.hCL]
        exact hδf _ hm.le
      g_pos := fun {m} hm ↦ by
        change 0 < S.Φ.s.g ((S.op n).oldOrder n + m)
        rw [S.hs]
        exact hg _ hm.le }⟩
  have hr𝔫 : S.A.𝔫.cubeTest.r = B.r := by rw [S.h𝔫]; exact hrB
  have hεtop : S.A.𝔫.ε ((S.op n).oldOrder n) ≠ ⊤ := by
    rw [S.h𝔫]
    change S.Φ.c.ε ((S.op n).oldOrder n) ≠ ⊤
    rw [S.hε _ (S.lt.le.trans hn)]
    exact ENNReal.ofReal_ne_top
  have hout : ∀ b ∈ C.outerBonds n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (S.t.1.label.treatedBox (S.op n).toOperationParams X), (S.A.centre.box X).outer b.1 b.2 = S.t.1.label.stageData (S.op n).toOperationParams X S.A.𝔫.cubeTest.hr (S.t.1.data x) (S.op n).depth n b.1 b.2 := fun b hb ↦ by
    rw [houter]
    exact Subtype.ext ((hV₁ b hb).trans (hav b hb))
  have hreal : (S.A.h𝒳 X hX).IsRealFields S.A.hL S.A.𝔫 ε V₁ ((S.t.1.data x).gauge w) ((S.A.h𝒳 X hX).newBackgroundFields (P := S.op n) S.A.hL S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) ((S.t.1.data x).gauge w) (S.Φ.operationBackground S.A.hL S.t S.ξ x V)).box
      ((S.A.h𝒳 X hX).labelCoordinates S.A.hL S.A.𝔫 ((S.t.1.data x).gauge w)) :=
    h.gauge.isRealFields_newBackgroundFields hX HB Hu hO hεtop (by rw [hr𝔫]; exact hδr n le_rfl) hout (fun b hb ↦ by rw [houter]; exact (hV₁ b hb).symm) hplaq
  have hform : (S.A.h𝒳 X hX).lastStageDataAt (P := S.op n) S.A.hL S.A.𝔫 B.Kₘ B.Kd K.c₉ K.B₈ ε (S.A.R X) V₁ V₁.toConfig φ.box φ.old.toComplex =
      (S.A.h𝒳 X hX).lastStageData S.A.hL S.A.𝔫 V₁.toConfig (S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) V₁.toConfig) φ.box φ.old.toComplex := by
    rw [Label.IsSmallOld.lastStageDataAt, ← hbox, ← S.hsize.2]
  rw [hform, h.fields_eq, h.label.coord_eq]
  refine ⟨hreal, Label.IsSmallOld.starForms_newBackgroundFields (P := S.op n) (S.A.h𝒳 X hX) S.A.hL, h.label.data_eq.trans ?_⟩
  exact (S.A.h𝒳 X hX).lastStageData_congr S.A.hL S.A.𝔫 (fun b hb ↦ (hV₁ b hb).symm) (fun i hi b hb ↦ Label.IsSmallOld.boxPairReferenceAt_apply_congr (P := S.op n) (S.A.h𝒳 X hX) S.A.hL (fun b hb ↦ (hV₁ b hb).symm) (hi := hi) (.inr hb)) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)

/-- **The fields of a component at a point of an operation are fields over every gauge field with the averages of the new background** (Core, `lem:label-data-background`, `prop:chain-real`), in the sense of `OperationSetting.IsComponentField`; the bound of the data of the centre on the bonds of the box is that of `Label.TermPieceChain.IsComponentBounded`. -/
theorem OperationSetting.isComponentField_of_isComponentPoint {B : OperationBase G} {K : OperationConstants G B} {T : ThresholdData} {f c ϖ : ℝ} {a : StepNumbers} {C : CubeSystem} {n : ℕ} (S : OperationSetting G K T f c ϖ a C n) (hMc : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc) (hg : ∀ j ≤ n, 0 < a.g j)
    (hδr : ∀ j ≤ n, (S.op n).δ' j ≤ B.r) (hδf : ∀ j ≤ n, (S.op n).δ' j ≤ fluctCoordRadius B.r B.L / (5 * Real.pi)) {X : Finset (C.pi n S.t.1.label.ord_le).Idx} {hX : X ∈ S.ξ.treated} {x : S.t.1.Field} {V : GField G (C.cellNum n)} {w : Site C.size → G.carrier}
    {φ : ComponentFields C n (S.op n).toOperationParams G} (h : S.IsComponentPoint hX x V w φ) {ε B₃ : ℝ} {V₁ : GField G (C.cellNum n)}
    (hbox : S.A.centre.box X = S.t.1.label.boxPairCentreAt (S.op n) X S.A.𝔫 (S.A.R X) K.c₉ K.B₈ (B.Kd.trivialRadius B.Kₘ.a₁v) B.Kd.B₆ ε V₁)
    (HB : S.t.1.label.IsBoxPairCentreAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) B₃) (Hu : S.t.1.label.IsBoxGaugeAt (S.op n) X S.A.𝔫 (S.A.centre.box X)) (hplaq : C.PlaqSmallOn n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) ε V₁)
    (hav : ∀ b ∈ C.outerBonds n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (S.t.1.label.treatedBox (S.op n).toOperationParams X),
      C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n b.1 b.2 = (S.t.1.label.stageData (S.op n).toOperationParams X S.A.𝔫.cubeTest.hr (S.t.1.data x) (S.op n).depth n b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hV₁ : ∀ b ∈ C.outerBonds n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (S.t.1.label.treatedBox (S.op n).toOperationParams X),
      V₁.toConfig b.1 b.2 = C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n b.1 b.2)
    (hle : ∀ (hh : (S.op n).oldOrder n ≤ C.k), ∀ b ∈ (S.A.h𝒳 X hX).boxBonds S.A.hL ((S.op n).oldOrder n) hh, ‖(((S.A.centre.label X).data ((S.op n).oldOrder n) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 2 * (K.Cς * S.Φ.ρ.ρ₀ n * (C.spacing ((S.op n).oldOrder n) / C.spacing n) + K.Cς * a.ε n)) :
    S.IsComponentField hX φ ε V₁ := by
  obtain ⟨h₁, h₂, h₃⟩ := S.isRealFields_of_isComponentPoint hMc hg hδr hδf h hbox HB Hu hplaq hav hV₁
  have hXs : S.t.1.label.IsSmallOld (S.op n).toOperationParams X := S.A.h𝒳 X hX
  have hold : φ.old = (S.t.1.data x).gauge w := by
    rw [h.fields_eq]
    rfl
  have hyp := h.gauge.labelDataHyp X hX (C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n) hav (S.t.1.data x) fun _ _ _ _ _ ↦ rfl
  refine ⟨h₁, h₂, h₃, h.label.isBackgroundCentre, h.labelRadius, h.labelData_eq, ⟨x, w, h.point.mem_history, h.point.testFunction_ne_zero, hold⟩, fun hh b hb ↦ ?_⟩
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : ComplexData N C.toScales, V₀ = S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n) := ⟨_, rfl⟩
  have hdat : (S.A.centre.label X).data.toComplex = hXs.lastStageData S.A.hL S.A.𝔫 (C.complexAverages (S.Φ.operationBackground S.A.hL S.t S.ξ x V).toConfig n) V₀
      ((S.t.1.label.stageData (S.op n).toOperationParams X S.A.𝔫.cubeTest.hr ((S.t.1.data x).gauge w) (S.op n).depth).toComplex.bondRows V₀) ((S.t.1.data x).gauge w).toComplex := by
    rw [hV₀]
    exact h.label.data_eq
  have hlt : ‖((((S.t.1.label.stageData (S.op n).toOperationParams X S.A.𝔫.cubeTest.hr ((S.t.1.data x).gauge w) (S.op n).depth).toComplex ((S.op n).oldOrder n) b.1 b.2 * (V₀ ((S.op n).oldOrder n) b.1 b.2)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ)) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := by
    rw [hV₀]
    exact hyp.norm_sub_one_lt _ hh b hb
  have e₁ : (S.A.centre.label X).data.toComplex ((S.op n).oldOrder n) b.1 b.2 = (S.t.1.label.stageData (S.op n).toOperationParams X S.A.𝔫.cubeTest.hr ((S.t.1.data x).gauge w) (S.op n).depth).toComplex ((S.op n).oldOrder n) b.1 b.2 := by
    rw [hdat, Label.IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hh (hXs.boxBonds_subset_stageDataBonds S.A.hL S.A.𝔫 _ hh hb), ComplexData.piecewise_apply_of_mem hh hb]
    exact expU_I_smul_bondRows_mul hlt
  have e₂ : S.t.1.label.stageData (S.op n).toOperationParams X S.A.𝔫.cubeTest.hr ((S.t.1.data x).gauge w) (S.op n).depth ((S.op n).oldOrder n) = (S.t.1.data x).gauge w ((S.op n).oldOrder n) := Label.stageData_apply_of_le_oldOrder _ _ le_rfl
  have h₄ := hle hh b hb
  rw [Data.toComplex_apply, Data.toComplex_apply, e₂] at e₁
  rw [hold]
  rwa [e₁] at h₄

/-- **The data of a component at the pairs of an argument** (Core, `lem:label-data-real`(i), `lem:label-data-complex`): for small couplings the data of the stages are regular at the centre with the constant `2a_⋆`, they are defined at every pair of the family, and the data of the last stage are within `ς` of those of the centre, for every `ς` which is at least a multiple of `ρ_{0,n}`. The same holds at the gauge field of the centre, where the data of the last stage are those of the centre (Core, `lem:label-data-background`). The thresholds of the couplings are chosen after `a_⋆`. -/
theorem forSmall_componentBounded [ConnectedSpace G.carrier] (B : OperationBase G) :
    ∃ (m₀ : ℕ) (ε₀ : ℝ) (Cr : OperationConstants G B → ℝ) (Cs : OperationConstants G B → ℝ → ℝ), 0 < ε₀ ∧ ∀ K : OperationConstants G B, m₀ ≤ K.eMc → K.nb.ε ≤ ε₀ → ∀ Cb : ℝ, 0 < Cb → Cr K.sizeFree ≤ Cb → Cs K.sourceFree Cb ≤ K.Cς →
      ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aₛ : ℝ, 0 < aₛ → aₛ ≤ a₀ → ∀ (T : ThresholdData) (f c ϖ : ℝ), 1 ≤ f → 0 < c → 15 * c ≤ K.cb → 0 < ϖ → 1 / 2 < T.p₀ → T.p₀ + 2 < T.q₀ → T.q₁ = T.q₀ → T.Cα₁ ≤ K.Cρ * T.Cα₀ →
        ForSmall T fun a C ↦ ∀ (n : ℕ) (S : OperationSetting G K T f c ϖ a C n), S.aStar = aₛ → ∀ (𝒟 : Set S.t.1.label.ChainDomains) (Yp : Finset (C.pi n S.t.1.label.ord_le).Idx) (fc : Finset (C.pi n S.t.1.label.ord_le).Idx → ComponentFields C n (S.op n).toOperationParams G)
          (p : PairData S.Φ.D₀.toSeqDom N) (Pz : ℂ → PairData S.Φ.D₀.toSeqDom N) (Fz : ℂ → BaseForms N S.Φ.D₀.toSeqDom), S.IsArgumentFamily Cb 𝒟 Yp fc p Pz Fz → ∀ ς : ℝ, Cs K.sourceFree Cb * S.Φ.ρ.ρ₀ n ≤ ς →
          ∀ D ∈ 𝒟, ∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ X (hX : X ∈ S.ξ.treated), X ⊆ D.Y₂ →
            S.A.IsComponentBounded hX K.nb.Kd K.nb.ε ς ς (fun j ↦ K.Cς * a.ε j) ((Pz (y * Complex.I)).Ub.cast S.Φ.D₀.size_eq_N0.symm) (fc X) ∧
            S.A.IsComponentBounded hX K.nb.Kd K.nb.ε ς ς (fun j ↦ K.Cς * a.ε j) (S.A.centre.chainOf S.ξ.treated fc).base.toConfig (fc X) ∧
            (S.A.h𝒳 X hX).lastStageData (P := (S.op n).toOperationParams) S.A.hL S.A.𝔫 (C.complexAverages (S.A.centre.chainOf S.ξ.treated fc).base.toConfig n)
              (S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) (C.complexAverages (S.A.centre.chainOf S.ξ.treated fc).base.toConfig n)) (fc X).box (fc X).old.toComplex = (S.A.centre.label X).data.toComplex := by
  have hL : 28 ≤ B.L := B.hL
  have hL₀ : 0 < B.L := (by norm_num : 0 < 28).trans_le hL
  have hL₁ : 1 < B.L := (by norm_num : 1 < 28).trans_le hL
  obtain ⟨Kc, ε₀, hKc, hε₀, HD⟩ := B.moved.exists_componentDataBounds B.hKₘ
  obtain ⟨Q₀, -, HQ⟩ := B.hKₘ.exists_twoMinimisersComparison
  obtain ⟨m₂, hm₂⟩ := Filter.eventually_atTop.1 (HQ B.Kd)
  obtain ⟨Cr, Hbox⟩ := forSmall_boxAverages_fieldAverage (G := G) B
  obtain ⟨cv, hcv, Hcv⟩ := Label.AreSmallOld.exists_fieldAverage_eq_complexAverages (G := G) B.hr B.L
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, m₀ = max m₂ (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1) := ⟨_, rfl⟩
  have hm₀₂ : m₂ ≤ m₀ := hm₀ ▸ le_max_left _ _
  have hm₀₃ : B.Kₘ.eM₁ + B.Kₘ.R₂ + 1 ≤ m₀ := hm₀ ▸ le_max_right _ _
  have HMc : ∀ K : OperationConstants G B, m₀ ≤ K.eMc → B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := fun K hm ↦ by
    have e₁ : B.Kₘ.R₂ ≤ B.L ^ B.Kₘ.R₂ := (Nat.lt_pow_self hL₁).le
    calc B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L * B.L ^ B.Kₘ.R₂ * B.L ^ B.Kₘ.eM₁ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ e₁)
      _ = B.L ^ (B.Kₘ.eM₁ + B.Kₘ.R₂ + 1) := by ring
      _ ≤ B.L ^ K.eMc := Nat.pow_le_pow_right hL₀ (hm₀₃.trans hm)
  -- the constants of the boxes, which depend on the block size
  have HC : ∀ K : OperationConstants G B, ∃ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ, m₀ ≤ K.eMc → B.Kₘ.IsBoxGeneralConstants B.hr B.hG K.eMc K.c₉ K.B₈ c₁₀ C₁₄ ∧ 0 < c₁₀' ∧ 0 < c₁₄ ∧ 1 ≤ C₂₄ ∧ B.Kₘ.IsBoxPairConstants B.hr B.hG B.Kd K.eMc K.c₉ K.B₈ c₁₀' c₁₄ C₂₄ := fun K ↦ by
    by_cases hm : m₀ ≤ K.eMc
    · obtain ⟨c₁₀, C₁₄, hgen⟩ : ∃ c₁₀ C₁₄ : ℝ, B.Kₘ.IsBoxGeneralConstants B.hr B.hG K.eMc K.c₉ K.B₈ c₁₀ C₁₄ := box_general (G := G) B.hr B.hG B.Kₘ B.hKₘ K.eMc (B.Kₘ.R₂_mul_M₁_le_pow ((Nat.le_succ _).trans (hm₀₃.trans hm))) K.hfree
      obtain ⟨c₁₀', c₁₄, C₂₄, h₁, -, h₂, h₃, hbox⟩ : ∃ c₁₀' c₁₄ C₂₄ : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < c₁₄ ∧ 1 ≤ C₂₄ ∧ B.Kₘ.IsBoxPairConstants B.hr B.hG B.Kd K.eMc K.c₉ K.B₈ c₁₀' c₁₄ C₂₄ := B.moved.exists_boxPairProperty hL B.hKₘ (HMc K hm) K.hfree hgen
      exact ⟨c₁₀, C₁₄, c₁₀', c₁₄, C₂₄, fun _ ↦ ⟨hgen, h₁, h₂, h₃, hbox⟩⟩
    · exact ⟨0, 0, 0, 0, 0, fun h ↦ absurd h hm⟩
  choose c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ HC using HC
  refine ⟨m₀, ε₀, Cr, fun K Cb ↦ max 1 (Kc * ((1 + C₂₄ K * ((B.L : ℝ) ^ K.e) ^ 7) * Cb) * K.Cρ), hε₀, fun K hm hKε Cb hCb hCr hCs ↦ ?_⟩
  have hMc : B.L * B.Kₘ.R₂ * B.Kₘ.M₁ ≤ B.L ^ K.eMc := HMc K hm
  have hCς : 1 ≤ K.Cς := (le_max_left _ _).trans hCs
  obtain ⟨hgen, hc₁₀, hc₁₄, hC₂₄, hboxc⟩ : B.Kₘ.IsBoxGeneralConstants B.hr B.hG K.eMc K.c₉ K.B₈ (c₁₀ K.sourceFree) (C₁₄ K.sourceFree) ∧ 0 < c₁₀' K.sourceFree ∧ 0 < c₁₄ K.sourceFree ∧ 1 ≤ C₂₄ K.sourceFree ∧
      B.Kₘ.IsBoxPairConstants B.hr B.hG B.Kd K.eMc K.c₉ K.B₈ (c₁₀' K.sourceFree) (c₁₄ K.sourceFree) (C₂₄ K.sourceFree) := HC K.sourceFree hm
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = C₂₄ K.sourceFree := ⟨_, rfl⟩
  rw [← hC₂] at hC₂₄ hboxc
  have hC₂₀ : 0 < C₂ := one_pos.trans_le hC₂₄
  obtain ⟨cd, K₁, hcd, hK₁, HD⟩ := HD (eMc := K.eMc) (Kd' := B.Kd) (Q := Q₀) hMc K.hfree hgen (hm₂ K.eMc (hm₀₂.trans hm)).2 hc₁₀ hc₁₄ hC₂₄ hboxc K.nb.ε K.hε.1 hKε
  refine ⟨min cd B.Kₘ.a₁v, lt_min hcd B.Kₘ.a₁v_pos, fun aₛ haₛ haₛ' T f c ϖ hf hc hcb hϖ h₁ h₂ h₃ hCα ↦ ?_⟩
  have haₛ₁ : aₛ ≤ cd := haₛ'.trans (min_le_left _ _)
  have haₛ₃ : aₛ ≤ B.Kₘ.a₁v := haₛ'.trans (min_le_right _ _)
  obtain ⟨δ, cX, hδ, hcX, HD⟩ := HD aₛ haₛ haₛ₁
  have hf₀ : 0 < f := one_pos.trans_le hf
  have hKc₀ : 0 < Kc := one_pos.trans_le hKc
  -- the smallness of the couplings
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (B.L : ℝ) ^ K.e := ⟨_, rfl⟩
  have hM₀ : 0 < M := hM ▸ pow_pos (Nat.cast_pos.2 hL₀) _
  obtain ⟨s₀, hs₀⟩ : ∃ s₀ : ℝ, s₀ = (1 + C₂ * M ^ 7) * Cb := ⟨_, rfl⟩
  have hs₀₀ : 0 < s₀ := by rw [hs₀]; positivity
  have hCs' : max 1 (Kc * s₀ * K.Cρ) ≤ K.Cς := by rw [hs₀, hC₂, hM]; exact hCs
  obtain ⟨m, hm'⟩ : ∃ m : ℝ, m = min (cX / 2) (min (1 / 8) cv) := ⟨_, rfl⟩
  have hmp : 0 < m := hm' ▸ lt_min (half_pos hcX) (lt_min (by norm_num) hcv)
  have hm₁' : m ≤ cX / 2 := hm' ▸ min_le_left _ _
  have hm₃' : m ≤ 1 / 8 := hm' ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hm₄' : m ≤ cv := hm' ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1 + 16 * c + M ^ 16 * Cb + M ^ 5 * Cb + C₂ * M ^ 7 * Cb + M ^ 7 * Cb + Kc * s₀ + Cb := ⟨_, rfl⟩
  have q₁ : 0 < 16 * c := by positivity
  have q₂ : 0 < M ^ 16 * Cb := by positivity
  have q₃ : 0 < M ^ 5 * Cb := by positivity
  have q₄ : 0 < C₂ * M ^ 7 * Cb := by positivity
  have q₅ : 0 < M ^ 7 * Cb := by positivity
  have q₆ : 0 < Kc * s₀ := mul_pos hKc₀ hs₀₀
  have hQ₁ : 1 ≤ Q := by linarith only [hQ, q₁, q₂, q₃, q₄, q₅, q₆, hCb]
  have hQ₀ : 0 < Q := one_pos.trans_le hQ₁
  have hτ : 0 < m / Q := div_pos hmp hQ₀
  have hτm : m / Q ≤ m := div_le_self hmp.le hQ₁
  have hle {x e : ℝ} (hx : x ≤ m / Q) (he₀ : 0 ≤ e) (he : e ≤ Q) : e * x ≤ m :=
    (mul_le_mul_of_nonneg_left hx he₀).trans ((mul_le_mul_of_nonneg_right he hτ.le).trans (mul_div_cancel₀ m hQ₀.ne').le)
  have hbasic := forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ 8
  have hnumbers : ForSmall T fun a C ↦ ∀ j ≤ C.k, a.ε j = T.A₀ * a.ĝ j * logInv (a.ĝ j) ^ T.p₀ ∧ a.α₀ j = T.Cα₀ * a.ĝ j * logInv (a.ĝ j) ^ T.q₀ ∧ a.α₁ j = T.Cα₁ * a.ĝ j * logInv (a.ĝ j) ^ T.q₁ :=
    hbasic.imp fun γ₀ ⟨g₁, g₂, _⟩ ↦ ⟨g₁, g₂, fun γ hγ hγ' {a C} h₀ j hj ↦ ⟨h₀.ε_eq j hj, h₀.α₀_eq j hj, h₀.α₁_eq j hj⟩⟩
  refine ((((hbasic.and (forSmall_width_mul_radius T hL₀ hτ)).and ((forSmall_labelDataSize T (L := B.L) hL₁ (B.L ^ K.e) hδ (half_pos hcX) aₛ).and (forSmall_depth_mul_threshold T (L := B.L) hL₁ (A := K₁ + 1) (τ := 1) (by linarith only [hK₁]) one_pos))).and
    ((forSmall_pow_depth_mul_le T (L := B.L) hL₁ hKc T.p₀ (A := T.A₀) (τ := cd / 2) T.A₀_pos (half_pos hcd)).and (forSmall_pow_depth_mul_le T (L := B.L) hL₁ hKc T.q₁ (A := Kc * s₀ * T.Cα₁) (τ := cd / 2) (mul_pos q₆ T.Cα₁_pos) (half_pos hcd)))).and
    (hnumbers.and (Hbox K Cb hCr T f c ϖ hf hϖ h₁ h₂ h₃))).mono fun a C hnum n S hSa 𝒟 Yp fc p Pz Fz hArg ς hς D hD y hy X hX hXD ↦ ?_
  obtain ⟨⟨⟨⟨⟨hpos, hsm, hmono, -, hR⟩, hwid⟩, hsizes, hthr⟩, hpow₁, hpow₂⟩, heqs, hboxes⟩ := hnum
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hCM : (C.M : ℝ) = M := by rw [hM, CubeSystem.M, S.hCL, S.hCe]; push_cast; rfl
  have hCM' : C.M = B.L ^ K.e := by rw [CubeSystem.M, S.hCL, S.hCe]
  have hPa : (S.op n).aStar = aₛ := (S.hop.aStar_eq n).trans hSa
  have hδ' : (S.op n).δ' = a.δ' T := by rw [S.hop.δ'_eq n hn, S.hs]
  -- the radii
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : ℝ, ρ₀ = S.Φ.ρ.ρ₀ n := ⟨_, rfl⟩
  obtain ⟨ρ₁, hρ₁⟩ : ∃ ρ₁ : ℝ, ρ₁ = S.Φ.ρ.ρ₁ n := ⟨_, rfl⟩
  have hρ₀e : ρ₀ = a.α₀ n / f := by
    rw [hρ₀, S.hρ]
    change a.α₀ (min n C.k) / f = a.α₀ n / f
    rw [min_eq_left hn]
  have hρ₁e : ρ₁ = a.α₁ n / f := by
    rw [hρ₁, S.hρ]
    change a.α₁ (min n C.k) / f = a.α₁ n / f
    rw [min_eq_left hn]
  obtain ⟨hĝ, hgn, hεn, -, hα₀, hα₁⟩ := hpos n hn
  obtain ⟨hĝm, hεm, -, hα₀m, hα₁m⟩ := hsm n hn
  have hρ₀p : 0 < ρ₀ := hρ₀e ▸ div_pos hα₀ hf₀
  have hρ₁p : 0 < ρ₁ := hρ₁e ▸ div_pos hα₁ hf₀
  have hρ₀m : ρ₀ ≤ m / Q := hρ₀e ▸ (div_le_self hα₀.le hf).trans hα₀m
  have hρ₁α : ρ₁ ≤ a.α₁ n := hρ₁e ▸ div_le_self hα₁.le hf
  have hρ₁m : ρ₁ ≤ m / Q := hρ₁α.trans hα₁m
  have hRρ : (C.R n : ℝ) * ρ₁ ≤ m / Q := (mul_le_mul_of_nonneg_left hρ₁α (Nat.cast_nonneg _)).trans (hwid S.hCL n hn)
  have hlog : 0 < logInv (a.ĝ n) := by
    have h : Real.log (a.ĝ n) < 0 := Real.log_neg hĝ (by linarith only [hĝm, hτm, hm₃'])
    rw [logInv_eq]
    linarith only [h]
  obtain ⟨he₀, he₁, he₂⟩ : a.ε n = T.A₀ * a.ĝ n * logInv (a.ĝ n) ^ T.p₀ ∧ a.α₀ n = T.Cα₀ * a.ĝ n * logInv (a.ĝ n) ^ T.q₀ ∧ a.α₁ n = T.Cα₁ * a.ĝ n * logInv (a.ĝ n) ^ T.q₁ := heqs n hn
  have hratio : ρ₁ ≤ K.Cρ * ρ₀ := by
    rw [hρ₁e, hρ₀e, ← mul_div_assoc, he₁, he₂, h₃, ← mul_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCα hĝ.le) (Real.rpow_nonneg hlog.le _)) hf₀.le
  -- the depth of the operation
  have hX' : S.t.1.label.IsSmallOld (S.op n).toOperationParams X := S.A.h𝒳 X hX
  obtain ⟨N₀, dp, hdp⟩ : ∃ N₀ d, a.IsDepth T C n N₀ d := hX'.isActive.isDepthStart.exists_isDepth (s := a) (by rw [S.hCL]; exact hL₁) hlog T
  have hdep : (S.op n).depth = dp := S.hop.depth n hn N₀ dp (S.hs.symm ▸ hdp)
  -- the thresholds of the stages
  obtain ⟨δ₁, hδ₁⟩ : ∃ δ₁ : ℝ, δ₁ = a.ε n / ((K₁ + 1) * ((dp : ℝ) + 1)) := ⟨_, rfl⟩
  have hdp₀ : (0 : ℝ) ≤ dp := Nat.cast_nonneg _
  have hA₁ : 1 ≤ (K₁ + 1) * ((dp : ℝ) + 1) := one_le_mul_of_one_le_of_one_le (by linarith only [hK₁]) (by linarith only [hdp₀])
  have hA₀ : 0 < (K₁ + 1) * ((dp : ℝ) + 1) := one_pos.trans_le hA₁
  have hδ₁₀ : 0 < δ₁ := hδ₁ ▸ div_pos hεn hA₀
  have hδ₁ε : δ₁ ≤ a.ε n := hδ₁ ▸ div_le_self hεn.le hA₁
  have hthr' : ∀ j ≤ n, (S.op n).δ' j ≤ δ₁ ∧ (S.op n).δ' j ≤ a.ε j := fun j hj ↦ by
    obtain ⟨t₁, t₂⟩ : 0 < a.δ' T j ∧ (K₁ + 1) * ((dp : ℝ) + 1) * a.δ' T j ≤ 1 * a.ε j := hthr S.hCL n hn N₀ dp hdp j hj
    rw [one_mul] at t₂
    rw [hδ']
    refine ⟨?_, (le_mul_of_one_le_left t₁.le hA₁).trans t₂⟩
    rw [hδ₁, le_div_iff₀' hA₀]
    exact t₂.trans (hmono j n hj hn)
  have hεnm : a.ε n ≤ m := hεm.trans hτm
  have hK₁δ : K₁ * ((S.op n).depth : ℝ) * δ₁ ≤ K.Cς * a.ε n := by
    have t₁ : K₁ * (dp : ℝ) ≤ (K₁ + 1) * ((dp : ℝ) + 1) := mul_le_mul (by linarith only) (by linarith only) hdp₀ (by linarith only [hK₁])
    have t₂ : (K₁ + 1) * ((dp : ℝ) + 1) * δ₁ = a.ε n := by rw [hδ₁]; exact mul_div_cancel₀ _ hA₀.ne'
    rw [hdep]
    exact ((mul_le_mul_of_nonneg_right t₁ hδ₁₀.le).trans t₂.le).trans (le_mul_of_one_le_left hεn.le hCς)
  -- the bound of the averages and the numbers of the box
  obtain ⟨ε₁, hε₁⟩ : ∃ ε₁ : ℝ, ε₁ = Cb * ρ₁ := ⟨_, rfl⟩
  have hε₁p : 0 < ε₁ := hε₁ ▸ mul_pos hCb hρ₁p
  have b₁₆ : (C.M : ℝ) ^ 16 * ε₁ ≤ m := by
    rw [hCM, hε₁, ← mul_assoc]
    exact hle hρ₁m q₂.le (by linarith only [hQ, q₁, q₃, q₄, q₅, q₆, hCb])
  have b₅ : (C.M : ℝ) ^ 5 * C.R n * ε₁ ≤ m := by
    rw [hCM, hε₁, show M ^ 5 * (C.R n : ℝ) * (Cb * ρ₁) = M ^ 5 * Cb * ((C.R n : ℝ) * ρ₁) by ring]
    exact hle hRρ q₃.le (by linarith only [hQ, q₁, q₂, q₄, q₅, q₆, hCb])
  have b₇ : C₂ * (C.M : ℝ) ^ 7 * ε₁ ≤ m := by
    rw [hCM, hε₁, ← mul_assoc]
    exact hle hρ₁m q₄.le (by linarith only [hQ, q₁, q₂, q₃, q₅, q₆, hCb])
  have b₇' : (C.M : ℝ) ^ 7 * ε₁ ≤ m := by
    rw [hCM, hε₁, ← mul_assoc]
    exact hle hρ₁m q₅.le (by linarith only [hQ, q₁, q₂, q₃, q₄, q₆, hCb])
  have b₀ : ε₁ ≤ m := by
    rw [hε₁]
    exact hle hρ₁m hCb.le (by linarith only [hQ, q₁, q₂, q₃, q₄, q₅, q₆])
  have hmX : m ≤ cX := by linarith only [hm₁', hcX]
  have bs : labelDataSize C (S.op n) n δ ε₁ ≤ cX := by
    have t₁ : labelDataSize C (S.op n) n δ 0 ≤ cX / 2 := (hsizes S.hCL hCM' (S.op n) hPa n hn S.lt N₀ dp hdp hdep (fun i _ ↦ by rw [hδ'])).2
    have t₂ : labelDataSize C (S.op n) n δ ε₁ = (C.M : ℝ) ^ 7 * ε₁ + labelDataSize C (S.op n) n δ 0 := by rw [labelDataSize, labelDataSize]; ring
    rw [t₂]
    linarith only [t₁, b₇', hm₁']
  -- the number `t` of the move
  have hst : (1 + C₂ * (C.M : ℝ) ^ 7) * ε₁ = s₀ * ρ₁ := by rw [hCM, hε₁, hs₀]; ring
  have ht₀ : 0 ≤ Kc * (s₀ * ρ₁) := by positivity
  have htm : Kc * (s₀ * ρ₁) ≤ 1 / 8 := by
    rw [← mul_assoc]
    exact (hle hρ₁m q₆.le (by linarith only [hQ, q₁, q₂, q₃, q₄, q₅, hCb])).trans hm₃'
  have htς : Kc * (s₀ * ρ₁) ≤ ς := by
    have t₁ : max 1 (Kc * s₀ * K.Cρ) * ρ₀ ≤ ς := by rw [hs₀, hC₂, hM, hρ₀]; exact hς
    calc Kc * (s₀ * ρ₁) = Kc * s₀ * ρ₁ := (mul_assoc _ _ _).symm
      _ ≤ Kc * s₀ * (K.Cρ * ρ₀) := mul_le_mul_of_nonneg_left hratio q₆.le
      _ = Kc * s₀ * K.Cρ * ρ₀ := (mul_assoc _ _ _).symm
      _ ≤ max 1 (Kc * s₀ * K.Cρ) * ρ₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hρ₀p.le
      _ ≤ ς := t₁
  have hpowy : Kc ^ (S.op n).depth * (a.ε n + Kc * (s₀ * ρ₁)) ≤ cd := by
    have t₁ : T.A₀ * Kc ^ (dp + 1) * a.ĝ n * logInv (a.ĝ n) ^ T.p₀ ≤ cd / 2 := (hpow₁ S.hCL n hn N₀ dp hdp).2
    have t₂ : Kc * s₀ * T.Cα₁ * Kc ^ (dp + 1) * a.ĝ n * logInv (a.ĝ n) ^ T.q₁ ≤ cd / 2 := (hpow₂ S.hCL n hn N₀ dp hdp).2
    have t₃ : Kc ^ dp ≤ Kc ^ (dp + 1) := pow_le_pow_right₀ hKc (Nat.le_succ dp)
    have t₄ : Kc ^ dp * a.ε n ≤ cd / 2 := (mul_le_mul_of_nonneg_right t₃ hεn.le).trans (le_trans (le_of_eq (by rw [he₀]; ring)) t₁)
    have t₅ : Kc ^ dp * (Kc * (s₀ * ρ₁)) ≤ cd / 2 := by
      have t₆ : Kc * (s₀ * ρ₁) ≤ Kc * (s₀ * a.α₁ n) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ₁α hs₀₀.le) hKc₀.le
      exact (mul_le_mul t₃ t₆ ht₀ (pow_pos hKc₀ _).le).trans (le_trans (le_of_eq (by rw [he₂]; ring)) t₂)
    rw [hdep, mul_add]
    linarith only [t₄, t₅]
  -- the domains, the member, and the point
  have hgeo := (S.isPieceGeometry (hR n hn)).outerStageDomains (D := D) (hArg.stage D hD).1
  obtain ⟨-, -, hY₃, hY₄, -, -, -⟩ := hgeo
  have hsub {Y Y' : Finset (C.pi n S.t.1.label.ord_le).Idx} (h : (C.pi n S.t.1.label.ord_le).enlargeSites 1 ((C.pi n S.t.1.label.ord_le).unionSites Y) ⊆ (C.pi n S.t.1.label.ord_le).unionSites Y') : Y ⊆ Y' :=
    CubeGrid.unionSites_subset_unionSites.1 (((C.pi n S.t.1.label.ord_le).subset_enlargeSites 1 _).trans h)
  have hXY : X ⊆ Yp := (hArg.stage D hD).2 ▸ (hXD.trans (hsub hY₃)).trans (hsub hY₄)
  have hsm4 : 4 * (c * S.Φ.ρ.ρ₀ n) ≤ 1 / 4 := by
    have t₁ : 16 * c * ρ₀ ≤ m := hle hρ₀m q₁.le (by linarith only [hQ, q₂, q₃, q₄, q₅, q₆, hCb])
    rw [← hρ₀]
    linarith only [t₁, hm₃']
  have hmem : S.IsMember .strict Cb 𝒟 Yp fc (Pz (y * Complex.I)) (Fz (y * Complex.I)) := hArg.isMember hc.le hsm4 hy
  obtain ⟨V₁, hV₁e⟩ : ∃ V₁ : GField G (C.cellNum n), V₁ = fieldAverage C.toScales B.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base := ⟨_, rfl⟩
  obtain ⟨-, hcen, hmove⟩ := (hboxes n S 𝒟 Yp fc .strict (Pz (y * Complex.I)) (Fz (y * Complex.I)) hmem).2 X hX hXY
  rw [← hρ₁, ← hε₁, ← hV₁e] at hcen hmove
  have hP : S.IsComponentField hX (fc X) (Cb * S.Φ.ρ.ρ₁ n) (fieldAverage C.toScales B.hr n S.t.1.label.ord_le (S.A.centre.chainOf S.ξ.treated fc).base) := hArg.component D hD X hX hXD
  rw [← hρ₁, ← hε₁, ← hV₁e] at hP
  have huse : S.A.𝔫.UsesMinimiserConstants B.Kₘ B.hr B.hG K.eMc := by
    rw [S.h𝔫]
    exact S.hmin.usesMinimiserConstants B.hr B.hG
  have h𝔱 : S.A.𝔫.UsesMeanTransports := by
    rw [S.h𝔫]
    exact S.hmean
  have hset : S.A.𝔫.MinimiserSetting B.Kₘ B.hr B.hG K.eMc := { huse with
    isMinimalOrbit := B.hKₘ
    R₂_mul_M₁_le := by rw [S.hCL]; exact (Nat.le_mul_of_pos_left _ hL₀).trans (by rw [← mul_assoc]; exact hMc)
    eMc_le_eM₂ := S.heMc }
  have hF : (S.A.h𝒳 X hX).IsRealFields S.A.hL S.A.𝔫 ε₁ V₁ (fc X).old (fc X).box (S.A.centre.label X).coord := hP.isRealFields
  have hstar : (fc X).starForms S.t.1.label X = (S.A.centre.label X).coord.toForms := hP.starForms_eq
  have hdata : (S.A.centre.label X).data.toComplex = (S.A.h𝒳 X hX).lastStageDataAt (P := S.op n) S.A.hL S.A.𝔫 B.Kₘ B.Kd K.c₉ K.B₈ ε₁ (S.A.R X) V₁ V₁.toConfig (fc X).box (fc X).old.toComplex := hP.data_eq
  -- the bounds at the averages of the pair and of the base
  have hbounds {Vn : Config N (C.cellNum n)} (hVn : G.IsMoveOn (C.outerBonds n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (S.t.1.label.treatedBox (S.op n).toOperationParams X)) V₁.toConfig ε₁ Vn) :
      (S.A.h𝒳 X hX).ComponentDataBounds (P := S.op n) S.A.hL S.A.𝔫 B.Kₘ B.Kd K.c₉ K.B₈ ε₁ K.nb.ε (Kc * (s₀ * ρ₁)) K₁ (S.A.R X) V₁ (fc X).old.toComplex (fc X).box (S.A.centre.label X) Vn := by
    have H := HD S.A.hL hset h𝔱 (P := S.op n) (S.A.h𝒳 X hX) hPa (ε := ε₁) hε₁p (b₁₆.trans hmX) (b₅.trans hmX) (b₇.trans hmX) bs (R := S.A.R X) (V := V₁) (F := (fc X).old) (B' := (fc X).box) (Z := S.A.centre.label X) hF hdata hP.isBackgroundCentre.field_eq
      (by rw [← K.hKd]; exact hP.labelRadius.1) (by rw [← K.hKd]; exact hP.labelRadius.2) (y := a.ε n + Kc * (s₀ * ρ₁)) (fun k hk ↦ ((hthr' _ hk.le).1.trans hδ₁ε).trans (le_add_of_nonneg_right ht₀)) (by rw [hst]; exact le_add_of_nonneg_left hεn.le) hpowy (Vn := Vn) hVn
    rwa [hst] at H
  have ha₁v : (S.op n).aStar ≤ S.A.𝔫.cubeTest.a₁v := by
    have t₁ : S.A.𝔫.cubeTest.a₁v = B.Kₘ.a₁v := by rw [huse.cubeTest_eq]; rfl
    rw [hPa, t₁]
    exact haₛ₃
  -- the averages of the gauge field of the centre
  obtain ⟨Uc, hUc⟩ : ∃ Uc : Config N C.size, Uc = (S.A.centre.chainOf S.ξ.treated fc).base.toConfig := ⟨_, rfl⟩
  have hVc : ∀ b ∈ C.outerBonds n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (S.t.1.label.treatedBox (S.op n).toOperationParams X), C.complexAverages Uc n b.1 b.2 = V₁.toConfig b.1 b.2 := fun b hb ↦ by
    have hreg := restrict_mem_regularFields_of_subset (Finset.inter_subset_inter_left (s := (C.pi n S.t.1.label.ord_le).unionSites Yp) (Finset.union_subset_union_left S.t.1.label.linkSupport_subset_supportPlus)) hArg.regular
    rw [← hρ₁, ← hε₁] at hreg
    rw [hV₁e, hUc]
    exact (Hcv S.hCL S.A.h𝒳 S.A.hL (Y := Yp) (hG := B.hG) (t := ε₁) (U := (S.A.centre.chainOf S.ξ.treated fc).base) hε₁p.le (b₀.trans hm₄') hreg X hX hXY b (Finset.mem_sdiff.1 hb).1).symm
  have hmovec : G.IsMoveOn (C.outerBonds n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (S.t.1.label.treatedBox (S.op n).toOperationParams X)) V₁.toConfig ε₁ (C.complexAverages Uc n) := fun b hb ↦
    ⟨0, (G.lieCSubmodule B.hG).zero_mem, norm_zero.trans_le hε₁p.le, by rw [smul_zero, expU_zero, one_mul]; exact hVc b hb⟩
  have key {U : Config N C.size} (hU : G.IsMoveOn (C.outerBonds n S.t.1.label.ord_le ((C.pi n S.t.1.label.ord_le).unionSites X) (S.t.1.label.treatedBox (S.op n).toOperationParams X)) V₁.toConfig ε₁ (C.complexAverages U n)) :
      S.A.IsComponentBounded hX K.nb.Kd K.nb.ε ς ς (fun j ↦ K.Cς * a.ε j) U (fc X) := by
    rw [K.hKd]
    exact Label.TermPieceChain.isComponentBounded_of_dataBounds (A := S.A) hX (K := B.Kₘ) (Kd := B.Kd) (c₉ := K.c₉) (B₈ := K.B₈) (ε := ε₁) (e := K.nb.ε) (t := Kc * (s₀ * ρ₁)) (ς := ς) (K₁ := K₁) (δ₁ := δ₁) (V := V₁) (U := U) S.hsize.2 hcen hF hstar hP.labelData_eq hdata
      (hbounds hU) (hbounds (GaugeGroup.IsMoveOn.self B.hG hε₁p.le)) ht₀ htm htς ha₁v hδ₁₀.le ((hδ₁ε.trans hεnm).trans hm₃') (fun j hj ↦ (hthr' j hj).1) (fun j hj ↦ (hthr' j hj).2.trans (le_mul_of_one_le_left (hpos j (hj.trans hn)).2.2.1.le hCς)) hK₁δ
  refine ⟨key (hmove.mono Finset.sdiff_subset le_rfl), by rw [← hUc]; exact key hmovec, ?_⟩
  have hform : (S.A.h𝒳 X hX).lastStageDataAt (P := S.op n) S.A.hL S.A.𝔫 B.Kₘ B.Kd K.c₉ K.B₈ ε₁ (S.A.R X) V₁ V₁.toConfig (fc X).box (fc X).old.toComplex =
      (S.A.h𝒳 X hX).lastStageData S.A.hL S.A.𝔫 V₁.toConfig (S.t.1.label.boxPairReferenceAt (S.op n) X S.A.𝔫 (S.A.R X) S.A.size (S.A.centre.box X) V₁.toConfig) (fc X).box (fc X).old.toComplex := by
    rw [Label.IsSmallOld.lastStageDataAt, ← hcen, ← S.hsize.2]
  rw [← hUc, hdata, hform]
  exact (S.A.h𝒳 X hX).lastStageData_congr S.A.hL S.A.𝔫 hVc (fun i hi b hb ↦ Label.IsSmallOld.boxPairReferenceAt_apply_congr (P := S.op n) (S.A.h𝒳 X hX) S.A.hL hVc (hi := hi) (.inr hb)) (fun _ _ _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)

end CoreLean.WilsonLoop
