module

public import CoreLean.WilsonLoop.Core.BoxSlice
public import CoreLean.WilsonLoop.Core.BoxTestContinuity
public import CoreLean.WilsonLoop.Core.BoxWeightSupportBounds
public import CoreLean.WilsonLoop.Core.MinimiserSmallness
public import CoreLean.WilsonLoop.Core.ThirdLinkAtTerm

/-!
# Continuity of the density of the box

Core `def:box-weight`, `lem:box-slice` and `prop:box-denominator`.

* The background is continuous where it exists by the closed graph of the critical
  extensions on the tree. The change to the tree gauge is continuous by forest induction.
* On the closure of the nonzero set of the weight, the bounds of `eq:relic-data-room`
  keep the logarithms and minimiser in their domains. Elsewhere the weight vanishes locally.
* The normaliser is continuous by dominated convergence and positive because the weight
  is positive at the background, in the support of the measure on the slice.
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}

/-- The gauge transformation setting a forest to one is continuous in the field
(Core `lem:box-slice`). Each parent step multiplies by a bond or its inverse. -/
theorem RootedForest.continuous_transform {A : Set (Site n)} {T : Set (Fin 4 × Site n)}
    (F : RootedForest A T) {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] :
    Continuous fun V : Fin 4 → Site n → K ↦ F.transform V := by
  refine GaugeTransform.continuous_ofFun.comp (continuous_pi fun x ↦ ?_)
  change Continuous fun V : Fin 4 → Site n → K ↦ F.transform V x
  induction x using F.induction with
  | notMem x hx =>
    simp_rw [F.transform_apply_of_notMem _ hx]
    exact continuous_const
  | parent x hx ih =>
    simp_rw [F.transform_apply_of_mem _ hx]
    unfold EdgeForest.step
    split_ifs <;> simp only [Equiv.mulRight_symm_apply, Equiv.coe_mulRight] <;> fun_prop

/-- The bond logarithm is continuous inside its disc of convergence (Core `lem:logarithm`,
`eq:box-weight`). -/
theorem continuousAt_bondLog {m : ℕ} {V W : GField G m} {b : Fin 4 × Site m}
    (h : bondDeviation V W b < 1) :
    ContinuousAt (fun p : GField G m × GField G m ↦ bondLog p.1 p.2 b) (V, W) := by
  have hc : Continuous fun p : GField G m × GField G m ↦
      (((p.1 b.1 b.2 * (p.2 b.1 b.2)⁻¹ : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) := by fun_prop
  rw [bondDeviation_eq_ofReal, ENNReal.ofReal_lt_one] at h
  exact (((analyticOnNhd_LogM _ h).continuousAt).comp_of_eq
    (hc.continuousAt (x := (V, W))) rfl).const_smul (-Complex.I)

variable [CompactSpace G.carrier]

/-- **The box background is continuous on its domain** (Core `def:box-background`(iii)),
when the critical small fields form a closed set. The tree singles out a unique extension
from a closed relation with compact range. -/
theorem CubeTestParams.continuousOn_boxBackground {P : CubeTestParams C G}
    {𝔱 : TransportRule G C.toScales} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)}
    {s : ℝ} (r : LatticeSymm (C.cellNum n)) (hc : IsClosed (P.criticalSmallSet 𝔱 n hn Z Λ s)) :
    ContinuousOn (P.boxBackground 𝔱 n hn Z Λ s r)
      {V | P.HasBoxBackground 𝔱 n hn Z Λ s r V} :=
  continuousOn_of_unique_mem_isClosed (P.isClosed_boxCriticalGraph 𝔱 n hn Z Λ s r hc)
    (fun _ h ↦ boxBackground_spec h) fun _ h _ hw ↦ (boxBackground_eq_of_mem h hw).symm

namespace Label

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s e : ℝ} {V : GField G (C.cellNum n)}
  [NeZero N]

open CubeTestParams

/-- **The weight is continuous where the background exists locally with small plaquettes**
(Core `def:box-weight`(i)). Even at a limit of nonzero weights the bond deviations are
strictly below one and the plaquettes are strictly below `a^v_1`. -/
theorem IsSmallOld.continuousAt_boxWeight (hX : ℓ.IsSmallOld P.toOperationParams X)
    {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (hκ : 0 < 𝔫.κs) (hε : 0 < (𝔫.ε n).toReal)
    (hd : (1 + 𝔫.κs) * (P.M₀ * (𝔫.ε n).toReal) < 1)
    (ha : e + 4 * ((1 + 𝔫.κs) * (P.M₀ * (𝔫.ε n).toReal)) < 𝔫.cubeTest.a₁v)
    (hc : IsClosed (𝔫.cubeTest.criticalSmallSet 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s))
    (hb : ∀ᶠ U in 𝓝 V, 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s
      (LatticeSymm.ofSignedPerm R) U ∧ C.PlaqSmallOn n ℓ.ord_le
        ((C.pi n ℓ.ord_le).unionSites X) e (ℓ.boxBackgroundAt P X 𝔫 R s U)) :
    ContinuousAt (ℓ.boxWeight P X 𝔫 R s) V := by
  by_cases hz : ∀ᶠ U in 𝓝 V, ℓ.boxWeight P X 𝔫 R s U = 0
  · exact continuousAt_const.congr (EventuallyEq.symm hz)
  have hf : ∃ᶠ U in 𝓝 V, ℓ.boxWeight P X 𝔫 R s U ≠ 0 := not_eventually.mp hz
  have hs := hf.mono fun _ hu ↦ isBoxWeightSupport_iff.2 hu
  have hbg : ContinuousAt (ℓ.boxBackgroundAt P X 𝔫 R s) V :=
    (continuousOn_boxBackground _ hc).continuousAt (hb.mono fun _ h ↦ h.1)
  have hm := mul_pos P.M₀_pos hε
  have hdc (b : Fin 4 × Site (C.cellNum n)) :
      ContinuousAt (fun U ↦ bondDeviation U (ℓ.boxBackgroundAt P X 𝔫 R s U) b) V := by
    have h := (continuous_bondDeviation (G := G) b).continuousAt.comp (continuousAt_id.prodMk hbg)
    exact h
  have hdev (b : Fin 4 × Site (C.cellNum n)) :
      bondDeviation V (ℓ.boxBackgroundAt P X 𝔫 R s V) b < 1 := by
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_one.mpr hd)
    refine le_of_tendsto_of_frequently (hdc b).tendsto ?_
    exact hs.mono fun _ hu ↦ (bondDeviation_le_ofReal_iff_norm_sub_le
      (by positivity)).2 (hu.norm_sub_le hκ hm b.1 b.2)
  have hZ := (C.pi n ℓ.ord_le).isUnion_unionSites X
  have hp : C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (e + 4 * ((1 + 𝔫.κs) * (P.M₀ * (𝔫.ε n).toReal))) V :=
    (C.isClosed_setOf_plaqSmallOn _ _ _ _).mem_of_frequently_of_tendsto
      ((hs.and_eventually hb).mono fun _ hu ↦ hu.1.plaqSmallOn hκ hm hu.2.2) tendsto_id
  have hu : ∀ᶠ U in 𝓝 V, 𝔫.cubeTest.IsFreeDefined 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) U :=
    (hp.eventually_nhds ha).mono fun _ h ↦ hX.isFreeDataRegion.isFreeDefined_of_plaqSmallOn
      (hS.minimiserHyp_freeSeq ℓ.ord_le hZ).toMinimiserUniquenessHyp h le_rfl
  have hcut : ContinuousAt (ℓ.boxWeightCutoff P X 𝔫 R s) V := by
    refine tendsto_finsetProd _ fun b _ ↦ (continuous_softChiReal _).continuousAt.comp ?_
    exact ((continuousAt_bondLog (hdev b)).comp_of_eq
      (continuousAt_id.prodMk hbg) rfl).norm.div_const _
  have hdef : ∀ᶠ U in 𝓝 V, ℓ.IsBoxWeightDefined P X 𝔫 R s U := by
    filter_upwards [hb, hu, (eventually_all_finset (ℓ.treatedBoxBonds P X)).2 fun b _ ↦
      (hdc b).eventually (gt_mem_nhds (hdev b))]
      with U hU hU' hdev'
    exact ⟨hU.1, hdev', hU'⟩
  have hA : ContinuousAt (ℓ.boxWeightAction X 𝔫) V :=
    (continuousOn_boxWeightAction (hS.isFreeMinimiserContinuous 𝔫.𝔱 ℓ.ord_le hZ)).continuousAt hu
  have hcut' : ContinuousAt (ℓ.boxWeightCutoffOn P X 𝔫 R s) V :=
    hcut.congr (hdef.mono fun _ h ↦ (boxWeightCutoffOn_of_isBoxWeightDefined h).symm)
  exact hcut'.mul (Real.continuous_exp.continuousAt.comp (hA.neg.div_const _))

section Slice

variable (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
  (hw : ∀ W ∈ GField.extensions (ℓ.treatedBoxBonds P X) V,
    ContinuousAt (ℓ.boxWeight P X 𝔫 R s) W)

include H hw

/-- **The denominator is continuous** (Core `def:box-weight`(ii)) if the weight is continuous
at every extension of the given field. The integration measure is fixed and the weights
are bounded by one. -/
theorem continuousAt_toReal_boxNormaliser :
    ContinuousAt (fun U ↦ (ℓ.boxNormaliser P X 𝔫 R s U).toReal) V := by
  simp_rw [toReal_boxNormaliser H]
  refine continuousAt_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (.of_forall fun U ↦ (measurable_boxWeight_glue_left H U).aestronglyMeasurable)
    (.of_forall fun U ↦ .of_forall fun v ↦ ?_) (integrable_const _) (.of_forall fun v ↦ ?_)
  · rw [Real.norm_of_nonneg (boxWeight_mem_Icc _).1]
    exact (boxWeight_mem_Icc _).2
  · exact (hw _ (GField.glue_mem_extensions _ v V)).comp_of_eq
      (((GField.continuous_glue _).comp
        ((continuous_const (y := v)).prodMk continuous_id)).continuousAt) rfl

/-- **Positivity of the denominator by continuity on the slice** (Core `prop:box-denominator`,
`lem:box-slice`). Pull the weight back to product Haar measure by the tree gauge. The
background is already on the slice, and the weight there is nonzero. -/
theorem IsSmallOld.toReal_boxNormaliser_pos (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hκ : 0 < 𝔫.κs) (hb : ℓ.IsBoxDefinedAt P X 𝔫 R s V) :
    0 < (ℓ.boxNormaliser P X 𝔫 R s V).toReal := by
  let B := ℓ.treatedBoxBonds P X
  let F := hX.boxGaugeForest R
  let W := ℓ.boxBackgroundAt P X 𝔫 R s V
  have hB : GField.ContainsBondsAt B (ℓ.treatedBoxPoints P X : Set _) :=
    containsBondsAt_treatedBoxBonds
  have he : GField.glue B (GField.restrict B W) V = W :=
    GField.glue_restrict_of_mem_extensions boxBackground_mem_extensions
  have hg : Continuous (fun v : B → G.carrier ↦ F.transform (GField.glue B v V) • v) :=
    (F.continuous_transform.comp (GField.continuous_glue_left B V)).smul continuous_id
  have hc : Continuous (fun v : B → G.carrier ↦ ℓ.boxWeight P X 𝔫 R s (GField.glue B v V)) :=
    continuous_iff_continuousAt.2 fun v ↦ (hw _ (GField.glue_mem_extensions B v V)).comp_of_eq
      (GField.continuous_glue_left B V).continuousAt rfl
  have hm : (Measure.pi fun _ : B ↦ haar G).map (fun v ↦ F.transform (GField.glue B v V) • v) =
      ℓ.boxHaar P X G R := F.map_transform_smul_pi_haar hB V
  rw [toReal_boxNormaliser H, ← hm,
    integral_map hg.measurable.aemeasurable hc.aestronglyMeasurable]
  refine integral_pos_of_integrable_nonneg_ne_zero (x := GField.restrict B W)
    (hc.comp hg)
    ((hc.comp hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ ↦ (boxWeight_mem_Icc _).1) ?_
  have hW : F.transform W = 1 := F.transform_eq_one (boxBackground_spec hb.1).2
  simp only [he, hW, one_smul]
  exact boxWeight_boxBackgroundAt_ne_zero hκ hb

/-- **Continuity of the normalised density** (Core `lem:box-slice`, `eq:box-density`) from
continuity of the weight at all extensions. The numerator is evaluated in the tree gauge. -/
theorem IsSmallOld.continuousAt_boxDensity (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hκ : 0 < 𝔫.κs) (hb : ℓ.IsBoxDefinedAt P X 𝔫 R s V) :
    ContinuousAt (ℓ.boxDensity P X 𝔫 R s) V := by
  have hg : Continuous (ℓ.boxGauge P X R : GField G (C.cellNum n) → _) := by
    rw [funext (boxGauge_eq_transform (hX.boxGaugeForest R) (G := G))]
    exact (hX.boxGaugeForest R).continuous_transform
  have he := GField.smul_mem_extensions_of_mem_trivialOff
    (boxGauge_mem_trivialOff (ℓ := ℓ) (P := P) (X := X) (R := R) V)
    containsBondsAt_treatedBoxBonds (GField.self_mem_extensions _ V)
  exact ((hw _ he).comp_of_eq (hg.smul continuous_id).continuousAt rfl).div
    (continuousAt_toReal_boxNormaliser H hw) (hX.toReal_boxNormaliser_pos H hw hκ hb).ne'

end Slice

/-- **Continuity of the density from the local conclusion of `prop:box-background`(i)**
(Core `eq:box-density`, `eq:relic-data-room`). The same background serves at every extension
of the outer field, including the change to the tree gauge in the numerator. -/
theorem IsSmallOld.continuousAt_boxDensity_of_boxBackgroundProperty
    (hX : ℓ.IsSmallOld P.toOperationParams X)
    {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (R : SignedPerm (Fin 4)) (hκ : 0 < 𝔫.κs) (hε : 0 < (𝔫.ε n).toReal)
    (he : 0 ≤ e) (ha : e + 4 * ((1 + 𝔫.κs) * (P.M₀ * (𝔫.ε n).toReal)) < 𝔫.cubeTest.a₁v)
    (hc : IsClosed (𝔫.cubeTest.criticalSmallSet 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s))
    {εb α : ℝ} (hb : ∀ᶠ U in 𝓝 V, 𝔫.cubeTest.BoxBackgroundProperty 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X) s U e εb α) :
    ContinuousAt (ℓ.boxDensity P X 𝔫 R s) V := by
  have hZ := (C.pi n ℓ.ord_le).isUnion_unionSites X
  have hd : (1 + 𝔫.κs) * (P.M₀ * (𝔫.ε n).toReal) < 1 := by
    have h₁ : 𝔫.cubeTest.a₁v < 1 := by
      rw [hS.cubeTest_eq]
      exact (K.a₁v_le_r.trans_lt hr.lt_one)
    linarith
  refine hX.continuousAt_boxDensity
    (.of_isClosed (hS.isFreeMinimiserContinuous 𝔫.𝔱 ℓ.ord_le hZ) hc) ?_ hκ ?_
  · intro W hW
    refine hX.continuousAt_boxWeight hS hκ hε hd ha hc ?_
    let B := ℓ.treatedBoxBonds P X
    have hg := GField.tendsto_glue_restrict_of_mem_extensions (GField.mem_extensions_comm.mp hW)
    filter_upwards [hg.eventually hb] with U hU
    have hext := GField.mem_extensions_comm.mp
      (GField.glue_mem_extensions B (GField.restrict B V) U)
    have hbg := hU.hasBoxBackground_of_isFreeDataRegion hX.isFreeDataRegion
      (LatticeSymm.ofSignedPerm R)
    refine ⟨(hasBoxBackground_iff_of_mem_extensions hext).2 hbg, ?_⟩
    rw [boxBackgroundAt_def, boxBackground_eq_of_mem_extensions hbg hext]
    exact hU.plaqSmallOn R.perm fun μ ↦ decide (R.sign μ = 1)
  · have h := hb.self_of_nhds
    have hm := P.M₀_pos
    exact ⟨h.hasBoxBackground_of_isFreeDataRegion hX.isFreeDataRegion _,
      hX.isFreeDataRegion.isFreeDefined_of_plaqSmallOn
        (hS.minimiserHyp_freeSeq ℓ.ord_le hZ).toMinimiserUniquenessHyp
        (h.plaqSmallOn R.perm fun μ ↦ decide (R.sign μ = 1))
        ((le_add_of_nonneg_right (by positivity)).trans ha.le)⟩

end Label

end CoreLean.WilsonLoop
