module

public import CoreLean.WilsonLoop.Core.BackgroundFieldContinuity
public import CoreLean.WilsonLoop.Core.MeanTransportTests
public import CoreLean.WilsonLoop.Core.StepCoordinateSetting
public import CoreLean.WilsonLoop.Core.StepField

@[expose] public section

/-!
# The case of a step of `thm:fluctuation-coordinates`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:fluctuation-coordinates`, the case of a
step) applies the coordinates of the fluctuation to a step of the order `n`: the sets
`𝖼' = 𝖼(Ω_{n+1})`, `𝖻' = 𝖻(Ω_{n+1})`, the data on the layer `Γ_n` as the fixed field, the set `𝒲`
of the fields `W` on `𝖼(Ω_{n+1})` for which the data with `W` on the layer `n + 1` are regular, and
the reference field `V^{ref}_W = V^{(n)}_W = M^n(U_{n+1})` (`eq:evaluation-field`).  Its proof:

* `𝖻(Ω_{n+1})`, `𝖼(Ω_{n+1})`, the data on `Γ_n` and `V^{(n)}_W` form a setting of the
  coordinates, by `prop:unit-linearising`(iv);
* `W ↦ V^{(n)}_W` is continuous, by `thm:background-field`(iii);
* `M(V^{(n)}_W)(c) = M^{n+1}(U_{n+1})(c) = W(c)`, since `c` is a bond of the layer `Γ_{n+1}` and
  `U_{n+1}` has the data `W` there.

This file proves the case of a step (`HistoryTests.exists_isStepReferenceFamily`) from these
three facts: `DomainSeq.exists_isCoordinateSetting_fieldAverage`
(`Core/StepCoordinateSetting.lean`), the named theorem with a `sorry`
`MinimiserConstants.IsMinimalOrbit.exists_continuousOn_axialMinimiser`
(`Core/BackgroundFieldContinuity.lean`), and the averages of the new data.  The reference field
`stepReference` is `V^{(n)}_W` on `𝖻(Ω_{n+1})` completed by `V^{out}_n`, and the family is built
by `IsReferenceFamily.glue_restrict` from `V^{(n)}_W`.

## Main statements

* `Label.bondCells_subset_support`: a support of the sequence of a step contains the blocks of the
  bonds meeting `Ω_{n+1}`.
* `HistoryTests.stepEvaluationFieldAt_cast_apply_of_mem_fixedBonds`: `V^{(n)}_W = V^{out}_n` on
  `𝖿'`.
* `HistoryTests.coarseAverage_stepEvaluationFieldAt`: `M(V^{(n)}_W) = W` on `𝖼(Ω_{n+1})`.
* `HistoryTests.continuousOn_restrict_stepEvaluationFieldAt`: `W ↦ V^{(n)}_W` on `𝖻(Ω_{n+1})` is
  continuous on `𝒲`, where the minimiser is continuous in the data.
* `HistoryTests.exists_isStepReferenceFamily`: the case of a step of
  `thm:fluctuation-coordinates`.

## Implementation notes

* **The numbers.**  The Core asks the data to be regular with a constant `ε₁` for which
  `thm:background-field` holds and `4 B_3 ε₁ ≤ a^v_1` (`def:step-setting`(iii)), and reduces
  `a^v_1` so that `2 B_3 a^v_1 ≤ α_ul` (`prop:unit-linearising`(iv)).  Here these conditions are
  one number `c > 0`, depending on the numbers `K` of `thm:minimiser` and on `G` only: the case
  of a step holds for `ε' = 2 L² (1 + κ_s) ε̂ ≤ c`, as the filters of `StepPoint` state the
  conditions of a step.
* **The rule.**  The setting of the coordinates and the averages hold for the minimiser in the
  axial gauge of every rule; the continuity is stated for the mean transports `𝔱 = m`
  (`HistoryTests.UsesMeanTransports`), which the Core uses throughout the section of the step.

## References

* Core, `thm:fluctuation-coordinates` (the case of a step), `def:step-setting`,
  `prop:unit-linearising`(iv), `thm:background-field`(iii), `thm:minimiser`(i).
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The supports of a step -/

namespace Label

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  (ℓ : Label C n) {hk : n < C.k}
  (hLR : 27 < 8 * C.L * C.R (n + 1)) (Ω : ℓ.newRegions hk) {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {heM₁ : K.eM₁ ≤ C.mT + C.k}

/-- **A support of the sequence of a step contains the blocks of the bonds meeting `Ω_{n+1}`**
(Core, the remark after `def:support`): of the bonds of `T^{(i)}`, `i ≤ n + 1`, for a sequence
which fits the numbers of `thm:minimiser` (`DomainSeq.Support.bondCells_subset_sites`). -/
theorem bondCells_subset_support (W : (ℓ.stepSeq hLR Ω).Support K.eM₁ heM₁ K.R₂)
    (hK : K.Fits (ℓ.stepSeq hLR Ω)) {i : ℕ} (hi : i ≤ C.k) (hin : i ≤ n + 1)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ C.bondsMeeting i hi ((ℓ.stepSeq hLR Ω).Ω (n + 1))) :
    C.bondCells hi b ⊆ W.sites :=
  W.bondCells_subset_sites hK.two_mul_L_le hK.two_le_R₂_mul hi (by omega) hin hb

end Label

/-! ### The case of a step -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {H : HistoryTests C G}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)}
  {Ω : ℓ.newRegions hk} {V : Data G C.toScales}

variable (H ℓ hLR Ω V) in
/-- **The data `stepNewData` depend continuously on `W`** (Core, `thm:step-identity`, the data of
`lem:old-tests`(ii) with `W` in the place of `V_{n+1}` on `𝖼(Ω_{n+1})`; read by
`thm:background-field`(iii) in the case of a step of `thm:fluctuation-coordinates`). -/
theorem continuous_stepNewData (Vo : GField G (C.cellNum n)) :
    Continuous fun w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier ↦
      H.stepNewData ℓ hLR Ω V w Vo :=
  (Data.continuous_withStep V n).comp (continuous_const.prodMk (GField.continuous_glue_left _ _))

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {heM₁ : K.eM₁ ≤ C.mT + C.k}
  {W : (ℓ.stepSeq hLR Ω).Support K.eM₁ heM₁ K.R₂} {ε : ℝ}
  {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier} {Vo : GField G (C.cellNum n)}

/-- **`V^{(n)}_W` is the fixed field `V^{out}_n` on `𝖿'`** (Core, the proof of
`thm:fluctuation-coordinates`, the case of a step), for `W ∈ 𝒲` and `ε' ≤ a^v_1` in the setting
of `thm:minimiser` (`DomainSeq.fieldAverage_cast_apply_of_mem_fixedBonds`). -/
theorem stepEvaluationFieldAt_cast_apply_of_mem_fixedBonds (hS : H.MinimiserSetting K hr hG eMc)
    (hε : H.newDataConstant ε ≤ H.cubeTest.a₁v) (hw : w ∈ H.stepRegularSet ℓ hLR Ω W.sites V ε Vo)
    {b : Fin 4 × Site (C.L * C.cellNum (n + 1))}
    (hb : b ∈ (ℓ.stepCoordinateSets hLR Ω).fixedBonds) :
    (H.stepEvaluationFieldAt ℓ hLR Ω W.sites V w Vo).cast
        (C.L_mul_cellNum_succ (by omega)).symm b.1 b.2 =
      Vo.cast (C.L_mul_cellNum_succ (by omega)).symm b.1 b.2 := by
  have hK := hS.fits hS.eMc_le_eM (by norm_num) (ℓ.stepSeq hLR Ω)
  have h := (ℓ.stepSeq hLR Ω).fieldAverage_cast_apply_of_mem_fixedBonds hk hK.two_mul_L_le
    (hS.axialMinimiser_mem _ W H.𝔱 hε hw).2
    (fun c hc ↦ ℓ.bondCells_subset_support hLR Ω W hK hk le_rfl hc) hb
  rwa [stepNewData, Data.withStep_self] at h

/-- **The averages of `V^{(n)}_W` on `𝖼(Ω_{n+1})` are `W`** (Core, the proof of
`thm:fluctuation-coordinates`, the case of a step: `M(V^{(n)}_W)(c) = M^{n+1}(U_{n+1})(c) = W(c)`),
for `W ∈ 𝒲` and `ε' ≤ a^v_1` in the setting of `thm:minimiser`: `c` is a bond of the layer
`Γ_{n+1}`, where `U_{n+1}` has the data `W`
(`DomainSeq.fieldAverage_succ_apply_of_mem_fieldsWithData`, `Label.stepSeq_Ω_add_two`). -/
theorem coarseAverage_stepEvaluationFieldAt (hS : H.MinimiserSetting K hr hG eMc)
    (hε : H.newDataConstant ε ≤ H.cubeTest.a₁v)
    (hw : w ∈ H.stepRegularSet ℓ hLR Ω W.sites V ε Vo) :
    coarseAverage H.cubeTest.hr (ℓ.stepCoordinateSets hLR Ω)
      ((H.stepEvaluationFieldAt ℓ hLR Ω W.sites V w Vo).cast
        (C.L_mul_cellNum_succ (by omega)).symm) = w := by
  funext c
  have h := (ℓ.stepSeq hLR Ω).fieldAverage_succ_apply_of_mem_fieldsWithData hk
    (hS.axialMinimiser_mem _ W H.𝔱 hε hw).2 (Label.stepSeq_Ω_add_two Ω) c.2
    (ℓ.bondCells_subset_support hLR Ω W (hS.fits hS.eMc_le_eM (by norm_num) (ℓ.stepSeq hLR Ω)) hk le_rfl c.2)
  rw [fieldAverage_succ, stepNewData, Data.withStep_succ, stepNewField,
    GField.glue_of_mem c.2] at h
  exact h

/-- **`W ↦ V^{(n)}_W` on `𝖻(Ω_{n+1})` is continuous on `𝒲`** (Core, the proof of
`thm:fluctuation-coordinates`, the case of a step, from `thm:background-field`(iii)), for
`ε' ≤ a^v_1` in the setting of `thm:minimiser`, if the minimiser is continuous on the data regular
with the constant `ε'` (`MinimiserConstants.exists_continuousOn_axialMinimiser`).
At a bond of `𝖻(Ω_{n+1})`, `M^n(U_{n+1})` reads `U_{n+1}` on the blocks of order `n` of the bond,
which lie in `W ∩ Ω_{n-1}`, where `U_{n+1} ∈ 𝔘(B_3 ε')` has the plaquettes of the domain of the
averages (`mem_fineAvgDomainOn_of_plaqDev_le_of_cells`, for `B_3 ε' < a^v_0 ≤ c₂`), on which the
average is continuous (`continuousOn_evaluationField_apply`). -/
theorem continuousOn_restrict_stepEvaluationFieldAt (hS : H.MinimiserSetting K hr hG eMc)
    (hε : H.newDataConstant ε ≤ H.cubeTest.a₁v)
    (hcont : ContinuousOn (axialMinimiser H.cubeTest.hr (ℓ.stepSeq hLR Ω) W.sites H.cubeTest.hG
      H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v)
      {V' | IsRegularData H.cubeTest.hr (ℓ.stepSeq hLR Ω) W.sites V' (H.newDataConstant ε)}) :
    ContinuousOn (fun w ↦ GField.restrict (ℓ.stepCoordinateSets hLR Ω).fine
        ((H.stepEvaluationFieldAt ℓ hLR Ω W.sites V w Vo).cast
          (C.L_mul_cellNum_succ (by omega)).symm))
      (H.stepRegularSet ℓ hLR Ω W.sites V ε Vo) := by
  have hK := hS.fits hS.eMc_le_eM (by norm_num) (ℓ.stepSeq hLR Ω)
  have hα : 0 ≤ K.B₃ * max (H.newDataConstant ε) 0 := mul_nonneg K.B₃_nonneg (le_max_right _ _)
  have hB₃ : K.B₃ * max (H.newDataConstant ε) 0 ≤ regAvgSmallConst G H.cubeTest.r C.L := by
    refine (K.B₃_mul_lt_a₀v (max_le (hS.a₁v_eq ▸ hε) K.a₁v_pos.le)).le.trans ?_
    rw [← hS.a₀v_eq]
    exact (hS.minimiserHyp hS.eMc_le_eM _ W).a₀v_le
  refine continuousOn_pi.2 fun b ↦ ?_
  -- the bond of `𝖻(Ω_{n+1})` as a bond of `T^{(n)}`, whose blocks lie in `W ∩ Ω_{n-1}`
  have hb : (b.1.1, b.1.2.cast (C.L_mul_cellNum_succ (by omega))) ∈
      C.bondsMeeting n (by omega) ((ℓ.stepSeq hLR Ω).Ω (n + 1)) :=
    (DomainSeq.mem_fine_stepCoordinateSets_iff _ hk).1 b.2
  have hXW := ℓ.bondCells_subset_support hLR Ω W hK (by omega) (by omega) hb
  have hXΩ : C.bondCells (by omega) (b.1.1, b.1.2.cast (C.L_mul_cellNum_succ (by omega))) ⊆
      (ℓ.stepSeq hLR Ω).Ω (n - 1) :=
    (ℓ.stepSeq hLR Ω).bondCells_subset_Ω_pred_of_mem_bondsMeeting hK.two_mul_L_le _
      (Scales.bondsMeeting_mono ((ℓ.stepSeq hLR Ω).Ω_anti n.le_succ) hb)
  refine ((continuousOn_evaluationField_apply hk hcont
    (b.1.1, b.1.2.cast (C.L_mul_cellNum_succ (by omega))) fun V' hV' ↦ ?_).comp
    (H.continuous_stepNewData ℓ hLR Ω V Vo).continuousOn fun _ hw ↦ hw).congr fun w _ ↦ ?_
  · exact mem_fineAvgDomainOn_of_plaqDev_le_of_cells C.toScales H.cubeTest.hr _
      (C.isUnion_bondCells _ _) hα hB₃ fun x ν ρ hx ↦
        plaqDev_extend_le_of_mem_regularFields _ H.cubeTest.hG hα
          (hS.axialMinimiser_mem _ W H.𝔱 hε hV').1 _ (by omega)
          (Finset.subset_inter (hx.trans hXW) (hx.trans hXΩ))
  · simp only [GField.restrict_apply, GField.cast_apply_eq]
    rfl

/-- **The case of a step of `thm:fluctuation-coordinates`** (Core, the last paragraph of the
theorem and its proof): for numbers `K` of `thm:minimiser` with `M₁`, `R₂` large there is a number `c > 0`, depending on
`K` (and so on `L` and `G`) only, such that in the setting of `thm:minimiser`
(`MinimiserSetting`) with the mean transports (`UsesMeanTransports`), for every step of the order
`n` to a region `Ω_{n+1}`, every support `W` of the new sequence, the data `V` of the label, every
`ε̂` with `ε' = 2 L² (1 + κ_s) ε̂ ≤ c` and every field `V^{out}_n`, the family of the reference
fields `V^{ref}_W` (`stepReference`) on the set `𝒲` is a reference family
(`IsStepReferenceFamily`).  It is `V^{(n)}_W` on `𝖻(Ω_{n+1})` completed by `V^{out}_n`
(`IsReferenceFamily.glue_restrict`): `𝒲` is a Borel set (`measurableSet_stepRegularSet`),
`V^{(n)}_W` on `𝖻(Ω_{n+1})` depends continuously on `W`
(`continuousOn_restrict_stepEvaluationFieldAt`), forms a setting of the coordinates with
`V^{out}_n` as the fixed field (`prop:unit-linearising`(iv),
`DomainSeq.exists_isCoordinateSetting_fieldAverage`), and has the averages `W` on `𝖼(Ω_{n+1})`
(`coarseAverage_stepEvaluationFieldAt`).

The number `c` stands for the Core's conditions on `ε₁ = ε'`: `thm:background-field` holds for
`ε₁` and `4 B_3 ε₁ ≤ a^v_1` (`def:step-setting`(iii)), with `2 B_3 a^v_1 ≤ α_ul`
(`prop:unit-linearising`(iv)).  A Borel subset of `𝒲` carries a reference family as well
(`IsReferenceFamily.mono`). -/
theorem exists_isStepReferenceFamily [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, ∃ c > (0 : ℝ), e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∀ {eMc : ℕ} {C : CubeSystem} (H : HistoryTests C G),
      H.MinimiserSetting K hr hG eMc → H.UsesMeanTransports →
      ∀ {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (hLR : 27 < 8 * C.L * C.R (n + 1))
        (Ω : ℓ.newRegions hk) {heM₁ : K.eM₁ ≤ C.mT + C.k}
        (W : (ℓ.stepSeq hLR Ω).Support K.eM₁ heM₁ K.R₂) (V : Data G C.toScales) {ε : ℝ}
        (Vo : GField G (C.cellNum n)), H.newDataConstant ε ≤ c →
        H.IsStepReferenceFamily ℓ hLR Ω W.sites V ε Vo := by
  obtain ⟨e₀, R₀, hcont⟩ := MinimiserConstants.exists_continuousOn_axialMinimiser hr hG L
  refine ⟨e₀, R₀, fun K ↦ ?_⟩
  by_cases hK : K.IsMinimalOrbit hr hG ∧ e₀ ≤ K.eM₁ ∧ R₀ ≤ K.R₂
  swap
  · exact ⟨1, one_pos, fun he hR _ _ H hS ↦ absurd ⟨hS.isMinimalOrbit, he, hR⟩ hK⟩
  obtain ⟨c₀, hc₀, hcont⟩ := hcont K hK.1 hK.2.1 hK.2.2
  obtain ⟨β, hβ, hset⟩ := DomainSeq.exists_isCoordinateSetting_fieldAverage G r L
  refine ⟨min (min K.a₁v (β / K.B₃)) c₀,
    lt_min (lt_min K.a₁v_pos (div_pos hβ K.B₃_pos)) hc₀,
    fun _ _ {eMc C} H hS hm n ℓ hk hLR Ω heM₁ W V ε Vo hε ↦ ?_⟩
  have hK' := hS.fits hS.eMc_le_eM (by norm_num) (ℓ.stepSeq hLR Ω)
  have hε₁ : H.newDataConstant ε ≤ H.cubeTest.a₁v :=
    hS.a₁v_eq ▸ hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hB₃ : K.B₃ * max (H.newDataConstant ε) 0 ≤ β :=
    (le_div_iff₀' K.B₃_pos).1 (max_le (hε.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (div_nonneg hβ.le K.B₃_nonneg))
  refine IsReferenceFamily.glue_restrict (F := Vo.cast (C.L_mul_cellNum_succ (by omega)).symm)
    (Vref := fun w ↦ (H.stepEvaluationFieldAt ℓ hLR Ω W.sites V w Vo).cast
      (C.L_mul_cellNum_succ (by omega)).symm)
    C.odd_L (by have := C.three_le_cellNum_succ hk; omega)
    (measurable_prodMk_right (H.measurableSet_stepRegularSet ℓ hLR Ω W.sites V ε))
    (continuousOn_restrict_stepEvaluationFieldAt hS hε₁ ?_) (fun w hw ↦ ?_)
    (fun w hw ↦ coarseAverage_stepEvaluationFieldAt hS hε₁ hw)
  · -- the minimiser at the numbers of the tests is that of `K`, for the mean transports
    rw [hm.transport_eq, hS.mean_eq, hS.axialMinimiser_eq]
    exact (hcont _ hK' W).mono fun V' hV' ↦
      ((hS.isRegularData_iff _ _ _ _).1 hV').mono (hε.trans (min_le_right _ _))
  · -- `prop:unit-linearising`(iv) at the radius of the tests, which is that of `K`
    rw [← hS.r_eq] at hset
    have hmem := hS.axialMinimiser_mem _ W H.𝔱 hε₁ hw
    have h := hset H.cubeTest.hr hS.L_eq (ℓ.stepSeq hLR Ω) hK'.two_mul_L_le hk
      (fun c hc ↦ ℓ.bondCells_subset_support hLR Ω W hK' hk le_rfl hc) H.cubeTest.hG
      (V := H.stepNewData ℓ hLR Ω V w Vo) (mul_nonneg K.B₃_nonneg (le_max_right _ _)) hB₃
      hmem.1 hmem.2
    rwa [stepNewData, Data.withStep_self] at h

end HistoryTests

end WilsonLoop

end CoreLean
