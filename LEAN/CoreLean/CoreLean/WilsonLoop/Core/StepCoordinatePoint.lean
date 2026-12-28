module

public import CoreLean.WilsonLoop.Core.StepFibre
public import CoreLean.WilsonLoop.Core.StepMoveField
public import CoreLean.WilsonLoop.Core.StepReferenceFamily

@[expose] public section

/-!
# The coordinate setting of a step at `a_8`: congruences and constructors

The coordinates `Ψ(W, B̃) = e^{iB'_W(B̃)}V^{ref}_W` of the fluctuation (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:fluctuation-coordinates`) are defined, in the case
of a step, at a field `W` of the set `𝒲` of the fields on `𝖼(Ω_{n+1})` whose data are regular
(`def:step-setting`(iii)), for the reference fields `V^{ref}_W = V^{(n)}_W` of a fixed field
`V^{out}_n`, and for `‖B̃‖_∞ ≤ a_8` under the first condition `(2 + 4L³C_ul)a_8 ≤ a_7` of
`eq:coordinates-constant`: the point `(W, V^{out}_n)` is in the coordinate setting at `a_8`
(`HistoryTests.IsStepCoordinatePoint`, `Core/StepCoordinatePointDefs.lean`), and a step
(`HistoryTests.BoundaryChangeStep`) is, at its own data `W = M(V_n)`, `V^{out}_n = V_n`
(`HistoryTests.BoundaryChangeStep.IsCoordinateStep`, `Core/StepMoveField.lean`).  This file shows
that the coordinate setting reads `V^{out}_n` off `𝖻(Ω_{n+1})` only, and derives it from the
settings in which the Core works.

## Main statements

* `IsCoordinateSetting.congr_fixed`, `IsReferenceFamily.congr_fixed`: a setting of the coordinates
  reads the fixed field on `𝖿'` only.
* `HistoryTests.stepRegularSet_congr`, `HistoryTests.isStepReferenceFamily_congr`,
  `HistoryTests.isStepCoordinatePoint_congr`: the set `𝒲`, the case of a step and the coordinate
  setting read `V^{out}_n` off `𝖻(Ω_{n+1})` only.
* `HistoryTests.BoundaryChangeStep.coarseField_mem_stepRegularSet_iff`: `M(V_n) ∈ 𝒲` at `V_n` is the
  regularity of the data after the step (`def:step-setting`(iii)).
* `HistoryTests.exists_isCoordinateStep`: in the setting of `thm:minimiser` with the mean
  transports, for `ε'` below a number which depends on the numbers of `thm:minimiser` only, a step
  whose data after the step are regular with the constant `ε'` is in the coordinate setting
  (`thm:fluctuation-coordinates`, the case of a step).
* `HistoryTests.StepIdentitySetting.isStepReferenceFamily_of_mem_extensions`: in the setting of
  `thm:step-identity`, the case of a step holds at every field `V_n` which carries the fixed fields.
* `HistoryTests.StepIdentitySetting.isCoordinateStep_toBoundaryChangeStep`,
  `StepIdentitySetting.isCoordinateStep_fibreStep`: the step of `prop:boundary-change` at such a
  field with regular data after the step, and the step of a fibre `(W, V^{out}_n)` with `W ∈ 𝒲`,
  are in the coordinate setting at the number `a_8` of the setting;
  `StepIdentitySetting.isCoordinateStep_toBoundaryChangeStep_of_oldTestsRegular`: the same from the
  hypotheses of `lem:old-tests`(ii) at `V_n`, through its conclusion (`OldTestsConstants.Holds`).

## Implementation notes

* **The field `V_n` of a step and `V^{out}_n`.**  The setting of `thm:step-identity` states the
  case of a step at the fields `V^{out}_n` continued by its fixed field `F`
  (`StepIdentitySetting.outField`).  The field `V_n` of a step is such a field off `𝖻(Ω_{n+1})`
  when it carries the fixed fields (`V_n = F` off the Haar distributed bonds), and the case of a
  step reads `V^{out}_n` off `𝖻(Ω_{n+1})` only (`isStepReferenceFamily_congr`).
* **Placement.**  `IsCoordinateSetting.congr_fixed` and `IsReferenceFamily.congr_fixed` belong with
  `IsCoordinateSetting` and `IsReferenceFamily` (`Core/CoordinateSetting.lean`,
  `Core/FluctuationCoordinates.lean`); both files have many downstream modules, so the lemmas are
  stated here for now.

## References

* Core, `thm:fluctuation-coordinates` (the case of a step), `eq:coordinates-constant`,
  `def:step-setting`, `thm:step-identity`, `prop:boundary-change`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

variable {N : ℕ}

/-! ### The fixed field is read on `𝖿'` only -/

section FixedField

variable {G : GaugeGroup N} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {S : CoordinateSets L m}

/-- **A setting of the coordinates reads the fixed field on `𝖿'` only** (Core,
`def:coordinate-setting`(ii)): two fixed fields which agree on `𝖿'` form settings with the same
configurations. -/
theorem IsCoordinateSetting.congr_fixed {F F' V : Config N (L * m)}
    (hS : IsCoordinateSetting G r S F V) (hF : ∀ b ∈ S.fixedBonds, F' b.1 b.2 = F b.1 b.2) :
    IsCoordinateSetting G r S F' V where
  fixed_mem b hb := hF b hb ▸ hS.fixed_mem b hb
  eq_fixed b hb := (hS.eq_fixed b hb).trans (hF b hb).symm
  near := hS.near

/-- **A reference family reads the fixed field on `𝖿'` only**
(`IsCoordinateSetting.congr_fixed`). -/
theorem IsReferenceFamily.congr_fixed [CompactSpace G.carrier] {hr : G.IsLogRadius r}
    {F F' : GField G (L * m)}
    {𝒲 : Set (S.coarse → G.carrier)} {Vref : (S.coarse → G.carrier) → GField G (L * m)}
    (h : IsReferenceFamily hr S F 𝒲 Vref) (hF : ∀ b ∈ S.fixedBonds, F' b.1 b.2 = F b.1 b.2) :
    IsReferenceFamily hr S F' 𝒲 Vref where
  measurableSet := h.measurableSet
  continuousOn := h.continuousOn
  isCoordinateSetting W hW :=
    (h.isCoordinateSetting W hW).congr_fixed fun b hb ↦ congrArg Subtype.val (hF b hb)
  coarseAverage_eq := h.coarseAverage_eq

end FixedField

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (hLR : 27 < 8 * C.L * C.R (n + 1))
  (Ω : ℓ.newRegions hk) (W : Finset (Site C.size)) (V : Data G C.toScales)

variable {H ℓ hLR Ω W V} {ε a₈ : ℝ} {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier}
  {Vo Vo' : GField G (C.cellNum n)}

/-! ### The coordinate setting reads `V^{out}_n` off `𝖻(Ω_{n+1})` only -/

section Congr

variable (h : Vo' ∈ GField.extensions (C.stepBonds hk Ω) Vo)
include h

/-- **The set `𝒲` reads `V^{out}_n` off `𝖻(Ω_{n+1})` only** (`isRegularData_stepNewData_iff`). -/
theorem stepRegularSet_congr :
    H.stepRegularSet ℓ hLR Ω W V ε Vo' = H.stepRegularSet ℓ hLR Ω W V ε Vo :=
  Set.ext fun _ ↦ H.isRegularData_stepNewData_iff h

variable {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ} (S : (ℓ.stepSeq hLR Ω).Support eM₁ heM₁ R₂)
  (hR₂ : 0 < R₂)
include hR₂

/-- **The case of a step of `thm:fluctuation-coordinates` reads `V^{out}_n` off `𝖻(Ω_{n+1})`
only**, on a support of the new sequence: the set `𝒲` (`stepRegularSet_congr`) and the reference
fields `V^{ref}_W` (`stepReference_congr`) do, and the fixed field is read on `𝖿'`
(`IsReferenceFamily.congr_fixed`), whose bonds lie off `𝖻(Ω_{n+1})`. -/
theorem isStepReferenceFamily_congr :
    H.IsStepReferenceFamily ℓ hLR Ω S.sites V ε Vo' ↔
      H.IsStepReferenceFamily ℓ hLR Ω S.sites V ε Vo := by
  have hF := ℓ.cast_mem_extensions_fine_stepCoordinateSets (hLR := hLR) h
  have hF' := ℓ.cast_mem_extensions_fine_stepCoordinateSets (hLR := hLR)
    (GField.mem_extensions_comm.1 h)
  have href : (fun w ↦ H.stepReference ℓ hLR Ω S.sites V w Vo') =
      fun w ↦ H.stepReference ℓ hLR Ω S.sites V w Vo :=
    funext fun w ↦ stepReference_congr S hR₂ h
  rw [IsStepReferenceFamily, IsStepReferenceFamily, stepRegularSet_congr h, href]
  exact ⟨fun hf ↦ hf.congr_fixed fun b hb ↦ hF' b hb.1,
    fun hf ↦ hf.congr_fixed fun b hb ↦ hF b hb.1⟩

/-- **The coordinate setting at a point reads `V^{out}_n` off `𝖻(Ω_{n+1})` only**
(`isStepReferenceFamily_congr`, `stepRegularSet_congr`), on a support of the new sequence. -/
theorem isStepCoordinatePoint_congr :
    H.IsStepCoordinatePoint ℓ hLR Ω S.sites V ε a₈ w Vo' ↔
      H.IsStepCoordinatePoint ℓ hLR Ω S.sites V ε a₈ w Vo := by
  refine ⟨fun hp ↦ ⟨(isStepReferenceFamily_congr h S hR₂).1 hp.1, ?_, hp.3⟩,
    fun hp ↦ ⟨(isStepReferenceFamily_congr h S hR₂).2 hp.1, ?_, hp.3⟩⟩
  · exact stepRegularSet_congr h ▸ hp.2
  · exact (stepRegularSet_congr h).symm ▸ hp.2

end Congr

/-! ### The coordinate setting at a step -/

namespace BoundaryChangeStep

variable {eM₁ R₂ : ℕ} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

/-- **`M(V_n) ∈ 𝒲` at `V^{out}_n = V_n` is the regularity of the data after the step** (Core,
`def:step-setting`(iii), with `V_{n+1} = M(V_n)`): the data with `M(V_n)` on `𝖼(Ω_{n+1})` and
`V_n` on the layer `n` are the data of `lem:old-tests`(ii) at `V_n`
(`stepNewData_restrict_stepAverage`). -/
theorem coarseField_mem_stepRegularSet_iff :
    S.coarseField ∈ H.stepRegularSet ℓ S.hLR σ.region S.W.sites S.V ε S.Vn ↔
      IsRegularData H.cubeTest.hr (ℓ.stepSeq S.hLR σ.region) S.W.sites
        (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) (H.newDataConstant ε) := by
  rw [stepRegularSet, Set.mem_ofPred_eq, coarseField, stepNewData_restrict_stepAverage]

/-- **In the setting of a step (`def:step-setting`) `M(V_n) ∈ 𝒲`**: the data after the step are
regular on the torus with a constant `ε₁ ≤ ε'` (`DomainSeq.IsStepSetting.isRegularData`), hence on
the support of the step with the constant `ε'` (`coarseField_mem_stepRegularSet_iff`). -/
theorem coarseField_mem_stepRegularSet_of_isStepSetting {hG : G.LieInput} {a₀v a₁v B₃ ε₁ : ℝ}
    {Mc : ℕ}
    (hset : (ℓ.step σ S.hLR).toDomainSeq.IsStepSetting H.cubeTest.hr hG a₀v a₁v B₃ Mc n
      (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) ε₁) (hε : ε₁ ≤ H.newDataConstant ε) :
    S.coarseField ∈ H.stepRegularSet ℓ S.hLR σ.region S.W.sites S.V ε S.Vn := by
  have : NeZero (C.R (n + 1)) := ⟨fun h ↦ by have := S.hLR; rw [h] at this; omega⟩
  rw [coarseField_mem_stepRegularSet_iff, ← Label.toDomainSeq_step]
  exact IsRegularData.mono (fun j hj p hp _ ↦ hset.isRegularData j hj p hp (Finset.subset_univ _))
    hε

end BoundaryChangeStep

/-! ### The case of a step at the data of a step -/

variable [NeZero N] [ConnectedSpace G.carrier] {r : ℝ} {L : ℕ}

/-- **A step whose data after the step are regular is in the coordinate setting** (Core,
`thm:fluctuation-coordinates`, the case of a step, at `W = M(V_n)` and `V^{out}_n = V_n`): for
numbers `K` of `thm:minimiser` there is a number `c > 0`, depending on `K` (and so on `L` and `G`)
only, such that in the setting of `thm:minimiser` (`MinimiserSetting`) with the mean transports
(`UsesMeanTransports`), every step whose support has the numbers `M₁`, `R₂` of `K` is in the
coordinate setting at `a_8` for the number `ε̂` (`BoundaryChangeStep.IsCoordinateStep`), if
`ε' = 2L²(1 + κ_s)ε̂ ≤ c`, the data after the step are regular with the constant `ε'` on its
support (`def:step-setting`(iii)), and `(2 + 4L³C_ul)a_8 ≤ a_7`.  The case of a step is
`exists_isStepReferenceFamily` at `V^{out}_n = V_n`, and `M(V_n) ∈ 𝒲` is the regularity
(`BoundaryChangeStep.coarseField_mem_stepRegularSet_iff`). -/
theorem exists_isCoordinateStep
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, ∃ c > (0 : ℝ), e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∀ {eMc : ℕ} {C : CubeSystem} (H : HistoryTests C G),
      H.MinimiserSetting K hr hG eMc → H.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
        (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {ε a₈ : ℝ}, H.newDataConstant ε ≤ c →
        IsRegularData H.cubeTest.hr (ℓ.stepSeq S.hLR σ.region) S.W.sites
          (Data.afterStep H.cubeTest.hr n hk S.V S.Vn) (H.newDataConstant ε) →
        (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤ unitFixedRadius H.cubeTest.r C.L →
        S.IsCoordinateStep ε a₈ := by
  obtain ⟨e₀, R₀, h⟩ := exists_isStepReferenceFamily hr hG L
  refine ⟨e₀, R₀, fun K ↦ ?_⟩
  obtain ⟨c, hc, hfam⟩ := h K
  exact ⟨c, hc, fun he hR _ _ H hS hm n ℓ hk σ S ε a₈ hε hreg ha₈ ↦
    ⟨hfam he hR H hS hm ℓ S.hLR σ.region (S.W.congr (ℓ.toDomainSeq_step σ)) S.V S.Vn hε,
      S.coarseField_mem_stepRegularSet_iff.2 hreg, ha₈⟩⟩

/-! ### The setting of the step identity -/

namespace StepIdentitySetting

variable {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} (T : H.StepIdentitySetting O K hr hG eMc ℓ hk)

omit [ConnectedSpace G.carrier]

/-- **A field which carries the fixed fields is an extension of its own field `V^{out}_n`**: if
`V_n` is the fixed field `F` of the setting off the Haar distributed bonds, it is the field
`V^{out}_n` of its values on the bonds with no end in `Ω_{n+1}`, continued by `F`
(`outField`), off `𝖻(Ω_{n+1})`. -/
theorem mem_extensions_outField_restrict (Ω : ℓ.newRegions hk) {Vn : GField G (C.cellNum n)}
    (hVn : Vn ∈ GField.extensions ℓ.haarBonds T.F) :
    Vn ∈ GField.extensions (C.stepBonds hk Ω)
      (T.outField Ω (GField.restrict (ℓ.stepOutBonds Ω) Vn)) := by
  rintro ⟨μ, x⟩ hb
  by_cases ho : (μ, x) ∈ ℓ.stepOutBonds Ω
  · rw [outField, GField.glue_of_mem ho, GField.restrict_apply]
  · rw [outField, GField.glue_of_notMem ho]
    exact hVn _ fun hh ↦ ho (ℓ.mem_stepOutBonds.2 ⟨hh, hb⟩)

/-- **The case of a step at every field which carries the fixed fields** (Core,
`thm:step-identity`, `thm:fluctuation-coordinates`): the setting states the case of a step at the
fields `V^{out}_n` continued by `F` (`isStepReferenceFamily`), and it reads `V^{out}_n` off
`𝖻(Ω_{n+1})` only (`isStepReferenceFamily_congr`). -/
theorem isStepReferenceFamily_of_mem_extensions (Ω : ℓ.newRegions hk)
    {Vn : GField G (C.cellNum n)} (hVn : Vn ∈ GField.extensions ℓ.haarBonds T.F) :
    H.IsStepReferenceFamily ℓ T.hLR Ω (T.W Ω).sites T.V T.ε Vn :=
  (isStepReferenceFamily_congr (T.mem_extensions_outField_restrict Ω hVn) (T.W Ω) K.R₂_pos).2
    (T.isStepReferenceFamily Ω _)

/-- **A fibre `(W, V^{out}_n)` with `W ∈ 𝒲` is in the coordinate setting at `a_8`** (Core,
`thm:step-identity`): the setting has the case of a step at `V^{out}_n` and
`(2 + 4L³C_ul)a_8 ≤ a_7` (`FluctuationScaleHyp.a₈_le`). -/
theorem isStepCoordinatePoint {Ω : ℓ.newRegions hk} {Vout : ℓ.stepOutBonds Ω → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR Ω).coarse → G.carrier} (hw : w ∈ T.regularSet Ω Vout) :
    H.IsStepCoordinatePoint ℓ T.hLR Ω (T.W Ω).sites T.V T.ε T.a₈ w (T.outField Ω Vout) :=
  ⟨T.isStepReferenceFamily Ω Vout, hw, T.hyp.a₈_le⟩

/-- **The step of `prop:boundary-change` at a field `V_n` is in the coordinate setting at `a_8`**
(Core, `thm:fluctuation-coordinates`, the case of a step with `W = M(V_n)`, as the proof of
`lem:step-term` applies it), if `V_n` carries the fixed fields of the setting and the data after
the step are regular with the constant `ε'` on the support of its region (`def:step-setting`(iii)):
`isStepReferenceFamily_of_mem_extensions` and
`BoundaryChangeStep.coarseField_mem_stepRegularSet_iff`. -/
theorem isCoordinateStep_toBoundaryChangeStep (σ : ℓ.StepChoice hk) {Vn : GField G (C.cellNum n)}
    (hVn : Vn ∈ GField.extensions ℓ.haarBonds T.F)
    (hreg : IsRegularData H.cubeTest.hr (ℓ.stepSeq T.hLR σ.region) (T.W σ.region).sites
      (Data.afterStep H.cubeTest.hr n hk T.V Vn) (H.newDataConstant T.ε)) :
    (T.toBoundaryChangeStep σ Vn).IsCoordinateStep T.ε T.a₈ :=
  ⟨T.isStepReferenceFamily_of_mem_extensions σ.region hVn,
    (T.toBoundaryChangeStep σ Vn).coarseField_mem_stepRegularSet_iff.2 hreg, T.hyp.a₈_le⟩

/-- **The step of `prop:boundary-change` at a field `V_n` is in the coordinate setting at `a_8`,
under the hypotheses of `lem:old-tests`(ii)** (Core, `thm:step-identity`, `lem:old-tests`(ii),
`thm:fluctuation-coordinates`): for `V_n` which carries the fixed fields of the setting, passes
the plaquette tests of `Ω^∼_{n+1}` (`plaquetteTestProduct ≠ 0`) and has regular data of the label
on the support of the region (`oldTestsRegular`), the data after the step are regular with the
constant `ε'` (the first assertion of `lem:old-tests`(ii), `OldTestsConstants.Holds.isRegularData`,
which holds in the setting), and `isCoordinateStep_toBoundaryChangeStep` applies. -/
theorem isCoordinateStep_toBoundaryChangeStep_of_oldTestsRegular (σ : ℓ.StepChoice hk)
    {Vn : GField G (C.cellNum n)} (hVn : Vn ∈ GField.extensions ℓ.haarBonds T.F)
    (hp : H.plaquetteTestProduct n hk (ℓ.stepTestRegion σ.region) Vn ≠ 0)
    (hreg : IsRegularData H.cubeTest.hr ℓ.toDomainSeq (T.support σ).sites
      (Function.update T.V n Vn) (H.newDataConstant T.ε)) :
    (T.toBoundaryChangeStep σ Vn).IsCoordinateStep T.ε T.a₈ := by
  refine T.isCoordinateStep_toBoundaryChangeStep σ hVn ?_
  have h := T.holds.isRegularData n hk ℓ σ T.hLR Vn T.V _ (T.support σ) T.ε T.hyp.numbers hp
    (T.oldTestsRegular σ hreg)
  rwa [support_sites, Label.toDomainSeq_step] at h

/-- **The step of a fibre `(W, V^{out}_n)` with `W ∈ 𝒲` is in the coordinate setting at `a_8`**
(Core, the proof of `lem:step-term`): its field `W` is that of the fibre (`coarseField_fibreStep`),
and its field `V_n`, the field `eq:step-field` at `A = 0`, is `V^{out}_n` off `𝖻(Ω_{n+1})`
(`fibreField_mem_extensions`), where the coordinate setting reads it
(`isStepCoordinatePoint_congr`). -/
theorem isCoordinateStep_fibreStep {σ : ℓ.StepChoice hk}
    {Vout : ℓ.stepOutBonds σ.region → G.carrier}
    {w : (ℓ.stepCoordinateSets T.hLR σ.region).coarse → G.carrier}
    (hw : w ∈ T.regularSet σ.region Vout) :
    (T.fibreStep σ w Vout).IsCoordinateStep T.ε T.a₈ := by
  rw [BoundaryChangeStep.IsCoordinateStep, T.coarseField_fibreStep hw]
  exact (isStepCoordinatePoint_congr (T.fibreField_mem_extensions σ) (T.W σ.region)
    K.R₂_pos).2 (T.isStepCoordinatePoint hw)

end StepIdentitySetting

end HistoryTests

end WilsonLoop

end CoreLean
