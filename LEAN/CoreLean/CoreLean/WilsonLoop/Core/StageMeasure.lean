module

public import CoreLean.WilsonLoop.Core.OperationFactors
public import CoreLean.WilsonLoop.Core.StageChainBounds
public import CoreLean.WilsonLoop.Core.StageMapMeasurability
public import CoreLean.WilsonLoop.Core.StageCoordinateField
public import CoreLean.WilsonLoop.Core.ComplexStageData

/-!
# The measure of a stage

The integral of a stage `j = h + m` of the operation over its field `V^{(m)}_j` on `𝖻(D_j)`, with
the tests `φ_m χ'_j χ'^{(j)}`, is bounded by a power of `δ'_j` times the integral over the averages
`W ∈ 𝒲` of the supremum over the coordinates of the stage (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-measure`).

## Main definitions

* `CoreLean.WilsonLoop.haarDensitySup`: `σ̄`, the supremum of the density `σ` of the Haar measure in
  the chart on a ball.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.norm_lieForm_stageScaledCoordinate_lt`:
  `‖g_j B_j‖_∞ < δ'_j` on the support of `χ'^{(j)}` (part (i)).
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.stageDensity_le`: the bound of the Jacobian
  of the stage (part (i); its positivity is `IsStageNumbers.stageDensity_pos`).
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.exists_stageChainWeight_le`: the density
  of the composite of the stages is bounded uniformly in the data.
* `CoreLean.WilsonLoop.MinimiserConstants.IsStageNumbers.lintegral_stageTests_mul_le`: the bound of
  the integral (part (iii)).

## Implementation notes

* The Jacobian is `∏_{b ∈ D*_j} σ(g_jB(b)) · z`, with the factor `z` of the central bonds
  (`IsCoordinateSetting.fluctJacobian_eq_mul_centralFactor`).  So the constants are
  `(L^{3𝖽} e^{𝖽/3})^{#𝖼(D_j)} σ̄^{#D*_j}`.  The Core writes the densities of the central bonds
  separately and bounds them by `σ̄`, `σ₀⁻¹` and `(4/3)^𝖽`; its constant is larger, because
  `σ₀ ≤ σ̄` and `#𝖻(D_j) = #𝖼(D_j) + #D*_j`.
* With the normalised trace the norm of `𝔤` is at most the operator norm, so that the coordinates
  with `‖g_jB_j(b)‖ < δ'_j` lie in the ball of the radius `δ'_j` of `𝔤`; the Core has `√N δ'_j`.
* Part (ii), `0 ≤ 𝗀_j ≤ z_j^{-(L⁴-1)#𝖯_j}`, is `Label.stageGaugeFixing_nonneg` and
  `Label.stageGaugeFixing_le` (`Core/OperationFactors.lean`).
* The supremum over the coordinates need not be a Borel function of `W`; the integral over `W` is
  the lower integral.

## References

* Core, `lem:stage-measure`, `lem:stage-coordinates`, `def:preparatory-tests`, `eq:jacobian`,
  `eq:preparatory-gauge`, `lem:jacobian-factor`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The density of the Haar measure -/

section Density

variable {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {a : ℝ}

variable (hG) in
/-- **The supremum `σ̄` of the density `σ`** of the Haar measure in the chart (Core,
`lem:haar-density`, `lem:stage-measure`) on the ball `‖X‖ ≤ a` of `𝔤`. -/
def haarDensitySup (a : ℝ) : ℝ :=
  ⨆ X : {X : LieSpace hG // ‖val X‖ ≤ a}, haarDensity hG X

/-- `σ ≤ σ̄` on the ball, for `a < log 2`. -/
theorem haarDensity_le_haarDensitySup (ha : a < Real.log 2) {X : LieSpace hG} (hX : ‖val X‖ ≤ a) :
    haarDensity hG X ≤ haarDensitySup hG a := by
  obtain ⟨M, -, hM⟩ := exists_haarDensity_le (hG := hG) ha
  exact le_ciSup (f := fun X : {X : LieSpace hG // ‖val X‖ ≤ a} ↦ haarDensity hG X)
    ⟨M, by rintro _ ⟨X, rfl⟩; exact hM X X.2⟩ ⟨X, hX⟩

variable (hG) in
theorem haarDensitySup_nonneg (a : ℝ) : 0 ≤ haarDensitySup hG a :=
  Real.iSup_nonneg fun _ ↦ haarDensity_nonneg hG _

end Density

namespace Label

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

omit [CompactSpace G.carrier] in
/-- The data `stageFieldData` are continuous in the field on `𝖻(D_j)`. -/
theorem continuous_stageFieldData {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {j : ℕ}
    {hj : j < n} (V : Data G C.toScales) : Continuous (ℓ.stageFieldData P X j hj V) :=
  continuous_const.update j
    ((GField.continuous_cast _).comp (GField.continuous_glue_left _ _))

end Label

/-! ### The measure of a stage -/

namespace MinimiserConstants

open Label Label.IsSmallOld

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {c : ℝ}
  {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hN : K.IsStageNumbers hr hG eMc c 𝔫 P n) (hc : K.IsStageConstant hr hG c)
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)

include hN in
/-- **`‖g_j B_j‖_∞ < δ'_j` on the support of `χ'^{(j)}`** (Core, `lem:stage-measure`(i)), for the
coordinates `g_j B_j` of the field of the stage. -/
theorem IsStageNumbers.norm_lieForm_stageScaledCoordinate_lt {m : ℕ} (hm : P.oldOrder n + m < n)
    {V : Data G C.toScales} (h : hX.stageCoordinateTest hL 𝔫 m hm V ≠ 0) :
    ‖lieForm 𝔫.cubeTest.hG _ (hX.stageScaledCoordinate hL 𝔫 m hm V)‖ <
      P.δ' (P.oldOrder n + m) := by
  classical
  have hδ := P.δ'_pos (P.oldOrder n + m)
  obtain ⟨⟨h₁, h₂⟩, -⟩ := ite_ne_right_iff.1 h
  have hreg := (ite_ne_right_iff.1 h₁).1
  refine (pi_norm_lt_iff hδ).2 fun μ ↦ (pi_norm_lt_iff hδ).2 fun x ↦ ?_
  by_cases hx : (μ, x) ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds
  · obtain ⟨b, hb, hbx⟩ := exists_mem_stageStarBonds ⟨_, hx⟩
    obtain rfl := congrArg Prod.fst hbx
    obtain rfl := congrArg Prod.snd hbx
    rw [lieForm_apply_of_mem _ hx, val_stageScaledCoordinate hN.κs_pos hN.κs_le
      (hN.δ'_le_radius hm) (hN.g_pos hm).ne' h₁ hb hx, stageCoordinate, ite_eq_left hreg,
      smul_inv_smul₀ (Complex.ofReal_ne_zero.2 (hN.g_pos hm).ne')]
    exact h₂ b hb
  · rw [lieForm_apply_of_notMem _ hx, norm_zero]
    exact hδ

include hN hc in
/-- **The bound of the Jacobian of a stage** (Core, `lem:stage-measure`(i), `eq:jacobian`):
`g_j^{𝖽#D*_j} 𝒥 ≤ g_j^{𝖽#D*_j} (L^{3𝖽}e^{𝖽/3})^{#𝖼(D_j)} σ̄^{#D*_j}` on the domain of the
coordinates, `𝖽 = dim 𝔤`, with the supremum `σ̄` of `σ` on the ball of the radius `a_8`. -/
theorem IsStageNumbers.stageDensity_le {m : ℕ} (hm : P.oldOrder n + m < n)
    {V : Data G C.toScales} {p} (hp : p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V) :
    hX.stageDensity hL 𝔫 m hm V p ≤
      𝔫.g (P.oldOrder n + m) ^ (#(ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) *
          Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG)) *
        (haarDensitySup 𝔫.cubeTest.hG (fluctCoordRadius 𝔫.cubeTest.r C.L) ^
            #(ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) *
          ((C.L : ℝ) ^ (3 * Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG)) *
              Real.exp (Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG) / 3)) ^
            #(ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse) := by
  have hr' := 𝔫.cubeTest.hr
  have ha := mul_fluctCoordRadius_le hr'.pos C.L_pos
  have hm3 := C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le)
  have hS := (hN.isReferenceFamily hc hX hL hm V).isCoordinateSetting p.1 hp.1
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (hN.g_pos hm).le _)
  rw [hS.fluctJacobian_eq_mul_centralFactor hr' C.odd_L hm3 ha hp.2]
  refine mul_le_mul ?_ (hS.centralFactor_glue_fluctCoord_le hr' C.odd_L (by omega) ha hp.2)
    (centralFactor_nonneg _ _) (pow_nonneg (haarDensitySup_nonneg _ _) _)
  refine (Finset.prod_le_prod₀ (fun s _ ↦ haarDensity_nonneg _ _) fun s _ ↦
    haarDensity_le_haarDensitySup (lt_log_two_of_mul_le_unitFixedRadius hr'.pos C.L_pos ha)
      ((norm_val_le_norm_lieForm _ s).trans hp.2)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, card_starBonds_stageCoordinateSets]

include hN hc in
/-- **The density of a stage, as a step of the chain, is bounded uniformly in the data**
(`stageDensity_le`, whose bound does not depend on the data; zero off the domain and beyond the
last stage). -/
theorem IsStageNumbers.exists_stageStepWeight_le (m : ℕ) :
    ∃ M : NNReal, ∀ V₀ y, hX.stageStepWeight hL 𝔫 V₀ m y ≤ M := by
  classical
  by_cases hm : P.oldOrder n + m < n
  · obtain ⟨M, hM⟩ : ∃ M, ∀ V p, p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V →
        hX.stageDensity hL 𝔫 m hm V p ≤ M := ⟨_, fun _ _ ↦ hN.stageDensity_le hc hX hL hm⟩
    refine ⟨M.toNNReal, fun V₀ y ↦ ?_⟩
    rw [hX.stageStepWeight_of_lt hL 𝔫 V₀ hm, Function.comp_apply]
    simp only [Function.uncurry, stageStepDensity, Function.curry_apply, Set.piecewise]
    split_ifs with hd
    · exact ENNReal.ofReal_le_ofReal (hM _ _ hd)
    · exact zero_le
  · exact ⟨0, fun V₀ y ↦ by simp [stageStepWeight, hm]⟩

include hN hc in
/-- **The density of the composite of the stages is bounded uniformly in the data** (Core,
`eq:stage-jacobian` at the stages `h, …, n - 1`): the product of the bounds of the stages
(`exists_stageStepWeight_le`). -/
theorem IsStageNumbers.exists_stageChainWeight_le :
    ∃ M : NNReal, ∀ V₀ x, hX.stageChainWeight hL 𝔫 V₀ x ≤ M := by
  choose M hM using hN.exists_stageStepWeight_le hc hX hL
  refine ⟨∏ k ∈ range (n - P.oldOrder n), M k, fun V₀ x ↦ ?_⟩
  push_cast
  exact prod_le_prod fun k _ ↦ hM k V₀ _

include hN hc in
/-- **The tests at the field with given coordinates** (Core, the proof of
`lem:stage-measure`(iii)): if `χ'^{(j)} ≠ 0` at the field `Ψ(W, g_jB)`, with `W ∈ 𝒲` and
`‖g_jB‖_∞ ≤ a_8`, then `‖g_jB‖_∞ < δ'_j`: these are the coordinates of the field. -/
theorem IsStageNumbers.norm_lieForm_smul_lt {m : ℕ} (hm : P.oldOrder n + m < n)
    {V : Data G C.toScales} {p} (hp : p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V)
    (h : hX.stageCoordinateTest hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V
      (hX.stageMap hL 𝔫 m hm V p)) ≠ 0) :
    ‖lieForm 𝔫.cubeTest.hG _ (𝔫.g (P.oldOrder n + m) • p.2)‖ < P.δ' (P.oldOrder n + m) := by
  classical
  have hδ := P.δ'_pos (P.oldOrder n + m)
  have hr' := 𝔫.cubeTest.hr
  have ha := mul_fluctCoordRadius_le hr'.pos C.L_pos
  obtain ⟨⟨-, h₂⟩, -⟩ := ite_ne_right_iff.1 h
  refine (pi_norm_lt_iff hδ).2 fun μ ↦ (pi_norm_lt_iff hδ).2 fun x ↦ ?_
  by_cases hx : (μ, x) ∈
      (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds
  · obtain ⟨b, hb, hbx⟩ := exists_mem_stageStarBonds ⟨_, hx⟩
    obtain rfl := congrArg Prod.fst hbx
    obtain rfl := congrArg Prod.snd hbx
    rw [lieForm_apply_of_mem _ hx]
    set V' := ℓ.stageFieldData P.toOperationParams X _ hm V (hX.stageMap hL 𝔫 m hm V p) with hV'
    set B := (𝔫.g (P.oldOrder n + m) • p.2) ⟨_, hx⟩ with hBdef
    -- the averages of the field are `W`, and its reference field is `V^ref_W`
    have havg : coarseAverage hr'
        (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm)
        ((V' (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)) = p.1 := by
      rw [hV', cast_stageFieldData_self]
      exact coarseAverage_glue_fluctCoord C.odd_L
        (C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le)) (hN.isReferenceFamily hc hX hL hm V)
        ha hp.1 hp.2
    have href : hX.stageReferenceField hL 𝔫 m hm V' b.1 b.2 =
        hX.stageReference hL 𝔫 m hm V p.1 b.1 (b.2.cast (ℓ.cellNum_eq_of_lt hm)) := by
      rw [← hX.stageReference_coarseAverage_apply_of_mem hL 𝔫 (stageStarBonds_subset _ _ hb),
        havg, hV', stageReference_stageFieldData]
    -- the field is `e^{iB} V^ref_W` on `D*_j`
    have hfield : V' (P.oldOrder n + m) b.1 b.2 =
        expChart B * hX.stageReferenceField hL 𝔫 m hm V' b.1 b.2 := by
      rw [href, hV', stageFieldData_apply_of_mem (CoordinateSets.starBonds_subset _ hx)]
      exact fluctCoord_apply_of_mem_starBonds _ _ _ hx
    have hB : ‖val B‖ < Real.log 2 := ((norm_val_le_norm_lieForm _ ⟨_, hx⟩).trans hp.2).trans_lt
      (lt_log_two_of_mul_le_unitFixedRadius hr'.pos C.L_pos ha)
    have h₃ := h₂ b hb
    rwa [bondLog, hfield, mul_inv_cancel_right, Average.logU,
      LieSpace.smul_logM_expChart ((mem_chartBall _).2 hB)] at h₃
  · rw [lieForm_apply_of_notMem _ hx, norm_zero]
    exact hδ

omit [CompactSpace G.carrier] in
/-- **The volume of the coordinates of a stage** (Core, the proof of `lem:stage-measure`(iii)): the
functions `B` on `T` with `‖gB(b)‖ < δ` have a volume of at most `(ω_𝖽 (δ/g)^𝖽)^{#T}`, with the
volume `ω_𝖽` of the unit ball of `𝔤`. -/
theorem volume_setOf_norm_lieForm_smul_lt_le {k : ℕ} [NeZero k] {T : Finset (Fin 4 × Site k)}
    {hG : G.LieInput} {g δ : ℝ} (hg : 0 < g) (hδ : 0 < δ) :
    volume {B : T → LieSpace hG | ‖lieForm hG T (g • B)‖ < δ} ≤
      (ENNReal.ofReal ((δ / g) ^ Module.finrank ℝ (LieSpace hG)) *
        volume (Metric.ball (0 : LieSpace hG) 1)) ^ #T := by
  have hsub : {B : T → LieSpace hG | ‖lieForm hG T (g • B)‖ < δ} ⊆
      Set.pi Set.univ fun _ ↦ Metric.ball (0 : LieSpace hG) (δ / g) := fun B hB b _ ↦ by
    have h := (norm_val_le_norm_lieForm (hG := hG) (g • B) b).trans_lt hB
    rw [mem_ball_zero_iff, lt_div_iff₀' hg]
    calc g * ‖B b‖ = ‖(g • B) b‖ := by rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hg.le]
      _ ≤ _ := norm_le_norm_val _
      _ < δ := h
  refine (measure_mono hsub).trans_eq ?_
  rw [volume_pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
    Measure.addHaar_ball_of_pos _ _ (div_pos hδ hg)]

include hN hc in
/-- **The measure of a stage** (Core, `lem:stage-measure`(iii)): for a Borel function `F ≥ 0` of the
field `v` on `𝖻(D_j)`,

`∫ φ_m χ'_j χ'^{(j)} F dv ≤ (L^{3𝖽}e^{𝖽/3})^{#𝖼(D_j)} σ̄^{#D*_j} (ω_𝖽 δ'_j^𝖽)^{#D*_j}
  ∫_𝒲 sup_B F(Ψ(W, g_jB)) dW`,

the supremum over the coordinates with `‖g_jB‖_∞ < δ'_j`, `𝖽 = dim 𝔤`, and the volume `ω_𝖽` of the
unit ball of `𝔤`.  The tests vanish off the image of the coordinates
(`IsStageNumbers.mem_stageImage`); in the coordinates (`IsStageNumbers.isChangeOfVariables`) the
density is bounded (`IsStageNumbers.stageDensity_le`), and `χ'^{(j)}` restricts `B` to a set of the
volume `(ω_𝖽 (δ'_j/g_j)^𝖽)^{#D*_j}`. -/
theorem IsStageNumbers.lintegral_stageTests_mul_le {m : ℕ} (hm : P.oldOrder n + m < n)
    (V : Data G C.toScales)
    {F : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine → G.carrier) →
      ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ v, ENNReal.ofReal
          (hX.stageFactor hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) *
            hX.stageDeviationTest hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) *
            hX.stageCoordinateTest hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v)) *
          F v ∂(Measure.pi fun _ ↦ haar G) ≤
      ENNReal.ofReal
          (haarDensitySup 𝔫.cubeTest.hG (fluctCoordRadius 𝔫.cubeTest.r C.L) ^
              #(ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) *
            ((C.L : ℝ) ^ (3 * Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG)) *
                Real.exp (Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG) / 3)) ^
              #(ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse) *
        (ENNReal.ofReal (P.δ' (P.oldOrder n + m) ^ Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG)) *
            volume (Metric.ball (0 : LieSpace 𝔫.cubeTest.hG) 1)) ^
          #(ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) *
        ∫⁻ W in hX.stageFactorSet hL 𝔫 m hm V,
          ⨆ B ∈ {B | ‖lieForm 𝔫.cubeTest.hG _ (𝔫.g (P.oldOrder n + m) • B)‖ <
            P.δ' (P.oldOrder n + m)}, F (hX.stageMap hL 𝔫 m hm V (W, B))
          ∂(Measure.pi fun _ ↦ haar G) := by
  classical
  have hδ := P.δ'_pos (P.oldOrder n + m)
  have hg := hN.g_pos hm
  have hdata := continuous_stageFieldData (ℓ := ℓ) (P := P.toOperationParams) (X := X)
    (hj := hm) V
  set f : ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).fine → G.carrier) →
      ℝ≥0∞ := fun v ↦ ENNReal.ofReal
    (hX.stageFactor hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) *
      hX.stageDeviationTest hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v) *
      hX.stageCoordinateTest hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V v)) * F v
    with hf
  have hfm : Measurable f := (ENNReal.measurable_ofReal.comp
    ((((hX.measurable_stageFactor hL 𝔫 m hm).comp hdata.measurable).mul
      ((hX.measurable_stageDeviationTest hL 𝔫 m hm).comp hdata.measurable)).mul
      ((hX.measurable_stageCoordinateTest hL 𝔫 m hm).comp hdata.measurable))).mul hF
  -- the numbers of the bound
  set d := Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG)
  set s := #(ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m) hm) with hs
  set J : ℝ := haarDensitySup 𝔫.cubeTest.hG (fluctCoordRadius 𝔫.cubeTest.r C.L) ^ s *
    ((C.L : ℝ) ^ (3 * d) * Real.exp (d / 3)) ^
      #(ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).coarse
  set ω := volume (Metric.ball (0 : LieSpace 𝔫.cubeTest.hG) 1)
  set 𝔅 : Set ((ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds →
      LieSpace 𝔫.cubeTest.hG) :=
    {B | ‖lieForm 𝔫.cubeTest.hG _ (𝔫.g (P.oldOrder n + m) • B)‖ < P.δ' (P.oldOrder n + m)}
  have hD : MeasurableSet (hX.stageCoordinateDomain hL 𝔫 m hm V) :=
    (hX.measurableSet_stageFactorSet hL 𝔫).prod
      (measurableSet_stageCoordinateBall P X 𝔫 m hm)
  have h𝔅 : MeasurableSet 𝔅 := (isOpen_lt
    ((lieForm 𝔫.cubeTest.hG _).continuous_of_finiteDimensional.comp
      (continuous_const_smul _)).norm continuous_const).measurableSet
  have hdens : AEMeasurable (fun p ↦ ENNReal.ofReal (hX.stageDensity hL 𝔫 m hm V p))
      (((Measure.pi fun _ ↦ haar G).prod volume).restrict
        (hX.stageCoordinateDomain hL 𝔫 m hm V)) :=
    aemeasurable_restrict_of_measurable_subtype hD (ENNReal.measurable_ofReal.comp
      (hN.measurable_stageDensity_comp hc hX hL hm measurable_const measurable_subtype_coe
        fun p ↦ p.2))
  -- the tests vanish off the image of the coordinates
  have hsupp : (hX.stageImage hL 𝔫 m hm V).indicator f = f := by
    refine Set.indicator_eq_self.2 fun v hv ↦ ?_
    refine hN.mem_stageImage hc hX hL hm V fun h0 ↦ hv ?_
    simp only [hf, h0, zero_mul, ENNReal.ofReal_zero]
  -- the integrand in the coordinates
  have hpt : ∀ p ∈ hX.stageCoordinateDomain hL 𝔫 m hm V,
      ENNReal.ofReal (hX.stageDensity hL 𝔫 m hm V p) * f (hX.stageMap hL 𝔫 m hm V p) ≤
        𝔅.indicator (fun _ ↦ ENNReal.ofReal (𝔫.g (P.oldOrder n + m) ^ (s * d) * J) *
          ⨆ B ∈ 𝔅, F (hX.stageMap hL 𝔫 m hm V (p.1, B))) p.2 := by
    intro p hp
    by_cases ht : hX.stageCoordinateTest hL 𝔫 m hm (ℓ.stageFieldData P.toOperationParams X _ hm V
        (hX.stageMap hL 𝔫 m hm V p)) = 0
    · simp only [hf, ht, mul_zero, ENNReal.ofReal_zero, zero_mul, zero_le]
    have hp𝔅 : p.2 ∈ 𝔅 := hN.norm_lieForm_smul_lt hc hX hL hm hp ht
    rw [Set.indicator_of_mem hp𝔅]
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal (hN.stageDensity_le hc hX hL hm hp)) ?_
    refine (mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 ?_)).trans
      (le_iSup₂ (f := fun B _ ↦ F (hX.stageMap hL 𝔫 m hm V (p.1, B))) p.2 hp𝔅)
    have h₁ := hX.stageFactor_mem_Icc hL 𝔫 m hm
      (ℓ.stageFieldData P.toOperationParams X _ hm V (hX.stageMap hL 𝔫 m hm V p))
    have h₂ := hX.stageDeviationTest_mem_Icc hL 𝔫 m hm
      (ℓ.stageFieldData P.toOperationParams X _ hm V (hX.stageMap hL 𝔫 m hm V p))
    have h₃ := hX.stageCoordinateTest_mem_Icc hL 𝔫 m hm
      (ℓ.stageFieldData P.toOperationParams X _ hm V (hX.stageMap hL 𝔫 m hm V p))
    exact (mul_le_of_le_one_left h₃.1 ((mul_le_of_le_one_left h₂.1 h₁.2).trans h₂.2)).trans h₃.2
  -- the integral over the coordinates at fixed `W`
  have hin : ∀ S : ℝ≥0∞, ∫⁻ B, 𝔅.indicator (fun _ ↦
        ENNReal.ofReal (𝔫.g (P.oldOrder n + m) ^ (s * d) * J) * S) B ≤
      ENNReal.ofReal J * (ENNReal.ofReal (P.δ' (P.oldOrder n + m) ^ d) * ω) ^ s * S := by
    intro S
    rw [lintegral_indicator h𝔅, setLIntegral_const]
    have hvol := volume_setOf_norm_lieForm_smul_lt_le (hG := 𝔫.cubeTest.hG)
      (T := (ℓ.stageCoordinateSets P.toOperationParams X (P.oldOrder n + m) hm).starBonds) hg hδ
    rw [card_starBonds_stageCoordinateSets, ← hs] at hvol
    refine (mul_le_mul' le_rfl hvol).trans_eq ?_
    rw [ENNReal.ofReal_mul (pow_nonneg hg.le _), mul_pow, mul_pow, ← ENNReal.ofReal_pow
      (by positivity), ← ENNReal.ofReal_pow (by positivity), ← pow_mul, ← pow_mul, div_pow,
      mul_comm d s]
    have h1 : ENNReal.ofReal (𝔫.g (P.oldOrder n + m) ^ (s * d)) * ENNReal.ofReal
        (P.δ' (P.oldOrder n + m) ^ (s * d) / 𝔫.g (P.oldOrder n + m) ^ (s * d)) =
        ENNReal.ofReal (P.δ' (P.oldOrder n + m) ^ (s * d)) := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hg.le _), mul_div_cancel₀ _ (pow_pos hg _).ne']
    rw [← h1]
    ring
  calc ∫⁻ v, f v ∂(Measure.pi fun _ ↦ haar G)
      = ∫⁻ v, (hX.stageImage hL 𝔫 m hm V).indicator f v ∂(Measure.pi fun _ ↦ haar G) := by
        rw [hsupp]
    _ ≤ ∫⁻ v in hX.stageImage hL 𝔫 m hm V, f v ∂(Measure.pi fun _ ↦ haar G) :=
        lintegral_indicator_le _ _
    _ = ∫⁻ p in hX.stageCoordinateDomain hL 𝔫 m hm V,
          ENNReal.ofReal (hX.stageDensity hL 𝔫 m hm V p) * f (hX.stageMap hL 𝔫 m hm V p)
          ∂((Measure.pi fun _ ↦ haar G).prod volume) :=
        ((hN.isChangeOfVariables hc hX hL hm V).lintegral_comp hdens hfm.aemeasurable).symm
    _ ≤ ∫⁻ p in hX.stageCoordinateDomain hL 𝔫 m hm V,
          𝔅.indicator (fun _ ↦ ENNReal.ofReal (𝔫.g (P.oldOrder n + m) ^ (s * d) * J) *
            ⨆ B ∈ 𝔅, F (hX.stageMap hL 𝔫 m hm V (p.1, B))) p.2
          ∂((Measure.pi fun _ ↦ haar G).prod volume) := setLIntegral_mono' hD hpt
    _ ≤ ∫⁻ W in hX.stageFactorSet hL 𝔫 m hm V,
          ∫⁻ B in ℓ.stageCoordinateBall P X 𝔫 m hm,
            𝔅.indicator (fun _ ↦ ENNReal.ofReal (𝔫.g (P.oldOrder n + m) ^ (s * d) * J) *
              ⨆ B ∈ 𝔅, F (hX.stageMap hL 𝔫 m hm V (W, B))) B
          ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
        rw [Label.IsSmallOld.stageCoordinateDomain, ← Measure.prod_restrict]
        exact lintegral_prod_le _
    _ ≤ ∫⁻ W in hX.stageFactorSet hL 𝔫 m hm V,
          ENNReal.ofReal J * (ENNReal.ofReal (P.δ' (P.oldOrder n + m) ^ d) * ω) ^ s *
            ⨆ B ∈ 𝔅, F (hX.stageMap hL 𝔫 m hm V (W, B)) ∂(Measure.pi fun _ ↦ haar G) :=
        lintegral_mono fun W ↦ (setLIntegral_le_lintegral _ _).trans (hin _)
    _ = _ := lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.pow_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          Metric.isBounded_ball.measure_lt_top.ne)))

end MinimiserConstants

end CoreLean.WilsonLoop

end

end
