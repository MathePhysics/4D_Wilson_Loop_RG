module

public import CoreLean.WilsonLoop.Core.ComponentConfigsGauge
public import CoreLean.WilsonLoop.Core.OperationFailures
public import CoreLean.WilsonLoop.Core.StageGaugeGroups
public import CoreLean.WilsonLoop.Core.ZetaProduct

/-!
# The averaged product of the operation at a failed factor

The product `P_X` of the operation (Core, `def:r-operation`(i)) contains the averages `θ̄_j` of the weights `𝗀_j ψ_j` over the groups `𝒢_j`. Here the lower bound of the action at a failed factor
(`prop:operation-failures`) becomes a bound of `1 - P_X` at every point (Core, the proof of `lem:untreated-factor`, steps (1), (3), (4)).

The points of `D_j` outside `𝖯_j` are fixed by `𝒢_j`, so that the exponential of the gauge fixing at them can be taken at the given data, before the average. Hence the bound holds at every point, and no
integral over the groups is left in it.

* `Label.StageOrbit`: the data which arise by transformations of the first stages.
* `Label.IsSmallOld.exists_stageOrbit_passed`: where the averages do not vanish, the weights do not vanish at transformed data.
* `Label.IsSmallOld.stageRestWeight`: the gauge fixing at the points of `D_j` outside `𝖯_j`.
* `Label.IsSmallOld.one_sub_operationAverageProduct_mul_le`: the bound.
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

/-- **An average with a weight of the integral one**: `(1 - ∫ g t) w ≤ b + c` for `g ≥ 0`, `0 ≤ t ≤ 1`, if `w g (1 - t) ≤ b + c g` at every point. -/
theorem one_sub_integral_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ] {g t : α → ℝ} (hg : ∀ u, 0 ≤ g u) (ht : ∀ u, t u ∈ Set.Icc (0 : ℝ) 1) (hg1 : ∫ u, g u ∂μ = 1)
    (hgt : AEStronglyMeasurable (fun u ↦ g u * t u) μ) {w b c : ℝ} (h : ∀ u, w * (g u - g u * t u) ≤ b + c * g u) : (1 - ∫ u, g u * t u ∂μ) * w ≤ b + c := by
  have hgi : Integrable g μ := integrable_of_integral_eq_one hg1
  have hgti : Integrable (fun u ↦ g u * t u) μ := hgi.mono' hgt (.of_forall fun u ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (hg u) (ht u).1)]
    exact mul_le_of_le_one_right (hg u) (ht u).2)
  calc (1 - ∫ u, g u * t u ∂μ) * w = ∫ u, w * (g u - g u * t u) ∂μ := by rw [integral_const_mul, integral_sub hgi hgti, hg1, mul_comm]
    _ ≤ ∫ u, (b + c * g u) ∂μ := integral_mono ((hgi.sub hgti).const_mul w) ((integrable_const _).add (hgi.const_mul _)) h
    _ = b + c := by rw [integral_add (integrable_const _) (hgi.const_mul _), integral_const_mul, hg1, integral_const, probReal_univ, one_smul, mul_one]

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}

namespace Label

/-- **The data which arise from `V` by transformations of the groups `𝒢_{h+m}` of the stages `m < k`.** -/
inductive StageOrbit (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (V : Data G C.toScales) (k : ℕ) : Data G C.toScales → Prop
  | refl : StageOrbit ℓ P X V k V
  | step {V' : Data G C.toScales} (m : ℕ) (hm : P.oldOrder n + m < n) (hmk : m < k) (u : ℓ.stageGaugeSites P.toOperationParams X (P.oldOrder n + m) hm → G.carrier) :
      StageOrbit ℓ P X V k V' → StageOrbit ℓ P X V k (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + m) hm u V')

namespace StageOrbit

variable {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {V V' : Data G C.toScales} {k k' : ℕ}

omit [NeZero N] in
theorem mono (h : ℓ.StageOrbit P X V k V') (hk : k ≤ k') : ℓ.StageOrbit P X V k' V' := by
  induction h with
  | refl => exact .refl
  | step m hm hmk u _ ih => exact .step m hm (hmk.trans_le hk) u ih

omit [NeZero N] in
/-- A function which is invariant under the groups has the same value at the transformed data. -/
theorem apply_eq (h : ℓ.StageOrbit P X V k V') {α : Type*} {F : Data G C.toScales → α}
    (hF : ∀ m (hm : P.oldOrder n + m < n), m < k → ℓ.IsStageInvariant P.toOperationParams X (P.oldOrder n + m) hm F) : F V' = F V := by
  induction h with
  | refl => rfl
  | step m hm hmk u _ ih => exact (hF m hm hmk u _).trans ih

/-- The configurations of the component at the transformed data have the same actions. -/
theorem exists_componentConfigs (h : ℓ.StageOrbit P X V k V') (hX : ℓ.IsSmallOld P.toOperationParams X) {c : DensityConstants C G} {heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k} {a : ℝ}
    {U : GField G C.size} (hU : U ∈ ℓ.componentConfigs X c heM₁ a V) :
    ∃ U' ∈ ℓ.componentConfigs X c heM₁ a V', ∀ w Q, regionAction w Q U'.toConfig = regionAction w Q U.toConfig := by
  induction h with
  | refl => exact ⟨U, hU, fun _ _ ↦ rfl⟩
  | step m hm hmk u _ ih =>
    obtain ⟨U', hU', h⟩ := ih
    exact ⟨_, hX.gauge_mem_componentConfigs hU' hm u, fun w Q ↦ (regionAction_gauge w Q U' _).trans (h w Q)⟩

end StageOrbit

variable (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)

/-- **The points of `T^{(j+1)}` in `D_j` outside `𝖯_j`**, `j = h + m`: the points at which the step to the order `j + 1` fixes the gauge. -/
def stageRestPoints (m : ℕ) (hm : P.oldOrder n + m < n) : Finset (C.cells (P.oldOrder n + m + 1) (hm.trans_le ℓ.ord_le)).Idx :=
  (C.cells _ (hm.trans_le ℓ.ord_le)).pointsIn (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m)) \ ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm

/-- **The gauge fixing `χ_Ax e^{-𝐆/g_j²}` at the points of `D_j` outside `𝖯_j`**, without its normalisation. -/
def stageRestWeight (m : ℕ) (hm : P.oldOrder n + m < n) (V : GField G (C.cellNum (P.oldOrder n + m))) : ℝ :=
  𝔫.𝔱.axialCutoff _ (hm.trans_le ℓ.ord_le) (𝔫.ε (P.oldOrder n + m)).toReal (ℓ.stageRestPoints P X m hm) V *
    Real.exp (-(1 / 𝔫.g (P.oldOrder n + m) ^ 2) * 𝔫.𝔱.gaugeFixingFunction _ (hm.trans_le ℓ.ord_le) (ℓ.stageRestPoints P X m hm) V)

variable {ℓ P X 𝔫}

omit [CompactSpace G.carrier] in
theorem stageRestWeight_mem_Icc (m : ℕ) (hm : P.oldOrder n + m < n) (V : GField G (C.cellNum (P.oldOrder n + m))) : ℓ.stageRestWeight P X 𝔫 m hm V ∈ Set.Icc (0 : ℝ) 1 := by
  refine unitInterval.mul_mem ⟨𝔫.𝔱.axialCutoff_nonneg _ _ _ _ _, 𝔫.𝔱.axialCutoff_le_one _ _ _ _ _⟩ ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 ?_⟩
  rw [neg_mul]
  exact neg_nonpos.2 (mul_nonneg (by positivity) (𝔫.𝔱.gaugeFixingFunction_nonneg _ _ _ _))

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)

omit [CompactSpace G.carrier] in
/-- The transformations of the stage fix the gauge fixing at the points outside `𝖯_j`. -/
theorem stageRestWeight_gauge (m : ℕ) (hm : P.oldOrder n + m < n) (u : ℓ.stageGaugeSites P.toOperationParams X (P.oldOrder n + m) hm → G.carrier) (V : GField G (C.cellNum (P.oldOrder n + m))) :
    ℓ.stageRestWeight P X 𝔫 m hm (V.gauge (C.extendOne _ (hm.trans_le ℓ.ord_le) (ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm) u)) = ℓ.stageRestWeight P X 𝔫 m hm V := by
  have h : ∀ z ∈ C.offCentrePoints _ (hm.trans_le ℓ.ord_le) (ℓ.stageRestPoints P X m hm),
      C.extendOne _ (hm.trans_le ℓ.ord_le) (ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm) u (C.blockCentre _ (hm.trans_le ℓ.ord_le) z) =
        C.extendOne _ (hm.trans_le ℓ.ord_le) (ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm) u z := fun z hz ↦ by
    rw [Scales.extendOne_blockCentre, Scales.extendOne_apply_of_notMem]
    exact fun h ↦ (mem_sdiff.1 (Scales.mem_offCentrePoints.1 hz).1).2 (Scales.mem_offCentrePoints.1 h).1
  rw [stageRestWeight, stageRestWeight, 𝔫.𝔱.axialCutoff_gauge_of_blockCentre _ _ _ h, 𝔫.𝔱.gaugeFixingFunction_gauge_of_blockCentre _ _ h]

variable (𝔫) in
/-- **The factors of `Π^Θ_X` before the stage `k` do not vanish**, at the data `V` and the outer variables `A`. -/
structure WeightsPassed (A : (j : ℕ) → Form1 N (C.cellNum j)) (V : Data G C.toScales) (k : ℕ) : Prop where
  cascade : hX.cascadeFunction hL 𝔫 0 V ≠ 0
  stageFactor : ∀ m (hm : P.oldOrder n + m < n), m < k → hX.stageFactor hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0
  weight : ∀ m (hm : P.oldOrder n + m < n), m < k → hX.stageWeight hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A (P.oldOrder n + m)) ≠ 0

variable {hX hL} {A : (j : ℕ) → Form1 N (C.cellNum j)} {V : Data G C.toScales} {k : ℕ} {B₃ : ℝ}

omit [NeZero N] in
theorem WeightsPassed.stagesPassed (h : hX.WeightsPassed 𝔫 hL A V k) : hX.StagesPassed hL 𝔫 V k where
  cascade := h.cascade
  stageFactor := h.stageFactor
  deviation m hm hmk := left_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul (h.weight m hm hmk)))
  coordinate m hm hmk := right_ne_zero_of_mul (right_ne_zero_of_mul (h.weight m hm hmk))

/-- The transformations of a stage `m ≥ k` keep the factors before the stage `k`. -/
theorem WeightsPassed.stageGaugeTransform (H : hX.StagesMinimal hL 𝔫 B₃) (h : hX.WeightsPassed 𝔫 hL A V k) {m : ℕ} (hm : P.oldOrder n + m < n) (hkm : k ≤ m)
    (u : ℓ.stageGaugeSites P.toOperationParams X (P.oldOrder n + m) hm → G.carrier) : hX.WeightsPassed 𝔫 hL A (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + m) hm u V) k where
  cascade := ne_of_eq_of_ne (isStageInvariant_cascadeFunction (H 0) _ hm u V) h.cascade
  stageFactor i hi hik := ne_of_eq_of_ne (isStageInvariant_stageFactor (H (i + 1)) _ hm hi u V) (h.stageFactor i hi hik)
  weight i hi hik := ne_of_eq_of_ne (isStageInvariant_stageWeight (H (i + 1)) _ hm hi (by omega) _ u V) (h.weight i hi hik)

/-- **Where the averages `θ̄_j` of the stages before `k` do not vanish, the weights `𝗀_j ψ_j` do not vanish at data which arise by transformations of these stages** (Core, the proof of
`lem:untreated-factor`, step (3)). -/
theorem exists_stageOrbit_passed (H : hX.StagesMinimal hL 𝔫 B₃) (h0 : hX.cascadeFunction hL 𝔫 0 V ≠ 0)
    (hφ : ∀ m (hm : P.oldOrder n + m < n), m < k → hX.stageFactor hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0)
    (hθ : ∀ m (hm : P.oldOrder n + m < n), m < k → hX.stageGaugeAverage hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A (P.oldOrder n + m)) ≠ 0) :
    ∃ V', ℓ.StageOrbit P X V k V' ∧ hX.WeightsPassed 𝔫 hL A V' k := by
  induction k with
  | zero => exact ⟨V, .refl, h0, fun _ _ h ↦ absurd h (Nat.not_lt_zero _), fun _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨V', hV', hp⟩ := ih (fun m hm hmk ↦ hφ m hm (hmk.trans k.lt_succ_self)) (fun m hm hmk ↦ hθ m hm (hmk.trans k.lt_succ_self))
    by_cases hk : P.oldOrder n + k < n
    · have h1 : hX.stageGaugeAverage hL 𝔫 k hk (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V' k) (A (P.oldOrder n + k)) ≠ 0 :=
        ne_of_eq_of_ne (hV'.apply_eq fun i hi _ ↦ hX.isStageInvariant_stageGaugeAverage hL 𝔫 (H (k + 1)) _ hi hk _) (hθ k hk k.lt_succ_self)
      obtain ⟨u, hu⟩ : ∃ u, hX.stageWeight hL 𝔫 k hk (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + k) hk u (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V' k)) (A (P.oldOrder n + k)) ≠ 0 := by
        by_contra! h
        refine h1 ?_
        unfold stageGaugeAverage
        simp only [h, integral_zero]
      have h2 := hp.stageGaugeTransform H hk le_rfl u
      refine ⟨_, .step k hk k.lt_succ_self u (hV'.mono k.le_succ), h2.cascade, fun m hm hmk ↦ ?_, fun m hm hmk ↦ ?_⟩
      · refine ne_of_eq_of_ne (isStageInvariant_stageFactor (H (m + 1)) _ hk hm u V') ?_
        exact ne_of_eq_of_ne (hV'.apply_eq fun i hi _ ↦ isStageInvariant_stageFactor (H (m + 1)) _ hi hm) (hφ m hm hmk)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hmk with h | rfl
        · exact h2.weight m hm h
        · rwa [stageData_stageGaugeTransform]
    · exact ⟨V', hV'.mono k.le_succ, hp.cascade, fun m hm _ ↦ hp.stageFactor m hm (by omega), fun m hm _ ↦ hp.weight m hm (by omega)⟩

omit [NeZero N] in
/-- The weight of the gauge fixing of a stage times that at the other points of `D_j` is at most its normalisation times the exponential at all points of `D_j`, and both cutoffs give that at all points. -/
theorem stageGaugeFixing_mul_stageRestWeight_le (m : ℕ) (hm : P.oldOrder n + m < n) (W : Data G C.toScales) :
    ℓ.stageGaugeFixing P.toOperationParams X 𝔫 (P.oldOrder n + m) hm W * ℓ.stageRestWeight P X 𝔫 m hm (W (P.oldOrder n + m)) ≤
      ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫 (P.oldOrder n + m) hm * Real.exp (-(1 / 𝔫.g (P.oldOrder n + m) ^ 2 *
        𝔫.𝔱.gaugeFixingFunction _ (hm.trans_le ℓ.ord_le) ((C.cells _ (hm.trans_le ℓ.ord_le)).pointsIn (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m))) (W (P.oldOrder n + m)))) := by
  have hsub : ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm ⊆
      (C.cells _ (hm.trans_le ℓ.ord_le)).pointsIn (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m)) := CubeGrid.pointsIn_mono inter_subset_left
  have hG : 𝔫.𝔱.gaugeFixingFunction _ (hm.trans_le ℓ.ord_le) (ℓ.stageRestPoints P X m hm) (W (P.oldOrder n + m)) +
      𝔫.𝔱.gaugeFixingFunction _ (hm.trans_le ℓ.ord_le) (ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm) (W (P.oldOrder n + m)) =
      𝔫.𝔱.gaugeFixingFunction _ (hm.trans_le ℓ.ord_le) ((C.cells _ (hm.trans_le ℓ.ord_le)).pointsIn (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m))) (W (P.oldOrder n + m)) := by
    rw [TransportRule.gaugeFixingFunction_eq_sum _ (ℓ.stageRestPoints P X m hm), TransportRule.gaugeFixingFunction_eq_sum _ (ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm),
      TransportRule.gaugeFixingFunction_eq_sum _ ((C.cells _ (hm.trans_le ℓ.ord_le)).pointsIn _)]
    exact sum_sdiff hsub
  rw [← hG, mul_add, neg_add, Real.exp_add]
  unfold stageGaugeFixing stageRestWeight TransportRule.gaugeFixingWeight stageGaugeFixingBound
  have h1 := 𝔫.𝔱.axialCutoff_le_one (hn := hm.trans_le ℓ.ord_le) _ (𝔫.ε (P.oldOrder n + m)).toReal (ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm) (W (P.oldOrder n + m))
  have h2 := 𝔫.𝔱.axialCutoff_le_one (hn := hm.trans_le ℓ.ord_le) _ (𝔫.ε (P.oldOrder n + m)).toReal (ℓ.stageRestPoints P X m hm) (W (P.oldOrder n + m))
  have h3 := 𝔫.𝔱.axialCutoff_nonneg (hn := hm.trans_le ℓ.ord_le) _ (𝔫.ε (P.oldOrder n + m)).toReal (ℓ.stageRestPoints P X m hm) (W (P.oldOrder n + m))
  have hz := inv_nonneg.2 (pow_nonneg (gaugeNormalisation_nonneg G (𝔫.g (P.oldOrder n + m)) (𝔫.ε (P.oldOrder n + m)).toReal) ((C.L ^ 4 - 1) * #(ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm)))
  rw [mul_assoc, neg_mul, neg_mul]
  refine mul_le_mul_of_nonneg_left ?_ hz
  calc _ = (𝔫.𝔱.axialCutoff _ (hm.trans_le ℓ.ord_le) (𝔫.ε (P.oldOrder n + m)).toReal (ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm) (W (P.oldOrder n + m)) *
        𝔫.𝔱.axialCutoff _ (hm.trans_le ℓ.ord_le) (𝔫.ε (P.oldOrder n + m)).toReal (ℓ.stageRestPoints P X m hm) (W (P.oldOrder n + m))) * _ := by ring
    _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (mul_le_one₀ h1 h3 h2) (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    _ = _ := one_mul _

omit [NeZero N] in
/-- Where the gauge fixing of a stage and that at the other points of `D_j` do not vanish, the cutoff at all points of `D_j` does not. -/
theorem axialCutoff_stageDomain_ne_zero {m : ℕ} {hm : P.oldOrder n + m < n} {W : Data G C.toScales} (h1 : ℓ.stageGaugeFixing P.toOperationParams X 𝔫 (P.oldOrder n + m) hm W ≠ 0)
    (h2 : ℓ.stageRestWeight P X 𝔫 m hm (W (P.oldOrder n + m)) ≠ 0) :
    𝔫.𝔱.axialCutoff _ (hm.trans_le ℓ.ord_le) (𝔫.ε (P.oldOrder n + m)).toReal ((C.cells _ (hm.trans_le ℓ.ord_le)).pointsIn (ℓ.stageDomain P.toOperationParams X (P.oldOrder n + m)))
      (W (P.oldOrder n + m)) ≠ 0 := by
  have h3 := 𝔫.𝔱.axialCutoff_ne_zero_iff.1 (left_ne_zero_of_mul (right_ne_zero_of_mul h1))
  have h4 := 𝔫.𝔱.axialCutoff_ne_zero_iff.1 (left_ne_zero_of_mul h2)
  refine 𝔫.𝔱.axialCutoff_ne_zero_iff.2 fun z hz ↦ ?_
  obtain ⟨h5, h6⟩ := Scales.mem_offCentrePoints.1 hz
  by_cases h : z ∈ C.offCentrePoints _ (hm.trans_le ℓ.ord_le) (ℓ.stageGaugePoints P.toOperationParams X (P.oldOrder n + m) hm)
  · exact h3 z h
  · exact h4 z (Scales.mem_offCentrePoints.2 ⟨mem_sdiff.2 ⟨h5, fun h7 ↦ h (Scales.mem_offCentrePoints.2 ⟨h7, h6⟩)⟩, h6⟩)

/-- **The average of a stage at a failure** (Core, the proof of `lem:untreated-factor`, step (4)): let the factors before the stage `m` not vanish at the data `V'`, and let `T ≤ x + G` hold at all data of the orbit
at which a factor fails first, with its term `G`. Then `(1 - θ̄_j) e^{-x}` times the gauge fixing at the points outside `𝖯_j` is at most `z_j^{-(L⁴-1)#𝖯_j} e^{-T} + 1 - χ^{(j)}_cpl`. -/
theorem one_sub_stageGaugeAverage_mul_le (H : hX.StagesMinimal hL 𝔫 B₃) {R : SignedPerm (Fin 4)} {s T x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : P.oldOrder n + m < n) (hε : 0 < (𝔫.ε (P.oldOrder n + m)).toReal)
    (hT : ∀ u Gj, hX.FailsFirst hL 𝔫 R s (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + m) hm u V) Gj → T ≤ x + Gj)
    (hp : hX.WeightsPassed 𝔫 hL A V m) (hφ : hX.stageFactor hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) ≠ 0) :
    (1 - hX.stageGaugeAverage hL 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A (P.oldOrder n + m))) *
        (Real.exp (-x) * ℓ.stageRestWeight P X 𝔫 m hm (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m (P.oldOrder n + m))) ≤
      ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫 (P.oldOrder n + m) hm * Real.exp (-T) + (1 - ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) hm (A (P.oldOrder n + m))) := by
  obtain ⟨W, hW⟩ : ∃ W, W = ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Real.exp (-x) * ℓ.stageRestWeight P X 𝔫 m hm (W (P.oldOrder n + m)) := ⟨_, rfl⟩
  obtain ⟨cp, hcp⟩ : ∃ cp, cp = ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) hm (A (P.oldOrder n + m)) := ⟨_, rfl⟩
  have hcp1 : cp ∈ Set.Icc (0 : ℝ) 1 := hcp ▸ stageOuterTest_mem_Icc _ hm _
  have hF := stageRestWeight_mem_Icc (ℓ := ℓ) (P := P) (X := X) (𝔫 := 𝔫) m hm (W (P.oldOrder n + m))
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg (Real.exp_pos _).le hF.1
  have hw1 : w ≤ 1 := hw ▸ mul_le_one₀ (Real.exp_le_one_iff.2 (neg_nonpos.2 hx)) hF.1 hF.2
  have hB := stageGaugeFixingBound_nonneg (ℓ := ℓ) (P := P.toOperationParams) (X := X) (𝔫 := 𝔫) (P.oldOrder n + m) hm
  have hq : Measurable fun u : ℓ.stageGaugeSites P.toOperationParams X (P.oldOrder n + m) hm → G.carrier ↦ (u, W) := measurable_prodMk_right
  have hm1 := (measurable_stageGaugeTransform (ℓ := ℓ) (P := P.toOperationParams) (X := X) (G := G) _ hm).comp hq
  rw [← hW, ← hw, ← hcp]
  refine one_sub_integral_mul_le (g := fun u ↦ ℓ.stageGaugeFixing P.toOperationParams X 𝔫 (P.oldOrder n + m) hm (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + m) hm u W))
    (t := fun u ↦ hX.stageTestFactor hL 𝔫 m hm (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + m) hm u W) (A (P.oldOrder n + m))) (fun u ↦ stageGaugeFixing_nonneg _ hm _) (fun u ↦ hX.stageTestFactor_mem_Icc hL 𝔫 m hm _ _) (integral_stageGaugeFixing W hε)
    ((hX.measurable_stageWeight hL 𝔫 m hm).comp (hm1.prodMk measurable_const)).aestronglyMeasurable fun u ↦ ?_
  obtain ⟨W', hW'⟩ : ∃ W', W' = ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + m) hm u W := ⟨_, rfl⟩
  have hW'' : ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr (ℓ.stageGaugeTransform P.toOperationParams X (P.oldOrder n + m) hm u V) m = W' := by
    rw [stageData_stageGaugeTransform, hW', hW]
  have hrest : ℓ.stageRestWeight P X 𝔫 m hm (W (P.oldOrder n + m)) = ℓ.stageRestWeight P X 𝔫 m hm (W' (P.oldOrder n + m)) := by
    rw [hW', stageGaugeTransform_apply_self, stageRestWeight_gauge]
  rw [← hW']
  have htu : hX.stageTestFactor hL 𝔫 m hm W' (A (P.oldOrder n + m)) = hX.stageDeviationTest hL 𝔫 m hm W' * cp * hX.stageCoordinateTest hL 𝔫 m hm W' := by rw [hcp]; rfl
  obtain ⟨g, hgu⟩ : ∃ g, g = ℓ.stageGaugeFixing P.toOperationParams X 𝔫 (P.oldOrder n + m) hm W' := ⟨_, rfl⟩
  obtain ⟨t, htt⟩ : ∃ t, t = hX.stageTestFactor hL 𝔫 m hm W' (A (P.oldOrder n + m)) := ⟨_, rfl⟩
  have hg0 : 0 ≤ g := hgu ▸ stageGaugeFixing_nonneg _ hm _
  have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := htt ▸ hX.stageTestFactor_mem_Icc hL 𝔫 m hm _ _
  rw [← hgu, ← htt]
  have h2 : 0 ≤ (1 - cp) * g := mul_nonneg (sub_nonneg.2 hcp1.2) hg0
  have h3 : 0 ≤ ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫 (P.oldOrder n + m) hm * Real.exp (-T) := mul_nonneg hB (Real.exp_pos _).le
  have hd := hX.stageDeviationTest_mem_Icc hL 𝔫 m hm W'
  have hc := hX.stageCoordinateTest_mem_Icc hL 𝔫 m hm W'
  by_cases h0 : w * g = 0
  · have e : w * (g - g * t) = (w * g) * (1 - t) := by ring
    rw [e, h0, zero_mul]
    exact add_nonneg h3 h2
  by_cases h1 : hX.stageDeviationTest hL 𝔫 m hm W' < 1 ∨ hX.stageCoordinateTest hL 𝔫 m hm W' < 1
  · -- a test of the stage fails
    have hr0 : ℓ.stageRestWeight P X 𝔫 m hm (W' (P.oldOrder n + m)) ≠ 0 := hrest ▸ right_ne_zero_of_mul (hw ▸ left_ne_zero_of_mul h0)
    have hq := hp.stageGaugeTransform H hm le_rfl u
    have hf := hT u _ (.stageTest m hm hq.stagesPassed (ne_of_eq_of_ne (isStageInvariant_stageFactor (H (m + 1)) _ hm hm u V) hφ)
      (hW''.symm ▸ axialCutoff_stageDomain_ne_zero (hgu ▸ right_ne_zero_of_mul h0) hr0) (hW''.symm ▸ h1))
    rw [hW''] at hf
    have h4 := stageGaugeFixing_mul_stageRestWeight_le (ℓ := ℓ) (P := P) (X := X) (𝔫 := 𝔫) m hm W'
    refine le_trans ?_ (le_add_of_nonneg_right h2)
    calc w * (g - g * t) ≤ w * g := mul_le_mul_of_nonneg_left (sub_le_self _ (mul_nonneg hg0 ht1.1)) hw0
      _ = Real.exp (-x) * (ℓ.stageGaugeFixing P.toOperationParams X 𝔫 (P.oldOrder n + m) hm W' * ℓ.stageRestWeight P X 𝔫 m hm (W' (P.oldOrder n + m))) := by rw [hw, hrest, hgu]; ring
      _ ≤ Real.exp (-x) * _ := mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le
      _ = ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫 (P.oldOrder n + m) hm * Real.exp (-(x + _)) := by rw [neg_add, Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hf)) hB
  · -- only the test of the outer variable can fail
    push Not at h1
    have e : t = cp := by rw [htt, htu, le_antisymm hd.2 h1.1, le_antisymm hc.2 h1.2, one_mul, mul_one]
    refine le_trans ?_ (le_add_of_nonneg_left h3)
    calc w * (g - g * t) = w * ((1 - cp) * g) := by rw [e]; ring
      _ ≤ 1 * ((1 - cp) * g) := mul_le_mul_of_nonneg_right hw1 h2
      _ = _ := one_mul _

/-- **The product `P_X` of the operation at a failure** (Core, the proof of `lem:untreated-factor`, steps (1), (3), (4)): let `T ≤ x + G` hold at all data which arise from `V` by transformations of the stages and
at which a factor of the operation fails first, with its term `G` of the gauge fixing. Then `(1 - P_X) e^{-x}`, times the gauge fixings at the points of the sets `D_j` outside `𝖯_j`, is at most a multiple of `e^{-T}`
and the sum of the failures `1 - χ^{(j)}_cpl` of the outer variables. -/
theorem one_sub_operationAverageProduct_mul_le (H : hX.StagesMinimal hL 𝔫 B₃) {R : SignedPerm (Fin 4)} {s T x : ℝ} (hx : 0 ≤ x) (hε : ∀ m, P.oldOrder n + m < n → 0 < (𝔫.ε (P.oldOrder n + m)).toReal)
    (hT : ∀ V' Gj, ℓ.StageOrbit P X V P.depth V' → hX.FailsFirst hL 𝔫 R s V' Gj → T ≤ x + Gj) :
    (1 - hX.operationAverageProduct hL 𝔫 R s V A) * (Real.exp (-x) * ∏ m : Fin P.depth,
        ℓ.stageRestWeight P X 𝔫 m (hX.isActive.oldOrder_add_lt m.2) (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m (P.oldOrder n + m))) ≤
      3 * Real.exp (-T) + ∑ m : Fin P.depth, ((1 + ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫 (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)) * Real.exp (-T) +
        (1 - ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2) (A (P.oldOrder n + m)))) := by
  have hlt : ∀ m : Fin P.depth, P.oldOrder n + m < n := fun m ↦ hX.isActive.oldOrder_add_lt m.2
  obtain ⟨F, hF⟩ : ∃ F : Fin P.depth → ℝ, F = fun m : Fin P.depth ↦ ℓ.stageRestWeight P X 𝔫 m (hlt m) (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m (P.oldOrder n + m)) := ⟨_, rfl⟩
  have hF1 : ∀ m, F m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ hF ▸ stageRestWeight_mem_Icc _ (hlt m) _
  obtain ⟨w, hw⟩ : ∃ w, w = Real.exp (-x) * ∏ m, F m := ⟨_, rfl⟩
  have hFp : ∏ m, F m ∈ Set.Icc (0 : ℝ) 1 := ⟨prod_nonneg fun m _ ↦ (hF1 m).1, prod_le_one₀ (fun m _ ↦ (hF1 m).1) fun m _ ↦ (hF1 m).2⟩
  have hw0 : 0 ≤ w := hw ▸ mul_nonneg (Real.exp_pos _).le hFp.1
  have hwx : w ≤ Real.exp (-x) := hw ▸ mul_le_of_le_one_right (Real.exp_pos _).le hFp.2
  have hwF : ∀ m, w ≤ Real.exp (-x) * F m := fun m ↦ hw ▸ mul_le_mul_of_nonneg_left
    ((mul_prod_erase univ F (mem_univ m)).symm.trans_le (mul_le_of_le_one_right (hF1 m).1 (prod_le_one₀ (fun i _ ↦ (hF1 i).1) fun i _ ↦ (hF1 i).2))) (Real.exp_pos _).le
  -- a factor of the kind without a term of the gauge fixing
  have act : ∀ {f : ℝ} {V'}, 0 ≤ f → ℓ.StageOrbit P X V P.depth V' → (f < 1 → hX.FailsFirst hL 𝔫 R s V' 0) → (1 - f) * w ≤ Real.exp (-T) := fun {f V'} hf0 hV' h ↦ by
    rcases lt_or_ge f 1 with h1 | h1
    · have h2 := hT V' 0 hV' (h h1)
      calc (1 - f) * w ≤ 1 * w := mul_le_mul_of_nonneg_right (sub_le_self _ hf0) hw0
        _ ≤ Real.exp (-x) := (one_mul w).trans_le hwx
        _ ≤ _ := Real.exp_le_exp.2 (by linarith only [h2])
    · exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h1) hw0).trans (Real.exp_pos _).le
  -- one factor more
  have grow : ∀ {p f b c : ℝ}, p ∈ Set.Icc (0 : ℝ) 1 → (1 - p) * w ≤ b → 0 ≤ c → (p ≠ 0 → (1 - f) * w ≤ c) → (1 - p * f) * w ≤ b + c := fun {p f b c} hp hb hc h ↦ by
    have e : (1 - p * f) * w = (1 - p) * w + p * ((1 - f) * w) := by ring
    rw [e]
    refine add_le_add hb ?_
    rcases eq_or_ne p 0 with h0 | h0
    · rw [h0, zero_mul]; exact hc
    · exact (mul_le_mul_of_nonneg_left (h h0) hp.1).trans (mul_le_of_le_one_left hc hp.2)
  obtain ⟨φ, hφ⟩ : ∃ φ : Fin P.depth → ℝ, φ = fun m : Fin P.depth ↦ hX.stageFactor hL 𝔫 m (hlt m) (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : Fin P.depth → ℝ, θ = fun m : Fin P.depth ↦ hX.stageGaugeAverage hL 𝔫 m (hlt m) (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V m) (A (P.oldOrder n + m)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin P.depth → ℝ, b = fun m : Fin P.depth ↦ (1 + ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫 (P.oldOrder n + m) (hlt m)) * Real.exp (-T) +
    (1 - ℓ.stageOuterTest X 𝔫 (P.oldOrder n + m) (hlt m) (A (P.oldOrder n + m))) := ⟨_, rfl⟩
  have hφ1 : ∀ m, φ m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ hφ ▸ hX.stageFactor_mem_Icc hL 𝔫 m (hlt m) _
  have hθ1 : ∀ m, θ m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ hθ ▸ hX.stageGaugeAverage_mem_Icc hL 𝔫 m (hlt m) _ _
  have h0I := hX.cascadeFunction_mem_Icc hL 𝔫 0 V
  -- the data at which the weights before the stage `k` do not vanish
  have orbit : ∀ k ≤ P.depth, hX.cascadeFunction hL 𝔫 0 V * ∏ m ∈ univ.filter (fun m : Fin P.depth ↦ (m : ℕ) < k), (φ m * θ m) ≠ 0 → ∃ V', ℓ.StageOrbit P X V k V' ∧ hX.WeightsPassed 𝔫 hL A V' k := fun k hk h ↦ by
    have h1 := prod_ne_zero_iff.1 (right_ne_zero_of_mul h)
    refine exists_stageOrbit_passed H (left_ne_zero_of_mul h) (fun m hm hmk ↦ ?_) fun m hm hmk ↦ ?_
    · have h2 := left_ne_zero_of_mul (h1 ⟨m, hmk.trans_le hk⟩ (mem_filter.2 ⟨mem_univ _, hmk⟩))
      rwa [hφ] at h2
    · have h2 := right_ne_zero_of_mul (h1 ⟨m, hmk.trans_le hk⟩ (mem_filter.2 ⟨mem_univ _, hmk⟩))
      rwa [hθ] at h2
  have hpI : ∀ k, hX.cascadeFunction hL 𝔫 0 V * ∏ m ∈ univ.filter (fun m : Fin P.depth ↦ (m : ℕ) < k), (φ m * θ m) ∈ Set.Icc (0 : ℝ) 1 := fun k ↦
    unitInterval.mul_mem h0I ⟨prod_nonneg fun m _ ↦ mul_nonneg (hφ1 m).1 (hθ1 m).1, prod_le_one₀ (fun m _ ↦ mul_nonneg (hφ1 m).1 (hθ1 m).1) fun m _ ↦ (unitInterval.mul_mem (hφ1 m) (hθ1 m)).2⟩
  -- the stages
  have hstages : ∀ k ≤ P.depth, (1 - hX.cascadeFunction hL 𝔫 0 V * ∏ m ∈ univ.filter (fun m : Fin P.depth ↦ (m : ℕ) < k), (φ m * θ m)) * w ≤ Real.exp (-T) + ∑ m ∈ univ.filter (fun m : Fin P.depth ↦ (m : ℕ) < k), b m := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.not_lt_zero, filter_false, prod_empty, sum_empty, mul_one, add_zero]
      exact act h0I.1 .refl .cascade
    | succ k ih =>
      intro hk
      have hk' : k < P.depth := hk
      have hs : (univ.filter fun m : Fin P.depth ↦ (m : ℕ) < k + 1) = insert ⟨k, hk'⟩ (univ.filter fun m : Fin P.depth ↦ (m : ℕ) < k) := by
        ext m
        simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
        omega
      have hn : (⟨k, hk'⟩ : Fin P.depth) ∉ univ.filter fun m : Fin P.depth ↦ (m : ℕ) < k := by simp
      rw [hs, prod_insert hn, sum_insert hn, mul_comm (φ _ * θ _), ← mul_assoc, ← mul_assoc]
      have hkn := hlt ⟨k, hk'⟩
      have step1 := grow (f := φ ⟨k, hk'⟩) (hpI k) (ih hk'.le) (Real.exp_pos (-T)).le fun h ↦ by
        obtain ⟨V', hV', hp⟩ := orbit k hk'.le h
        refine act (hφ1 _).1 (hV'.mono hk'.le) fun h1 ↦ .stageFactor k hkn hp.stagesPassed ?_
        rw [hφ] at h1
        exact lt_of_eq_of_lt (hV'.apply_eq fun i hi _ ↦ isStageInvariant_stageFactor (H (k + 1)) _ hi hkn) h1
      have hB := stageGaugeFixingBound_nonneg (ℓ := ℓ) (P := P.toOperationParams) (X := X) (𝔫 := 𝔫) (P.oldOrder n + k) hkn
      have hc0 : 0 ≤ ℓ.stageGaugeFixingBound P.toOperationParams X 𝔫 (P.oldOrder n + k) hkn * Real.exp (-T) + (1 - ℓ.stageOuterTest X 𝔫 (P.oldOrder n + k) hkn (A (P.oldOrder n + k))) :=
        add_nonneg (mul_nonneg hB (Real.exp_pos _).le) (sub_nonneg.2 (stageOuterTest_mem_Icc _ hkn _).2)
      have step2 := grow (f := θ ⟨k, hk'⟩) (unitInterval.mul_mem (hpI k) (hφ1 ⟨k, hk'⟩)) step1 hc0 fun h ↦ by
        obtain ⟨V', hV', hp⟩ := orbit k hk'.le (left_ne_zero_of_mul h)
        have h1 := right_ne_zero_of_mul h
        rw [hφ] at h1
        have h2 := one_sub_stageGaugeAverage_mul_le H (R := R) (s := s) hx hkn (hε k hkn) (fun u Gj hf ↦ hT _ Gj (.step k hkn hk' u (hV'.mono hk'.le)) hf) hp
          (ne_of_eq_of_ne (hV'.apply_eq fun i hi _ ↦ isStageInvariant_stageFactor (H (k + 1)) _ hi hkn) h1)
        have e1 : hX.stageGaugeAverage hL 𝔫 k hkn (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V' k) (A (P.oldOrder n + k)) = θ ⟨k, hk'⟩ := by
          rw [hθ]
          exact hV'.apply_eq fun i hi _ ↦ hX.isStageInvariant_stageGaugeAverage hL 𝔫 (H (k + 1)) _ hi hkn _
        have e2 : ℓ.stageRestWeight P X 𝔫 k hkn (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V' k (P.oldOrder n + k)) = F ⟨k, hk'⟩ := by
          rw [hF]
          exact hV'.apply_eq fun i hi hik ↦ isStageInvariant_stageData_apply_of_lt 𝔫.cubeTest.hr (Nat.add_lt_add_left hik _) k (ℓ.stageRestWeight P X 𝔫 k hkn)
        rw [e1, e2] at h2
        exact (mul_le_mul_of_nonneg_left (hwF _) (sub_nonneg.2 (hθ1 _).2)).trans h2
      refine step2.trans (le_of_eq ?_)
      rw [hb]
      ring
  have hall : (univ.filter fun m : Fin P.depth ↦ (m : ℕ) < P.depth) = univ := filter_true_of_mem fun m _ ↦ m.2
  have h1 := hstages P.depth le_rfl
  have horb := orbit P.depth le_rfl
  have hI := hpI P.depth
  rw [hall] at h1 horb hI
  -- the box
  have step1 := grow (f := ℓ.boxTestFactorAt P X 𝔫 (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n)) hI h1 (Real.exp_pos (-T)).le fun h ↦ by
    obtain ⟨V', hV', hp⟩ := horb h
    refine act (CubeTestParams.boxTestFactor_mem_Icc ..).1 hV' fun h2 ↦ .boxTest hp.stagesPassed ?_
    exact lt_of_eq_of_lt (hV'.apply_eq fun i hi _ ↦ isStageInvariant_stageData_apply_of_lt 𝔫.cubeTest.hr hi P.depth (ℓ.boxTestFactorAt P X 𝔫)) h2
  have hfl : hX.boxFluctuationFactor hL 𝔫 R s (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) ∈ Set.Icc (0 : ℝ) 1 := by
    classical
    unfold boxFluctuationFactor
    split_ifs
    · exact unitInterval.mul_mem (hX.boxFluctuationTest_mem_Icc hL R _ _) (ℓ.boxHalfFactor_mem_Icc P X 𝔫 R _ _)
    · exact unitInterval.zero_mem
  have step2 := grow (f := hX.boxFluctuationFactor hL 𝔫 R s (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth)) (unitInterval.mul_mem hI (CubeTestParams.boxTestFactor_mem_Icc ..)) step1
    (Real.exp_pos (-T)).le fun h ↦ by
    obtain ⟨V', hV', hp⟩ := horb (left_ne_zero_of_mul h)
    refine act hfl.1 hV' fun h2 ↦ .boxFluctuation hp.stagesPassed ?_ ?_
    · exact ne_of_eq_of_ne (hV'.apply_eq fun i hi _ ↦ isStageInvariant_stageData_apply_of_lt 𝔫.cubeTest.hr hi P.depth (ℓ.boxTestFactorAt P X 𝔫)) (right_ne_zero_of_mul h)
    · exact lt_of_eq_of_lt (hV'.apply_eq fun i hi _ ↦ hX.isStageInvariant_boxFluctuationFactor hL 𝔫 R s) h2
  have hP : hX.operationAverageProduct hL 𝔫 R s V A = hX.cascadeFunction hL 𝔫 0 V * (∏ m, (φ m * θ m)) * ℓ.boxTestFactorAt P X 𝔫 (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n) *
      hX.boxFluctuationFactor hL 𝔫 R s (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth) := by
    rw [hφ, hθ, operationAverageProduct, operationProduct, boxFactor_eq_mul_boxFluctuationFactor, ← mul_assoc]
  rw [hF] at hw
  rw [← hw, hP]
  refine step2.trans (le_of_eq ?_)
  rw [hb]
  ring

end IsSmallOld

end Label

end CoreLean.WilsonLoop

end

end
