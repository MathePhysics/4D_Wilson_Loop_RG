module

public import CoreLean.WilsonLoop.Core.LocalisationNumbers
import CoreLean.WilsonLoop.Proof.LocalisationChartHolder

/-!
# Localisation numbers uniform in the cube test exponent

In stage 3 of [WL] `app:conditions`, the lower bound on the block size coming from the
walks and their rates can be fixed before the exponent `e` of the cube tests. The remaining
condition on `M = L^m` is `L² M_c ≤ M`, where `M_c = L^e`.

## Main definitions and statements

* `LocalisationNumbers.HasUniformData` fixes the walk data as `e` varies.
* `HasUniformData.isBlockSize_of_base` reduces the block condition at `e` to that at zero
  when `e + 2 ≤ m`.
* `LocalisationNumbers.IsChart` compares the constants of a chart with the numbers, and
  `HasCharts`, `HasHolderCharts` ask for such a chart at every step of positive order, the
  latter with a given Hölder exponent.
* `IsChart.radius_le`, `IsChart.bound_le` are the comparisons for the matrix ball.
* `exists_stepLocalisationChart_uniform_holder` chooses the charts with uniform data and the
  exponent `1 / 2`, and `exists_stepLocalisationChart_uniform` forgets the exponent.
* `HasCharts.holds_forMatrices` gives the field at all orders for the same choice of charts.
* `exists_holds_hasUniformData` gives the field at all orders with uniform data.

## Implementation notes

The critical scale changes the separation bound through `R₁` alone. Its correction uses
the walk size, which is already fixed. The extension to the matrix ball changes the
analytic constants and preserves the block data. Uniformity concerns the block data only,
leaving the regularity threshold free to depend on the cube test exponent.

## References

* [WL] `sec:localisation-expansion` (a)–(c), `app:conditions` (stage 3).
* Core `def:block-size`, `eq:block-size`, `lem:nearby-critical`, `lem:step-field`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.LocalisationNumbers

open RetainedSmallField

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- The walk data in Core `eq:block-size` are independent of the exponent of the cube
tests for fixed minimiser constants. The scale factor and rates are already fixed by
`data_L` and `data_rates`, so only `M_c` can vary among the block data. -/
def HasUniformData (LP : LocalisationNumbers G r L) : Prop :=
  ∀ K e, (LP.data K e).RW = (LP.data K 0).RW ∧ (LP.data K e).R₁ = (LP.data K 0).R₁ ∧
    (LP.data K e).Mw = (LP.data K 0).Mw

/-- At stage 3 of [WL] `app:conditions`, a block size at the base exponent works at
every exponent `e` with `e + 2 ≤ m`. This inequality supplies the second bound of Core
`eq:block-size`, and the other three bounds are independent of `e`. -/
theorem HasUniformData.isBlockSize_of_base {LP : LocalisationNumbers G r L}
    (hLP : LP.HasUniformData) (K : MinimiserConstants G r L) {e m : ℕ} {κ₁ : ℝ}
    (h : (LP.data K 0).IsBlockSize κ₁ (L ^ m)) (he : e + 2 ≤ m) :
    (LP.data K e).IsBlockSize κ₁ (L ^ m) := by
  obtain ⟨hW, hR, hw⟩ := hLP K e
  have h₀ := (LP.data K 0).blockSize_condition h
  unfold BlockSizeData.Condition at h₀
  rw [LP.data_L, LP.data_rates, Nat.cast_pow] at h₀
  refine ⟨⟨m, by rw [LP.data_L]⟩, ?_⟩
  conv_rhs => rw [← LP.data_L K e]
  apply BlockSizeData.Mstar_le
  unfold BlockSizeData.Condition
  rw [hW, hR, hw, LP.data_L, LP.data_rates, LP.data_Mc]
  refine ⟨h₀.1, ?_, h₀.2.2⟩
  rw [mul_comm, ← pow_add]
  exact pow_le_pow_right₀ (by exact_mod_cast K.one_lt_L.le : (1 : ℝ) ≤ L) he

/-- Extending the field of [WL] `sec:localisation-expansion` to matrices preserves the
block data of Core `def:block-size`. -/
@[simp] theorem forMatrices_data (P : LocalisationNumbers G r L) :
    P.forMatrices.data = P.data := rfl

/-- Numerical data satisfying the identities of Core `def:block-size` for use when
there is no cube system at this scale factor (Core `def:lattices`). -/
def trivialOf (hL : 3 ≤ L) : LocalisationNumbers G r L :=
  let ρ : BlockSizeRates := {
    δ₀ := 1, δ₂ := 1, δ₆ := 1, δac := 1, δD := 1, θΓ := 1, δU := 1, θU := 1, δI := 1
    δ₅ := 2⁻¹ ^ 21 * 1
    δ₀_pos := one_pos, δ₂_pos := one_pos, δ₆_pos := one_pos, δac_pos := one_pos
    δD_pos := one_pos, θΓ_pos := one_pos, δU_pos := one_pos, θU_pos := one_pos
    δI_pos := one_pos, δ₅_pos := by positivity }
  { rates := ρ, c₁₂ := 1, C₁₉ := 1, δ₅_eq := rfl, c₁₂_pos := one_pos
    C₁₉_nonneg := zero_le_one
    actionFluctuationRadius := fun _ ↦ 1, actionFluctuationRadius_pos := fun _ ↦ one_pos
    data := fun _ e ↦ ⟨L, hL, ρ, 200 * L, 1, 1, (L : ℝ) ^ e⟩
    threshold := fun _ _ ↦ 1
    data_rates := fun _ _ ↦ rfl, data_L := fun _ _ ↦ rfl, data_Mc := fun _ _ ↦ rfl
    threshold_pos := fun _ _ ↦ one_pos }

/-! ### Charts for the numbers -/

section Charts

variable {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L}
  {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
  {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ} {κ₁ : ℝ}

/-- The constants of the chart `D` of a step are those of the numbers `P` or better (Core
`prop:parameter-field`), and its field realises the block field on the ball of (a′) in [WL]
`sec:localisation-expansion`, taken for the numbers `P.forMatrices`. -/
structure IsChart (P : LocalisationNumbers G r L) (K : MinimiserConstants G r L)
    {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ} (D : StepLocalisationChart S hG κ₁) : Prop where
  /-- The rate of the chart is twice `δ₅`. -/
  rate : D.θ / 2 = P.rates.δ₅
  /-- The radius coefficient of the chart is at least `c₁₂`. -/
  radius : P.c₁₂ ≤ D.c₁₂
  /-- The bound of the chart is at most `C₁₉`. -/
  bound : D.C₁₉ ≤ P.C₁₉
  /-- The real identification (a′). -/
  realises : D.RealisesBlockField (P.forMatrices.moveRadius K κ₁)

/-- Every step of positive order in the setting of [WL] `sec:localisation-expansion` with the
numbers `P` has a chart with the constants of `P` (`IsChart`). -/
def HasCharts (P : LocalisationNumbers G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) : Prop :=
  ∀ (K : MinimiserConstants G r L) (e : ℕ) {C : CubeSystem} {H : HistoryTests C G} {n : ℕ}
    {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
    (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {κ₁ ε₁ : ℝ}, 1 ≤ n →
    S.IsLocalisationSetting K hr hG e (P.data K e) (P.threshold K e) κ₁ ε₁ →
      ∃ D : StepLocalisationChart S hG κ₁, P.IsChart K D

/-- `HasCharts` with charts whose block norms have the Hölder exponent `β` (Core
`def:block-bounds`). -/
def HasHolderCharts (P : LocalisationNumbers G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
    (β : ℝ) : Prop :=
  ∀ (K : MinimiserConstants G r L) (e : ℕ) {C : CubeSystem} {H : HistoryTests C G} {n : ℕ}
    {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
    (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {κ₁ ε₁ : ℝ}, 1 ≤ n →
    S.IsLocalisationSetting K hr hG e (P.data K e) (P.threshold K e) κ₁ ε₁ →
      ∃ D : StepLocalisationChart S hG κ₁, P.IsChart K D ∧ D.β = β

variable {P : LocalisationNumbers G r L}

theorem HasHolderCharts.hasCharts {β : ℝ} (h : P.HasHolderCharts hr hG β) : P.HasCharts hr hG :=
  fun K e _ _ _ _ _ _ S _ _ hn hS ↦ (h K e S hn hS).imp fun _ ↦ And.left

theorem forMatrices_fieldRadius_pos (P : LocalisationNumbers G r L) (κ : ℝ) :
    0 < P.forMatrices.fieldRadius κ :=
  mul_pos P.forMatrices.c₁₂_pos (Real.exp_pos _)

/-- The matrix ball of `P.forMatrices` satisfies the smallness condition of Core
`lem:step-field`(i) for the chart. -/
theorem IsChart.radius_le {D : StepLocalisationChart S hG κ₁} (hD : P.IsChart K D) :
    Real.exp (112 * κ₁) * (Real.sqrt N * P.forMatrices.fieldRadius κ₁) ≤ D.c₁₂ := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)
  rw [fieldRadius, forMatrices_c₁₂, ← mul_assoc (Real.sqrt N), mul_div_cancel₀ _ hN.ne',
    Real.exp_neg, mul_left_comm, mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  exact hD.radius

/-- The constant `C_𝐇` of [WL] `eq:localised-h-bound` for the numbers `P.forMatrices` bounds
that of the chart, including the factor `√N` of the projection to `𝔤^c`. -/
theorem IsChart.bound_le {D : StepLocalisationChart S hG κ₁} (hD : P.IsChart K D)
    (hL : C.L = L) :
    4 * D.C₁₉ * D.T.toContSeq.c1 (1 / 2) (D.θ / 2) * Real.exp (112 * κ₁) * Real.sqrt N ≤
      P.forMatrices.fieldConst κ₁ := by
  have heq : D.T.toContSeq.c1 (1 / 2) (D.θ / 2) = summationC1 L (1 / 2) P.rates.δ₅ := by
    rw [← summationC1_eq_c1, show D.T.toContSeq.L = L from D.L_eq.trans hL, hD.rate]
  rw [heq, mul_right_comm, mul_right_comm (4 * D.C₁₉), mul_assoc 4]
  have hC : D.C₁₉ * Real.sqrt N ≤ P.forMatrices.C₁₉ :=
    le_max_of_le_left (mul_le_mul_of_nonneg_right hD.bound (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hC (by norm_num)) (summationC1_nonneg _ _ _)) (Real.exp_pos _).le

/-- The field of a step of order zero ([WL] `sec:localisation-expansion`, "The step from order
zero") for the numbers `P.forMatrices`, with any data and threshold of the setting. -/
theorem exists_isLocalisationField_forMatrices_zero {ℓ : Label C 0} {hk : 0 < C.k}
    {σ : ℓ.StepChoice hk} {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ} {e : ℕ}
    {D : BlockSizeData} {c ε₁ : ℝ} (hS : S.IsLocalisationSetting K hr hG e D c κ₁ ε₁) (εᵣ : ℝ) :
    ∃ F, S.IsLocalisationField (Real.exp κ₁) (P.forMatrices.fieldRadius κ₁) εᵣ
      (P.forMatrices.fieldConst κ₁) F :=
  hS.exists_isLocalisationField_zero (P.forMatrices_fieldRadius_pos κ₁)
    (P.two_mul_exp_le_forMatrices_fieldConst K.L_pos (zero_le_one.trans hS.one_le_κ₁))

/-- Charts at positive order with the constants of `P` give the field of [WL]
`sec:localisation-expansion` (a)–(c) at every order for the numbers `P.forMatrices`. -/
theorem HasCharts.holds_forMatrices (h : P.HasCharts hr hG) : P.forMatrices.Holds hr hG := by
  intro K e C H n ℓ hk σ S κ₁ ε₁ hS
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact exists_isLocalisationField_forMatrices_zero hS _
  obtain ⟨D, hD⟩ := h K e S hn hS
  exact D.exists_isLocalisationField hD.radius_le (hD.bound_le hS.minimiserSetting.L_eq)
    (zero_lt_one.trans_le hS.one_le_κ₁) (P.forMatrices_fieldRadius_pos κ₁) hD.realises

end Charts

/-- The positive-order charts of [WL] `sec:localisation-expansion` (a′) with uniform block data
and the Hölder exponent `1 / 2` of the block norms (Core `def:block-bounds`). The walk exponent
and the separation of Core `lem:nearby-critical` are fixed before the cube tests. The real
identification holds on the intersection of the matrix ball with the ball for `K` of Core
`prop:action-fluctuation`. -/
theorem exists_stepLocalisationChart_uniform_holder [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∃ P : LocalisationNumbers G r L, P.HasUniformData ∧ P.HasHolderCharts hr hG (1 / 2) := by
  by_cases hodd : Odd L
  · let R₀ := Lattices.SeqDom.torus L hodd (by omega)
    obtain ⟨w₀, hcharts⟩ := exists_analyticLocalisationChart_holder hr hG R₀ hL
    obtain ⟨w, ρ, hw, hs⟩ := exists_criticalBall hG L w₀
    obtain ⟨W, c, rfl, hc, hchart⟩ := hcharts w hw
    choose a₈ d ha₈ hd hrealise using exists_realisesBlockField hr hG W hs
    let P : LocalisationNumbers G r L := {
      rates := W.rates, c₁₂ := W.c₁₂, C₁₉ := W.C₁₉
      δ₅_eq := W.δ₅_eq, c₁₂_pos := W.c₁₂_pos, C₁₉_nonneg := W.C₁₉_nonneg
      actionFluctuationRadius := a₈, actionFluctuationRadius_pos := ha₈
      data := fun _ ↦ W.criticalData ρ, threshold := fun K _ ↦ min (W.threshold c K) (d K)
      data_rates := fun _ _ ↦ rfl, data_L := fun _ _ ↦ rfl, data_Mc := fun _ _ ↦ rfl
      threshold_pos := fun K _ ↦ lt_min (W.threshold_pos hc K) (hd K) }
    -- The correction ρ / 27 / M_w in R₁ uses the fixed walk exponent w.
    refine ⟨P, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, ?_⟩
    intro K e C H n ℓ hk σ S κ₁ ε₁ hn h
    have h' : S.IsLocalisationSetting K hr hG e (W.data e) (P.threshold K e) κ₁ ε₁ :=
      { h with isBlockSize := (LocalisationWalkConstants.criticalData_spec
          (W := W) (ρ := ρ) h.isBlockSize).1 }
    obtain ⟨D, hD, hβ⟩ := hchart K e S hn (h'.mono (min_le_left _ _))
    exact ⟨D, { rate := congrArg (· / 2) hD.rate, radius := hD.radius.ge, bound := hD.bound.le
                realises := hrealise K e S hn (h.mono (min_le_right _ _)) D hD }, hβ⟩
  refine ⟨trivialOf (by omega), fun _ _ ↦ ⟨rfl, rfl, rfl⟩, ?_⟩
  intro K e C H n ℓ hk σ S κ₁ ε₁ hn hS
  exact (hodd (hS.minimiserSetting.L_eq ▸ C.odd_L)).elim

/-- `exists_stepLocalisationChart_uniform_holder` without the Hölder exponent ([WL]
`sec:localisation-expansion` (a′)). -/
theorem exists_stepLocalisationChart_uniform [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∃ P : LocalisationNumbers G r L, P.HasUniformData ∧ P.HasCharts hr hG :=
  (exists_stepLocalisationChart_uniform_holder hr hG hL).imp fun _ h ↦ ⟨h.1, h.2.hasCharts⟩

/-- The block data of `P.forMatrices` are uniform in the cube test exponent when those of `P`
are (Core `eq:block-size`). -/
theorem HasUniformData.forMatrices {P : LocalisationNumbers G r L} (h : P.HasUniformData) :
    P.forMatrices.HasUniformData := by
  simpa only [HasUniformData, forMatrices_data] using h

/-- Choose numbers for the field of [WL] `sec:localisation-expansion` (a)–(c), with
the real move restricted to `moveRadius`, so the same walk data work for all cube test
exponents in stage 3 of [WL] `app:conditions`. -/
theorem exists_holds_hasUniformData [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∃ LP : LocalisationNumbers G r L, LP.Holds hr hG ∧ LP.HasUniformData := by
  obtain ⟨P, hP, hchart⟩ := exists_stepLocalisationChart_uniform hr hG hL
  exact ⟨P.forMatrices, hchart.holds_forMatrices, hP.forMatrices⟩

end CoreLean.WilsonLoop.LocalisationNumbers
