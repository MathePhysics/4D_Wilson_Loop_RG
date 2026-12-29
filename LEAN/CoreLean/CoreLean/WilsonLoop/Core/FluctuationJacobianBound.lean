module

public import CoreLean.WilsonLoop.Core.FluctuationJacobianMeasurability
public import CoreLean.WilsonLoop.Core.JacobianFactor

/-!
# The Jacobian of the coordinates at zero, and bounds uniform in the reference field

The Jacobian `𝒥(V, B̃)` of `eq:jacobian` (`fluctJacobian`, Core
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:fluctuation-coordinates`(iii)) enters a step of
the renormalisation group divided by its value at `B̃ = 0` and multiplied by the factor `z` of the
central bonds at the reference field (`thm:step-identity`).  This file bounds
`|𝒥(V, B̃) / 𝒥(V, 0)|`, and `z(V) |𝒥(V, B̃) / 𝒥(V, 0)|`, by constants which depend neither on the
reference field `V` nor on `B̃`, for `‖B̃‖_∞ ≤ a_8`: by `IsCoordinateSetting.fluctJacobian_eq_div`,
`𝒥(V, B̃) = ∏_b σ(B̃(b)) ∏_c |det L q_c|⁻¹`, the maps `L q_c` being formed at `Ψ(V, B̃)`, and
`lem:jacobian-factor`(ii), (iv) bounds `|det L q_c|⁻¹` above and below by `L^{3d} e^{±d/3}` at every
such configuration (`centralFactor_le_of_isRealNearTrivial`,
`le_centralFactor_of_isRealNearTrivial`); the density `σ` is bounded on the ball `‖X‖ ≤ a_8`, a
compact subset of the ball `‖X‖ < log 2` where it is continuous, and `σ(0) > 0`.  At `B̃ = 0` the
coordinates are the reference field, because `D̃` vanishes to the second order
(`prop:unit-linearising`(ii)), so that `𝒥(V, 0) = σ₀^{#𝖻'^*} z(V)` with `σ₀ = σ(0)`.

## Main statements

* `CoreLean.WilsonLoop.exists_haarDensity_le`: `σ` is bounded on the closed balls `‖X‖ ≤ a` with
  `a < log 2`.
* `CoreLean.WilsonLoop.IsCoordinateSetting.centralFactor_glue_fluctCoord_le`,
  `IsCoordinateSetting.le_centralFactor_glue_fluctCoord`: the bounds of `lem:jacobian-factor` for
  the factor `z` of `𝖼'` at `Ψ(V, B̃)`.
* `CoreLean.WilsonLoop.IsCoordinateSetting.linearisedForm_zero`,
  `IsCoordinateSetting.fluctCoord_zero`: `B'_W(0) = 0`, and `Ψ(V, 0) = V` on `𝖻'`.
* `CoreLean.WilsonLoop.IsCoordinateSetting.fluctJacobian_zero`: `𝒥(V, 0) = σ₀^{#𝖻'^*} z(V)`.
* `CoreLean.WilsonLoop.exists_fluctJacobian_le`, `IsCoordinateSetting.le_fluctJacobian_zero`:
  `𝒥(V, B̃)` is bounded above, and `𝒥(V, 0)` below, uniformly.
* `CoreLean.WilsonLoop.IsCoordinateSetting.fluctJacobian_pos`: `𝒥(V, B̃) > 0`.
* `CoreLean.WilsonLoop.exists_abs_fluctJacobian_div_le`: `|𝒥(V, B̃) / 𝒥(V, 0)| ≤ C` for every gauge
  field `V` forming a setting of the coordinates and every `‖B̃‖_∞ ≤ a_8`.
* `CoreLean.WilsonLoop.exists_centralFactor_mul_abs_fluctJacobian_div_le`: the same for
  `z(V) |𝒥(V, B̃) / 𝒥(V, 0)|`.

## Implementation notes

* The bound of the product `z(V) |𝒥(V, B̃) / 𝒥(V, 0)|` does not use the cancellation of `z(V)`
  against `𝒥(V, 0) = σ₀^{#𝖻'^*} z(V)`: `z(V)` is bounded above and `𝒥(V, 0)` below.  The constant of
  the product is therefore `(L^{3d} e^{d/3})^{2 #𝖼'} (L^{3d} e^{-d/3})^{-#𝖼'} (M / σ₀)^{#𝖻'^*}`,
  cruder than with the cancellation, but uniform, which is all its users need.

## References

* Core, `thm:fluctuation-coordinates`(iii), `eq:jacobian`, `lem:jacobian-factor`(ii), (iv),
  `lem:haar-density`, `prop:unit-linearising`(ii), `thm:step-identity`, the proof of
  `lem:step-term`.
-/

@[expose] public section

open Module

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

open GaugeGroup GaugeGroup.LieSpace

namespace WilsonLoop

variable {G : GaugeGroup N} {hG : G.LieInput}

/-- **The density `σ` of `lem:haar-density` is bounded on the closed balls `‖X‖ ≤ a`, `a < log 2`**
(the norm of the matrices), by a nonnegative constant: such a ball is compact and lies in the ball
`‖X‖ < log 2` on which `σ` is continuous (`continuousOn_haarDensity`). -/
theorem exists_haarDensity_le [CompactSpace G.carrier] {a : ℝ} (ha : a < Real.log 2) :
    ∃ M, 0 ≤ M ∧ ∀ X : LieSpace hG, ‖val X‖ ≤ a → haarDensity hG X ≤ M := by
  have hK : IsCompact {X : LieSpace hG | ‖val X‖ ≤ a} := by
    have e : {X : LieSpace hG | ‖val X‖ ≤ a} = equivLieSub hG ⁻¹' Metric.closedBall 0 a := by
      ext X
      simp
    rw [e]
    exact (equivLieSub hG).toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 a)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((continuousOn_haarDensity hG).mono
    fun X hX ↦ (mem_chartBall hG).2 (lt_of_le_of_lt hX ha))
  exact ⟨max M 0, le_max_right _ _, fun X hX ↦
    ((le_abs_self _).trans (hM X hX)).trans (le_max_left _ _)⟩

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {S : CoordinateSets L m} {a₈ : ℝ}
  {F V : GField G (L * m)}

/-- **`B'_W(0) = 0`** (Core, `eq:fluctuation-coordinates`): the linearised form vanishes at
`B̃ = 0`, by the quadratic bound `‖D̃(B)(c)‖ ≤ C_ul ‖B‖²` of `prop:unit-linearising`(ii). -/
theorem IsCoordinateSetting.linearisedForm_zero {F₀ W : Config N (L * m)}
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (hS : IsCoordinateSetting G r S F₀ W) :
    linearisedForm hG r L S W 0 = 0 := by
  have h0 : ∀ c ∈ S.coarse, unitD r L W 0 c.1 c.2 = (0 : Form1 N m) c.1 c.2 := fun c hc ↦ by
    simpa using hS.norm_unitD_apply_le hr hL hm (B := 0)
      (by simpa using (unitFixedRadius_pos hr.pos hL.pos).le) hc
  rw [linearisedForm, map_zero, map_zero, unitLinearising_apply, unitH_congr h0, map_zero, sub_zero]

/-- **`Ψ(V, 0) = V` on `𝖻'`** (Core, `thm:fluctuation-coordinates`): at `B̃ = 0` the coordinates
are the reference field. -/
theorem IsCoordinateSetting.fluctCoord_zero (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (hS : IsCoordinateSetting G r S F.toConfig V.toConfig) :
    fluctCoord hG r L S V 0 = GField.restrict S.fine V := by
  funext b
  rw [fluctCoord_apply, linearisedField, hS.linearisedForm_zero hr hL hm]
  simp

/-- **The factor `z` of `𝖼'` at `Ψ(V, B̃)` is at most `(L^{3d} e^{d/3})^{#𝖼'}`** (Core,
`lem:jacobian-factor`(ii), (iv)), for `‖B̃‖_∞ ≤ a_8`
(`IsCoordinateSetting.isRealNearTrivial_glue_fluctCoord`). -/
theorem IsCoordinateSetting.centralFactor_glue_fluctCoord_le (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (hS : IsCoordinateSetting G r S F.toConfig V.toConfig)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {B : S.starBonds → LieSpace hG} (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    centralFactor hG r L (GField.glue S.fine (fluctCoord hG r L S V B) F).toConfig S.coarse ≤
      ((L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * Real.exp (finrank ℝ (LieSpace hG) / 3)) ^
        S.coarse.card :=
  centralFactor_le_of_isRealNearTrivial hG hr hL hm le_rfl
    (hS.isRealNearTrivial_glue_fluctCoord hr hL hm ha₈' hB)

/-- **The factor `z` of `𝖼'` at `Ψ(V, B̃)` is at least `(L^{3d} e^{-d/3})^{#𝖼'}`** (Core,
`lem:jacobian-factor`(ii), (iv)), for `‖B̃‖_∞ ≤ a_8`
(`IsCoordinateSetting.isRealNearTrivial_glue_fluctCoord`). -/
theorem IsCoordinateSetting.le_centralFactor_glue_fluctCoord (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) (hS : IsCoordinateSetting G r S F.toConfig V.toConfig)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {B : S.starBonds → LieSpace hG} (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    ((L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * Real.exp (-(finrank ℝ (LieSpace hG) / 3))) ^
        S.coarse.card ≤
      centralFactor hG r L (GField.glue S.fine (fluctCoord hG r L S V B) F).toConfig S.coarse :=
  le_centralFactor_of_isRealNearTrivial hG hr hL hm le_rfl
    (hS.isRealNearTrivial_glue_fluctCoord hr hL hm ha₈' hB)

variable [CompactSpace G.carrier]

/-- `𝒥(V, B̃) = ∏_b σ(B̃(b)) z(Ψ(V, B̃) ∪ F)` (`IsCoordinateSetting.fluctJacobian_eq_div`). -/
theorem IsCoordinateSetting.fluctJacobian_eq_mul_centralFactor (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 3 ≤ m) (hS : IsCoordinateSetting G r S F.toConfig V.toConfig)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {B : S.starBonds → LieSpace hG} (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    fluctJacobian hG r L S V.toConfig B = (∏ s, haarDensity hG (B s)) *
      centralFactor hG r L (GField.glue S.fine (fluctCoord hG r L S V B) F).toConfig S.coarse := by
  rw [hS.fluctJacobian_eq_div hr hL hm ha₈' hB, div_eq_mul_inv, centralFactor,
    ← Finset.prod_inv_distrib, Finset.prod_coe_sort S.coarse fun c ↦
      |LinearMap.det (unitQcLie hG r L (GField.glue S.fine (fluctCoord hG r L S V B) F).toConfig
        c)|⁻¹]

/-- **`𝒥|_{A=0} = σ₀^{#𝖻'^*} z(V)`** (Core, the proof of `thm:step-identity`: "At `A = 0` the
Jacobian is `σ₀^{#𝖻^*(Ω_{n+1})} z^{(n)}`"), for a gauge field `V` forming a setting of the
coordinates: `𝒥(V, B̃) = ∏_b σ(B̃(b)) z(Ψ(V, B̃) ∪ V)`
(`IsCoordinateSetting.fluctJacobian_eq_mul_centralFactor`) at `B̃ = 0`, where `Ψ(V, 0) = V`
(`IsCoordinateSetting.fluctCoord_zero`). -/
theorem IsCoordinateSetting.fluctJacobian_zero (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m)
    (hS : IsCoordinateSetting G r S F.toConfig V.toConfig) :
    fluctJacobian hG r L S V.toConfig 0 =
      haarDensityZero hG ^ Fintype.card S.starBonds * centralFactor hG r L V.toConfig S.coarse := by
  have : NeZero m := ⟨by omega⟩
  -- neither side depends on the fixed field, which may be `V` itself
  replace hS := hS.self
  have ha : (2 + 4 * (L : ℝ) ^ 3 * unitConst r L) * 0 ≤ unitFixedRadius r L := by
    rw [mul_zero]; exact (unitFixedRadius_pos hr.pos hL.pos).le
  rw [hS.fluctJacobian_eq_mul_centralFactor hr hL hm ha (by rw [map_zero, norm_zero]),
    hS.fluctCoord_zero hr hL (by omega),
    GField.glue_restrict_of_mem_extensions (GField.self_mem_extensions _ V)]
  simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, haarDensityZero_def]

variable (hG) in
/-- **`𝒥(V, B̃)` is bounded uniformly in the reference field and `B̃`** (Core,
`lem:jacobian-factor`(ii), (iv), `lem:haar-density`): there is a constant `C` with
`0 ≤ 𝒥(V, B̃) ≤ C` for every gauge field `V` forming a setting of the coordinates with a fixed field
`F` and every `B̃` with `‖B̃‖_∞ ≤ a_8`: `σ` is bounded on the ball `‖X‖ ≤ a_8`
(`exists_haarDensity_le`) and `z(Ψ(V, B̃) ∪ F) ≤ (L^{3d} e^{d/3})^{#𝖼'}`
(`IsCoordinateSetting.centralFactor_glue_fluctCoord_le`). -/
theorem exists_fluctJacobian_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    ∃ C, ∀ (F V : GField G (L * m)), IsCoordinateSetting G r S F.toConfig V.toConfig →
      ∀ B : S.starBonds → LieSpace hG, ‖lieForm hG S.starBonds B‖ ≤ a₈ →
        0 ≤ fluctJacobian hG r L S V.toConfig B ∧ fluctJacobian hG r L S V.toConfig B ≤ C := by
  obtain ⟨M, hM₀, hM⟩ := exists_haarDensity_le (hG := hG)
    (lt_log_two_of_mul_le_unitFixedRadius hr.pos hL.pos ha₈')
  refine ⟨M ^ Fintype.card S.starBonds * ((L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) *
    Real.exp (finrank ℝ (LieSpace hG) / 3)) ^ S.coarse.card, fun F V hS B hB ↦ ?_⟩
  rw [hS.fluctJacobian_eq_mul_centralFactor hr hL hm ha₈' hB]
  have hσ := Finset.prod_nonneg fun s (_ : s ∈ Finset.univ) ↦ haarDensity_nonneg hG (B s)
  refine ⟨mul_nonneg hσ (centralFactor_nonneg hG _), mul_le_mul ?_
    (hS.centralFactor_glue_fluctCoord_le hr hL (by omega) ha₈' hB) (centralFactor_nonneg hG _)
    (pow_nonneg hM₀ _)⟩
  refine (Finset.prod_le_prod₀ (fun s _ ↦ haarDensity_nonneg hG _) fun s _ ↦
    hM _ ((norm_val_le_norm_lieForm B s).trans hB)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ]

/-- **`𝒥(V, B̃) > 0`** (Core, `thm:fluctuation-coordinates`(iii), `eq:jacobian`,
`lem:jacobian-factor`(ii), (iv)), for a gauge field `V` forming a setting of the coordinates and
`‖B̃‖_∞ ≤ a_8`: `𝒥(V, B̃) = ∏_b σ(B̃(b)) z(Ψ(V, B̃) ∪ F)`
(`IsCoordinateSetting.fluctJacobian_eq_mul_centralFactor`), the density `σ` is positive on the
ball `‖X‖ < log 2` (`haarDensity_pos`), and `z ≥ (L^{3d} e^{-d/3})^{#𝖼'}`
(`IsCoordinateSetting.le_centralFactor_glue_fluctCoord`).  So the logarithm of the ratio
`𝒥 / 𝒥|_{A=0}` of `eq:fluctuation-weight` is defined. -/
theorem IsCoordinateSetting.fluctJacobian_pos (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m)
    (hS : IsCoordinateSetting G r S F.toConfig V.toConfig)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {B : S.starBonds → LieSpace hG} (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    0 < fluctJacobian hG r L S V.toConfig B := by
  rw [hS.fluctJacobian_eq_mul_centralFactor hr hL hm ha₈' hB]
  refine mul_pos (Finset.prod_pos fun s _ ↦ haarDensity_pos ((mem_chartBall hG).2 ?_))
    ((pow_pos (mul_pos (pow_pos (Nat.cast_pos.2 hL.pos) _) (Real.exp_pos _)) _).trans_le
      (hS.le_centralFactor_glue_fluctCoord hr hL (by omega) ha₈' hB))
  exact ((norm_val_le_norm_lieForm B s).trans hB).trans_lt
    (lt_log_two_of_mul_le_unitFixedRadius hr.pos hL.pos ha₈')

variable (hG) in
/-- **`𝒥(V, 0)` is bounded below uniformly in the reference field** (Core,
`lem:jacobian-factor`(ii), (iv)): `σ₀^{#𝖻'^*} (L^{3d} e^{-d/3})^{#𝖼'} ≤ 𝒥(V, 0)`, from
`𝒥(V, 0) = σ₀^{#𝖻'^*} z(V)` (`IsCoordinateSetting.fluctJacobian_zero`) and the lower bound of
`lem:jacobian-factor` at `V` (`IsRealCoordinateSetting.le_centralFactor`). -/
theorem IsCoordinateSetting.le_fluctJacobian_zero (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 3 ≤ m) (hS : IsCoordinateSetting G r S F.toConfig V.toConfig) :
    haarDensityZero hG ^ Fintype.card S.starBonds *
        ((L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * Real.exp (-(finrank ℝ (LieSpace hG) / 3))) ^
          S.coarse.card ≤ fluctJacobian hG r L S V.toConfig 0 := by
  have : NeZero m := ⟨by omega⟩
  rw [hS.fluctJacobian_zero hr hL hm]
  exact mul_le_mul_of_nonneg_left
    ((IsRealCoordinateSetting.of_gField hS).le_centralFactor hG hr hL (by omega))
    (pow_nonneg (haarDensityZero_pos hG).le _)

variable (hG) in
/-- **`|𝒥(V, B̃) / 𝒥(V, 0)|` is bounded uniformly in the reference field and `B̃`** (Core,
`lem:jacobian-factor`(ii), (iv), `lem:haar-density`; used in `thm:step-identity` and the proof of
`lem:step-term`): there is a constant `C` such that for every gauge field `V` forming a setting of
the coordinates with a fixed field `F` and every `B̃` with `‖B̃‖_∞ ≤ a_8`,
`|𝒥(V, B̃) / 𝒥(V, 0)| ≤ C` (`exists_fluctJacobian_le`,
`IsCoordinateSetting.le_fluctJacobian_zero`, `haarDensityZero_pos`). -/
theorem exists_abs_fluctJacobian_div_le (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    ∃ C, ∀ (F V : GField G (L * m)), IsCoordinateSetting G r S F.toConfig V.toConfig →
      ∀ B : S.starBonds → LieSpace hG, ‖lieForm hG S.starBonds B‖ ≤ a₈ →
        |fluctJacobian hG r L S V.toConfig B / fluctJacobian hG r L S V.toConfig 0| ≤ C := by
  obtain ⟨C, hC⟩ := exists_fluctJacobian_le (S := S) hG hr hL hm ha₈'
  set k := haarDensityZero hG ^ Fintype.card S.starBonds *
    ((L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * Real.exp (-(finrank ℝ (LieSpace hG) / 3))) ^
      S.coarse.card
  have hk : 0 < k := by have := haarDensityZero_pos hG; have := hL.pos; positivity
  refine ⟨C / k, fun F V hS B hB ↦ ?_⟩
  have h0 := hS.le_fluctJacobian_zero hG hr hL hm
  obtain ⟨hJ₀, hJ⟩ := hC F V hS B hB
  rw [abs_of_nonneg (div_nonneg hJ₀ (hk.trans_le h0).le)]
  exact div_le_div₀ (hJ₀.trans hJ) hJ hk h0

variable (hG) in
/-- **`z(V) |𝒥(V, B̃) / 𝒥(V, 0)|` is bounded uniformly in the reference field and `B̃`** (Core,
`lem:jacobian-factor`(ii), (iv), `lem:haar-density`, `thm:step-identity`): the factor `z` of the
central bonds `𝖼'` (`centralFactor`) at `V` is at most `(L^{3d} e^{d/3})^{#𝖼'}`
(`IsRealCoordinateSetting.centralFactor_le`), and `|𝒥(V, B̃) / 𝒥(V, 0)|` is bounded
(`exists_abs_fluctJacobian_div_le`). -/
theorem exists_centralFactor_mul_abs_fluctJacobian_div_le (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 3 ≤ m) (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    ∃ C, ∀ (F V : GField G (L * m)), IsCoordinateSetting G r S F.toConfig V.toConfig →
      ∀ B : S.starBonds → LieSpace hG, ‖lieForm hG S.starBonds B‖ ≤ a₈ →
        centralFactor hG r L V.toConfig S.coarse *
          |fluctJacobian hG r L S V.toConfig B / fluctJacobian hG r L S V.toConfig 0| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_fluctJacobian_div_le (S := S) hG hr hL hm ha₈'
  refine ⟨((L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * Real.exp (finrank ℝ (LieSpace hG) / 3)) ^
    S.coarse.card * C, fun F V hS B hB ↦ ?_⟩
  exact mul_le_mul ((IsRealCoordinateSetting.of_gField hS).centralFactor_le hG hr hL (by omega))
    (hC F V hS B hB) (abs_nonneg _) (by positivity)

end WilsonLoop

end CoreLean
