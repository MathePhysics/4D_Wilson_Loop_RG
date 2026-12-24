module

public import CoreLean.WilsonLoop.Core.FluctuationJacobianMeasurability
public import CoreLean.WilsonLoop.Core.JacobianFactor

@[expose] public section

/-!
# A bound of the Jacobian of the coordinates uniform in the reference field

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
compact subset of the ball `‖X‖ < log 2` where it is continuous, and `σ(0) > 0`.

## Main statements

* `CoreLean.WilsonLoop.exists_haarDensity_le`: `σ` is bounded on the closed balls `‖X‖ ≤ a` with
  `a < log 2`.
* `CoreLean.WilsonLoop.IsCoordinateSetting.centralFactor_glue_fluctCoord_le`,
  `IsCoordinateSetting.le_centralFactor_glue_fluctCoord`: the bounds of `lem:jacobian-factor` for
  the factor `z` of `𝖼'` at `Ψ(V, B̃)`.
* `CoreLean.WilsonLoop.exists_fluctJacobian_le`, `IsCoordinateSetting.le_fluctJacobian_zero`:
  `𝒥(V, B̃)` is bounded above, and `𝒥(V, 0)` below, uniformly.
* `CoreLean.WilsonLoop.IsCoordinateSetting.fluctJacobian_pos`: `𝒥(V, B̃) > 0`.
* `CoreLean.WilsonLoop.exists_abs_fluctJacobian_div_le`: `|𝒥(V, B̃) / 𝒥(V, 0)| ≤ C` for every gauge
  field `V` forming a setting of the coordinates and every `‖B̃‖_∞ ≤ a_8`.
* `CoreLean.WilsonLoop.exists_centralFactor_mul_abs_fluctJacobian_div_le`: the same for
  `z(V) |𝒥(V, B̃) / 𝒥(V, 0)|`.

## Implementation notes

* The bounds do not use `Ψ(V, 0) = V`: `𝒥(V, 0)` is bounded below by the lower bound of
  `lem:jacobian-factor` at `Ψ(V, 0)`, and `z(V)` above by its upper bound at `V`.  The constant of
  the product is therefore `(L^{3d} e^{d/3})^{2 #𝖼'} (L^{3d} e^{-d/3})^{-#𝖼'} (M / σ₀)^{#𝖻'^*}`,
  cruder than the exact cancellation `𝒥(V, 0) = σ₀^{#𝖻'^*} z(V)` of the Core, but uniform, which
  is all its users need.

## References

* Core, `thm:fluctuation-coordinates`(iii), `eq:jacobian`, `lem:jacobian-factor`(ii), (iv),
  `lem:haar-density`, `thm:step-identity`, the proof of `lem:step-term`.
-/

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
`lem:jacobian-factor`(ii), (iv)): `σ₀^{#𝖻'^*} (L^{3d} e^{-d/3})^{#𝖼'} ≤ 𝒥(V, 0)`, from the lower
bound of `lem:jacobian-factor` at `Ψ(V, 0)`
(`IsCoordinateSetting.le_centralFactor_glue_fluctCoord`).  The Core's
`𝒥(V, 0) = σ₀^{#𝖻'^*} z(V)` needs `Ψ(V, 0) = V`, which is not used here. -/
theorem IsCoordinateSetting.le_fluctJacobian_zero (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 3 ≤ m) (hS : IsCoordinateSetting G r S F.toConfig V.toConfig)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) (ha₈ : 0 ≤ a₈) :
    haarDensityZero hG ^ Fintype.card S.starBonds *
        ((L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * Real.exp (-(finrank ℝ (LieSpace hG) / 3))) ^
          S.coarse.card ≤ fluctJacobian hG r L S V.toConfig 0 := by
  have h0 : ‖lieForm hG S.starBonds 0‖ ≤ a₈ := by rwa [map_zero, norm_zero]
  rw [hS.fluctJacobian_eq_mul_centralFactor hr hL hm ha₈' h0]
  refine mul_le_mul (le_of_eq ?_) (hS.le_centralFactor_glue_fluctCoord hr hL (by omega) ha₈' h0)
    (by have := hL.pos; positivity) (Finset.prod_nonneg fun s _ ↦ haarDensity_nonneg hG _)
  simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, haarDensityZero_def]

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
  have ha₈ : 0 ≤ a₈ := (norm_nonneg _).trans hB
  have h0 := hS.le_fluctJacobian_zero hG hr hL hm ha₈' ha₈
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
