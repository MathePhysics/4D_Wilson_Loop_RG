module

public import CoreLean.WilsonLoop.Core.RealNearTrivial
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Charpoly
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.Determinant

@[expose] public section

/-!
# The first factor of the Jacobian at a real configuration — `lem:jacobian-factor`(ii), (iv)

The first factor `∏_c (σ₀ |det(L q_c)|)⁻¹` of the Jacobian `eq:jacobian` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) depends on the configuration through the maps `q_c`.
Under the hypothesis of `lem:unit-average-bond` at a bond `c`, `q_c = L⁻⁴ (I + E_c) Ad_{u(z_c)}`
with `‖E_c‖ ≤ 1/4` (`exists_unitQc_eq`), so that `|det(L q_c)|⁻¹ = L^{3d} e^{𝗓_c}` with
`|𝗓_c| ≤ d/3`, `d = dim 𝔤` (`lem:jacobian-factor`(ii)).  This file proves this at a real
configuration, where the form `A` of the hypothesis has values in `𝔤` (`IsRealNearTrivial`) and
`L q_c` is a real linear map of `𝔤` (`unitQcLie`, `lem:jacobian-factor`(iv)), and bounds the factor
`z^{(n)}` of the central bonds (`centralFactor`) from above and below.

## Main definitions

* `CoreLean.WilsonLoop.realJacobianTerm hG r L V c`: the number `𝗓_c(V)` of `eq:jacobian-term` at a
  real configuration, `-log (L^{3d} |det (L q_c)|)`, with the determinant of the real linear map
  `L q_c` of `𝔤`.

## Main statements

* `CoreLean.WilsonLoop.IsRealNearTrivial.exists_unitQcLie_eq`: on `𝔤`,
  `L q_c = L⁻³ (I + E_c) Ad_{u(z_c)}` with a real linear map `E_c` of `𝔤` of norm at most `1/4` for
  the operator norm of the matrices, and `det (I + E_c) > 0`.
* `CoreLean.WilsonLoop.IsRealNearTrivial.exists_mul_abs_det_unitQcLie_eq`:
  `L^{3d} |det (L q_c)| = |det (I + E_c)|`, from `mul_abs_det_unitQcLie_eq_of_eq`.
* `CoreLean.WilsonLoop.IsRealNearTrivial.abs_realJacobianTerm_le`: `|𝗓_c| ≤ d/3`
  (`lem:jacobian-factor`(ii)).
* `CoreLean.WilsonLoop.inv_abs_det_unitQcLie_eq`: `|det(L q_c)|⁻¹ = L^{3d} e^{𝗓_c}`, and
  `neg_log_mul_abs_det_unitQcLie`: `-log (σ₀ |det(L q_c)|) = 3d log L - log σ₀ + 𝗓_c`
  (`lem:jacobian-factor`(ii), (iv)).
* `CoreLean.WilsonLoop.IsRealNearTrivial.mul_exp_neg_le_inv_abs_det_unitQcLie`,
  `IsRealNearTrivial.inv_abs_det_unitQcLie_le_mul_exp`:
  `L^{3d} e^{-d/3} ≤ |det(L q_c)|⁻¹ ≤ L^{3d} e^{d/3}`.
* `CoreLean.WilsonLoop.centralFactor_le_of_isRealNearTrivial`,
  `le_centralFactor_of_isRealNearTrivial`, `IsRealCoordinateSetting.centralFactor_le`,
  `IsRealCoordinateSetting.le_centralFactor`: the same bounds for the factor
  `z = ∏_{c ∈ s} |det(L q_c)|⁻¹` of the central bonds, to the power `#s`.

## Implementation notes

* **The real case.**  The Core defines `𝗓_c = -tr log (I + E_c)` with the series of the logarithm,
  for complex configurations, and the determinant of `L q_c` as a complex linear map of `𝔤^c`.  At
  a real configuration `E_c` is the complex linear extension of a real linear map of `𝔤`,
  `tr log (I + E_c)` is real and `det (I + E_c) = e^{tr log (I + E_c)} > 0`
  (`lem:jacobian-factor`(iv)); so `realJacobianTerm`, defined through the modulus of the real
  determinant, is the Core's `𝗓_c` there.  This agreement
  (`IsRealNearTrivial.jacobianTerm_eq_realJacobianTerm`) and the complex case ((i), (iii), (v))
  are in `Core/JacobianTerm.lean`.
* **The sign in (iv) is not stated.**  The Core's (iv) also says that the real determinant of
  `L q_c` on `𝔤` is positive.  By the factorisation (`IsRealNearTrivial.exists_unitQcLie_eq`) this
  needs `det (I + E_c) > 0`, which is proved there, and `det Ad_{u(z_c)} = 1` on `𝔤`, which holds
  under `[ConnectedSpace G.carrier]` and is left to the complex case.  The Jacobian `eq:jacobian`
  and `centralFactor` use only `|det(L q_c)|`.
* **`det Ad_{u(z_c)}`.**  The Core proves `det Ad_g = 1` from the connectedness of `G`.  The bounds
  need only `|det Ad_g| = 1` on `𝔤`, which holds because `Ad_g` is an isometry of `𝔤`
  (`LinearIsometryEquiv.abs_det_eq_one`), with no connectedness.
* **The norm.**  `‖E_c‖ ≤ 1/4` is the operator norm for the operator norm of the matrices
  (`Matrix.Norms.L2Operator`), as in the Core.  The space `LieSpace hG` carries the
  Hilbert–Schmidt norm, so the bound of `det (I + E_c)` is applied through the inclusion
  `LieSpace.val` into the matrices (`LinearMap.abs_log_abs_det_one_add_le_of_norm_comp_le`).

## References

* Core, `lem:jacobian-factor`(ii), (iv), `eq:jacobian-term`, `eq:jacobian`, `eq:step-constant`,
  `def:step-weights`(iii), `lem:unit-average-bond`(i), (iv).
-/

open Module

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

open GaugeGroup GaugeGroup.LieSpace

section RealJacobianTerm

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} (r : ℝ) (L : ℕ) [NeZero (L * m)]

/-- **The logarithm `𝗓_c` of the first factor of the Jacobian at a real configuration** (Core,
`eq:jacobian-term`, `lem:jacobian-factor`(ii), (iv)): `𝗓_c(V) = -log (L^{3d} |det(L q_c)|)`,
`d = dim 𝔤`, with the determinant of the real linear map `L q_c` of `𝔤` (`unitQcLie`), so that
`|det(L q_c)|⁻¹ = L^{3d} e^{𝗓_c}` (`inv_abs_det_unitQcLie_eq`).

The Core defines `𝗓_c = -tr log (I + E_c)` (`eq:jacobian-term`), with the series of the logarithm,
at complex configurations.  At a real configuration `E_c` is real, `det (I + E_c) > 0`, and
`-tr log (I + E_c) = -log det (I + E_c) = -log (L^{3d} |det(L q_c)|)`, `|det Ad_{u(z_c)}|` being
`1` (`lem:jacobian-factor`(iv)); so this is the Core's `𝗓_c` there
(`IsRealNearTrivial.jacobianTerm_eq_realJacobianTerm`, in `Core/JacobianTerm.lean`).

Where `det(L q_c) = 0` the value is the junk value `-log 0 = 0`; every theorem about
`realJacobianTerm` excludes that case. -/
def realJacobianTerm (V : Config N (L * m)) (c : Fin 4 × Site m) : ℝ :=
  -Real.log ((L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * |LinearMap.det (unitQcLie hG r L V c)|)

end RealJacobianTerm

variable {G : GaugeGroup N} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)}
  {c : Fin 4 × Site m} {ρ : ℝ}

/-! ### The factorisation `L q_c = L⁻³ (I + E_c) Ad_{u(z_c)}` on `𝔤` -/

/-- **`L q_c = L⁻³ (I + E_c) Ad_{u(z_c)}` on `𝔤`** (Core, the proof of `lem:jacobian-factor`(ii),
(iv)): under the hypothesis of `lem:unit-average-bond` at `c` with a form with values in `𝔤` and a
radius `ρ ≤ r_0²/(16 L³)`, twice the Core's (ledger #294), there are `w = u(z_c) ∈ G` and a real
linear map `E_c` of `𝔤` with `‖E_c X‖ ≤ ‖X‖/4` in the operator norm of the matrices such that the
real linear map `L q_c` of `𝔤` (`unitQcLie`) is `L⁻³ (I + E_c) Ad_w`; then `det (I + E_c) > 0`
(`LinearMap.det_one_sub_pos_of_norm_comp_le` at `-E_c`).  From `q_c = L⁻⁴ (I + E_c) Ad_w`
(`exists_unitQc_eq_of_lie`, where `E_c` preserves `𝔤`). -/
theorem IsRealNearTrivial.exists_unitQcLie_eq (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) (h : IsRealNearTrivial L G V c ρ)
    (hρ : ρ ≤ 2 * unitNearRadius r L) :
    ∃ (w : (Matrix (Fin N) (Fin N) ℂ)ˣ) (hw : w ∈ G.carrier) (E : LieSpace hG →ₗ[ℝ] LieSpace hG),
      (∀ X, ‖val (E X)‖ ≤ 1 / 4 * ‖val X‖) ∧ 0 < LinearMap.det (1 + E) ∧
      unitQcLie hG r L V c =
        ((L : ℝ) ^ 3)⁻¹ • ((1 + E) ∘ₗ ((adIsometry hG hw).toLinearEquiv : _ →ₗ[ℝ] _)) := by
  obtain ⟨u, A, h, hA⟩ := h
  obtain ⟨E, hE, hE𝔤, hq⟩ := exists_unitQc_eq_of_lie hG hr hL hm h hρ hA
  set w := u (unitCentralBond L c).2
  have hw : w ∈ G.carrier := h.apply_unitCentralBond_mem hL hm
  have hQ : Set.MapsTo ((L : ℂ) • unitQc r L V c) G.lie G.lie := fun Z hZ ↦ by
    rw [smul_apply, Nat.cast_smul_eq_nsmul]
    exact (lieSubmodule hG).nsmul_mem (h.unitQc_mapsTo_lie hG hr hL hm (hρ.trans (by
      linarith [unitNearRadius_le_unitRadius_div_32 hr.pos hL.pos, unitRadius_pos hr.pos hL.pos]))
      hA hZ) L
  set E' : LieSpace hG →ₗ[ℝ] LieSpace hG := compress hG (E.toLinearMap.restrictScalars ℝ)
  have hE' : ∀ X, val (E' X) = E (val X) :=
    val_compress_of_mapsTo (T := E.toLinearMap.restrictScalars ℝ) fun _ hZ ↦ hE𝔤 hZ
  have hE'le : ∀ X, ‖val (E' X)‖ ≤ 1 / 4 * ‖val X‖ := fun X ↦ by
    rw [hE']
    exact (E.le_opNorm _).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
  have hs : ∀ Y : Matrix (Fin N) (Fin N) ℂ, (L : ℂ) • ((L : ℂ) ^ 4)⁻¹ • Y = ((L : ℝ) ^ 3)⁻¹ • Y :=
    fun Y ↦ by
      have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
      rw [smul_smul, ← Complex.coe_smul]
      congr 1
      push_cast
      field_simp
  refine ⟨w, hw, E', hE'le, ?_, LinearMap.ext fun X ↦ LieSpace.ext ?_⟩
  · simpa using LinearMap.det_one_sub_pos_of_norm_comp_le (-E') val val_injective
      (by norm_num : (1 / 4 : ℝ) < 1) fun X ↦ by simpa using hE'le X
  · rw [unitQcLie, val_compress_of_mapsTo (T := (((L : ℂ) • unitQc r L V c :
      Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ).toLinearMap.restrictScalars ℝ)) hQ,
      LinearMap.smul_apply, map_smul, LinearMap.comp_apply, LinearMap.add_apply, map_add,
      one_apply_eq_self, hE', LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      val_adIsometry, LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe,
      smul_apply, hq, hs]

/-- **`L^{3d} |det(L q_c)| = |det (I + E)|`** whenever `L q_c = L⁻³ (I + E) Ad_w` on `𝔤` with
`w ∈ G`, `d = dim 𝔤`, the determinants being those of real linear maps of `𝔤`: `|det Ad_w| = 1` on
`𝔤`, `Ad_w` being an isometry of `𝔤` (`LinearIsometryEquiv.abs_det_eq_one`). -/
theorem mul_abs_det_unitQcLie_eq_of_eq (hG : G.LieInput) (hL : L ≠ 0)
    {w : (Matrix (Fin N) (Fin N) ℂ)ˣ} (hw : w ∈ G.carrier) {E : LieSpace hG →ₗ[ℝ] LieSpace hG}
    (key : unitQcLie hG r L V c =
      ((L : ℝ) ^ 3)⁻¹ • ((1 + E) ∘ₗ ((adIsometry hG hw).toLinearEquiv : _ →ₗ[ℝ] _))) :
    (L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * |LinearMap.det (unitQcLie hG r L V c)| =
      |LinearMap.det (1 + E)| := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL
  rw [key, LinearMap.det_smul, LinearMap.det_comp, abs_mul, abs_mul,
    LinearIsometryEquiv.abs_det_eq_one, mul_one, ← mul_assoc, abs_pow, abs_inv,
    abs_of_pos (by positivity : (0 : ℝ) < (L : ℝ) ^ 3), pow_mul, ← mul_pow,
    mul_inv_cancel₀ (pow_ne_zero _ hL0), one_pow, one_mul]

/-- **`L^{3d} |det(L q_c)| = |det (I + E_c)|`** (Core, the proof of `lem:jacobian-factor`(ii),
(iv)): under the hypothesis of `lem:unit-average-bond` at `c` with a form with values in `𝔤` and a
radius `ρ ≤ r_0²/(16 L³)`, twice the Core's (ledger #294), there is a real linear map `E_c` of `𝔤`
with `‖E_c X‖ ≤ ‖X‖/4` in the operator norm of the matrices such that
`L^{3d} |det(L q_c)| = |det (I + E_c)|`, `d = dim 𝔤`, the determinants being those of real linear
maps of `𝔤`: `L q_c = L⁻³ (I + E_c) Ad_{u(z_c)}` (`IsRealNearTrivial.exists_unitQcLie_eq`) and
`|det Ad_{u(z_c)}| = 1` on `𝔤`, `Ad_{u(z_c)}` being an isometry of `𝔤`
(`LinearIsometryEquiv.abs_det_eq_one`). -/
theorem IsRealNearTrivial.exists_mul_abs_det_unitQcLie_eq (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsRealNearTrivial L G V c ρ)
    (hρ : ρ ≤ 2 * unitNearRadius r L) :
    ∃ E : LieSpace hG →ₗ[ℝ] LieSpace hG, (∀ X, ‖val (E X)‖ ≤ 1 / 4 * ‖val X‖) ∧
      (L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * |LinearMap.det (unitQcLie hG r L V c)| =
        |LinearMap.det (1 + E)| := by
  obtain ⟨w, hw, E, hE, -, key⟩ := h.exists_unitQcLie_eq hG hr hL hm hρ
  exact ⟨E, hE, mul_abs_det_unitQcLie_eq_of_eq hG hL.pos.ne' hw key⟩

/-- Under the hypothesis of `lem:unit-average-bond` at `c` with a form with values in `𝔤`, the
real linear map `L q_c` of `𝔤` has a nonzero determinant: `L^{3d} |det(L q_c)| = |det (I + E_c)|`
with `det (I + E_c) > 0` (`IsRealNearTrivial.exists_unitQcLie_eq`). -/
theorem IsRealNearTrivial.det_unitQcLie_ne_zero (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) (h : IsRealNearTrivial L G V c ρ)
    (hρ : ρ ≤ 2 * unitNearRadius r L) :
    LinearMap.det (unitQcLie hG r L V c) ≠ 0 := by
  obtain ⟨w, hw, E, -, hpos, key⟩ := h.exists_unitQcLie_eq hG hr hL hm hρ
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  rw [key, LinearMap.det_smul, LinearMap.det_comp]
  refine mul_ne_zero (pow_ne_zero _ (inv_ne_zero (pow_ne_zero _ hL0)))
    (mul_ne_zero hpos.ne' fun h0 ↦ ?_)
  have := LinearIsometryEquiv.abs_det_eq_one (adIsometry hG hw)
  rw [h0, abs_zero] at this
  exact zero_ne_one this

/-! ### The number `𝗓_c` at a real configuration -/

/-- **`|𝗓_c| ≤ d/3`** (Core, `lem:jacobian-factor`(ii)) at a real configuration: under the
hypothesis of `lem:unit-average-bond` at `c` with a form with values in `𝔤` and a radius
`ρ ≤ r_0²/(16 L³)`, twice the Core's (ledger #294), `|log (L^{3d} |det(L q_c)|)| ≤ d/3`,
`d = dim 𝔤`: `L^{3d} |det(L q_c)| = |det (I + E_c)|`
(`IsRealNearTrivial.exists_mul_abs_det_unitQcLie_eq`) with `‖E_c‖ ≤ 1/4` and
`(1/4)/(1 - 1/4) = 1/3` (`LinearMap.abs_log_abs_det_one_add_le_of_norm_comp_le`). -/
theorem IsRealNearTrivial.abs_realJacobianTerm_le (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) (h : IsRealNearTrivial L G V c ρ)
    (hρ : ρ ≤ 2 * unitNearRadius r L) :
    |realJacobianTerm hG r L V c| ≤ finrank ℝ (LieSpace hG) / 3 := by
  obtain ⟨E, hE, e⟩ := h.exists_mul_abs_det_unitQcLie_eq hG hr hL hm hρ
  rw [realJacobianTerm, abs_neg, e]
  refine (LinearMap.abs_log_abs_det_one_add_le_of_norm_comp_le E val_injective (by norm_num)
    (by norm_num) hE).trans_eq ?_
  ring

/-- **`|det(L q_c)|⁻¹ = L^{3d} e^{𝗓_c}`** (Core, `lem:jacobian-factor`(ii), (iv):
`(σ₀ det(L q_c))⁻¹ = σ₀⁻¹ L^{3d} e^{𝗓_c}`), with the modulus; (ii) has the complex determinant
without it.  Wherever `L q_c` is invertible on `𝔤`, for `L ≠ 0`. -/
theorem inv_abs_det_unitQcLie_eq (hG : G.LieInput) (hL : L ≠ 0)
    (hdet : LinearMap.det (unitQcLie hG r L V c) ≠ 0) :
    |LinearMap.det (unitQcLie hG r L V c)|⁻¹ =
      (L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * Real.exp (realJacobianTerm hG r L V c) := by
  have hL' : (0 : ℝ) < (L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) := by positivity
  rw [realJacobianTerm, Real.exp_neg, Real.exp_log (mul_pos hL' (abs_pos.2 hdet)), mul_inv,
    ← mul_assoc, mul_inv_cancel₀ hL'.ne', one_mul]

/-- **`-log (σ₀ |det(L q_c)|) = 3d log L - log σ₀ + 𝗓_c`** (Core, `lem:jacobian-factor`(iv)),
for `σ₀ > 0`, wherever `L q_c` is invertible on `𝔤`, for `L ≠ 0`. -/
theorem neg_log_mul_abs_det_unitQcLie (hG : G.LieInput) (hL : L ≠ 0)
    (hdet : LinearMap.det (unitQcLie hG r L V c) ≠ 0) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    -Real.log (σ₀ * |LinearMap.det (unitQcLie hG r L V c)|) =
      3 * finrank ℝ (LieSpace hG) * Real.log L - Real.log σ₀ + realJacobianTerm hG r L V c := by
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero hL)
  rw [realJacobianTerm, Real.log_mul hσ₀.ne' (abs_pos.2 hdet).ne',
    Real.log_mul (pow_pos hL' _).ne' (abs_pos.2 hdet).ne', Real.log_pow]
  push_cast
  ring

/-- **`L^{3d} e^{-d/3} ≤ |det(L q_c)|⁻¹`** (Core, `lem:jacobian-factor`(ii), (iv)) under the
hypothesis of `lem:unit-average-bond` at `c` with a form with values in `𝔤` and a radius
`ρ ≤ r_0²/(16 L³)`, twice the Core's (ledger #294). -/
theorem IsRealNearTrivial.mul_exp_neg_le_inv_abs_det_unitQcLie (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsRealNearTrivial L G V c ρ)
    (hρ : ρ ≤ 2 * unitNearRadius r L) :
    (L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * Real.exp (-(finrank ℝ (LieSpace hG) / 3)) ≤
      |LinearMap.det (unitQcLie hG r L V c)|⁻¹ := by
  rw [inv_abs_det_unitQcLie_eq hG hL.pos.ne' (h.det_unitQcLie_ne_zero hG hr hL hm hρ)]
  gcongr
  exact neg_le_of_abs_le (h.abs_realJacobianTerm_le hG hr hL hm hρ)

/-- **`|det(L q_c)|⁻¹ ≤ L^{3d} e^{d/3}`** (Core, `lem:jacobian-factor`(ii), (iv)) under the
hypothesis of `lem:unit-average-bond` at `c` with a form with values in `𝔤` and a radius
`ρ ≤ r_0²/(16 L³)`, twice the Core's (ledger #294). -/
theorem IsRealNearTrivial.inv_abs_det_unitQcLie_le_mul_exp (hG : G.LieInput)
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsRealNearTrivial L G V c ρ)
    (hρ : ρ ≤ 2 * unitNearRadius r L) :
    |LinearMap.det (unitQcLie hG r L V c)|⁻¹ ≤
      (L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * Real.exp (finrank ℝ (LieSpace hG) / 3) := by
  rw [inv_abs_det_unitQcLie_eq hG hL.pos.ne' (h.det_unitQcLie_ne_zero hG hr hL hm hρ)]
  gcongr
  exact le_of_abs_le (h.abs_realJacobianTerm_le hG hr hL hm hρ)

/-! ### The factor of the central bonds -/

variable {cs : Finset (Fin 4 × Site m)}

/-- **The factor of the central bonds is at most `(L^{3d} e^{d/3})^{#s}`** (Core,
`lem:jacobian-factor`(ii), (iv), `eq:step-constant`): if the hypothesis of `lem:unit-average-bond`
holds with a form with values in `𝔤` at every bond of `s` (`IsRealNearTrivial`), with a radius
`ρ ≤ r_0²/(16 L³)`, twice the Core's (ledger #294), then `z = ∏_{c ∈ s} |det(L q_c)|⁻¹` is at most
`(L^{3d} e^{d/3})^{#s}`. -/
theorem centralFactor_le_of_isRealNearTrivial (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) (hρ : ρ ≤ 2 * unitNearRadius r L)
    (h : ∀ c ∈ cs, IsRealNearTrivial L G V c ρ) :
    centralFactor hG r L V cs ≤
      ((L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * Real.exp (finrank ℝ (LieSpace hG) / 3)) ^
        cs.card := by
  rw [centralFactor, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ inv_nonneg.2 (abs_nonneg _)) fun c hc ↦
    (h c hc).inv_abs_det_unitQcLie_le_mul_exp hG hr hL hm hρ

/-- **The factor of the central bonds is at least `(L^{3d} e^{-d/3})^{#s}`** (Core,
`lem:jacobian-factor`(ii), (iv), `eq:step-constant`), under the hypothesis of
`centralFactor_le_of_isRealNearTrivial`. -/
theorem le_centralFactor_of_isRealNearTrivial (hG : G.LieInput) (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) (hρ : ρ ≤ 2 * unitNearRadius r L)
    (h : ∀ c ∈ cs, IsRealNearTrivial L G V c ρ) :
    ((L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * Real.exp (-(finrank ℝ (LieSpace hG) / 3))) ^
        cs.card ≤ centralFactor hG r L V cs := by
  rw [centralFactor, ← Finset.prod_const]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun c hc ↦
    (h c hc).mul_exp_neg_le_inv_abs_det_unitQcLie hG hr hL hm hρ

namespace IsRealCoordinateSetting

variable {S : CoordinateSets L m} {F : Config N (L * m)} (hV : IsRealCoordinateSetting G r S F V)
include hV

/-- **The factor `z` of `𝖼'` in a real setting of the coordinates is at most
`(L^{3d} e^{d/3})^{#𝖼'}`** (Core, `lem:jacobian-factor`(ii), (iv)): the setting satisfies the
hypothesis of `lem:unit-average-bond` with a real form at every bond of `𝖼'`
(`IsRealCoordinateSetting.isRealNearTrivial`). -/
theorem centralFactor_le (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) :
    centralFactor hG r L V S.coarse ≤
      ((L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * Real.exp (finrank ℝ (LieSpace hG) / 3)) ^
        S.coarse.card :=
  centralFactor_le_of_isRealNearTrivial hG hr hL hm unitNearRadius_le_two_mul fun _ hc ↦
    hV.isRealNearTrivial hr hL hc

/-- **The factor `z` of `𝖼'` in a real setting of the coordinates is at least
`(L^{3d} e^{-d/3})^{#𝖼'}`** (Core, `lem:jacobian-factor`(ii), (iv)). -/
theorem le_centralFactor (hG : G.LieInput) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) :
    ((L : ℝ) ^ (3 * finrank ℝ (LieSpace hG)) * Real.exp (-(finrank ℝ (LieSpace hG) / 3))) ^
        S.coarse.card ≤ centralFactor hG r L V S.coarse :=
  le_centralFactor_of_isRealNearTrivial hG hr hL hm unitNearRadius_le_two_mul fun _ hc ↦
    hV.isRealNearTrivial hr hL hc

end IsRealCoordinateSetting

end WilsonLoop

end CoreLean
