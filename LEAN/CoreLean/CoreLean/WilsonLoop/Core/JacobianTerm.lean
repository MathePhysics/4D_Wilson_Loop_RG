import CoreLean.WilsonLoop.Core.JacobianFactor
import CoreLean.WilsonLoop.Core.UnitAverageCovariance
import CoreLean.WilsonLoop.GaugeGroup.LieComplexification
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.TraceLog

/-!
# The logarithm `𝗓_c` of the first factor of the Jacobian — `lem:jacobian-factor`

At a complex configuration `𝐕` near the identity, the map `q_c` of `def:unit-average`(ii) of the
Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) is `q_c = L⁻⁴ (I + E_c) Ad_{u(z_c)}` on `𝔤^c`, for
a gauge transformation `u` with values in `G` and `‖E_c‖ ≤ 1/4`.  The Core defines

`𝗓_c(𝐕) = -tr log (I + E_c)`, `E_c = L⁴ q_c Ad_{u(z_c)}⁻¹ - I`, (`eq:jacobian-term`)

with the logarithm given by its series, and shows that it does not depend on `u`
(`lem:jacobian-factor`(i)).  This file defines `E_c` and `𝗓_c` at every configuration and proves
the parts of `lem:jacobian-factor` which follow from the series alone.

## Main definitions

* `CoreLean.WilsonLoop.jacobianDefect L q w`: `E_c = L⁴ q Ad_w⁻¹ - I`, a complex linear map of
  the matrices, for a complex linear map `q` of the matrices (`q_c`) and an invertible matrix `w`
  in place of `u(z_c)`.
* `CoreLean.WilsonLoop.IsJacobianGauge G L q w`: `w ∈ G`, and `E_c` maps `𝔤^c` to itself with a
  norm of at most `1/4` there (the condition on `u` of `lem:jacobian-factor`(i)).
* `CoreLean.WilsonLoop.jacobianMap hG L q w`: `E_c` as a linear map of `𝔤^c` (`0` where it does
  not map `𝔤^c` to itself).
* `CoreLean.WilsonLoop.jacobianTermWith hG L q w`: `-tr log (I + E_c)` (`eq:jacobian-term`).
* `CoreLean.WilsonLoop.jacobianTerm hG r L V c`: the Core's `𝗓_c(𝐕)`, `jacobianTermWith` at
  `q = q_c(V)` (`unitQc`) and a chosen `w` with `IsJacobianGauge`, and `0` where there is none.

## Main statements

* `CoreLean.WilsonLoop.IsNearTrivialWith.isJacobianGauge`: under the hypothesis of
  `lem:unit-average-bond` with a form with values in `𝔤^c`, `u(z_c)` satisfies `IsJacobianGauge`,
  and `jacobianDefect` at `u(z_c)` is the map `E_c` of `exists_unitQc_eq_of_lieC`.
* `CoreLean.WilsonLoop.norm_jacobianTerm_le`: `|𝗓_c| ≤ d/3` (`lem:jacobian-factor`(ii)), at every
  configuration.
* `CoreLean.WilsonLoop.IsJacobianGauge.exp_neg_jacobianTermWith`:
  `e^{-𝗓_c} = det (I + E_c)` on `𝔤^c` (the proof of `lem:jacobian-factor`(ii)).
* `CoreLean.WilsonLoop.jacobianTerm_congr_config`: `𝗓_c` reads the configuration on the bonds of
  the two blocks `B^1(c)` only.
* `CoreLean.WilsonLoop.jacobianDefect_eq_of_eq`: `E_c` is the map `E` of any factorisation
  `q = L⁻⁴ (I + E) Ad_w`.
* `CoreLean.WilsonLoop.IsJacobianGauge.jacobianTermWith_eq`: the independence of the gauge,
  `lem:jacobian-factor`(i); then `IsJacobianGauge.jacobianTerm_eq`.  It rests on
  `CoreLean.GaugeGroup.traceLogOneAdd_adLieC_sub_one`: `tr log Ad_h = 0` on `𝔤^c` for `h ∈ G`
  near `1` on `𝔤`.
* `CoreLean.WilsonLoop.exists_differentiableOn_jacobianTerm_moveC` (`sorry`): the holomorphy of
  `X ↦ 𝗓_c(e^{iX}V)` (`lem:jacobian-factor`(iii)).
* `CoreLean.WilsonLoop.jacobianTerm_gauge`: the gauge invariance (`lem:jacobian-factor`(v)), from
  `IsJacobianGauge.mul_mul_inv` and `IsJacobianGauge.jacobianTermWith_mul_mul_inv`: under
  `q' Ad_a = Ad_g q`, the gauge `w` of `q` gives the gauge `g w a⁻¹` of `q'` and the same number.
* `CoreLean.WilsonLoop.IsRealNearTrivial.exists_isJacobianGauge`: a gauge of (i) at a real
  configuration.
* `CoreLean.WilsonLoop.unitQcLie_eq_smul_comp`: `L q_c = L⁻³ (I + E_c) Ad_w` on `𝔤` at every
  `w ∈ G`, when `q_c` preserves `𝔤`.
* `CoreLean.WilsonLoop.IsRealNearTrivial.jacobianTerm_eq_realJacobianTerm`: at a real
  configuration `𝗓_c` is the real number `realJacobianTerm` (`lem:jacobian-factor`(iv)).

## Implementation notes

* **The map `q` as the argument.**  `E_c`, the condition on the gauge and `-tr log (I + E_c)`
  depend on the configuration through `q_c` only; they are defined for any complex linear map `q`
  of the matrices, and `jacobianTerm` evaluates them at `q_c(V)`.  The locality of `𝗓_c` is then
  that of `q_c` (`unitQc_congr_config`).

* **Only `u(z_c)` enters.**  The Core quantifies over gauge transformations `u` of the sites of
  `Δ'_c` with values in `G` and `u(c_-) = 1`; `E_c` depends on `u(z_c)` only.  `IsJacobianGauge`
  asks for `w ∈ G` in place of `u(z_c)`, which allows at least the Core's values, so the
  independence (`IsJacobianGauge.jacobianTermWith_eq`) is at least as strong as (i); its proof in
  the Core uses only `u(z_c), u'(z_c) ∈ G`.
* **The norm.**  The norm of `E_c` is its operator norm on `𝔤^c` for the operator norm of the
  matrices (`Matrix.Norms.L2Operator`), as in the Core, written as `‖E_c Z‖ ≤ ‖Z‖/4` for `Z ∈ 𝔤^c`.
* **The dimension.**  The trace is taken on `𝔤^c`, whose complex dimension is the Core's
  `d = dim_ℝ 𝔤` (`GaugeGroup.finrank_lieCSubmodule`); the bound of (ii) is stated with `dim_ℝ 𝔤`.
* **The domain of (iii).**  As in the Core, `‖X‖_c + ρ < c_um` for a constant `c_um > 0` which
  is asserted to exist, with the hypothesis of `lem:unit-average-bond` with a real form and the
  radius `ρ` in place of the Core's plaquette bound `α`.
* **`tr log Ad_h = 0`.**  The Core argues with the eigenvalues of `Ad_h`.  Here `Ad_h` on `𝔤^c`
  is the complex linear extension of the isometry `Ad_h` of `𝔤` along the real form `𝔤 ⊆ 𝔤^c`
  (`LieSpace.realForm`, `adLieC_realForm_incl`), so that `tr log Ad_h` is the real number
  `log det Ad_h|_𝔤`, and `det Ad_h|_𝔤` is positive (an exponential) of modulus `1`
  (`LinearMap.traceLogOneAdd_eq_zero_of_realForm`); no connectedness of `G` enters.  The
  continuity argument of the Core is the product formula
  `LinearMap.traceLogOneAdd_add_add_mul_of_norm_comp_le`.
* **Not yet here.**  The form `(det(L q_c))⁻¹ = L^{3d} e^{𝗓_c}` of (ii), which needs
  `det Ad_w = 1` on `𝔤^c`.

## References

* Core, `lem:jacobian-factor`, `eq:jacobian-term`, `def:unit-average`(ii),
  `lem:unit-average-bond`(i).
-/

open Module

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace GaugeGroup

/-! ### `tr log Ad_h = 0` on `𝔤^c` -/

/-- **`tr log Ad_h = 0` on `𝔤^c`** (Core, the proof of `lem:jacobian-factor`(i)) for `h ∈ G` with
`‖Ad_h X - X‖ ≤ ε ‖X‖` on `𝔤`, `ε < 1`, in the operator norm of the matrices.

`Ad_h` on `𝔤^c` extends the isometry `Ad_h` of `𝔤` (`adLieC_realForm_incl`), whose determinant
has modulus `1` (`LinearIsometryEquiv.abs_det_eq_one`), so that
`LinearMap.traceLogOneAdd_eq_zero_of_realForm` applies.  The Core argues with the eigenvalues of
`Ad_h`. -/
theorem traceLogOneAdd_adLieC_sub_one {G : GaugeGroup N} (hG : G.LieInput) {h : GLN}
    (hh : h ∈ G.carrier) {ε : ℝ} (hε : ε < 1) (hO : ∀ X ∈ G.lie, ‖Ad h X - X‖ ≤ ε * ‖X‖) :
    ((adLieC hG (G.carrier_le_lieCStabilizer hh) : Module.End ℂ (G.lieCSubmodule hG)) -
      1).traceLogOneAdd = 0 := by
  set S : LieSpace hG →ₗ[ℝ] LieSpace hG :=
    ((LieSpace.adIsometry hG hh).toLinearEquiv : LieSpace hG →ₗ[ℝ] LieSpace hG) - 1
  refine LinearMap.traceLogOneAdd_eq_zero_of_realForm (LieSpace.realForm hG) _ S (fun X ↦ ?_)
    LieSpace.val_injective hε (fun X ↦ ?_) ?_
  · rw [LinearMap.sub_apply, LinearMap.sub_apply, one_apply_eq_self, one_apply_eq_self, map_sub,
      LinearEquiv.coe_coe, adLieC_realForm_incl hh]
    rfl
  · simpa [S] using hO (LieSpace.val X) (LieSpace.val_mem X)
  · rw [show 1 + S = (LieSpace.adIsometry hG hh).toLinearEquiv from add_sub_cancel _ _,
      LinearIsometryEquiv.abs_det_eq_one]

end GaugeGroup

namespace WilsonLoop

open GaugeGroup RelativeAverage

section Definitions

variable {G : GaugeGroup N} (hG : G.LieInput) (L : ℕ)
  (q : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ)

/-- **The map `E_c = L⁴ q Ad_w⁻¹ - I`** of `lem:jacobian-factor`(i) (Core), for a complex linear
map `q` of the matrices, the map `q_c` of `def:unit-average`(ii), and an invertible matrix `w` in
place of `u(z_c)`. -/
def jacobianDefect (w : GLN) : Mat →L[ℂ] Mat :=
  ((L : ℂ) ^ 4) • (q ∘L AdL w⁻¹) - 1

variable (G) in
/-- **The condition on the gauge in `lem:jacobian-factor`(i)** (Core): `w ∈ G`, in place of
`u(z_c)`, and `E_c = L⁴ q Ad_w⁻¹ - I` (`jacobianDefect`) maps `𝔤^c` to itself with a norm of at
most `1/4` there, for the operator norm of the matrices. -/
structure IsJacobianGauge (w : GLN) : Prop where
  mem : w ∈ G.carrier
  mapsTo : Set.MapsTo (jacobianDefect L q w) G.lieC G.lieC
  norm_apply_le : ∀ Z ∈ G.lieC, ‖jacobianDefect L q w Z‖ ≤ 1 / 4 * ‖Z‖

open scoped Classical in
/-- **`E_c` as a linear map of `𝔤^c`** (Core, `lem:jacobian-factor`(i)): the restriction of
`jacobianDefect` to `𝔤^c` where it maps `𝔤^c` to itself, and `0` otherwise. -/
def jacobianMap (w : GLN) : Module.End ℂ (G.lieCSubmodule hG) :=
  if h : Set.MapsTo (jacobianDefect L q w) G.lieC G.lieC then
    (jacobianDefect L q w : Mat →ₗ[ℂ] Mat).restrict (p := G.lieCSubmodule hG)
      (q := G.lieCSubmodule hG) h
  else 0

/-- **`-tr log (I + E_c)`** (Core, `eq:jacobian-term`) for the gauge value `w`, with the logarithm
given by its series (`LinearMap.traceLogOneAdd`) and the trace on `𝔤^c`. -/
def jacobianTermWith (w : GLN) : ℂ :=
  -(jacobianMap hG L q w).traceLogOneAdd

end Definitions

open scoped Classical in
/-- **The logarithm `𝗓_c(𝐕)` of the first factor of the Jacobian** (Core, `eq:jacobian-term`,
`lem:jacobian-factor`): `-tr log (I + E_c)`, `E_c = L⁴ q_c Ad_w⁻¹ - I` with the map `q_c` of
`def:unit-average`(ii) at `V` (`unitQc`), at a gauge value `w` with `IsJacobianGauge`, chosen; by
`lem:jacobian-factor`(i) (`IsJacobianGauge.jacobianTerm_eq`) every such `w` gives the same number.
Where there is none the value is the junk value `0`. -/
def jacobianTerm {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} (r : ℝ) (L : ℕ) [NeZero (L * m)]
    (V : Config N (L * m)) (c : Fin 4 × Site m) : ℂ :=
  if h : ∃ w, IsJacobianGauge G L (unitQc r L V c) w then
    jacobianTermWith hG L (unitQc r L V c) h.choose
  else 0

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]
  {V : Config N (L * m)} {c : Fin 4 × Site m}
  {q : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ} {w : (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-! ### The map `E_c` -/

theorem jacobianDefect_apply (Z : Mat) :
    jacobianDefect L q w Z = ((L : ℂ) ^ 4) • q (Ad w⁻¹ Z) - Z :=
  rfl

/-- `E_c` is determined by `q`: if `q Z = L⁻⁴ (Ad_w Z + E (Ad_w Z))` for every matrix `Z`, then
`E = L⁴ q Ad_w⁻¹ - I`. -/
theorem jacobianDefect_eq_of_eq (hL : L ≠ 0) {E : Mat →L[ℂ] Mat}
    (hq : ∀ Z, q Z = ((L : ℂ) ^ 4)⁻¹ • (Ad w Z + E (Ad w Z))) :
    jacobianDefect L q w = E := by
  ext1 Y
  have hL4 : ((L : ℂ) ^ 4) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 hL)
  have hAd : Ad w (Ad w⁻¹ Y) = Y := by rw [← Ad_mul, mul_inv_cancel, Ad_one]
  rw [jacobianDefect_apply, hq, hAd, smul_inv_smul₀ hL4, add_sub_cancel_left]

theorem jacobianMap_apply (hw : Set.MapsTo (jacobianDefect L q w) G.lieC G.lieC)
    (Z : G.lieCSubmodule hG) :
    (jacobianMap hG L q w Z : Mat) = jacobianDefect L q w Z := by
  simp only [jacobianMap, hw, ↓reduceDIte]
  rfl

/-! ### The gauge of `lem:jacobian-factor`(i) -/

/-- **Under the hypothesis of `lem:unit-average-bond`, `u(z_c)` is a gauge of
`lem:jacobian-factor`(i)** (Core, the first two steps of its proof): if the form `A` has values in
`𝔤^c` on the bonds of `B^1(c)`, then `w = u(z_c) ∈ G` and `E_c = L⁴ q_c Ad_w⁻¹ - I` is the map of
`q_c = L⁻⁴ (I + E_c) Ad_w` (`exists_unitQc_eq_of_lieC`), which maps `𝔤^c` to itself with a norm of
at most `1/4`.  For a radius `ρ ≤ r_0²/(16 L³)`, as in `exists_unitQc_eq_of_lieC`. -/
theorem IsNearTrivialWith.isJacobianGauge (hG : G.LieInput) {ρ : ℝ} {u : Site (L * m) → GLN}
    {A : Form1 N (L * m)}
    (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m) (h : IsNearTrivialWith L G V c ρ u A)
    (hρ : ρ ≤ 2 * unitNearRadius r L)
    (hA : ∀ σ x, blockPair L c.1 c.2 x → blockPair L c.1 c.2 (x + unit _ σ) → A σ x ∈ G.lieC) :
    IsJacobianGauge G L (unitQc r L V c) (u (unitCentralBond L c).2) := by
  obtain ⟨E, hE, hE𝔤, hq⟩ := exists_unitQc_eq_of_lieC hG hr hL hm h hρ hA
  have hD := jacobianDefect_eq_of_eq hL.pos.ne' hq
  refine ⟨h.apply_unitCentralBond_mem hL hm, hD ▸ hE𝔤, fun Z _ ↦ hD ▸ ?_⟩
  exact (E.le_opNorm Z).trans (mul_le_mul_of_nonneg_right hE (norm_nonneg Z))

/-- Under the hypothesis of `lem:unit-average-bond` with a form with values in `𝔤^c`, a gauge of
`lem:jacobian-factor`(i) exists (`IsNearTrivialWith.isJacobianGauge`). -/
theorem IsNearTrivialWith.exists_isJacobianGauge (hG : G.LieInput) {ρ : ℝ} {u : Site (L * m) → GLN}
    {A : Form1 N (L * m)} (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (h : IsNearTrivialWith L G V c ρ u A) (hρ : ρ ≤ 2 * unitNearRadius r L)
    (hA : ∀ σ x, blockPair L c.1 c.2 x → blockPair L c.1 c.2 (x + unit _ σ) → A σ x ∈ G.lieC) :
    ∃ w, IsJacobianGauge G L (unitQc r L V c) w :=
  ⟨_, h.isJacobianGauge hG hr hL hm hρ hA⟩

/-! ### `|𝗓_c| ≤ d/3` and `e^{-𝗓_c} = det (I + E_c)` -/

namespace IsJacobianGauge

/-- On `𝔤^c`, `‖E_c Z‖ ≤ ‖Z‖/4` for the linear map `jacobianMap` of `𝔤^c`. -/
theorem norm_jacobianMap_apply_le (hw : IsJacobianGauge G L q w) (Z : G.lieCSubmodule hG) :
    ‖((jacobianMap hG L q w Z : G.lieCSubmodule hG) : Mat)‖ ≤ 1 / 4 * ‖(Z : Mat)‖ := by
  rw [jacobianMap_apply hG hw.mapsTo]
  exact hw.norm_apply_le Z Z.2

/-- **`|-tr log (I + E_c)| ≤ d/3`** (Core, `lem:jacobian-factor`(ii)), `d = dim_ℝ 𝔤 = dim_ℂ 𝔤^c`
(`GaugeGroup.finrank_lieCSubmodule`): the eigenvalues of `E_c^k` have a modulus of at most
`4^{-k}`, and `(1/4)/(1 - 1/4) = 1/3` (`LinearMap.norm_traceLogOneAdd_le`). -/
theorem norm_jacobianTermWith_le (hw : IsJacobianGauge G L q w) :
    ‖jacobianTermWith hG L q w‖ ≤ finrank ℝ (LieSpace hG) / 3 := by
  rw [jacobianTermWith, norm_neg, ← finrank_lieCSubmodule hG]
  refine (LinearMap.norm_traceLogOneAdd_le (ι := (G.lieCSubmodule hG).subtype) _
    Subtype.val_injective (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)
    (hw.norm_jacobianMap_apply_le hG)).trans_eq ?_
  ring

/-- **`e^{-𝗓_c} = det (I + E_c)`** (Core, the proof of `lem:jacobian-factor`(ii)), with the
determinant of the complex linear map of `𝔤^c`: `exp tr log (I + T) = det (I + T)` for `‖T‖ < 1`
(`LinearMap.exp_traceLogOneAdd_of_norm_comp_le`). -/
theorem exp_neg_jacobianTermWith (hw : IsJacobianGauge G L q w) :
    NormedSpace.exp (-jacobianTermWith hG L q w) =
      LinearMap.det (1 + jacobianMap hG L q w) := by
  rw [jacobianTermWith, neg_neg]
  exact LinearMap.exp_traceLogOneAdd_of_norm_comp_le (ι := (G.lieCSubmodule hG).subtype)
    Subtype.val_injective _ (by norm_num : (1 / 4 : ℝ) < 1) (hw.norm_jacobianMap_apply_le hG)

/-- **The independence of the gauge** (Core, `lem:jacobian-factor`(i)): two gauge values `w`,
`w'` with `IsJacobianGauge` give the same number `-tr log (I + E_c)`.

This needs only `w, w' ∈ G`, hence unitary, for every map `q`: no connectedness of `G` and no
normalisation `u(c_-) = 1` of the Core's gauge transformations, which is why it is stated for all
`w ∈ G` in place of the values `u(z_c)`.

The Core's proof: `I + E'_c = (I + E_c) O` with `O = Ad_h`, `h = w w'⁻¹ ∈ G`, an isometry of `𝔤^c`;
`tr log O = 0`, `O` being the complexification of an orthogonal map of `𝔤` near `I`; and a
continuity argument along `t ↦ (I + t E_c) O`.  Here `‖O - I‖ ≤ 1/2`, from
`O - I = E'_c - E_c O`, and the continuity argument is the product formula
`tr log ((I + A)(I + B)) = tr log (I + A) + tr log (I + B)`
(`LinearMap.traceLogOneAdd_add_add_mul_of_norm_comp_le`), for `A = E_c`, `B = O - I`, and
`tr log O = 0` is `GaugeGroup.traceLogOneAdd_adLieC_sub_one`. -/
theorem jacobianTermWith_eq {w' : GLN} (hw : IsJacobianGauge G L q w)
    (hw' : IsJacobianGauge G L q w') :
    jacobianTermWith hG L q w = jacobianTermWith hG L q w' := by
  have hh : w * w'⁻¹ ∈ G.carrier := G.carrier.mul_mem hw.mem (G.carrier.inv_mem hw'.mem)
  have hh' := G.carrier_le_lieCStabilizer hh
  have hpt : ∀ Z : Mat, jacobianDefect L q w' Z =
      jacobianDefect L q w (Ad (w * w'⁻¹) Z) + (Ad (w * w'⁻¹) Z - Z) := fun Z ↦ by
    rw [jacobianDefect_apply, jacobianDefect_apply, ← Ad_mul, inv_mul_cancel_left]
    abel
  have hE' : jacobianMap hG L q w' = jacobianMap hG L q w +
      ((adLieC hG hh' : Module.End ℂ (G.lieCSubmodule hG)) - 1) +
        jacobianMap hG L q w * ((adLieC hG hh' : Module.End ℂ (G.lieCSubmodule hG)) - 1) := by
    refine LinearMap.ext fun Z ↦ Subtype.ext ?_
    simp only [LinearMap.add_apply, mul_apply_eq_comp, LinearMap.sub_apply, map_sub,
      Submodule.coe_add, Submodule.coe_sub, jacobianMap_apply hG hw.mapsTo,
      jacobianMap_apply hG hw'.mapsTo, one_apply_eq_self, LinearEquiv.coe_coe, coe_adLieC_apply,
      hpt]
    abel
  have hO : ∀ Z ∈ G.lieC, ‖Ad (w * w'⁻¹) Z - Z‖ ≤ 1 / 2 * ‖Z‖ := fun Z hZ ↦ by
    have e : Ad (w * w'⁻¹) Z - Z =
        jacobianDefect L q w' Z - jacobianDefect L q w (Ad (w * w'⁻¹) Z) := by
      rw [hpt]
      abel
    rw [e]
    calc _ ≤ ‖jacobianDefect L q w' Z‖ + ‖jacobianDefect L q w (Ad (w * w'⁻¹) Z)‖ :=
          norm_sub_le _ _
      _ ≤ 1 / 4 * ‖Z‖ + 1 / 4 * ‖Ad (w * w'⁻¹) Z‖ :=
          add_le_add (hw'.norm_apply_le Z hZ) (hw.norm_apply_le _ (Ad_mem_lieC_of_mem hh hZ))
      _ = 1 / 2 * ‖Z‖ := by
          rw [← AdL_apply, norm_AdL_apply (G.unitary _ hh)]
          ring
  have hB : ∀ Z : G.lieCSubmodule hG,
      ‖(((adLieC hG hh' : Module.End ℂ (G.lieCSubmodule hG)) - 1) Z : Mat)‖ ≤
        1 / 2 * ‖(Z : Mat)‖ := fun Z ↦ by
    simpa using hO Z Z.2
  rw [jacobianTermWith, jacobianTermWith, hE',
    LinearMap.traceLogOneAdd_add_add_mul_of_norm_comp_le (ι := (G.lieCSubmodule hG).subtype)
      Subtype.val_injective (jacobianMap hG L q w)
      ((adLieC hG hh' : Module.End ℂ (G.lieCSubmodule hG)) - 1)
      (by norm_num : (1 / 4 : ℝ) < 1) (by norm_num : (1 / 2 : ℝ) < 1)
      (by norm_num : (1 / 4 : ℝ) < 1) (hw.norm_jacobianMap_apply_le hG) hB
      (hE' ▸ hw'.norm_jacobianMap_apply_le hG),
    GaugeGroup.traceLogOneAdd_adLieC_sub_one hG hh (by norm_num : (1 / 2 : ℝ) < 1)
      fun X hX ↦ hO X (G.lie_subset_lieC hX), add_zero]

/-- **`𝗓_c(𝐕) = -tr log (I + E_c)` at every gauge of `lem:jacobian-factor`(i)** (Core,
`eq:jacobian-term`): by the independence of the gauge
(`IsJacobianGauge.jacobianTermWith_eq`). -/
theorem jacobianTerm_eq (hw : IsJacobianGauge G L (unitQc r L V c) w) :
    jacobianTerm hG r L V c = jacobianTermWith hG L (unitQc r L V c) w := by
  have h : ∃ w, IsJacobianGauge G L (unitQc r L V c) w := ⟨w, hw⟩
  simp only [jacobianTerm, h, ↓reduceDIte]
  exact h.choose_spec.jacobianTermWith_eq hG hw

end IsJacobianGauge

/-- **`|𝗓_c(𝐕)| ≤ d/3`** (Core, `lem:jacobian-factor`(ii)), `d = dim_ℝ 𝔤`, at every
configuration: at a gauge of (i) by `IsJacobianGauge.norm_jacobianTermWith_le`, and the junk value
`0` otherwise. -/
theorem norm_jacobianTerm_le :
    ‖jacobianTerm hG r L V c‖ ≤ finrank ℝ (LieSpace hG) / 3 := by
  rw [jacobianTerm]
  split_ifs with h
  · exact h.choose_spec.norm_jacobianTermWith_le hG
  · rw [norm_zero]
    positivity

/-- **`e^{-𝗓_c} = det (I + E_c)`** (Core, the proof of `lem:jacobian-factor`(ii)) at every gauge
`w` of `lem:jacobian-factor`(i), with the determinant of the complex linear map of `𝔤^c`. -/
theorem IsJacobianGauge.exp_neg_jacobianTerm (hw : IsJacobianGauge G L (unitQc r L V c) w) :
    NormedSpace.exp (-jacobianTerm hG r L V c) =
      LinearMap.det (1 + jacobianMap hG L (unitQc r L V c) w) := by
  rw [hw.jacobianTerm_eq hG, hw.exp_neg_jacobianTermWith hG]

/-- **Locality of `𝗓_c`**: two configurations which agree on the bonds of the two blocks `B^1(c)`
have the same `𝗓_c` (`unitQc_congr_config`). -/
theorem jacobianTerm_congr_config (hL : Odd L) (hm : 2 ≤ m) {V' : Config N (L * m)}
    (h : ∀ σ x, blockPair L c.1 c.2 x → blockPair L c.1 c.2 (x + unit _ σ) → V σ x = V' σ x) :
    jacobianTerm hG r L V c = jacobianTerm hG r L V' c := by
  unfold jacobianTerm
  rw [unitQc_congr_config hL hm h]

/-! ### The gauge invariance -/

section Conj

variable {q' : Matrix (Fin N) (Fin N) ℂ →L[ℂ] Matrix (Fin N) (Fin N) ℂ}
  {g a : (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- `E_c` under a conjugation of `q`: if `q' Ad_a = Ad_g q`, then the map `E` of `q'` at
`g w a⁻¹` is `Ad_g E Ad_g⁻¹`, `E` the map of `q` at `w`. -/
theorem jacobianDefect_mul_mul_inv (hq : ∀ Z, q' (Ad a Z) = Ad g (q Z)) (Z : Mat) :
    jacobianDefect L q' (g * w * a⁻¹) Z = Ad g (jacobianDefect L q w (Ad g⁻¹ Z)) := by
  have hAd : Ad (g * w * a⁻¹)⁻¹ Z = Ad a (Ad w⁻¹ (Ad g⁻¹ Z)) := by
    rw [← Ad_mul, ← Ad_mul, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
  have hgg : Ad g (Ad g⁻¹ Z) = Z := by rw [← Ad_mul, mul_inv_cancel, Ad_one]
  rw [jacobianDefect_apply, jacobianDefect_apply, hAd, hq, ← AdL_apply, ← AdL_apply g, map_sub,
    map_smul, AdL_apply g (Ad g⁻¹ Z), hgg, AdL_apply]

/-- **A gauge of `lem:jacobian-factor`(i) under a conjugation of `q`**: if `q' Ad_a = Ad_g q` with
`g, a ∈ G`, and `w` is a gauge for `q`, then `g w a⁻¹` is a gauge for `q'`: its map `E` is
`Ad_g E Ad_g⁻¹` (`jacobianDefect_mul_mul_inv`), of the same norm on `𝔤^c`, `Ad_g` being an
isometry of the matrices which preserves `𝔤^c`. -/
theorem IsJacobianGauge.mul_mul_inv (hg : g ∈ G.carrier) (ha : a ∈ G.carrier)
    (hq : ∀ Z, q' (Ad a Z) = Ad g (q Z)) (hw : IsJacobianGauge G L q w) :
    IsJacobianGauge G L q' (g * w * a⁻¹) where
  mem := G.carrier.mul_mem (G.carrier.mul_mem hg hw.mem) (G.carrier.inv_mem ha)
  mapsTo Z hZ := by
    rw [jacobianDefect_mul_mul_inv hq]
    exact Ad_mem_lieC_of_mem hg (hw.mapsTo (Ad_mem_lieC_of_mem (G.carrier.inv_mem hg) hZ))
  norm_apply_le Z hZ := by
    rw [jacobianDefect_mul_mul_inv hq, ← AdL_apply, norm_AdL_apply (G.unitary _ hg)]
    refine (hw.norm_apply_le _ (Ad_mem_lieC_of_mem (G.carrier.inv_mem hg) hZ)).trans_eq ?_
    rw [← AdL_apply, norm_AdL_apply (G.unitary _ (G.carrier.inv_mem hg))]

/-- **`-tr log (I + E_c)` under a conjugation of `q`**: if `q' Ad_a = Ad_g q` with `g, a ∈ G`, and
`w` is a gauge for `q`, the number of `q'` at `g w a⁻¹` is that of `q` at `w`: the map of `𝔤^c` is
conjugated by `Ad_g` (`jacobianDefect_mul_mul_inv`), and `tr log (I + T)` is invariant under a
conjugation (`LinearMap.traceLogOneAdd_conj`). -/
theorem IsJacobianGauge.jacobianTermWith_mul_mul_inv (hg : g ∈ G.carrier) (ha : a ∈ G.carrier)
    (hq : ∀ Z, q' (Ad a Z) = Ad g (q Z)) (hw : IsJacobianGauge G L q w) :
    jacobianTermWith hG L q' (g * w * a⁻¹) = jacobianTermWith hG L q w := by
  have h : jacobianMap hG L q' (g * w * a⁻¹) =
      (adLieC hG (G.carrier_le_lieCStabilizer hg)).conj (jacobianMap hG L q w) := by
    refine LinearMap.ext fun Z ↦ Subtype.ext ?_
    rw [LinearEquiv.conj_apply_apply, jacobianMap_apply hG (hw.mul_mul_inv hg ha hq).mapsTo,
      coe_adLieC_apply, jacobianMap_apply hG hw.mapsTo, coe_adLieC_symm_apply,
      jacobianDefect_mul_mul_inv hq]
  rw [jacobianTermWith, jacobianTermWith, h, LinearMap.traceLogOneAdd_conj]

end Conj

/-- **Gauge invariance of `𝗓_c`** (Core, `lem:jacobian-factor`(v)): for a gauge transformation
`u` whose values at `c_-` and at the first end `z_c` of the central bond lie in `G`,
`𝗓_c(V^u) = 𝗓_c(V)`.  Stated at every configuration: the Core states it under the hypothesis of
`lem:jacobian-factor` and for `u` with values in `G` on the sites of `Δ'_c`.

The Core's proof: with `g = u(c_-)`, `q_c(V^u) Ad_{u(z_c)} = Ad_g q_c(V)` (`unitQc_gauge`), so that
`w'' = g w u(z_c)⁻¹ ∈ G` is a gauge for `V^u` whenever `w` is one for `V`, with
`E''_c = Ad_g E_c Ad_g⁻¹` (of the same norm, `Ad_g` being an isometry), and
`tr log (I + E''_c) = tr log (I + E_c)` (`IsJacobianGauge.jacobianTermWith_mul_mul_inv`); and
conversely with `g⁻¹` and `u(z_c)⁻¹`, so that both sides are the junk value `0` together. -/
theorem jacobianTerm_gauge (u : Site (L * m) → GLN) (hu₀ : u (scaleSite L c.2) ∈ G.carrier)
    (hu₁ : u (unitCentralBond L c).2 ∈ G.carrier) :
    jacobianTerm hG r L (V.gauge u) c = jacobianTerm hG r L V c := by
  have hq : ∀ Z, unitQc r L (V.gauge u) c (Ad (u (unitCentralBond L c).2) Z) =
      Ad (u (scaleSite L c.2)) (unitQc r L V c Z) := fun Z ↦ unitQc_gauge V u c Z hu₀
  have hq' : ∀ Z, unitQc r L V c (Ad (u (unitCentralBond L c).2)⁻¹ Z) =
      Ad (u (scaleSite L c.2))⁻¹ (unitQc r L (V.gauge u) c Z) := fun Z ↦ by
    have h := hq (Ad (u (unitCentralBond L c).2)⁻¹ Z)
    rw [← Ad_mul, mul_inv_cancel, Ad_one] at h
    rw [h, Ad_inv_Ad]
  by_cases h : ∃ w, IsJacobianGauge G L (unitQc r L V c) w
  · obtain ⟨w, hw⟩ := h
    rw [(hw.mul_mul_inv hu₀ hu₁ hq).jacobianTerm_eq hG, hw.jacobianTerm_eq hG,
      hw.jacobianTermWith_mul_mul_inv hG hu₀ hu₁ hq]
  · have h' : ¬∃ w, IsJacobianGauge G L (unitQc r L (V.gauge u) c) w := fun ⟨w, hw⟩ ↦
      h ⟨_, hw.mul_mul_inv (G.carrier.inv_mem hu₀) (G.carrier.inv_mem hu₁) hq'⟩
    simp only [jacobianTerm, h, h', ↓reduceDIte]

/-! ### The real case -/

/-- **A gauge of `lem:jacobian-factor`(i) at a real configuration**: under the hypothesis of
`lem:unit-average-bond` at `c` with a form with values in `𝔤 ⊆ 𝔤^c` and a radius
`ρ ≤ r_0²/(16 L³)` (`IsNearTrivialWith.exists_isJacobianGauge`). -/
theorem IsRealNearTrivial.exists_isJacobianGauge (hG : G.LieInput) {ρ : ℝ} (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) (h : IsRealNearTrivial L G V c ρ)
    (hρ : ρ ≤ 2 * unitNearRadius r L) :
    ∃ w, IsJacobianGauge G L (unitQc r L V c) w := by
  obtain ⟨u, A, h, hA⟩ := h
  exact h.exists_isJacobianGauge hG hr hL hm hρ fun σ x hx hx' ↦ G.lie_subset_lieC (hA σ x hx hx')

/-- **`𝗓_c(e^{iX}V)` is holomorphic in `X`** (Core, `lem:jacobian-factor`(iii)): there is a
constant `c_um > 0` (depending on `r`, `L`, `m` and `G`) such that, whenever `V` satisfies the
hypothesis of `lem:unit-average-bond` at `c` with a form with values in `𝔤` and the radius `ρ`, the
function `X ↦ 𝗓_c(e^{iX}V)` (`AverageHolo.moveC`) of the forms `X` with values in `𝔤^c` is
holomorphic on the open set of the `X` with `‖X‖_c + ρ < c_um`.  This is the Core's shape, with
the domain `α + ‖X‖_∞ ≤ c_um` of `lem:unit-maps`, `ρ` in place of `α`.

The expected value is `c_um = min (1/6) ((4/3) r_0²/(32 L³))`, for which `e^{iX}V` satisfies the
hypothesis of `lem:unit-average-bond` with the radius `(3/2)(‖X‖_c + ρ) ≤ r_0²/(16 L³)` of
`exists_unitQc_eq_of_lieC` (`IsNearTrivialWith.move`), subject to the smallness that upstream's
`psi_mem` needs for the moved form `Ψ(X^u, A)` to have values in `𝔤^c`.

The Core's proof: with the gauge transformation `u` of `V` alone, `E_c = F(Ψ(X^u, A))` is
holomorphic in `X`, and so is the trace of the series of `log (I + E_c)`, which converges
uniformly for `‖E_c‖ ≤ 1/4`. -/
theorem exists_differentiableOn_jacobianTerm_moveC (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 2 ≤ m) :
    ∃ c_um > 0, ∀ (V : Config N (L * m)) (ρ : ℝ), IsRealNearTrivial L G V c ρ →
      DifferentiableOn ℂ
        (fun X : Fin 4 → Site (L * m) → G.lieCSubmodule hG ↦
          jacobianTerm hG r L (AverageHolo.moveC V fun σ x ↦ (X σ x : Mat)) c)
        {X | blockNorm L c (fun σ x ↦ (X σ x : Mat)) + ρ < c_um} := by
  -- Planned: `𝗓_c = -tr log (I + E_c)` composes the holomorphic `X ↦ E_c(e^{iX}V)` (with the
  -- gauge of `V` held fixed) with `T ↦ tr log (1 + T)`, analytic on the unit ball.
  have _ := @ContinuousLinearMap.analyticOnNhd_traceLogOneAdd.{0, 0}
  sorry

/-- Under the hypothesis of `lem:unit-average-bond` at `c` with a form with values in `𝔤`, `q_c`
maps `𝔤` to itself (`IsNearTrivialWith.unitQc_mapsTo_lie`, Core `lem:unit-average-bond`(iv)), for
a radius `ρ ≤ r_0²/(16 L³)`. -/
theorem IsRealNearTrivial.unitQc_mapsTo_lie (hG : G.LieInput) {ρ : ℝ} (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) (h : IsRealNearTrivial L G V c ρ)
    (hρ : ρ ≤ 2 * unitNearRadius r L) : Set.MapsTo (unitQc r L V c) G.lie G.lie := by
  obtain ⟨u, A, h, hA⟩ := h
  exact h.unitQc_mapsTo_lie hG hr hL hm (hρ.trans (by
    linarith [unitNearRadius_le_unitRadius_div_32 hr.pos hL.pos, unitRadius_pos hr.pos hL.pos])) hA

include hG in
/-- **`E_c` preserves `𝔤` if `q` does**: for `w ∈ G`, `E_c = L⁴ q Ad_w⁻¹ - I` maps `𝔤` to itself
whenever `q` does, `Ad_w⁻¹` preserving `𝔤`. -/
theorem jacobianDefect_mapsTo_lie (hw : w ∈ G.carrier) (hq : Set.MapsTo q G.lie G.lie) :
    Set.MapsTo (jacobianDefect L q w) G.lie G.lie := fun Z hZ ↦ by
  rw [jacobianDefect_apply, show ((L : ℂ) ^ 4) • q (Ad w⁻¹ Z) = (L ^ 4) • q (Ad w⁻¹ Z) by
    rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow]]
  exact (lieSubmodule hG).sub_mem ((lieSubmodule hG).nsmul_mem
    (hq (Ad_mem_lie (G.carrier.inv_mem hw) hZ)) _) hZ

/-- **`L q_c = L⁻³ (I + E_c) Ad_w` on `𝔤`** (Core, the proof of `lem:jacobian-factor`(iv)) at every
`w ∈ G`, if `q_c` maps `𝔤` to itself, for the real linear map `E_c` of `𝔤` which `jacobianDefect`
induces (`jacobianDefect_mapsTo_lie`). -/
theorem unitQcLie_eq_smul_comp (hL : L ≠ 0) (hw : w ∈ G.carrier)
    (hq : Set.MapsTo (unitQc r L V c) G.lie G.lie) :
    unitQcLie hG r L V c = ((L : ℝ) ^ 3)⁻¹ • ((1 + LieSpace.compress hG
      ((jacobianDefect L (unitQc r L V c) w : Mat →ₗ[ℂ] Mat).restrictScalars ℝ)) ∘ₗ
        ((LieSpace.adIsometry hG hw).toLinearEquiv : LieSpace hG →ₗ[ℝ] LieSpace hG)) := by
  have hLq : Set.MapsTo ((L : ℂ) • unitQc r L V c) G.lie G.lie := fun Z hZ ↦ by
    rw [smul_apply, Nat.cast_smul_eq_nsmul]
    exact (lieSubmodule hG).nsmul_mem (hq hZ) L
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL
  refine LinearMap.ext fun X ↦ LieSpace.ext ?_
  rw [unitQcLie, LieSpace.val_compress_of_mapsTo (T := (((L : ℂ) • unitQc r L V c :
      Mat →L[ℂ] Mat) : Mat →ₗ[ℂ] Mat).restrictScalars ℝ) hLq, LinearMap.smul_apply, map_smul,
    LinearMap.comp_apply, LinearMap.add_apply, map_add, one_apply_eq_self,
    LieSpace.val_compress_of_mapsTo (T := ((jacobianDefect L (unitQc r L V c) w :
      Mat →L[ℂ] Mat) : Mat →ₗ[ℂ] Mat).restrictScalars ℝ) (jacobianDefect_mapsTo_lie hG hw hq),
    LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv, LieSpace.val_adIsometry]
  simp only [LinearMap.restrictScalars_apply, ContinuousLinearMap.coe_coe, jacobianDefect_apply,
    smul_apply, add_sub_cancel, Ad_inv_Ad, ← Complex.coe_smul, smul_smul]
  congr 1
  push_cast
  field_simp

/-- **At a real configuration `𝗓_c` is real** (Core, `lem:jacobian-factor`(iv)): under the
hypothesis of `lem:unit-average-bond` at `c` with a form with values in `𝔤`, `𝗓_c(V)` is the real
number `realJacobianTerm hG r L V c = -log (L^{3d} |det(L q_c)|)`, with the determinant of the
real linear map `L q_c` of `𝔤`.  For a radius `ρ ≤ r_0²/(16 L³)`, as in
`IsRealNearTrivial.exists_unitQcLie_eq`.

The Core's proof: `E_c` is the complex linear extension of a real linear map `E'_c` of `𝔤`
(`jacobianDefect_mapsTo_lie`), so that `tr_ℂ E_c^k = tr_ℝ E'^k_c` and
`tr log (I + E_c) = log det (I + E'_c)` (`LinearMap.traceLogOneAdd_eq_ofReal_of_realForm`,
`LinearMap.traceLogOneAdd_eq_log_det_of_norm_comp_le`), with
`det (I + E'_c) = L^{3d} |det(L q_c)|` (`unitQcLie_eq_smul_comp`,
`mul_abs_det_unitQcLie_eq_of_eq`), `det (I + E'_c)` being positive, an exponential. -/
theorem IsRealNearTrivial.jacobianTerm_eq_realJacobianTerm {ρ : ℝ} (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) (h : IsRealNearTrivial L G V c ρ)
    (hρ : ρ ≤ 2 * unitNearRadius r L) :
    jacobianTerm hG r L V c = realJacobianTerm hG r L V c := by
  obtain ⟨w, hw⟩ := h.exists_isJacobianGauge hG hr hL hm hρ
  have hq := h.unitQc_mapsTo_lie hG hr hL hm hρ
  have hE := jacobianDefect_mapsTo_lie hG (q := unitQc r L V c) (L := L) hw.mem hq
  set S : LieSpace hG →ₗ[ℝ] LieSpace hG := LieSpace.compress hG
    ((jacobianDefect L (unitQc r L V c) w : Mat →ₗ[ℂ] Mat).restrictScalars ℝ) with hS_def
  have hS : ∀ X, LieSpace.val (S X) = jacobianDefect L (unitQc r L V c) w (LieSpace.val X) :=
    LieSpace.val_compress_of_mapsTo (T := ((jacobianDefect L (unitQc r L V c) w :
      Mat →L[ℂ] Mat) : Mat →ₗ[ℂ] Mat).restrictScalars ℝ) hE
  have hTS : ∀ X, jacobianMap hG L (unitQc r L V c) w ((LieSpace.realForm hG).incl X) =
      (LieSpace.realForm hG).incl (S X) := fun X ↦ Subtype.ext (by
    rw [jacobianMap_apply hG hw.mapsTo]
    simp [hS])
  have hSn : ∀ X, ‖LieSpace.val (S X)‖ ≤ 1 / 4 * ‖LieSpace.val X‖ := fun X ↦ by
    rw [hS]
    exact hw.norm_apply_le _ (lie_subset_lieC (LieSpace.val_mem X))
  have hpos : 0 < LinearMap.det (1 + S) := by
    rw [← LinearMap.exp_traceLogOneAdd_of_norm_comp_le LieSpace.val_injective S
      (by norm_num : (1 / 4 : ℝ) < 1) hSn, ← Real.exp_eq_exp_ℝ]
    exact Real.exp_pos _
  have hdet := mul_abs_det_unitQcLie_eq_of_eq hG hL.pos.ne' hw.mem
    (unitQcLie_eq_smul_comp hG hL.pos.ne' hw.mem hq)
  rw [← hS_def, abs_of_pos hpos] at hdet
  rw [hw.jacobianTerm_eq hG, jacobianTermWith, LinearMap.traceLogOneAdd_eq_ofReal_of_realForm
      (LieSpace.realForm hG) _ S hTS,
    LinearMap.traceLogOneAdd_eq_log_det_of_norm_comp_le LieSpace.val_injective S
      (by norm_num : (1 / 4 : ℝ) < 1) hSn, realJacobianTerm, hdet, Complex.ofReal_neg]

end WilsonLoop

end CoreLean
