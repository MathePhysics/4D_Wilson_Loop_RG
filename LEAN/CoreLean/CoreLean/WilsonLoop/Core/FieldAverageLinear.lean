module

public import CoreLean.WilsonLoop.Core.BlockAverageAnalytic
public import CoreLean.WilsonLoop.Core.FieldAverageAnalytic
public import CoreLean.WilsonLoop.Core.LevelAverage
public import CoreLean.WilsonLoop.Core.UnitAverageTrivial
public import CoreLean.WilsonLoop.GaugeGroup.AdExp
public import CoreLean.WilsonLoop.GaugeGroup.LogChartAnalytic
public import CoreLean.WilsonLoop.Lattice.ComplexTransport

/-!
# The linear part of the averages at the trivial field

At the trivial configuration the average `M` of one step has the linear part
`Q^{pl}(id) = Q(id) - D Λ(id)` (Core `prop:relative-average`(iii)): the straight average `Q(id)`
of `prop:relative-average`(v) up to the gradient of the linear part `Λ(id)` of the logarithms of
the site factors.  The gradients are carried along the levels, `Q(id) d = L⁻¹ d Q'(id)`
(`prop:relative-average`(iv), `blockLineAverage_bondGradient`), and the straight averages compose
(`prop:momentum-space`(i), `Scales.levelAverage_succ`); so the linear part at `B = 0` of the lift
`(1/i) log M^i(e^{iB})` of a `1`-form `B` of the fine lattice to the level `i` is `L^i Q_i B` up to
a gradient on `T^{(i)}`.

## Main definitions

* `CoreLean.WilsonLoop.expField hG V₀ A`, `CoreLean.WilsonLoop.logField hG V₀ V`: the gauge field
  `e^{iA} V₀` of a `1`-form with values in `𝔤`, and the `1`-form `(1/i) log (V V₀⁻¹)`; the charts
  `LieSpace.expChartAt` and `LieSpace.logChartAt` centred at `V₀`, read on the positive bonds.
* `CoreLean.WilsonLoop.siteTerm hG L`: the linear part `Λ(id)` at the trivial field of the
  logarithms of the site factors, at the images `L y` of the sites of the block lattice.

## Main statements

* `expField_eq_move`, `logChart_toConfig_eq_valForm_logField`: the charts of the gauge fields are
  the moves `GField.move` and the chart `Config.logChart` of the configurations;
  `GField.logChart_mem_lie`, `GField.norm_logChart_le`, `GField.move_logChart`: near `V₀` a gauge
  field is `e^{iB}V₀` with the exponents `B = (1/i) Log(V V₀⁻¹)` in `𝔤`, of the size of
  `V V₀⁻¹ - 1`.
* `smul_unitQ_one_apply`: `L Q^{pl}(id) = TsumL + Λ(c_-) - Λ(c_+)`, from upstream's linear part
  of the average at the trivial configuration.
* `TsumL_apply_eq_smul_blockLineAverage`: upstream's line sums `TsumL` are `L` times the straight
  average `blockLineAverage`.
* `hasFDerivAt_logField_blockAverage_expField`: one step, the derivative of
  `A ↦ (1/i) log M(e^{iA})` at `0` is `L Q(id) - d Λ(id)`.
* `Scales.comp_formCast_comp_smul_levelAverage_sub`: the derivatives compose along the levels,
  `(L Q(id) - d Ξ)(L^i Q_i - d Λ) = L^{i+1} Q_{i+1} - d Λ'`.
* `Scales.eventuallyEq_logField_fieldAverage_succ`: near `0` the lift to the level `i + 1` is the
  step after the lift to the level `i`.
* `Scales.exists_hasFDerivAt_logField_fieldAverage_expField`: **the derivative of
  `B ↦ (1/i) log M^i(e^{iB})` at `0` is `L^i Q_i - d Λ_i`** for a linear map `Λ_i`.

## Implementation notes

The source writes `Q_i(id)` for the linear part at the trivial field of the *relative* average of
order `i` (`def:relative-average-order`), and computes it as the block mean of the straight-path
means (`prop:momentum-space`(i)); `Scales.levelAverage` is defined by the latter.  The plain
average `M^i` (`fieldAverage`) differs from the relative one by the conjugation with the gauge
transformations `v_i` of `eq:average-of-product-order`, so the last statement above identifies
the linear part of `M^i` with `L^i Q_i` up to the gradient `d Λ_i` of the linear part of
`(1/i) log v_i`.  The gradient is not determined in the statement (the proof builds it, one step
at a time); its users (`S-lem:level-lift`(iii), (iv)) only need that it is one.

## References

* Core `prop:relative-average`(iii)–(v), `def:relative-average-order`,
  `eq:composite-linear-part`, `prop:relative-average-order`(i), (v),
  `eq:average-of-product-order`, `prop:momentum-space`(i), `lem:logarithm`.
* Supplement `S-lem:level-lift`(iii).
-/

@[expose] public section

open Filter Finset
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup LatticePaths BlockPaths RelativeAverage AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} (hG : G.LieInput)

/-! ### The exponential chart of the gauge fields and the forms with values in `𝔤` -/

/-- **The gauge field `e^{iA} V₀`** of a `1`-form `A` with values in `𝔤`, on the positive bonds:
the exponential chart `LieSpace.expChartAt` centred at `V₀`, read on the bonds `(μ, x)`. -/
def expField {n : ℕ} (V₀ : GField G n) (A : Fin 4 × Site n → LieSpace hG) : GField G n :=
  Function.curry (LieSpace.expChartAt (Function.uncurry V₀) A)

@[simp]
theorem expField_apply {n : ℕ} (V₀ : GField G n) (A : Fin 4 × Site n → LieSpace hG) (μ : Fin 4)
    (x : Site n) : expField hG V₀ A μ x = LieSpace.expChart (A (μ, x)) * V₀ μ x :=
  rfl

@[simp]
theorem expField_zero {n : ℕ} (V₀ : GField G n) :
    expField hG V₀ (0 : Fin 4 × Site n → LieSpace hG) = V₀ := by
  rw [expField, LieSpace.expChartAt_zero, Function.curry_uncurry]

/-- **`e^{i Ad_w A} = (e^{iA})^w`** for a constant gauge transformation `w ∈ G`
(`LieSpace.expChart_adHom`). -/
theorem expField_one_adField {n : ℕ} (w : G.carrier) (A : Fin 4 × Site n → LieSpace hG) :
    expField hG 1 (adField hG _ w A) = (expField hG 1 A).gauge fun _ ↦ w := by
  funext μ x
  rw [expField_apply, adField_apply, LieSpace.expChart_adHom]
  simp [GField.gauge]

/-- **The logarithm `(1/i) log (V V₀⁻¹)` of a gauge field in the chart centred at `V₀`**, a
`1`-form with values in `𝔤`: the inverse `LieSpace.logChartAt` of the exponential chart, read on
the bonds `(μ, x)`. -/
def logField {n : ℕ} (V₀ V : GField G n) : Fin 4 × Site n → LieSpace hG :=
  LieSpace.logChartAt hG (Function.uncurry V₀) (Function.uncurry V)

@[simp]
theorem logField_apply {n : ℕ} (V₀ V : GField G n) (c : Fin 4 × Site n) :
    logField hG V₀ V c = LieSpace.logChart hG (V c.1 c.2 * (V₀ c.1 c.2)⁻¹) :=
  rfl

@[simp]
theorem logField_self {n : ℕ} (V : GField G n) : logField hG V V = 0 := by
  funext c
  simp [LieSpace.logChart_one]

/-- **`e^{i (1/i) log (V V₀⁻¹)} V₀ = V`** for a gauge field all of whose values lie in the ball
`‖V(c) V₀(c)⁻¹ - 1‖ ≤ r_G` (Core `lem:logarithm`(ii)). -/
theorem expField_logField {r : ℝ} (hr : G.IsLogRadius r) {n : ℕ} {V₀ V : GField G n}
    (hV : ∀ μ x, ‖((V μ x * (V₀ μ x)⁻¹ : G.carrier) : GLN) - (1 : Mat)‖ ≤ r) :
    expField hG V₀ (logField hG V₀ V) = V := by
  funext μ x
  rw [expField_apply, logField_apply, LieSpace.expChart_logChart hG hr (hV μ x),
    inv_mul_cancel_right]

/-- **`(1/i) log (e^{iA} V₀ V₀⁻¹) = A` near `A = 0`** (Core `lem:logarithm`(i); the chart identity
`LieSpace.logChartAt_expChartAt`). -/
theorem eventually_logField_expField {n : ℕ} [NeZero n] (V₀ : GField G n) :
    ∀ᶠ A in 𝓝 (0 : Fin 4 × Site n → LieSpace hG), logField hG V₀ (expField hG V₀ A) = A := by
  have h (c : Fin 4 × Site n) :
      ∀ᶠ A in 𝓝 (0 : Fin 4 × Site n → LieSpace hG), ‖LieSpace.val (A c)‖ < Real.pi :=
    ((LieSpace.continuous_val.comp (continuous_apply c)).norm.continuousAt (x := 0)).eventually
      (gt_mem_nhds (by simpa using Real.pi_pos))
  filter_upwards [eventually_all.2 h] with A hA
  exact LieSpace.logChartAt_expChartAt _ hA

/-- The configuration of `e^{iA} V₀` is upstream's `e^{iA} V₀` (`moveC`). -/
theorem toConfig_expField {n : ℕ} (V₀ : GField G n) (A : Fin 4 × Site n → LieSpace hG) :
    (expField hG V₀ A).toConfig = moveC V₀.toConfig (valForm hG A) := by
  funext μ x
  simp [GField.toConfig, moveC]

/-- **`e^{iA} V₀` is the move of `V₀` by the form of `A`** (`GField.move`). -/
theorem expField_eq_move {n : ℕ} (V₀ : GField G n) (A : Fin 4 × Site n → LieSpace hG) :
    expField hG V₀ A = V₀.move (valForm hG A) (valForm_mem_lie A) :=
  rfl

/-- **Near `V₀` the chart of the configurations is the chart of the gauge fields** (Core,
`lem:logarithm`(ii)): if the quotients `V V₀⁻¹ ∈ G` lie within a number `r_G` of
`lem:logarithm`(ii) of `1`, the exponents `(1/i) Log(V V₀⁻¹)` (`Config.logChart`) are the form of
`logField V₀ V`, the projection onto `𝔤` being the identity there
(`LieSpace.val_logChart_eq_smul_logM`). -/
theorem logChart_toConfig_eq_valForm_logField {r : ℝ} (hr : G.IsLogRadius r) {n : ℕ}
    {V₀ V : GField G n} (hV : ∀ μ x, ‖((V μ x * (V₀ μ x)⁻¹ : G.carrier) : GLN) - (1 : Mat)‖ ≤ r) :
    Config.logChart V₀.toConfig V.toConfig = valForm hG (logField hG V₀ V) := by
  funext μ x
  rw [valForm_apply, logField_apply, LieSpace.val_logChart_eq_smul_logM hr (hV μ x)]
  rfl

namespace GField

variable {r : ℝ} {n : ℕ}

/-- **Near `V₀` the chart of a gauge field takes its values in `𝔤`** (Core, `lem:logarithm`(ii)):
if the quotients `V_μ(z) V₀_μ(z)⁻¹ ∈ G` lie within a number `r_G` of `lem:logarithm`(ii) of `1`,
the exponents `(1/i) Log(V V₀⁻¹)` lie in `𝔤`. -/
theorem logChart_mem_lie (hr : G.IsLogRadius r) {V₀ V : GField G n}
    (h : ∀ μ z, ‖((V μ z * (V₀ μ z)⁻¹ : G.carrier) : GLN) - (1 : Mat)‖ ≤ r) (μ : Fin 4)
    (z : Site n) : Config.logChart V₀.toConfig V.toConfig μ z ∈ G.lie :=
  hr.smul_logM_mem_lie (V μ z * (V₀ μ z)⁻¹).2 (h μ z)

/-- **The chart of a gauge field near `V₀` is bounded by the distance of the quotients from `1`**
(Core, `lem:logarithm`(ii), (iii)): `‖(1/i) Log(V V₀⁻¹)‖ ≤ (π/2)‖V V₀⁻¹ - 1‖` on the bonds whose
quotient lies within `r_G` of `1`. -/
theorem norm_logChart_le (hr : G.IsLogRadius r) {V₀ V : GField G n} {μ : Fin 4} {z : Site n}
    (h : ‖((V μ z * (V₀ μ z)⁻¹ : G.carrier) : GLN) - (1 : Mat)‖ ≤ r) :
    ‖Config.logChart V₀.toConfig V.toConfig μ z‖ ≤
      Real.pi / 2 * ‖((V μ z * (V₀ μ z)⁻¹ : G.carrier) : GLN) - (1 : Mat)‖ :=
  hr.norm_smul_logM_le (V μ z * (V₀ μ z)⁻¹).2 h

include hG in
/-- **Near `V₀` a gauge field is a move of `V₀`** (Core, `lem:logarithm`(ii)): if the quotients
`V_μ(z) V₀_μ(z)⁻¹` lie within a number `r_G` of `lem:logarithm`(ii) of `1`, then `V = e^{iB}V₀`
(`GField.move`) with the exponents `B = (1/i) Log(V V₀⁻¹)` of the chart (`expField_logField`). -/
theorem move_logChart (hr : G.IsLogRadius r) {V₀ V : GField G n}
    (h : ∀ μ z, ‖((V μ z * (V₀ μ z)⁻¹ : G.carrier) : GLN) - (1 : Mat)‖ ≤ r) :
    V₀.move (Config.logChart V₀.toConfig V.toConfig) (logChart_mem_lie hr h) = V := by
  rw [V₀.move_congr (logChart_toConfig_eq_valForm_logField hG hr h) _ (valForm_mem_lie _),
    ← expField_eq_move, expField_logField hG hr h]

include hG in
/-- **The quotient of a move by the field is within the size of the move of `1`**: for `B` with
values in `𝔤`, `‖(e^{iB}V₀)_μ(z) V₀_μ(z)⁻¹ - 1‖ = ‖e^{iB_μ(z)} - 1‖ ≤ ‖B_μ(z)‖`
(`LieSpace.norm_expChart_sub_one_le`). -/
theorem norm_move_mul_inv_sub_one_le (V₀ : GField G n) {B : Form1 N n}
    (hB : ∀ μ z, B μ z ∈ G.lie) (μ : Fin 4) (z : Site n) :
    ‖((V₀.move B hB μ z * (V₀ μ z)⁻¹ : G.carrier) : GLN) - (1 : Mat)‖ ≤ ‖B μ z‖ := by
  have e : V₀.move B hB μ z * (V₀ μ z)⁻¹ =
      LieSpace.expChart (LieSpace.mk (hG := hG) (B μ z) (hB μ z)) :=
    Subtype.ext (by rw [Subgroup.coe_mul, Subgroup.coe_inv, coe_move_apply, LieSpace.coe_expChart,
      LieSpace.val_mk, mul_inv_cancel_right])
  rw [e]
  exact LieSpace.norm_expChart_sub_one_le _

end GField

/-- The values of `e^{iA} V₀` are real analytic in `A`: `e^{iA_σ(w)} V₀_σ(w)`, with the
exponential chart real analytic (`LieSpace.analyticAt_coe_expChart`). -/
theorem analyticAt_expField_apply {n : ℕ} [NeZero n] (V₀ : GField G n) (σ : Fin 4) (w : Site n)
    (A₀ : Fin 4 × Site n → LieSpace hG) :
    AnalyticAt ℝ (fun A ↦ ((expField hG V₀ A σ w : GLN) : Mat)) A₀ := by
  simp only [expField_apply, Subgroup.coe_mul, Units.val_mul]
  exact ((LieSpace.analyticAt_coe_expChart _).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 × Site n ↦ LieSpace hG)
      (σ, w)).analyticAt A₀)).mul analyticAt_const

/-- The field `e^{iA} V₀` of transported data is the transported field. -/
theorem expField_formCast {n n' : ℕ} (h : n = n') (V₀ : GField G n)
    (A : Fin 4 × Site n → LieSpace hG) :
    expField hG (V₀.cast h) (formCast (LieSpace hG) h A) = (expField hG V₀ A).cast h := by
  subst h
  rfl

/-- The logarithm of transported fields is the transported logarithm. -/
theorem logField_cast {n n' : ℕ} (h : n = n') (V₀ V : GField G n) :
    logField hG (V₀.cast h) (V.cast h) = formCast (LieSpace hG) h (logField hG V₀ V) := by
  subst h
  rfl

/-! ### One step -/

section Step

variable {m L : ℕ} [NeZero m] [NeZero (L * m)]

/-- **The linear part `Λ(id)` of the logarithms of the site factors** at the trivial field
(Core `prop:relative-average`(iii)), at the images `L y` of the sites `y` of the block lattice,
read in `𝔤`: `proj (siteL (L y) A)` with upstream's `RelativeAverage.siteL`. -/
def siteTerm (L : ℕ) : (Fin 4 × Site (L * m) → LieSpace hG) →ₗ[ℝ] (Site m → LieSpace hG) :=
  LinearMap.pi fun y ↦ LieSpace.proj hG ∘ₗ
    ((siteL (scaleSite L y) (L / 2)).toLinearMap.restrictScalars ℝ) ∘ₗ valForm hG

omit [NeZero m] [NeZero (L * m)] in
theorem siteTerm_apply (A : Fin 4 × Site (L * m) → LieSpace hG) (y : Site m) :
    siteTerm hG L A y = LieSpace.proj hG (siteL (scaleSite L y) (L / 2) (valForm hG A)) :=
  rfl

/-- **`L Q^{pl}(id) = TsumL + Λ(c_-) - Λ(c_+)`** (Core `prop:relative-average`(iii), (v) at
`𝐔 = id`): `L` times the linear map `Q̃` of `eq:unit-average` at the trivial field is upstream's
linear part `siteL(c_-) - siteL(c_+) + TsumL` of the average at the trivial configuration, at the
images of the ends of the bond. -/
theorem smul_unitQ_one_apply {r : ℝ} (hr : 0 < r) (hL : Odd L) (B : Form1 N (L * m)) (μ : Fin 4)
    (y : Site m) :
    (L : ℂ) • unitQ r L (1 : Config N (L * m)) B μ y =
      TsumL (scaleSite L y) μ (L / 2) B + siteL (scaleSite L y) (L / 2) B -
        siteL (scaleSite L (y + unit m μ)) (L / 2) B := by
  have hL2 : 2 * (L / 2) + 1 = L := Nat.two_mul_div_two_add_one_of_odd hL
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hL.pos.ne'
  rw [unitQ_apply_eq_Qpl hL (Config.avgLoopsLtAt_one (μ := μ) (y := y) hr), ← oneC_eq_one,
    Qpl_eq_smul_fderiv, (hasFDerivAt_unitLog_oneC _ μ _).fderiv, smul_apply, cPlus, hL2,
    smul_smul, mul_inv_cancel₀ hL0, one_smul, add_apply, sub_apply, ← scaleSite_add_unit]
  abel

omit [NeZero m] [NeZero (L * m)] in
/-- **Upstream's line sums are `2h + 1` times the straight average**: `TsumL` at the image `ι(y)`
is `(2h + 1) (Q A)(μ, y)`, `Q` the straight average over the cubes of side `2h + 1`. -/
theorem TsumL_apply_eq_smul_blockLineAverage {n : ℕ} [NeZero n] (h : ℕ) (ι : Site m → Site n)
    (B : Form1 N n) (μ : Fin 4) (y : Site m) :
    TsumL (ι y) μ h B =
      ((2 * h + 1 : ℕ) : ℝ) • blockLineAverage Mat h ι (fun c ↦ B c.1 c.2) (μ, y) := by
  rw [TsumL, smul_apply, sum_apply, blockLineAverage_apply, smul_smul]
  simp_rw [RegularAverages.segZ_nat, RelativeAverage.BsumL_seg_true, sum_apply, evalL_apply]
  have hn : ((2 * h + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [show ((2 * h + 1 : ℕ) : ℝ) * (((2 * h + 1 : ℕ) : ℝ) ^ 5)⁻¹ =
    ((((2 * h + 1 : ℕ) : ℝ) ^ 4)⁻¹ : ℝ) by field_simp, ← Complex.coe_smul]
  push_cast
  rfl

/-- **One step: the linear part of `(1/i) log M(e^{iA})` at `A = 0` is `L Q(id) - d Λ(id)`**
(Core `prop:relative-average`(iii), (v) at `𝐔 = id`): the straight average (`blockLineAverage`)
times `L`, up to the gradient of the linear part `Λ(id)` of the logarithms of the site factors
(`siteTerm`). -/
theorem hasFDerivAt_logField_blockAverage_expField [CompactSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hL : Odd L) :
    HasFDerivAt (fun A : Fin 4 × Site (L * m) → LieSpace hG ↦
        logField hG 1 (blockAverage G hr L (expField hG 1 A)))
      (((L : ℝ) • blockLineAverage (LieSpace hG) (L / 2) (scaleSite L) -
        bondGradient (LieSpace hG) ∘ₗ siteTerm hG L).toContinuousLinearMap) 0 := by
  rw [hasFDerivAt_pi']
  rintro ⟨μ, y⟩
  have hg : HasFDerivAt (𝕜 := ℝ) (fun B ↦ unitAvgLog r L 1 B μ y)
      ((fderiv ℂ (fun B ↦ unitAvgLog r L 1 B μ y) 0).restrictScalars ℝ) (valForm hG 0) := by
    rw [map_zero]
    exact (differentiableAt_unitAvgLog_apply_zero hL hr.lt_one.le
      (Config.avgLoopsLtAt_one hr.pos)).hasFDerivAt.restrictScalars ℝ
  have hc := (LieSpace.proj hG).toContinuousLinearMap.hasFDerivAt.comp
    (0 : Fin 4 × Site (L * m) → LieSpace hG)
    (hg.comp 0 (valForm hG).toContinuousLinearMap.hasFDerivAt)
  refine (hc.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · have hW : ContinuousAt (fun A : Fin 4 × Site (L * m) → LieSpace hG ↦
        (((moveC 1 (valForm hG A)).blockAverage r L μ y : GLN) : Mat)) 0 := by
      have ha := Config.analyticAt_blockAverage_apply (μ := μ) (y := y) hL hr.lt_one.le
        (U := fun B : Form1 N (L * m) ↦ moveC 1 B) (p₀ := 0)
        (fun σ w ↦ analyticAt_moveC_apply (fun _ _ ↦ analyticAt_const) analyticAt_id σ w)
        (by rw [moveC_zero]; exact Config.avgLoopsLtAt_one hr.pos)
      exact ha.continuousAt.comp_of_eq
        (valForm hG).toContinuousLinearMap.continuous.continuousAt (map_zero _)
    have h0 : ‖(((moveC 1 (valForm hG 0)).blockAverage r L μ y : GLN) : Mat) - 1‖ < r := by
      simpa [moveC_zero] using hr.pos
    filter_upwards [(hW.sub (continuousAt_const (y := (1 : Mat)))).norm.eventually
      (Iic_mem_nhds h0)] with A hA
    simp only [Function.comp_apply, logField_apply, LinearMap.coe_toContinuousLinearMap',
      unitAvgLog]
    rw [LieSpace.logChart_eq_proj_smul_logM (hG := hG) hr (by simpa [toConfig_expField] using hA)]
    simp [toConfig_expField]
  · have hL2 : ((2 * (L / 2) + 1 : ℕ) : ℝ) = L := by
      exact_mod_cast Nat.two_mul_div_two_add_one_of_odd hL
    have hfd (B : Form1 N (L * m)) :
        fderiv ℂ (fun B ↦ unitAvgLog r L 1 B μ y) 0 B = (L : ℂ) • unitQ r L 1 B μ y := by
      rw [unitQ_apply, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 hL.pos.ne'), one_smul]
    have hQ (A : Fin 4 × Site (L * m) → LieSpace hG) :
        LieSpace.proj hG (TsumL (scaleSite L y) μ (L / 2) (valForm hG A)) =
          (L : ℝ) • blockLineAverage (LieSpace hG) (L / 2) (scaleSite L) A (μ, y) := by
      rw [TsumL_apply_eq_smul_blockLineAverage, hL2, map_smul]
      congr 1
      simpa [Function.comp_def] using congrFun (comp_blockLineAverage (LieSpace.proj hG) (L / 2)
        (scaleSite L) fun c ↦ valForm hG A c.1 c.2) (μ, y)
    ext A : 1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
      LinearMap.coe_toContinuousLinearMap', ContinuousLinearMap.proj_apply, hfd,
      smul_unitQ_one_apply hr.pos hL, map_add, map_sub, hQ]
    simp only [FunLike.coe_sub, Pi.sub_apply, LinearMap.coe_toContinuousLinearMap',
      LinearMap.smul_apply, LinearMap.comp_apply, bondGradient_apply, siteTerm_apply]
    rw [show y + unit m μ = y + Pi.single μ 1 from rfl, Pi.smul_apply, sub_sub_eq_add_sub]

end Step

/-! ### The levels -/

namespace Scales

variable [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

/-- **`M^0` is the transport of the fields from the fine lattice to `T^{(0)}`**, the same
lattice. -/
theorem fieldAverage_zero_apply (hi : 0 ≤ S.k) (h : S.cellNum 0 = S.size) (V : GField G S.size)
    (μ : Fin 4) (x : Site (S.cellNum 0)) : fieldAverage S hr 0 hi V μ x = V μ (x.cast h) :=
  GField.cast_apply_eq (S.fineSize_cellNum (j := 0) (by omega)) V μ x

/-- **The derivatives compose along the levels** (Core `eq:composite-linear-part` and
`prop:relative-average-order`(v) at `𝐔 = id`): the step `L Q(id) - d Σ` after `L^i Q_i - d Λ` is
`L^{i+1} Q_{i+1} - d Λ'` with `Λ' = Q'(id) Λ + Σ (L^i Q_i - d Λ)`, for any linear `Σ` and `Λ`
and forms with values in any real vector space. -/
theorem comp_formCast_comp_smul_levelAverage_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    {i : ℕ} (hi : i < S.mT + S.k)
    (Ξ : (Fin 4 × Site (S.L * S.cellNum (i + 1)) → E) →ₗ[ℝ] (Site (S.cellNum (i + 1)) → E))
    (Λ : (Fin 4 × Site S.size → E) →ₗ[ℝ] (Site (S.cellNum i) → E)) :
    ((S.L : ℝ) • blockLineAverage E (S.L / 2) (scaleSite S.L) - bondGradient E ∘ₗ Ξ) ∘ₗ
        (formCast E (S.L_mul_cellNum_succ hi).symm).toLinearMap ∘ₗ
          (((S.L ^ i : ℕ) : ℝ) • S.levelAverage E i hi.le - bondGradient E ∘ₗ Λ) =
      ((S.L ^ (i + 1) : ℕ) : ℝ) • S.levelAverage E (i + 1) hi -
        bondGradient E ∘ₗ (blockMean E (S.L / 2) (S.stepEmbedding i hi) ∘ₗ Λ +
          Ξ ∘ₗ (formCast E (S.L_mul_cellNum_succ hi).symm).toLinearMap ∘ₗ
            (((S.L ^ i : ℕ) : ℝ) • S.levelAverage E i hi.le - bondGradient E ∘ₗ Λ)) := by
  have hL0 : (S.L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.L_pos.ne'
  have hL2 : 2 * (S.L / 2) + 1 = S.L := Nat.two_mul_div_two_add_one_of_odd S.odd_L
  have hsc : IsScaling (2 * (S.L / 2) + 1 : ℕ) (S.stepEmbedding i hi) := by
    rw [hL2]
    exact S.isScaling_stepEmbedding hi
  have hι : Site.cast (S.L_mul_cellNum_succ hi) ∘ scaleSite S.L = S.stepEmbedding i hi := by
    funext y
    rfl
  refine LinearMap.ext fun B ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
    LinearEquiv.coe_coe, map_sub, map_smul, map_add, blockLineAverage_formCast, hι,
    ← S.levelAverage_succ hi, blockLineAverage_bondGradient hsc, hL2]
  rw [smul_smul (S.L : ℝ) (S.L : ℝ)⁻¹, mul_inv_cancel₀ hL0, one_smul]
  push_cast
  module

/-- **The lift to the level `i + 1` is the step after the lift to the level `i`**, near `B = 0`:
`(1/i) log M^{i+1}(e^{iB}) = (1/i) log M(e^{i B_i})` with `B_i = (1/i) log M^i(e^{iB})`, since
`e^{i B_i} = M^i(e^{iB})` while the values of `M^i(e^{iB})` lie near `1` (Core
`lem:logarithm`(ii)). -/
theorem eventuallyEq_logField_fieldAverage_succ {i : ℕ} (hi : i + 1 ≤ S.k) :
    (fun B ↦ logField hG 1 (fieldAverage S hr (i + 1) hi (expField hG 1 B))) =ᶠ[𝓝 0]
      fun B ↦ logField hG 1 (blockAverage G hr S.L (expField hG 1
        (formCast (LieSpace hG) (S.L_mul_cellNum_succ (by omega)).symm
          (logField hG 1 (fieldAverage S hr i (by omega) (expField hG 1 B)))))) := by
  have hnear (μ : Fin 4) (x : Site (S.cellNum i)) :
      ∀ᶠ B in 𝓝 (0 : Fin 4 × Site S.size → LieSpace hG),
        ‖((fieldAverage S hr i (by omega) (expField hG 1 B) μ x : GLN) : Mat) - 1‖ ≤ r := by
    have ha := (analyticAt_fieldAverage_apply S hr (V := expField hG 1) (p₀ := 0)
      (fun σ w ↦ analyticAt_expField_apply hG 1 σ w 0) (expField_zero hG 1) (by omega) μ
        x).continuousAt
    refine (ha.sub (continuousAt_const (y := (1 : Mat)))).norm.eventually (Iic_mem_nhds ?_)
    simpa using hr.pos
  filter_upwards [eventually_all.2 fun μ ↦ eventually_all.2 (hnear μ)] with B hB
  rw [← GField.cast_one (S.L_mul_cellNum_succ (by omega)).symm, expField_formCast,
    expField_logField hG hr (V₀ := 1) fun μ x ↦ by simpa using hB μ x, fieldAverage_succ]

/-- **The linear part of `(1/i) log M^i(e^{iB})` at `B = 0` is `L^i Q_i` up to a gradient**
(Supplement `S-lem:level-lift`(iii); from Core `prop:relative-average-order`(i),
`eq:average-of-product-order` at `𝐔 = id`, with `def:relative-average-order`,
`eq:composite-linear-part` and `prop:momentum-space`(i)): for a `1`-form `B` of the fine lattice
with values in `𝔤`, the map `B ↦ (1/i) log M^i(e^{iB})` has at `0` the derivative `L^i Q_i - d Λ_i`
for a linear map `Λ_i` from the `1`-forms of the fine lattice to the `0`-forms of `T^{(i)}`, `Q_i`
the straight average of order `i` (`levelAverage`).  In the source `Λ_i` is the linear part of
`(1/i) log v_i(·)` of the gauge transformations `v_i` of `eq:average-of-product-order`; the factor
`L^i = a_i/a_0` converts the spacing `a_i` of `T^{(i)}` to that of the fine lattice. -/
theorem exists_hasFDerivAt_logField_fieldAverage_expField {i : ℕ} (hi : i ≤ S.k) :
    ∃ Λ : (Fin 4 × Site S.size → LieSpace hG) →ₗ[ℝ] (Site (S.cellNum i) → LieSpace hG),
      HasFDerivAt (fun B ↦ logField hG 1 (fieldAverage S hr i hi (expField hG 1 B)))
        ((((S.L ^ i : ℕ) : ℝ) • S.levelAverage (LieSpace hG) i (by omega) -
          bondGradient (LieSpace hG) ∘ₗ Λ).toContinuousLinearMap) 0 := by
  induction i with
  | zero =>
    refine ⟨0, ?_⟩
    have hc := (S.levelAverage (LieSpace hG) 0 (by omega)).toContinuousLinearMap.hasFDerivAt
      (x := (0 : Fin 4 × Site S.size → LieSpace hG))
    refine (hc.congr_of_eventuallyEq ?_).congr_fderiv ?_
    · have h0 : S.cellNum 0 = S.size := (S.fineSize_cellNum (j := 0) (by omega)).symm
      filter_upwards [eventually_logField_expField hG 1] with B hB
      funext c
      have hc := congrFun hB (c.1, c.2.cast h0)
      simp only [logField_apply, Pi.one_apply, _root_.inv_one, mul_one] at hc
      rw [LinearMap.coe_toContinuousLinearMap', logField_apply, Pi.one_apply, Pi.one_apply,
        _root_.inv_one, mul_one, S.fieldAverage_zero_apply hr _ h0, hc]
      exact (S.levelAverage_zero_apply _ _ B c).symm
    · ext A : 1
      simp
  | succ i ih =>
    obtain ⟨Λ, hΛ⟩ := ih (by omega)
    have hi' : i < S.mT + S.k := by omega
    have h0 : logField hG 1 (fieldAverage S hr i (by omega) (expField hG 1 0)) = 0 := by simp
    have hstep : HasFDerivAt (fun A ↦ logField hG 1 (blockAverage G hr S.L (expField hG 1 A)))
        (((S.L : ℝ) • blockLineAverage (LieSpace hG) (S.L / 2) (scaleSite S.L) -
          bondGradient (LieSpace hG) ∘ₗ siteTerm hG S.L).toContinuousLinearMap)
        (formCast (LieSpace hG) (S.L_mul_cellNum_succ hi').symm
          (logField hG 1 (fieldAverage S hr i (by omega) (expField hG 1 0)))) := by
      rw [h0, map_zero]
      exact hasFDerivAt_logField_blockAverage_expField hG hr S.odd_L
    have hc := hstep.comp 0 ((formCast (LieSpace hG)
      (S.L_mul_cellNum_succ hi').symm).toLinearMap.toContinuousLinearMap.hasFDerivAt.comp 0 hΛ)
    refine ⟨blockMean (LieSpace hG) (S.L / 2) (S.stepEmbedding i hi') ∘ₗ Λ +
      siteTerm hG S.L ∘ₗ (formCast (LieSpace hG) (S.L_mul_cellNum_succ hi').symm).toLinearMap ∘ₗ
        (((S.L ^ i : ℕ) : ℝ) • S.levelAverage (LieSpace hG) i hi'.le -
          bondGradient (LieSpace hG) ∘ₗ Λ),
      (hc.congr_of_eventuallyEq (S.eventuallyEq_logField_fieldAverage_succ hG hr hi)
        ).congr_fderiv ?_⟩
    ext B : 1
    exact LinearMap.congr_fun (S.comp_formCast_comp_smul_levelAverage_sub hi' (siteTerm hG S.L) Λ) B

end Scales

end CoreLean.WilsonLoop
