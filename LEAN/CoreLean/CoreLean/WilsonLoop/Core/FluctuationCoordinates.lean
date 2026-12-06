import CoreLean.WilsonLoop.Core.CoordinateSetting
import CoreLean.WilsonLoop.GaugeGroup.LieSpace
import CoreLean.WilsonLoop.Lattice.Glue

/-!
# The coordinates of the fluctuation and their Jacobian

A step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:fluctuation-field`) integrates
the field `V_j` on a set `𝖻'` of bonds of the unit lattice with its averages `W` on a set `𝖼'` of
bonds of the block lattice held fixed.  It does so in the coordinates

`B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)`, `Ψ(W, B̃) = e^{i B'_W(B̃)} V^ref_W`
(`eq:fluctuation-coordinates`),

where `B̃` is a function on `𝖻'^*` with values in `𝔤` and `V^ref_W` a reference field with the
averages `W`; the averages of `Ψ(W, B̃)` are `W`, `Ψ` is injective, and the Haar measure of `V_j`
is the image of `𝒥(W, B̃) dB̃ dW` (`thm:fluctuation-coordinates`, `eq:fluctuation-jacobian`), with
the Jacobian `eq:jacobian` built on the density `σ` of the Haar measure in exponential
coordinates (`def:haar-density`).  This file defines these objects and states the theorem.

## Main definitions

* `CoreLean.WilsonLoop.haarDensity hG`, `haarDensityZero hG`: the density `σ` of the Haar measure
  of `G` in the exponential coordinates `X ↦ e^{iX}` and `σ₀ = σ(0)` (`def:haar-density`), with
  `chartBall hG` the ball `‖X‖ < log 2` and `chartHaar hG` the Haar measure read in the chart.
* `CoreLean.WilsonLoop.lieForm T B`: a function `B` on a finite set `T` of bonds with values in
  `𝔤`, extended by zero to a form (`lieForm_eq_sum`: the sum of the forms `δ_b B(b)`); and
  `compressForms T T' A`, the real linear map of such functions defined by a map `A` of forms.
* `CoreLean.WilsonLoop.linearisedForm`, `linearisedField`: `B'_W(B̃)`, as a form and as a function
  on `𝖻'` with values in `𝔤`; `fluctCoord`: `Ψ(W, B̃)`, a gauge field on `𝖻'`
  (`eq:fluctuation-coordinates`).
* `CoreLean.WilsonLoop.fluctJacobian`: the Jacobian `𝒥(W, B̃)` (`eq:jacobian`), with its factors
  `unitQcLie` (`L q_c` as a real linear map of `𝔤`), `centralFactor` (`Π_c |det(L q_c)|⁻¹`, the
  factor `z^{(n)}` of `def:step-weights`(iii)) and `linearisingDet` (`det(I - h ∂D̃/∂B (C B̃))`).
* `CoreLean.WilsonLoop.coarseAverage`: the averages on `𝖼'` of a gauge field.
* `CoreLean.WilsonLoop.IsReferenceFamily`: the hypotheses of `thm:fluctuation-coordinates` on the
  family `W ↦ V^ref_W`.

## Main statements

* `def:haar-density`, sorried: `integral_eq_setIntegral_haarDensity` (the defining property of
  `σ`), `continuousOn_haarDensity`, `haarDensityZero_pos`, `haarDensity_ae_eq_rnDeriv`; proved:
  `haarDensity_nonneg`, `injOn_expChart_chartBall`.
* `thm:fluctuation-coordinates`, sorried: (i) `coarseAverage_glue_fluctCoord`, (ii)
  `injOn_fluctCoord`, `exists_fluctCoord_eq`, (iii) `integral_eq_integral_fluctCoord`
  (`eq:fluctuation-jacobian`).

## Implementation notes

* **`σ` as a limit.**  The Core defines `σ` on the ball `‖X‖ < log 2` by
  `∫ f(V) dV = ∫ f(e^{iX}) σ(X) dX`.  A Radon–Nikodym derivative is defined only almost
  everywhere, and the Core evaluates `σ` at points (`σ₀ = σ(0)` enters the constant of a step,
  `def:step-weights`).  Here `σ(X)` is the limit, as `ε → 0+`, of the ratio of the Haar measure of
  the image of the ball of radius `ε` about `X` to its Lebesgue measure: the continuous density at
  every point of the open ball `‖X‖ < log 2`, where the chart is injective.  The ratio is taken in
  `[0, ∞]`, so that `σ ≥ 0` everywhere.  Off that ball the Core does not define `σ`, and the
  statements do not use these values.  The defining property is the sorried
  `integral_eq_setIntegral_haarDensity`, and `haarDensity_ae_eq_rnDeriv` relates `σ` to Mathlib's
  Radon–Nikodym derivative.
* **Values in `𝔤`.**  The Core's `B'_W(B̃)` has values in `𝔤` by `prop:unit-linearising`(ii)
  (reality of `D̃`) and `lem:unit-average-bond`(iv) (reality of `q_c`).  To have `Ψ(W, B̃)` a gauge
  field by definition, `linearisedField` projects the values of the form `linearisedForm` onto
  `𝔤` (`GaugeGroup.LieSpace.proj`), which changes nothing where they lie in `𝔤`; likewise the
  determinants of `eq:jacobian`, "of real linear maps of `𝔤`", are those of the compressions
  `GaugeGroup.LieSpace.compress` of the maps `L q_c` and `h ∂D̃/∂B`, which are their restrictions
  where they preserve `𝔤`.
* **Fields on sets of bonds.**  A gauge field on `𝖻'` is a function `𝖻' → G`, with the product
  `Measure.pi` of the Haar measures; its averages on `𝖼'` are taken after gluing it with the fixed
  field off `𝖻'` (`GField.glue`), as in the Core.  A function on `𝖻'^*` with values in `𝔤` is a
  function `𝖻'^* → 𝔤` with the product of the Lebesgue measures of `𝔤` (`volume`).
* **The number `a_8`.**  The Core fixes a number `a_8` subject to the conditions
  `eq:coordinates-constant`, of which only the first, `(2 + 4 L³ C_ul) a_8 ≤ a_7`, is used in the
  proof of (i)–(iii) (the others serve `prop:action-fluctuation`).  The statements here hold for
  every `a_8 > 0` with this first condition, which includes the Core's `a_8`.
* **Lattice size.**  As in `Core/CoordinateSetting.lean`, the block lattice has at least three
  points per side.
* **Not stated.**  The paragraph "the case of a step" of the proof of
  `thm:fluctuation-coordinates` (`V^ref_W = V^{(n)}_W` is a reference family) needs the minimiser
  in the axial gauge of `thm:background-field` as a function of `W` and
  `prop:unit-linearising`(iv), neither of which is formalised yet.

## References

* Core, `def:group`, `def:unit-average`, `def:coordinate-setting`, `prop:unit-linearising`,
  `def:haar-density`, `thm:fluctuation-coordinates`, `eq:fluctuation-coordinates`,
  `eq:fluctuation-jacobian`, `eq:jacobian`.
-/

open MeasureTheory Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open GaugeGroup

namespace WilsonLoop

/-! ### The density of the Haar measure (`def:haar-density`) -/

section HaarDensity

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The ball `‖X‖ < log 2` of `𝔤`** (operator norm), on which the exponential chart is injective
(Core, `def:haar-density`, `lem:logarithm`(i)). -/
def chartBall : Set (LieSpace hG) := {X | ‖LieSpace.val X‖ < Real.log 2}

theorem mem_chartBall {X : LieSpace hG} : X ∈ chartBall hG ↔ ‖LieSpace.val X‖ < Real.log 2 :=
  Iff.rfl

/-- The exponential chart is injective on the ball `‖X‖ < log 2`. -/
theorem injOn_expChart_chartBall : Set.InjOn LieSpace.expChart (chartBall hG) :=
  LieSpace.injOn_expChart.mono fun _ hX ↦
    hX.trans ((Real.log_two_lt_d9.trans_le (by norm_num)).trans Real.pi_gt_three)

variable [CompactSpace G.carrier]

/-- **The Haar measure of `G` read in the exponential chart on the ball `‖X‖ < log 2`**: the
measure `S ↦ |exp(i (S ∩ {‖X‖ < log 2}))|_{Haar}` on `𝔤`, the pull-back of the normalised Haar
measure along the chart restricted to the ball (where it is injective), pushed forward to `𝔤`. -/
def chartHaar : Measure (LieSpace hG) :=
  ((haar G).comap fun X : chartBall hG ↦ LieSpace.expChart X.1).map Subtype.val

/-- **The density `σ` of the Haar measure in exponential coordinates** (Core, `def:haar-density`):
`σ(X) = lim_{ε → 0+} |exp(i B_ε(X))|_{Haar} / |B_ε(X)|`, the limit of the ratio of the normalised
Haar measure of the image under `X ↦ e^{iX}` of the closed ball of radius `ε` about `X` to its
Lebesgue measure (the Lebesgue measure of `𝔤` of the scalar product of `def:group`), taken in
`[0, ∞]`.  It is, by `integral_eq_setIntegral_haarDensity`, the density of `def:haar-density` on
the ball `‖X‖ < log 2`, where it is continuous (`continuousOn_haarDensity`) and equal almost
everywhere to the Radon–Nikodym derivative of `chartHaar` (`haarDensity_ae_eq_rnDeriv`). -/
def haarDensity (X : LieSpace hG) : ℝ :=
  (limUnder (𝓝[>] 0) fun ε : ℝ ↦
    haar G (LieSpace.expChart '' Metric.closedBall X ε) / volume (Metric.closedBall X ε)).toReal

/-- **The number `σ₀ = σ(0)`** (Core, `def:haar-density`). -/
def haarDensityZero : ℝ := haarDensity hG 0

theorem haarDensityZero_def : haarDensityZero hG = haarDensity hG 0 := rfl

theorem haarDensity_nonneg (X : LieSpace hG) : 0 ≤ haarDensity hG X := ENNReal.toReal_nonneg

/-- **`def:haar-density`, the defining property of `σ`**: for a continuous function `f` on `G`
supported in the image of the ball `‖X‖ < log 2` of `𝔤` (operator norm),
`∫ f(V) dV = ∫_{‖X‖ < log 2} f(e^{iX}) σ(X) dX`; here for `f` with values in any real Banach
space. -/
theorem integral_eq_setIntegral_haarDensity {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : G.carrier → E} (hf : Continuous f)
    (hsupp : tsupport f ⊆ LieSpace.expChart '' chartBall hG) :
    ∫ V, f V ∂haar G = ∫ X in chartBall hG, haarDensity hG X • f (LieSpace.expChart X) := by
  sorry

/-- **`σ` is continuous on the ball `‖X‖ < log 2`** (Core, `def:haar-density`, where `σ` is the
continuous density of the smooth chart; `lem:gauge-normalisation` uses it near `0`). -/
theorem continuousOn_haarDensity : ContinuousOn (haarDensity hG) (chartBall hG) := by
  sorry

/-- **`σ₀ > 0`** (Core, `def:haar-density`; `log σ₀` enters the constant of a step,
`eq:step-constant`). -/
theorem haarDensityZero_pos : 0 < haarDensityZero hG := by
  sorry

/-- **`σ` is the Radon–Nikodym derivative of the Haar measure in the chart**: almost everywhere
on the ball `‖X‖ < log 2`, `σ = d(chartHaar)/dX`, by the differentiation theorem of Besicovitch
(`Besicovitch.ae_tendsto_rnDeriv`) and the uniqueness of limits. -/
theorem haarDensity_ae_eq_rnDeriv :
    haarDensity hG =ᵐ[volume.restrict (chartBall hG)]
      fun X ↦ ((chartHaar hG).rnDeriv volume X).toReal := by
  sorry

end HaarDensity

/-! ### Functions on sets of bonds with values in `𝔤` -/

section LieForm

variable {G : GaugeGroup N} {hG : G.LieInput} {n : ℕ}

variable (hG) in
/-- **A function on a finite set `T` of bonds with values in `𝔤`, extended by zero to a form**,
a real linear map. -/
def lieForm (T : Finset (Fin 4 × Site n)) : (T → LieSpace hG) →ₗ[ℝ] Form1 N n where
  toFun B μ x := if h : (μ, x) ∈ T then LieSpace.val (B ⟨(μ, x), h⟩) else 0
  map_add' B B' := by
    funext μ x
    by_cases h : (μ, x) ∈ T <;> simp [h]
  map_smul' a B := by
    funext μ x
    by_cases h : (μ, x) ∈ T <;> simp [h]

theorem lieForm_apply_of_mem {T : Finset (Fin 4 × Site n)} (B : T → LieSpace hG) {μ : Fin 4}
    {x : Site n} (h : (μ, x) ∈ T) : lieForm hG T B μ x = LieSpace.val (B ⟨(μ, x), h⟩) := by
  simp [lieForm, h]

theorem lieForm_apply_of_notMem {T : Finset (Fin 4 × Site n)} (B : T → LieSpace hG) {μ : Fin 4}
    {x : Site n} (h : (μ, x) ∉ T) : lieForm hG T B μ x = 0 := by
  simp [lieForm, h]

/-- The values of `lieForm` lie in `𝔤`. -/
theorem lieForm_apply_mem {T : Finset (Fin 4 × Site n)} (B : T → LieSpace hG) (μ : Fin 4)
    (x : Site n) : lieForm hG T B μ x ∈ G.lie := by
  by_cases h : (μ, x) ∈ T
  · rw [lieForm_apply_of_mem B h]
    exact LieSpace.val_mem _
  · rw [lieForm_apply_of_notMem B h]
    exact G.zero_mem_lie

/-- **`lieForm` as a sum of forms carried by one bond**: `B = Σ_{b ∈ T} δ_b B(b)`. -/
theorem lieForm_eq_sum {T : Finset (Fin 4 × Site n)} (B : T → LieSpace hG) :
    lieForm hG T B = ∑ b : T, Form1.single b.1 (LieSpace.val (B b)) := by
  funext μ x
  simp only [Finset.sum_apply]
  by_cases h : (μ, x) ∈ T
  · rw [lieForm_apply_of_mem B h, Finset.sum_eq_single ⟨(μ, x), h⟩ (fun b _ hb ↦
      Form1.single_apply_of_ne _ fun e ↦ hb (Subtype.ext e.symm)) (by simp)]
    exact (Form1.single_apply_self _ _).symm
  · rw [lieForm_apply_of_notMem B h]
    exact (Finset.sum_eq_zero fun b _ ↦ Form1.single_apply_of_ne _ fun e ↦ h (e ▸ b.2)).symm

/-- **A function on the central bonds as a form**: the function on `𝖻'` which vanishes on `𝖻'^*`
and has the values `ν(c)` at the central bonds `b_0(c)` (`CoordinateSets.bondSplit`) is the form
`Σ_{c ∈ 𝖼'} δ_{b_0(c)} ν(c)`. -/
theorem lieForm_bondSplit_symm_zero {L m : ℕ} [NeZero m] (S : CoordinateSets L m) (hL : Odd L)
    (ν : S.coarse → LieSpace hG) :
    lieForm hG S.fine ((S.bondSplit hL ℝ (LieSpace hG)).symm (0, ν)) =
      ∑ c : S.coarse, Form1.single (unitCentralBond L c.1) (LieSpace.val (ν c)) := by
  rw [lieForm_eq_sum, ← (S.bondEquiv hL).sum_comp, Fintype.sum_sum_type]
  simp [CoordinateSets.bondSplit_symm_apply_bondEquiv]

variable (hG) in
/-- **The real linear map of the functions with values in `𝔤` defined by a real linear map `A` of
the forms**, from the functions on a finite set `T` of bonds of one lattice to those on a finite
set `T'` of bonds of another: `X ↦ (b ↦ proj (A X)(b))`, with `X` extended by zero.  If `A` maps
the forms with values in `𝔤` to themselves, it is the restriction of `A` followed by the
restriction to `T'`; the Core's determinant "of the functions on `𝖻'` with values in `𝔤`"
(`eq:jacobian`, `T = T'`) is that of such a map, and the constraint `L Q̃` of [WL]
`eq:gaussian-normalisation` is such a map from `𝖻(𝕋)` to `𝖼(𝕋)`. -/
def compressForms {n' : ℕ} (T : Finset (Fin 4 × Site n)) (T' : Finset (Fin 4 × Site n'))
    (A : Form1 N n →ₗ[ℝ] Form1 N n') : (T → LieSpace hG) →ₗ[ℝ] (T' → LieSpace hG) :=
  LinearMap.pi fun b ↦ LieSpace.proj hG ∘ₗ
    ((Form1.eval (N := N) b.1).toLinearMap.restrictScalars ℝ) ∘ₗ A ∘ₗ lieForm hG T

theorem compressForms_apply {n' : ℕ} (T : Finset (Fin 4 × Site n))
    (T' : Finset (Fin 4 × Site n')) (A : Form1 N n →ₗ[ℝ] Form1 N n') (X : T → LieSpace hG)
    (b : T') : compressForms hG T T' A X b = LieSpace.proj hG (A (lieForm hG T X) b.1.1 b.1.2) :=
  rfl

/-- Where `A` gives a value in `𝔤`, `compressForms` reads it without the projection: if `A` maps
the forms with values in `𝔤` on `T` to forms with values in `𝔤` on `T'`, `compressForms T T' A` is
the restriction of `A`. -/
theorem val_compressForms_apply_of_mem {n' : ℕ} {T : Finset (Fin 4 × Site n)}
    {T' : Finset (Fin 4 × Site n')} {A : Form1 N n →ₗ[ℝ] Form1 N n'} {X : T → LieSpace hG}
    {b : T'} (h : A (lieForm hG T X) b.1.1 b.1.2 ∈ G.lie) :
    LieSpace.val (compressForms hG T T' A X b) = A (lieForm hG T X) b.1.1 b.1.2 := by
  rw [compressForms_apply, LieSpace.proj_eq_mk h, LieSpace.val_mk]

end LieForm

/-! ### The coordinates `Ψ(W, B̃)` (`eq:fluctuation-coordinates`) -/

section Coordinates

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} (r : ℝ) (L : ℕ)
  [NeZero (L * m)] (S : CoordinateSets L m)

/-- **The form `B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)`** (Core, `eq:fluctuation-coordinates`), at the
reference configuration `V = V^ref_W`, for a function `B̃` on `𝖻'^*` with values in `𝔤` extended by
zero: the linearising transformation (`unitLinearising`) of `C_W B̃`. -/
def linearisedForm (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) : Form1 N (L * m) :=
  unitLinearising r L V S.coarse (unitProj r L V S.coarse (lieForm hG S.starBonds B))

/-- **`B'_W(B̃)` as a function on `𝖻'` with values in `𝔤`** (Core, `eq:fluctuation-coordinates`):
the values of `linearisedForm` on `𝖻'`, projected onto `𝔤` (where they lie, by
`prop:unit-linearising`(ii) and `lem:unit-average-bond`(iv); see the module docstring). -/
def linearisedField (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) :
    S.fine → LieSpace hG :=
  fun b ↦ LieSpace.proj hG (linearisedForm hG r L S V B b.1.1 b.1.2)

/-- **The coordinates `Ψ(W, B̃) = e^{i B'_W(B̃)} V^ref_W`** (Core, `eq:fluctuation-coordinates`), a
gauge field on `𝖻'`, for the reference field `V = V^ref_W`. -/
def fluctCoord (V : GField G (L * m)) (B : S.starBonds → LieSpace hG) : S.fine → G.carrier :=
  fun b ↦ LieSpace.expChart (linearisedField hG r L S V.toConfig B b) * V b.1.1 b.1.2

theorem fluctCoord_apply (V : GField G (L * m)) (B : S.starBonds → LieSpace hG) (b : S.fine) :
    fluctCoord hG r L S V B b =
      LieSpace.expChart (linearisedField hG r L S V.toConfig B b) * V b.1.1 b.1.2 :=
  rfl

variable {hG r L S}

/-- **Off the central bonds, `B'_W(B̃) = B̃`** (Core, after `thm:fluctuation-coordinates`):
`C_W B̃ = B̃` on `𝖻'^*`, and `h_W` vanishes there. -/
theorem linearisedForm_apply_of_mem_starBonds (V : Config N (L * m))
    (B : S.starBonds → LieSpace hG) {μ : Fin 4} {x : Site (L * m)} (h : (μ, x) ∈ S.starBonds) :
    linearisedForm hG r L S V B μ x = LieSpace.val (B ⟨(μ, x), h⟩) := by
  have hne := (CoordinateSets.mem_starBonds.1 h).2
  rw [linearisedForm, unitLinearising_apply, Pi.sub_apply, Pi.sub_apply,
    unitH_apply_of_forall_ne hne, sub_zero, unitProj_apply_of_forall_ne hne,
    lieForm_apply_of_mem B h]

/-- **Off the central bonds, `B'_W(B̃)(b) = B̃(b)`**, as elements of `𝔤`. -/
theorem linearisedField_apply_of_mem_starBonds (V : Config N (L * m))
    (B : S.starBonds → LieSpace hG) (b : S.fine) (h : b.1 ∈ S.starBonds) :
    linearisedField hG r L S V B b = B ⟨b.1, h⟩ := by
  rw [linearisedField, linearisedForm_apply_of_mem_starBonds V B h, LieSpace.proj_val]

/-- **Off the central bonds, `Ψ(W, B̃)` is the exponential chart** `B̃ ↦ e^{iB̃} V^ref_W` (Core,
after `thm:fluctuation-coordinates`). -/
theorem fluctCoord_apply_of_mem_starBonds (V : GField G (L * m))
    (B : S.starBonds → LieSpace hG) (b : S.fine) (h : b.1 ∈ S.starBonds) :
    fluctCoord hG r L S V B b = LieSpace.expChart (B ⟨b.1, h⟩) * V b.1.1 b.1.2 := by
  rw [fluctCoord_apply, linearisedField_apply_of_mem_starBonds _ B b h]

variable (hG r L S)

/-- **The map `L q_c` as a real linear map of `𝔤`** (Core, `eq:jacobian`, `def:step-weights`(iii)):
the compression to `𝔤` of `L q_c` (`unitQc`), which is its restriction where `q_c` preserves `𝔤`
(in a real setting, `lem:unit-average-bond`(iv), `LieSpace.compress_eq_restrict`).  At a complex
configuration `q_c` does not preserve `𝔤`, and `lem:jacobian-factor`(ii) takes instead the
determinant of the complex linear map `L q_c` of `𝔤^c`, which is not this one. -/
def unitQcLie (V : Config N (L * m)) (c : Fin 4 × Site m) : LieSpace hG →ₗ[ℝ] LieSpace hG :=
  LieSpace.compress hG (((L : ℂ) • unitQc r L V c).toLinearMap.restrictScalars ℝ)

/-- **The factor of the central bonds** (Core, `eq:step-constant`): `z = ∏_{c ∈ s} |det(L q_c)|⁻¹`
for a set `s` of bonds of the block lattice, the determinant being that of the real linear map
`L q_c` of `𝔤` (`unitQcLie`), as in `lem:jacobian-factor`(iv).  At a step, `s = 𝖼(Ω_{n+1})` and
`V` is the field of the data of `lem:old-tests`(ii), and this is `z^{(n)}` of
`def:step-weights`(iii).  This is the real determinant of `lem:jacobian-factor`(iv); at complex
fields `lem:jacobian-factor`(ii) uses the complex determinant on `𝔤^c`, not defined here. -/
def centralFactor (V : Config N (L * m)) (s : Finset (Fin 4 × Site m)) : ℝ :=
  ∏ c ∈ s, |LinearMap.det (unitQcLie hG r L V c)|⁻¹

/-- **The determinant of the linearising transformation** (Core, `eq:jacobian`, the last factor):
`det(I - h_W ∂D̃_W/∂B (C_W B̃))`, the determinant of a real linear map of the functions on `𝖻'`
with values in `𝔤`.  `h_W ∂D̃_W/∂B` is the complex derivative of `B ↦ h_W D̃_W(B)`, which reads
`D̃_W(B)` on `𝖼'` only (`unitH_congr`), where it is holomorphic
(`IsCoordinateSetting.differentiableOn_unitD_apply`). -/
def linearisingDet (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) : ℝ :=
  LinearMap.det (LinearMap.id - compressForms hG S.fine S.fine
    ((fderiv ℂ (fun B ↦ unitH r L V S.coarse (unitD r L V B))
      (unitProj r L V S.coarse (lieForm hG S.starBonds B))).toLinearMap.restrictScalars ℝ))

/-- **The Jacobian `𝒥(W, B̃)`** (Core, `eq:jacobian`), at the reference configuration
`V = V^ref_W`:

`𝒥 = ∏_{c ∈ 𝖼'} (σ₀ |det(L q_c)|)⁻¹ ∏_{b ∈ 𝖻'} σ(B'_W(B̃)(b)) det(I - h_W ∂D̃_W/∂B (C_W B̃))`,

the first product being `σ₀^{-#𝖼'}` times the factor of the central bonds (`centralFactor`), with
the determinants of the real linear maps `L q_c` of `𝔤` (`unitQcLie`), the last determinant that
of a real linear map of the functions on `𝖻'` with values in `𝔤` (`linearisingDet`).  The three
factors come from the elimination of the central bonds, from the density of the Haar measure, and
from the linearising transformation. -/
def fluctJacobian [CompactSpace G.carrier] (V : Config N (L * m))
    (B : S.starBonds → LieSpace hG) : ℝ :=
  (haarDensityZero hG ^ S.coarse.card)⁻¹ * centralFactor hG r L V S.coarse *
    (∏ b, haarDensity hG (linearisedField hG r L S V B b)) * linearisingDet hG r L S V B

end Coordinates

/-! ### `thm:fluctuation-coordinates` -/

section Theorem

variable {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {m : ℕ} {r : ℝ}
  (hr : G.IsLogRadius r) {L : ℕ} [NeZero (L * m)] (S : CoordinateSets L m)

/-- **The averages on `𝖼'` of a gauge field of the unit lattice**: `c ↦ M(V)(c)`, a gauge field
on `𝖼'`. -/
def coarseAverage (V : GField G (L * m)) : S.coarse → G.carrier :=
  fun c ↦ blockAverage G hr L V c.1.1 c.1.2

/-- **The hypotheses of `thm:fluctuation-coordinates` on the reference fields**: `𝒲` is a Borel
set of gauge fields on `𝖼'`, and for `W ∈ 𝒲` the gauge field `V^ref_W = Vref W` depends
continuously on `W`, forms with the sets `S` and the fixed field `F` a setting of the coordinates
(`IsCoordinateSetting`), and has the averages `M(V^ref_W)(c) = W(c)` on `𝖼'`. -/
structure IsReferenceFamily (F : GField G (L * m)) (𝒲 : Set (S.coarse → G.carrier))
    (Vref : (S.coarse → G.carrier) → GField G (L * m)) : Prop where
  /-- `𝒲` is a Borel set. -/
  measurableSet : MeasurableSet 𝒲
  /-- `V^ref_W` depends continuously on `W ∈ 𝒲`. -/
  continuousOn : ContinuousOn Vref 𝒲
  /-- `V^ref_W` forms a setting of the coordinates with the fixed field. -/
  isCoordinateSetting : ∀ W ∈ 𝒲, IsCoordinateSetting G r S F.toConfig (Vref W).toConfig
  /-- `V^ref_W` has the averages `W` on `𝖼'`. -/
  coarseAverage_eq : ∀ W ∈ 𝒲, coarseAverage hr S (Vref W) = W

variable {hr S} {F : GField G (L * m)} {𝒲 : Set (S.coarse → G.carrier)}
  {Vref : (S.coarse → G.carrier) → GField G (L * m)} {a₈ : ℝ}

/-- **`thm:fluctuation-coordinates`(i)**: the averages of `Ψ(W, B̃)` on `𝖼'`, taken with the fixed
field on `𝖿'`, are `W`, for `W ∈ 𝒲` and `‖B̃‖_∞ ≤ a_8`. -/
theorem coarseAverage_glue_fluctCoord (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref) (ha₈ : 0 < a₈)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {W : S.coarse → G.carrier} (hW : W ∈ 𝒲) {B : S.starBonds → LieSpace hG}
    (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    coarseAverage hr S (GField.glue S.fine (fluctCoord hG r L S (Vref W) B) F) = W := by
  sorry

/-- **`thm:fluctuation-coordinates`(ii), injectivity**: `(W, B̃) ↦ Ψ(W, B̃)` is injective on the
pairs with `W ∈ 𝒲` and `‖B̃‖_∞ ≤ a_8`. -/
theorem injOn_fluctCoord (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref) (ha₈ : 0 < a₈)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    Set.InjOn (fun p : (S.coarse → G.carrier) × (S.starBonds → LieSpace hG) ↦
        fluctCoord hG r L S (Vref p.1) p.2)
      (𝒲 ×ˢ {B | ‖lieForm hG S.starBonds B‖ ≤ a₈}) := by
  sorry

/-- **`thm:fluctuation-coordinates`(ii), the image**: a gauge field `V_j` on `𝖻'` whose averages
`W` on `𝖼'` (with the fixed field) lie in `𝒲` and which satisfies
`‖(1/i) log(V_j(b) V^ref_W(b)⁻¹)‖ ≤ a_8/4` on `𝖻'` is `Ψ(W, B̃)` for some `B̃` with
`‖B̃‖_∞ ≤ a_8`.  The hypothesis on `V_j` is stated as `V_j(b) = e^{iX} V^ref_W(b)` with `X ∈ 𝔤`,
`‖X‖ ≤ a_8/4` in the operator norm (the norm of the Core): this is the Core's hypothesis, since
`log e^{iX} = iX` for `‖X‖ < log 2` (`lem:logarithm`(i)) and the logarithm of an element of `G`
near `1` is `i` times an element of `𝔤` (`lem:logarithm`(ii)); it does not read the logarithm
series `LogM` outside its domain, where `LogM` has no meaning. -/
theorem exists_fluctCoord_eq (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref) (ha₈ : 0 < a₈)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {Vj : S.fine → G.carrier} (hW : coarseAverage hr S (GField.glue S.fine Vj F) ∈ 𝒲)
    (hVj : ∀ b : S.fine, ∃ X : LieSpace hG, ‖LieSpace.val X‖ ≤ a₈ / 4 ∧
      Vj b = LieSpace.expChart X *
        Vref (coarseAverage hr S (GField.glue S.fine Vj F)) b.1.1 b.1.2) :
    ∃ B : S.starBonds → LieSpace hG, ‖lieForm hG S.starBonds B‖ ≤ a₈ ∧
      fluctCoord hG r L S (Vref (coarseAverage hr S (GField.glue S.fine Vj F))) B = Vj := by
  sorry

/-- **`thm:fluctuation-coordinates`(iii), `eq:fluctuation-jacobian`**: for a bounded Borel function
`Φ` of the gauge fields on `𝖻'` which vanishes outside the image of `Ψ` and a bounded Borel function
`f` of the gauge fields on `𝖼'`,

`∫ f(M(V_j)) Φ(V_j) dV_j = ∫_𝒲 f(W) ∫_{‖B̃‖_∞ ≤ a_8} Φ(Ψ(W, B̃)) 𝒥(W, B̃) dB̃ dW`,

with the product Haar measures on `𝖻'` and `𝖼'` and the product Lebesgue measure on the functions
on `𝖻'^*` with values in `𝔤`. -/
theorem integral_eq_integral_fluctCoord (hL : Odd L) (hm : 3 ≤ m)
    (hV : IsReferenceFamily hr S F 𝒲 Vref) (ha₈ : 0 < a₈)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {Φ : (S.fine → G.carrier) → ℝ} (hΦ : Measurable Φ) (hΦb : ∃ C, ∀ V, |Φ V| ≤ C)
    (hΦ0 : ∀ V, (∀ W ∈ 𝒲, ∀ B : S.starBonds → LieSpace hG, ‖lieForm hG S.starBonds B‖ ≤ a₈ →
      fluctCoord hG r L S (Vref W) B ≠ V) → Φ V = 0)
    {f : (S.coarse → G.carrier) → ℝ} (hf : Measurable f) (hfb : ∃ C, ∀ W, |f W| ≤ C) :
    ∫ Vj, f (coarseAverage hr S (GField.glue S.fine Vj F)) * Φ Vj ∂(Measure.pi fun _ ↦ haar G) =
      ∫ W in 𝒲, f W * ∫ B in {B : S.starBonds → LieSpace hG | ‖lieForm hG S.starBonds B‖ ≤ a₈},
        Φ (fluctCoord hG r L S (Vref W) B) * fluctJacobian hG r L S (Vref W).toConfig B
          ∂volume ∂(Measure.pi fun _ ↦ haar G) := by
  sorry

end Theorem

end WilsonLoop

end CoreLean
