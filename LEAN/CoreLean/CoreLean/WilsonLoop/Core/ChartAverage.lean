module

public import CoreLean.WilsonLoop.Core.AliasField
public import CoreLean.WilsonLoop.Core.LevelLiftDerivative

/-!
# The averages read in the exponential charts at `1`

Supplement `S-lem:level-lift` reads the functionals of the level `i` on the lifts
`B_i = (1/i) log M^i(e^{iA})` of the fields `A` of the fine lattice with values in `𝔤`, the
average `M^i` of the order `i` read in the exponential charts at `1`.  This file defines that map
(`Scales.chartAverage`) and proves what the lifts to the levels use of it: it vanishes at `0`, is
covariant under the constant gauge transformations and real analytic at `0`, and its derivative
at `0` is `L^i Q_i - dλ` on one component of `𝔤`.  On the plane waves, `L^i Q_i - dλ` maps
`a₀ A_* + dω₀` to the field `V_i` of the level `i`, up to a gradient.

Both the lifts of the moved minimiser in the axial gauge (`ZeroCouplingSetting.levelLift`,
`Core/LevelLiftPolarisation.lean`) and the lifts in the Landau gauge
(`ZeroCouplingSetting.levelLandauLift`, `Core/LevelLandauLift.lean`) are read on the plane waves
through `Scales.exists_piExtend_comp_planeWaveField_eq`.

## Main definitions

* `Scales.chartAverage hG hr S i hi`: the average `M^i` of the order `i` read in the exponential
  charts at `1`, `A ↦ (1/i) log M^i(e^{iA})`.

## Main statements

* `Scales.chartAverage_zero`, `Scales.chartAverage_adField`, `Scales.analyticAt_chartAverage`: the
  chart average vanishes at `0`, is covariant under the constant gauge transformations, and is
  real analytic at `0`.
* `Scales.exists_piScalarPart_fderiv_chartAverage_eq`: its derivative at `0`, on one component, is
  `L^i Q_i - dλ` (Supplement `S-lem:level-lift`(iii)); it acts on the components alike
  (`Scales.fderiv_chartAverage_eq_piExtend`).
* `Scales.exists_fderiv_chartAverage_comp_eq_piExtend`: the chain rule after a lift `g` with
  `Dg(0) = A₀ ⊗ id_𝔤`: the derivative is `((L^i Q_i - dλ) ∘ A₀) ⊗ id_𝔤`.
* `Scales.exists_piExtend_comp_planeWaveField_eq`: `(L^i Q_i - dλ) ∘ A₀` maps the plane wave to the
  field `V_i` of the level `i` (`levelField`) up to a gradient, if `A₀` maps it to `a₀ A_* + dω₀`.

## References

* Supplement `S-lem:level-lift`(iii), `S-lem:level-sums`, `S-lem:alias-summability`.
* Core `prop:relative-average-order`(i), `lem:average`(iii), `lem:logarithm`.
-/

@[expose] public section

open LinearMap

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (S : Scales)

/-- **The average of the order `i` read in the exponential charts at `1`**: the field
`(1/i) log M^i(e^{iA})` of `T^{(i)}` (`logField`, `fieldAverage`, `expField`) of a field `A` of the
fine lattice with values in `𝔤` (Supplement `S-lem:level-lift`: the lifts
`B_j = (1/i) log M^j(e^{ia₀𝓗_k})` are this map after `a₀𝓗_k`). -/
def Scales.chartAverage (i : ℕ) (hi : i ≤ S.k) (A : Fin 4 × Site S.size → LieSpace hG) :
    Fin 4 × Site (S.cellNum i) → LieSpace hG :=
  logField hG 1 (fieldAverage S hr i hi (expField hG 1 A))

namespace Scales

variable {S}

theorem chartAverage_apply {i : ℕ} (hi : i ≤ S.k) (A : Fin 4 × Site S.size → LieSpace hG) :
    S.chartAverage hG hr i hi A = logField hG 1 (fieldAverage S hr i hi (expField hG 1 A)) :=
  rfl

/-- **The chart average vanishes at `0`**: the averages of `1` are `1` (`fieldAverage_one`). -/
@[simp]
theorem chartAverage_zero {i : ℕ} (hi : i ≤ S.k) : S.chartAverage hG hr i hi 0 = 0 := by
  simp [chartAverage, fieldAverage_one]

/-- **The chart average is covariant under the constant gauge transformations**:
`(1/i) log M^i(e^{i Ad_w A}) = Ad_w (1/i) log M^i(e^{iA})` for `w ∈ G` (Core `lem:average`(iii):
`expField_one_adField`, `fieldAverage_gauge`, `logField_one_gauge_const`). -/
theorem chartAverage_adField {i : ℕ} (hi : i ≤ S.k) (w : G.carrier)
    (A : Fin 4 × Site S.size → LieSpace hG) :
    S.chartAverage hG hr i hi (adField hG _ w A) =
      adField hG _ w (S.chartAverage hG hr i hi A) := by
  rw [chartAverage, expField_one_adField, fieldAverage_gauge, logField_one_gauge_const,
    chartAverage]

/-- **The chart average is real analytic at `0`** (Core `prop:relative-average-order`(i),
`lem:logarithm`): the averages are analytic along the analytic family `A ↦ e^{iA}` through `1`
(`analyticAt_fieldAverage_apply`), and so is the logarithm near `1`
(`LieSpace.analyticAt_logChart_comp_of_eq_one`). -/
theorem analyticAt_chartAverage {i : ℕ} (hi : i ≤ S.k) :
    AnalyticAt ℝ (S.chartAverage hG hr i hi) 0 := by
  refine analyticAt_pi_iff.2 fun c ↦ ?_
  simp only [chartAverage, logField_apply, Pi.one_apply, _root_.inv_one, mul_one]
  exact LieSpace.analyticAt_logChart_comp_of_eq_one hG hr
    (analyticAt_fieldAverage_apply S hr (fun σ w ↦ analyticAt_expField_apply hG 1 σ w 0)
      (expField_zero hG 1) hi c.1 c.2) (by simp [fieldAverage_one])

/-- **The chart average has at `0` the derivative `L^i Q_i - dΛ`**
(`exists_hasFDerivAt_logField_fieldAverage_expField`, Supplement `S-lem:level-lift`(iii)). -/
theorem exists_hasFDerivAt_chartAverage {i : ℕ} (hi : i ≤ S.k) :
    ∃ Λ : (Fin 4 × Site S.size → LieSpace hG) →ₗ[ℝ] (Site (S.cellNum i) → LieSpace hG),
      HasFDerivAt (S.chartAverage hG hr i hi)
        ((((S.L ^ i : ℕ) : ℝ) • S.levelAverage (LieSpace hG) i (by omega) -
          bondGradient (LieSpace hG) ∘ₗ Λ).toContinuousLinearMap) 0 :=
  S.exists_hasFDerivAt_logField_fieldAverage_expField hG hr hi

/-- **The derivative of the chart average at `0` acts on the components alike**, for a simple
group (`chartAverage_adField`, `fderiv_eq_piExtend`). -/
theorem fderiv_chartAverage_eq_piExtend (hsimple : G.IsSimple) {i : ℕ} (hi : i ≤ S.k) :
    (fderiv ℝ (S.chartAverage hG hr i hi) 0 :
        (Fin 4 × Site S.size → LieSpace hG) →ₗ[ℝ] (Fin 4 × Site (S.cellNum i) → LieSpace hG)) =
      piExtend (LieSpace hG) (piScalarPart (fderiv ℝ (S.chartAverage hG hr i hi) 0 :
        (Fin 4 × Site S.size → LieSpace hG) →ₗ[ℝ] (Fin 4 × Site (S.cellNum i) → LieSpace hG))) :=
  fderiv_eq_piExtend hsimple fun w ↦ .of_forall fun A ↦ chartAverage_adField hG hr hi w A

/-- **The derivative of the chart average at `0` on one component is `L^i Q_i - dλ`** (Supplement
`S-lem:level-lift`(iii)), for `𝔤 ≠ 0`: the scalar part (`LinearMap.piScalarPart`) of
`exists_hasFDerivAt_chartAverage`, the average acting on the components alike
(`Scales.piScalarPart_levelAverage`), as does the gradient (`bondGradient_eq_piExtend`,
`LinearMap.piScalarPart_piExtend_comp`). -/
theorem exists_piScalarPart_fderiv_chartAverage_eq [Nontrivial (LieSpace hG)] {i : ℕ}
    (hi : i ≤ S.k) :
    ∃ l : (Fin 4 × Site S.size → ℝ) →ₗ[ℝ] (Site (S.cellNum i) → ℝ),
      piScalarPart (fderiv ℝ (S.chartAverage hG hr i hi) 0 :
          (Fin 4 × Site S.size → LieSpace hG) →ₗ[ℝ] (Fin 4 × Site (S.cellNum i) → LieSpace hG)) =
        ((S.L ^ i : ℕ) : ℝ) • S.levelAverage ℝ i (by omega) - bondGradient ℝ ∘ₗ l := by
  obtain ⟨Λ, hΛ⟩ := exists_hasFDerivAt_chartAverage hG hr hi
  refine ⟨piScalarPart Λ, ?_⟩
  rw [hΛ.fderiv, LinearMap.coe_toContinuousLinearMap, map_sub, map_smul,
    S.piScalarPart_levelAverage, bondGradient_eq_piExtend, piScalarPart_piExtend_comp]

/-- **The derivative of the chart average after a lift which acts on the components alike**
(Supplement `S-lem:level-lift`(iii), the chain rule): for a simple group, if `g` is differentiable
at `0` with `g(0) = 0` and `Dg(0) = A₀ ⊗ id_𝔤`, then the chart average of the order `i` after `g`
has at `0` the derivative `((L^i Q_i - dλ) ∘ A₀) ⊗ id_𝔤` for a linear map `λ` into the real
functions of the sites of `T^{(i)}` (`exists_piScalarPart_fderiv_chartAverage_eq`,
`fderiv_chartAverage_eq_piExtend`). -/
theorem exists_fderiv_chartAverage_comp_eq_piExtend (hsimple : G.IsSimple) {i : ℕ}
    (hi : i ≤ S.k) {β : Type*} [Fintype β] [DecidableEq β]
    {g : (β → LieSpace hG) → (Fin 4 × Site S.size → LieSpace hG)} (hg : DifferentiableAt ℝ g 0)
    (hg0 : g 0 = 0) {A₀ : (β → ℝ) →ₗ[ℝ] (Fin 4 × Site S.size → ℝ)}
    (hA₀ : (fderiv ℝ g 0 : (β → LieSpace hG) →ₗ[ℝ] (Fin 4 × Site S.size → LieSpace hG)) =
      piExtend (LieSpace hG) A₀) :
    ∃ l : (Fin 4 × Site S.size → ℝ) →ₗ[ℝ] (Site (S.cellNum i) → ℝ),
      (fderiv ℝ (S.chartAverage hG hr i hi ∘ g) 0 :
          (β → LieSpace hG) →ₗ[ℝ] (Fin 4 × Site (S.cellNum i) → LieSpace hG)) =
        piExtend (LieSpace hG)
          ((((S.L ^ i : ℕ) : ℝ) • S.levelAverage ℝ i (by omega) - bondGradient ℝ ∘ₗ l) ∘ₗ A₀) := by
  have := hsimple.nontrivial_lieSpace hG
  obtain ⟨l, hl⟩ := exists_piScalarPart_fderiv_chartAverage_eq hG hr hi
  refine ⟨l, ?_⟩
  have hC : DifferentiableAt ℝ (S.chartAverage hG hr i hi) (g 0) :=
    hg0 ▸ (analyticAt_chartAverage hG hr hi).differentiableAt
  -- the instances of the spaces of fields are given, for the unifier
  rw [fderiv_comp (𝕜 := ℝ) (E := β → LieSpace hG) (F := Fin 4 × Site S.size → LieSpace hG)
      (G := Fin 4 × Site (S.cellNum i) → LieSpace hG) _ hC hg,
    ContinuousLinearMap.toLinearMap_comp, hA₀, hg0,
    fderiv_chartAverage_eq_piExtend hG hr hsimple hi, hl, piExtend_comp]

/-- **`L^i Q_i - dλ` maps `a₀ A_* + dω` to the field of the level `i`, up to a gradient**
(Supplement `S-lem:level-lift`(iii), as `S-lem:level-sums` reads it): if a map `A₀` of the real
fields of `T^{(k)}` to those of the fine lattice, extended to the complex fields, maps the plane
wave `c e^{ip·y}` of `q` to `a₀ A_* + dω₀`, `a₀ = L^{-k}`, `A_*` the minimiser of `⟨∂A, ∂A⟩` under
`Q_k A = B` on the fibre of `p` (`aliasMinimiserField`), then for `i ≤ k` and every linear map
`λ` into the real functions of the sites of `T^{(i)}`, `(L^i Q_i - dλ) ∘ A₀` maps it to
`V_i + dω` with the field `V_i = a_i Q_i A_*` of the level (`bondField`, `levelField`): the
averages map gradients to gradients (`levelAverage_bondGradient`), and `L^i a₀ = a_i`. -/
theorem exists_piExtend_comp_planeWaveField_eq {i k : ℕ} (hik : i ≤ k) (hk : k ≤ S.mT + S.k)
    (l : (Fin 4 × Site S.size → ℝ) →ₗ[ℝ] (Site (S.cellNum i) → ℝ))
    {A₀ : (Fin 4 × Site (S.cellNum k) → ℝ) →ₗ[ℝ] (Fin 4 × Site S.size → ℝ)}
    {q : Site (S.cellNum k)} {c : Fin 4 → ℂ} {ω₀ : Site S.size → ℂ}
    (h : piExtend ℂ A₀ (planeWaveField q c) =
      (((S.L : ℝ) ^ k)⁻¹ : ℂ) • S.aliasMinimiserField k q c + bondGradient ℂ ω₀) :
    ∃ ω : Site (S.cellNum i) → ℂ,
      piExtend ℂ ((((S.L ^ i : ℕ) : ℝ) • S.levelAverage ℝ i (hik.trans hk) -
          bondGradient ℝ ∘ₗ l) ∘ₗ A₀) (planeWaveField q c) =
        bondField (levelField S k i q c) + bondGradient ℂ ω := by
  set A := S.aliasMinimiserField k q c
  have hA : (((S.L : ℝ) ^ k)⁻¹ : ℂ) • A = (((S.L : ℝ) ^ k)⁻¹ : ℝ) • A := by
    ext b
    simp
  refine ⟨S.levelBlockMean ℂ i (hik.trans hk) ω₀ -
    piExtend ℂ l (piExtend ℂ A₀ (planeWaveField q c)), ?_⟩
  rw [piExtend_comp, comp_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    piExtend_comp, comp_apply, ← Scales.levelAverage_eq_piExtend, ← bondGradient_eq_piExtend,
    map_sub (bondGradient ℂ), h, hA, map_add, map_smul, Scales.levelAverage_bondGradient, smul_add,
    smul_smul, smul_smul, S.bondField_levelField hik hk]
  have hL : (S.L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 S.L_pos.ne'
  have hc : ((S.L ^ i : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_pos S.L_pos _).ne'
  have ha : ((S.L ^ i : ℕ) : ℝ) * ((S.L : ℝ) ^ k)⁻¹ = ((S.L : ℝ) ^ (k - i))⁻¹ := by
    rw [Nat.cast_pow, pow_sub₀ _ hL hik, mul_inv, inv_inv, mul_comm]
  rw [mul_inv_cancel₀ hc, one_smul, ha, add_sub_assoc]
  congr 1
  ext b
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv,
    Complex.ofReal_pow]
  rfl

end Scales

end CoreLean.WilsonLoop
