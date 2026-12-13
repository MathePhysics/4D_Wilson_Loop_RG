import CoreLean.WilsonLoop.Core.JacobianFactor
import CoreLean.WilsonLoop.Core.UnitDataTranslation
import CoreLean.WilsonLoop.Core.ZeroCoupling
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.LogDeterminant
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.PiLp

/-!
# The logarithm of the normalisation of a step — the proof of [WL] `lem:zero-coupling-family`

In the chart `B = C B̃ + h μ` the normalisation of a step is
`Z = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` (`unitGaussianNormalisation_eq`).  The proof of [WL]
`lem:zero-coupling-family` takes logarithms: `-log |det(L q_c)| = 3d log L + 𝗓_c` (Core
`lem:jacobian-factor`(iv)) and `log ∫ e^{-⟨A, Γ A⟩/2} dA = (N/2) log(2π/γ_r) - ½ Tr log(Γ/γ_r)`
(Core `lem:determinant-polymers`(iii), the step before the expansion of `Tr log(Γ/γ_r)` into the
polymer terms `𝖤^d`).  This file proves the resulting identity

`log Z = 3 d N_c log L + Σ_c 𝗓_c + (N/2) log(2π/γ) - ½ Tr X`

in a real setting with `Γ` positive definite, for every `γ > 0` and every logarithm `X` of `Γ/γ`
(`exp X = Γ/γ`), with `N_c` the number of the bonds `𝖼'`, `N = d · #𝖻'^*` the dimension of the
functions on the star bonds and `d = dim 𝔤`; and the same for the normalisations `Z^{(j)}` of the
levels on the tori of the chain.

## Main statements

* `CoreLean.WilsonLoop.log_centralFactor_eq`:
  `log ∏_{c ∈ s} |det(L q_c)|⁻¹ = 3d #s log L + Σ_c 𝗓_c`.
* `CoreLean.WilsonLoop.UnitFormData.isPositive_starGamma`, `UnitFormData.isUnit_starGamma`,
  `UnitFormData.integral_exp_neg_unitRealForm`: `Γ` as a positive invertible operator on `ℓ²`, and
  the Gaussian integral of the form `Γ` as the Gaussian integral of that operator.
* `UnitFormData.log_unitGaussianNormalisation_eq`: `log Z` with `log det Γ`.
* `UnitFormData.log_unitGaussianNormalisation_eq_sub_trace`: `log Z` with `Tr log(Γ/γ)`.
* `ZeroCouplingSetting.log_levelNormalisation_eq`,
  `ZeroCouplingSetting.log_levelNormalisation_eq_sub_trace`: the same for `Z^{(j)}` on the tori of
  the chain.

## Implementation notes

* **The normalisation of `dA`.**  The functions on the star bonds carry the product of the
  Lebesgue measures of `𝔤` for the scalar product `Re tr X^* Y` (`GaugeGroup.LieSpace`), which is
  the Lebesgue measure of the scalar product `Σ_b tr A(b) A'(b)` of the Core, and the determinant
  of `Γ` is taken for that scalar product (`UnitFormData.starGamma` on the `ℓ²` space).  So the
  constants are those of the source, `3dN_c log L` and `(N/2) log(2π/γ_r)`: no constant `c_N` or
  `σ_0` enters, `Z` being defined without them ([WL] `eq:gaussian-normalisation`).
* **The number `γ_r`.**  The Core's `γ_r` is a fixed number of `def:unit-walks`, for which
  `‖Γ‖ ≤ γ_r - 1` (`lem:unit-inverse-walks`); the identity holds for every `γ > 0`, and is
  stated so.
* **The logarithm.**  `Tr log(Γ/γ)` is `Tr X` for any real operator `X` of the `ℓ²` space with
  `exp X = γ⁻¹ Γ`: `log det(Γ/γ) = Tr X` for every such `X`
  (`ContinuousLinearMap.log_det_eq_trace_of_exp_eq`).  The logarithm of the walk expansion of
  `lem:logarithm-walks` (`ContinuousLinearMap.IsLogOn`) is a complex operator on the functions
  with values in `𝔤^c`, with a complex trace; restricted to the real functions it gives such an
  `X`, but that bridge is not yet in Lean.
* **`𝗓_c`.**  At a real configuration `𝗓_c` is `realJacobianTerm`, defined through the real
  determinant of `L q_c`; that it agrees with the Core's `-tr log(I + E_c)` is
  `lem:jacobian-factor`(iv).

## References

* [WL] `lem:zero-coupling-family` and its proof, `eq:gaussian-normalisation`.
* Core `lem:jacobian-factor`(iv), `lem:determinant-polymers`(iii), `thm:small-field-step`(iii).
-/

open Finset MeasureTheory Module

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

/-! ### The factor of the central bonds -/

section CentralFactor

variable {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]
  {V : Config N (L * m)} {s : Finset (Fin 4 × Site m)}

/-- **The logarithm of the factor of the central bonds** (the proof of [WL]
`lem:zero-coupling-family`, with Core `lem:jacobian-factor`(iv)): if the real linear maps `L q_c`
of `𝔤` are invertible at the bonds of `s`, then
`log ∏_{c ∈ s} |det(L q_c)|⁻¹ = 3d #s log L + Σ_{c ∈ s} 𝗓_c`, `d = dim 𝔤`. -/
theorem log_centralFactor_eq (hL : L ≠ 0)
    (hdet : ∀ c ∈ s, LinearMap.det (unitQcLie hG r L V c) ≠ 0) :
    Real.log (centralFactor hG r L V s) =
      3 * finrank ℝ (LieSpace hG) * #s * Real.log L + ∑ c ∈ s, realJacobianTerm hG r L V c := by
  have e : ∀ c ∈ s, Real.log |LinearMap.det (unitQcLie hG r L V c)|⁻¹ =
      3 * finrank ℝ (LieSpace hG) * Real.log L + realJacobianTerm hG r L V c := fun c hc ↦ by
    simpa using neg_log_mul_abs_det_unitQcLie hG hL (hdet c hc) one_pos
  rw [centralFactor, Real.log_prod fun c hc ↦ inv_ne_zero (abs_ne_zero.2 (hdet c hc)),
    sum_congr rfl e, sum_add_distrib, sum_const, nsmul_eq_mul]
  ring

/-- **The logarithm of the factor of the central bonds in a real setting**
(`log_centralFactor_eq`): the maps `L q_c` are invertible there. -/
theorem IsRealUnitAverage.log_centralFactor_eq (hV : IsRealUnitAverage G r L V s) (hL : L ≠ 0) :
    Real.log (centralFactor hG r L V s) =
      3 * finrank ℝ (LieSpace hG) * #s * Real.log L + ∑ c ∈ s, realJacobianTerm hG r L V c :=
  WilsonLoop.log_centralFactor_eq hG hL fun _ hc ↦ hV.det_unitQcLie_ne_zero hG hc

end CentralFactor

/-! ### The Gaussian integral of `Γ` -/

namespace UnitFormData

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {L m : ℕ} [NeZero (L * m)]
  {d : UnitFormData N L m}

omit [NeZero N] [NeZero (L * m)] in
/-- The dimension of the space of the functions on the star bonds with values in `𝔤` is
`#𝖻'^* · dim 𝔤`. -/
theorem finrank_starBonds_pi :
    finrank ℝ (PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) =
      #d.sets.starBonds * finrank ℝ (LieSpace hG) := by
  rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, finrank_pi_fintype, sum_const, smul_eq_mul,
    card_univ, Fintype.card_coe]

variable (hΓ : (unitRealForm hG d d.sets.starBonds).PosDef)
include hΓ

/-- `⟪B̃, Γ B̃⟫ > 0` for `B̃ ≠ 0` when the form `Γ` is positive definite. -/
theorem inner_starGamma_pos {f : PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG} (hf : f ≠ 0) :
    0 < inner ℝ f (d.starGamma hG f) := by
  obtain ⟨x, rfl⟩ : ∃ x, WithLp.toLp 2 x = f := ⟨f.ofLp, WithLp.toLp_ofLp 2 f⟩
  rw [inner_toLp_starGamma_toLp]
  exact hΓ x fun hx ↦ hf (by rw [hx, WithLp.toLp_zero])

/-- **`Γ` is a positive operator** on the `ℓ²` space of the functions on the star bonds when the
form `Γ` is positive definite (Core, `thm:small-field-step`(iii)). -/
theorem isPositive_starGamma : (d.starGamma hG).IsPositive :=
  isSymmetric_starGamma.isPositive_of_forall_inner_self_pos fun _ ↦ inner_starGamma_pos hΓ

/-- **`Γ` is invertible** when the form `Γ` is positive definite. -/
theorem isUnit_starGamma : IsUnit (d.starGamma hG) :=
  LinearMap.isUnit_of_forall_inner_self_pos fun _ ↦ inner_starGamma_pos hΓ

omit hΓ in
/-- **The Gaussian integral of the form `Γ` is that of the operator `Γ` on `ℓ²`**: the
identification of the functions on `𝖻'^*` with their `ℓ²` space preserves the volumes
(`PiLp.volume_preserving_toLp_pi`). -/
theorem integral_exp_neg_unitRealForm :
    ∫ x, Real.exp (-unitRealForm hG d d.sets.starBonds x / 2) =
      ∫ f, Real.exp (-inner ℝ f (d.starGamma hG f) / 2) := by
  rw [← PiLp.volume_preserving_toLp_pi.integral_comp
    (MeasurableEquiv.toLp 2 (d.sets.starBonds → LieSpace hG)).measurableEmbedding]
  simp_rw [inner_toLp_starGamma_toLp]

variable [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
  (hV : IsRealUnitAverage G d.r L d.config d.sets.coarse)
include hL hm hV

/-- **The logarithm of the normalisation of the unit lattice** (the proof of [WL]
`lem:zero-coupling-family`): in a real setting with `Γ` positive definite,
`log Z = 3 d N_c log L + Σ_c 𝗓_c + (N/2) log(2π) - ½ log det Γ`, with `N_c = #𝖼'`,
`N = d · #𝖻'^*`, `d = dim 𝔤`, and the determinant of `Γ` on the `ℓ²` space of the functions on
the star bonds (`starGamma`). -/
theorem log_unitGaussianNormalisation_eq :
    Real.log (unitGaussianNormalisation hG d) =
      3 * finrank ℝ (LieSpace hG) * #d.sets.coarse * Real.log L +
        ∑ c ∈ d.sets.coarse, realJacobianTerm hG d.r L d.config c +
        (#d.sets.starBonds * finrank ℝ (LieSpace hG) : ℝ) / 2 * Real.log (2 * Real.pi) -
        Real.log (LinearMap.det (d.starGamma hG)) / 2 := by
  rw [unitGaussianNormalisation_eq hL hm hV, Real.log_mul (hV.centralFactor_pos hG).ne'
      (integral_exp_pos (ProbabilityTheory.integrable_exp_neg_half_of_posDef hΓ volume)).ne',
    hV.log_centralFactor_eq hG hL.pos.ne', integral_exp_neg_unitRealForm,
    (isPositive_starGamma hΓ).log_integral_exp_neg_inner_div_two (isUnit_starGamma hΓ),
    finrank_starBonds_pi]
  push_cast
  ring

/-- **The logarithm of the normalisation of the unit lattice, with `Tr log(Γ/γ)`** (the proof of
[WL] `lem:zero-coupling-family`, with Core `lem:jacobian-factor`(iv) and the first step of
`lem:determinant-polymers`(iii)): in a real setting with `Γ` positive definite, for every `γ > 0`
and every logarithm `X` of `Γ/γ` on the `ℓ²` space of the functions on the star bonds
(`exp X = γ⁻¹ Γ`),

`log Z = 3 d N_c log L + Σ_c 𝗓_c + (N/2) log(2π/γ) - ½ Tr X`,

with `N_c = #𝖼'`, `N = d · #𝖻'^*` and `d = dim 𝔤`.  The source takes `γ = γ_r` of Core
`def:unit-walks` and `X = log(Γ/γ_r)`, which `lem:determinant-polymers`(iii) expands into the
polymer terms `𝖤^d`. -/
theorem log_unitGaussianNormalisation_eq_sub_trace {γ : ℝ} (hγ : 0 < γ)
    {X : (PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) →L[ℝ]
      (PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG)}
    (hX : ((NormedSpace.exp X : _ →L[ℝ] _) : _ →ₗ[ℝ] _) = γ⁻¹ • d.starGamma hG) :
    Real.log (unitGaussianNormalisation hG d) =
      3 * finrank ℝ (LieSpace hG) * #d.sets.coarse * Real.log L +
        ∑ c ∈ d.sets.coarse, realJacobianTerm hG d.r L d.config c +
        (#d.sets.starBonds * finrank ℝ (LieSpace hG) : ℝ) / 2 * Real.log (2 * Real.pi / γ) -
        LinearMap.trace ℝ (PiLp 2 fun _ : d.sets.starBonds ↦ LieSpace hG) X / 2 := by
  rw [unitGaussianNormalisation_eq hL hm hV, Real.log_mul (hV.centralFactor_pos hG).ne'
      (integral_exp_pos (ProbabilityTheory.integrable_exp_neg_half_of_posDef hΓ volume)).ne',
    hV.log_centralFactor_eq hG hL.pos.ne', integral_exp_neg_unitRealForm,
    (isPositive_starGamma hΓ).log_integral_exp_neg_inner_div_two_eq_sub_trace
      (isUnit_starGamma hΓ) hγ hX, finrank_starBonds_pi]
  push_cast
  ring

end UnitFormData

/-! ### The levels of the chain -/

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The logarithm of `Z^{(j)}` on the tori of the chain, with `log det Γ`** (the proof of [WL]
`lem:zero-coupling-family`): at every level `j + 1 ≤ n + 1` of the torus `𝕋_m` of the chain for
the step `n + 1`, at a configuration `U` in a real setting with `Γ` positive definite,

`log Z^{(j)}(U) = 3 d N_c log L + Σ_c 𝗓_c(U) + (N/2) log 2π - ½ log det Γ`,

with the determinant for the scalar product of the `ℓ²` space of the functions on the star bonds
(`UnitFormData.log_unitGaussianNormalisation_eq`). -/
theorem log_levelNormalisation_eq {n m j : ℕ} (hj : j ≤ n) {U : Config N (P.chainScales n m).size}
    (hV : IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitData n m j hj U).config
      (P.levelSets n m j hj).coarse)
    (hΓ : (unitRealForm G.lieInput_of_compactSpace (P.levelUnitData n m j hj U)
      (P.levelSets n m j hj).starBonds).PosDef) :
    Real.log (P.levelNormalisation n m j hj U) =
      3 * finrank ℝ (LieSpace G.lieInput_of_compactSpace) * #(P.levelSets n m j hj).coarse *
          Real.log (P.chainScales n m).L +
        ∑ c ∈ (P.levelSets n m j hj).coarse, realJacobianTerm G.lieInput_of_compactSpace P.r
          (P.chainScales n m).L (P.levelUnitData n m j hj U).config c +
        (#(P.levelSets n m j hj).starBonds * finrank ℝ (LieSpace G.lieInput_of_compactSpace) :
          ℝ) / 2 * Real.log (2 * Real.pi) -
        Real.log (LinearMap.det
          ((P.levelUnitData n m j hj U).starGamma G.lieInput_of_compactSpace)) / 2 :=
  UnitFormData.log_unitGaussianNormalisation_eq hΓ (P.chainScales n m).odd_L
    ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj)) hV

/-- **The logarithm of `Z^{(j)}` on the tori of the chain** (the proof of [WL]
`lem:zero-coupling-family`, `eq:zero-coupling-family` before the polymer expansion): at every
level `j + 1 ≤ n + 1` of the torus `𝕋_m` of the chain for the step `n + 1`, at a configuration `U`
in a real setting with `Γ` positive definite, for every `γ > 0` and every logarithm `X` of `Γ/γ`
(`exp X = γ⁻¹ Γ`),

`log Z^{(j)}(U) = 3 d N_c log L + Σ_c 𝗓_c(U) + (N/2) log(2π/γ) - ½ Tr X`,

with `N_c` the number of the bonds `𝖼(𝕋)` of `T^{(j+1)}`, `N = d · #𝖻^*(𝕋)` and `d = dim 𝔤`
(`UnitFormData.log_unitGaussianNormalisation_eq_sub_trace`).  Near the minimiser the hypotheses
`hV` and `hΓ` hold by `eventually_isRealUnitAverage_posDef_levelMinimiser`. -/
theorem log_levelNormalisation_eq_sub_trace {n m j : ℕ} (hj : j ≤ n)
    {U : Config N (P.chainScales n m).size}
    (hV : IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitData n m j hj U).config
      (P.levelSets n m j hj).coarse)
    (hΓ : (unitRealForm G.lieInput_of_compactSpace (P.levelUnitData n m j hj U)
      (P.levelSets n m j hj).starBonds).PosDef) {γ : ℝ} (hγ : 0 < γ)
    {X : (PiLp 2 fun _ : (P.levelUnitData n m j hj U).sets.starBonds ↦
        LieSpace G.lieInput_of_compactSpace) →L[ℝ]
      (PiLp 2 fun _ : (P.levelUnitData n m j hj U).sets.starBonds ↦
        LieSpace G.lieInput_of_compactSpace)}
    (hX : ((NormedSpace.exp X : _ →L[ℝ] _) : _ →ₗ[ℝ] _) =
      γ⁻¹ • (P.levelUnitData n m j hj U).starGamma G.lieInput_of_compactSpace) :
    Real.log (P.levelNormalisation n m j hj U) =
      3 * finrank ℝ (LieSpace G.lieInput_of_compactSpace) * #(P.levelSets n m j hj).coarse *
          Real.log (P.chainScales n m).L +
        ∑ c ∈ (P.levelSets n m j hj).coarse, realJacobianTerm G.lieInput_of_compactSpace P.r
          (P.chainScales n m).L (P.levelUnitData n m j hj U).config c +
        (#(P.levelSets n m j hj).starBonds * finrank ℝ (LieSpace G.lieInput_of_compactSpace) :
          ℝ) / 2 * Real.log (2 * Real.pi / γ) -
        LinearMap.trace ℝ (PiLp 2 fun _ : (P.levelUnitData n m j hj U).sets.starBonds ↦
          LieSpace G.lieInput_of_compactSpace) X / 2 :=
  UnitFormData.log_unitGaussianNormalisation_eq_sub_trace hΓ (P.chainScales n m).odd_L
    ((P.chainScales n m).three_le_cellNum_succ (Nat.succ_le_succ hj)) hV hγ hX

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
