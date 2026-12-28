module

public import CoreLean.WilsonLoop.FixedVolumeGap.Transfer
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.OrderedEigenvectors
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.Data.EReal.Basic

/-!
# The spectrum of the transfer operator at the cutoff `K`, in periodic and vacuum units

The objects of the setting of [FV] (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, fv:36–53, and
`eq:normalisation`) at the cutoff `K`.  The spatial period is `R = 2 u L^{m_T}` and the spacing is
`h_K = u L^{-K}`, so that the spatial torus is the cube of `n_K = R / h_K = 2 L^{m_T + K}` sites
per side, as in [WL] (`CoreLean.WilsonLoop.renormExpectWith`); the coupling is `β_K`.

* `T_K` is the transfer operator on the spatial cube (`cutoffTransfer`);
* `B_K = T_K^{R/(2h_K)} / √Z_K(C_R)`, with `R / (2 h_K) = L^{m_T + K}` and the partition function
  `Z_K(C_R)` of the four-dimensional cube of side `R` (`halfPeriodTransfer`);
* `b_{i,K} = s_i(B_K)`, the singular values in decreasing order with multiplicities from `i = 0`
  (`periodSingularValues`); they satisfy `∑ b_{i,K}² = 1`;
* `E_{i,K} = (2/R) log (b_{0,K} / b_{i,K})`, infinite when `b_{i,K} = 0` (`cutoffEnergies`, from
  the general `energyLevels`);
* `F_K(t) = Tr (T_K / ‖T_K‖)^{t/h_K}` ([FV] §2, fv:83), as the sum of the powers of the singular
  values of `T_K / ‖T_K‖` (`heatTrace`).

The half-period operator is compact and, for `β_K ≥ 0`, positive
(`isCompactOperator_halfPeriodTransfer`, `halfPeriodTransfer_isPositive`), so that for an infinite
group its ordered eigenvectors exist (`exists_isOrderedEigenvectors_halfPeriodTransfer`).

## Implementation notes

* The couplings are a sequence `β : ℕ → ℝ`, `β K = β_K`; the main theorem takes the bare couplings
  `g₀(K, ḡ)⁻²` of the construction of [WL].
* The energies are `EReal`-valued, so that a zero singular value has the energy `⊤`, as in [FV]
  ("a zero singular value corresponds to infinite energy").
* [FV] defines `F_K(t)` by spectral calculus.  Instance search does not find the continuous
  functional calculus of Mathlib, `ContinuousFunctionalCalculus ℝ _ IsSelfAdjoint`, on the
  operators of `Lp ℂ 2 μ` (it does on a general Hilbert space), although the term
  `IsSelfAdjoint.instContinuousFunctionalCalculus` can be supplied by hand.  The sum over the
  singular values needs no functional calculus, and it is the same number for the positive
  compact operator `T_K`.
* The length `u` enters only the energies and the heat traces (physical units); the lattice theory
  depends on `L`, `m_T`, `K` and `β_K` only.
-/

@[expose] public section

open MeasureTheory Filter Topology

open scoped NNReal ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- **The energy levels of a list of singular values** `b` at the time `τ`:
`E_i = τ⁻¹ log (b_0 / b_i)`, and `E_i = ⊤` when `b_i = 0`.  With `τ = R/2` and the singular
values of `B_K` these are the energies `E_{i,K} = (2/R) log (b_{0,K} / b_{i,K})` of [FV]
`eq:normalisation`. -/
def energyLevels (τ : ℝ) (b : ℕ → ℝ≥0) (i : ℕ) : EReal :=
  if b i = 0 then ⊤ else ((τ⁻¹ * Real.log (b 0 / b i) : ℝ) : EReal)

theorem energyLevels_of_ne_zero {τ : ℝ} {b : ℕ → ℝ≥0} {i : ℕ} (h : b i ≠ 0) :
    energyLevels τ b i = ((τ⁻¹ * Real.log (b 0 / b i) : ℝ) : EReal) := by
  simp [energyLevels, h]

theorem energyLevels_of_eq_zero {τ : ℝ} {b : ℕ → ℝ≥0} {i : ℕ} (h : b i = 0) :
    energyLevels τ b i = ⊤ := by
  simp [energyLevels, h]

variable {N : ℕ} (G : GaugeGroup N) [CompactSpace G.carrier] (L mT : ℕ) [NeZero L]

/-- The sides of the spatial cube of side `R = 2 u L^{m_T}` at the cutoff `K`, in lattice units:
`n_K = 2 L^{m_T + K}` sites per side. -/
abbrev spatialSides (K : ℕ) : Fin 3 → ℕ :=
  fun _ ↦ 2 * L ^ (mT + K)

/-- The transfer operator `T_K` of the spatial cube of side `R` at the cutoff `K` and the
coupling `β_K` ([FV] fv:48). -/
def cutoffTransfer (β : ℕ → ℝ) (K : ℕ) :
    Lp ℂ 2 (torusHaar G (spatialSides L mT K)) →L[ℂ] Lp ℂ 2 (torusHaar G (spatialSides L mT K)) :=
  transfer G (spatialSides L mT K) (β K)

/-- **The half-period operator** `B_K = T_K^{R/(2h_K)} / √Z_K(C_R)` of [FV] `eq:normalisation`:
`R / (2 h_K) = L^{m_T + K}` steps, normalised by the partition function of the four-dimensional
cube `C_R` of `2 L^{m_T + K}` sites per side (`CoreLean.WilsonLoop.partitionFunction`, the
denominator of the expectation of [WL]). -/
def halfPeriodTransfer (β : ℕ → ℝ) (K : ℕ) :
    Lp ℂ 2 (torusHaar G (spatialSides L mT K)) →L[ℂ] Lp ℂ 2 (torusHaar G (spatialSides L mT K)) :=
  ((Real.sqrt (partitionFunction G (2 * L ^ (mT + K)) (β K)))⁻¹ : ℂ) •
    cutoffTransfer G L mT β K ^ (L ^ (mT + K))

/-- **The half-period operator is compact**, as a multiple of a positive power of the compact
transfer operator (`isCompactOperator_transfer`). -/
theorem isCompactOperator_halfPeriodTransfer (β : ℕ → ℝ) (K : ℕ) :
    IsCompactOperator (halfPeriodTransfer G L mT β K) := by
  rw [halfPeriodTransfer, FunLike.coe_smul]
  exact ((isCompactOperator_transfer G _ (β K)).pow (pow_ne_zero _ (NeZero.ne L))).smul _

open scoped ComplexOrder in
/-- **The half-period operator is positive** for `β_K ≥ 0`, as a positive multiple of a power of
the positive transfer operator (`transfer_isPositive`). -/
theorem halfPeriodTransfer_isPositive (β : ℕ → ℝ) {K : ℕ} (hβ : 0 ≤ β K) :
    (halfPeriodTransfer G L mT β K).IsPositive :=
  ((transfer_isPositive G _ hβ).pow _).smul_of_nonneg <| by
    rw [← Complex.ofReal_inv]
    exact Complex.zero_le_real.2 (inv_nonneg.2 (Real.sqrt_nonneg _))

/-- **Ordered eigenvectors of the half-period operator exist** for an infinite group and
`β_K ≥ 0`: `B_K` is a positive compact operator on an infinite-dimensional Hilbert space
(`IsCompactOperator.exists_isOrderedEigenvectors`).  These are the eigenvectors `v_{i,K}` of
[FV] §4 (fv:282) in the order of the energies `E_{i,K}`. -/
theorem exists_isOrderedEigenvectors_halfPeriodTransfer [Infinite G.carrier] (β : ℕ → ℝ) {K : ℕ}
    (hβ : 0 ≤ β K) : ∃ v, (halfPeriodTransfer G L mT β K).IsOrderedEigenvectors v :=
  (isCompactOperator_halfPeriodTransfer G L mT β K).exists_isOrderedEigenvectors
    (not_finiteDimensional_torusHaar G _) (halfPeriodTransfer_isPositive G L mT β hβ)

/-- **The singular values `b_{i,K} = s_i(B_K)`** in decreasing order with multiplicities, from
`i = 0` ([FV] `eq:normalisation`, "periodic units"). -/
def periodSingularValues (β : ℕ → ℝ) (K : ℕ) : ℕ → ℝ≥0 :=
  (halfPeriodTransfer G L mT β K).singularValues

/-- **The energies `E_{i,K} = (2/R) log (b_{0,K} / b_{i,K})`** with `R = 2 u L^{m_T}`, infinite
when `b_{i,K} = 0` ([FV] `eq:normalisation`, "vacuum units"). -/
def cutoffEnergies (u : ℝ) (β : ℕ → ℝ) (K : ℕ) : ℕ → EReal :=
  energyLevels (u * L ^ mT) (periodSingularValues G L mT β K)

/-- **The heat trace** `F_K(t) = Tr T⁰_K(t)`, `T⁰_K(t) = S_K^{t/h_K}`, `S_K = T_K / ‖T_K‖`, with
`h_K = u L^{-K}` ([FV] §2, fv:83), as the sum `∑_i (s_i(T_K) / ‖T_K‖)^{t/h_K}` over the singular
values of `T_K`.  For the positive compact operator `T_K` (`transfer_isPositive`,
`isCompactOperator_transfer`) the singular values are its eigenvalues, and this is the trace of
`S_K^{t/h_K}` defined by spectral calculus. -/
def heatTrace (u : ℝ) (β : ℕ → ℝ) (K : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑' i, (((cutoffTransfer G L mT β K).singularValues i / ‖cutoffTransfer G L mT β K‖₊ : ℝ≥0) :
    ℝ≥0∞) ^ (t * L ^ K / u)

/-- **The limiting singular values** `b_i = lim_K b_{i,K}` (junk where the limit does not exist).
[FV] `prop:cutoff` shows that the lists converge in `ℓ¹` (`SingularValuesConvergeL1`), and every
statement about them is meant under that convergence. -/
def limitSingularValues (β : ℕ → ℝ) (i : ℕ) : ℝ≥0 :=
  limUnder atTop fun K ↦ periodSingularValues G L mT β K i

end WilsonLoop

end CoreLean
