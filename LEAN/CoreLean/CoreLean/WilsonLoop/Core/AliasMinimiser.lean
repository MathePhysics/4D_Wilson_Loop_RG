module

public import Mathlib.Analysis.PSeries
public import CoreLean.WilsonLoop.Core.MomentumMinimalAPI
public import CoreLean.WilsonLoop.Core.MomentumSymbolsAPI
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Lp.SumSq

/-!
# The minimiser at the trivial background, and the summability of its curvatures at the aliases

The fine field `H_k B` carried by a plane wave `B = c e^{ip·y}` of `T^{(k)}` is a sum over the
aliases `p + l`, `l = 2πm`, of its momentum, with the amplitudes `â_*(l)` of the minimiser of the
proof of Supplement `S-lem:alias-summability`(ii); its curvature has the coefficients `ĉ(l)` of
`S-eq:minimiser-curvature`.  This file defines these objects in momentum space, from upstream's
symbols (`MomentumSymbols.uk`, `vs`, `dsym`, `Del`, `phi`, `d1sym`, `shift`, `box`, with the
bounds of `Core/MomentumSymbolsAPI.lean`), and proves `S-lem:alias-summability`(iii): the
curvatures at the aliases are summable against `|p + l|^α` (`S-eq:alias-summability`).

## Main definitions

* `CoreLean.WilsonLoop.aliasSigma`, `aliasAmplitude`: `σ` and `λ̂` of `S-lem:alias-summability`(ii).
* `CoreLean.WilsonLoop.aliasMinimiser r p c m`: the amplitude `â_*(l)` at the alias `p + 2πm` of
  the minimiser `A_*` of the proof of `S-lem:alias-summability`(ii), for `L^k = 2r + 1`.
* `CoreLean.WilsonLoop.aliasCurvature r p c m μ ν`: `ĉ_{μν}(l)` (`S-eq:minimiser-curvature`), and
  its norm `aliasCurvatureNorm` (`‖ĉ(l)‖² = Σ_{μ<ν} |ĉ_{μν}(l)|²`).
* `CoreLean.WilsonLoop.aliasZeta α`, `aliasConst α`: `Z(α)` and `C(α)` of `S-eq:alias-summability`.

## Main statements

* `aliasMinimiser_add`, `aliasMinimiser_smul`, `aliasMinimiserLinearMap`: the minimiser is linear
  in the amplitude `c`.
* `aliasCurvature_eq`: `ĉ(l)` is the curvature of `â_*(l)`.
* `nsq_aliasAmplitude_le`: `‖λ̂‖ ≤ γ_0⁻¹ |p|² ‖B̂‖`, the projection `(1 - P_x)` being a contraction.
* `aliasCurvatureNorm_le`: `‖ĉ(l)‖ ≤ π/2 |p + l|⁻¹ |u_k(p + l)| γ_0⁻¹ |p|² ‖B̂‖`.
* `sum_rpow_mul_aliasCurvatureNorm_le`: **`S-lem:alias-summability`(iii)**,
  `Σ_l ‖ĉ(l)‖ |p + l|^α ≤ C(α) ‖B̂‖`.

## Implementation notes

* **Units.**  The momenta are in the units of `T^{(k)}` (`a_k = 1`); the aliases of `p` are
  `p + 2πm`, `m ∈ box r`, `2r + 1 = L^k` (upstream's `MomentumTorus.Phi_bij`), and the fine
  symbols are upstream's for the ratio `n = 2r + 1`.
* **Amplitudes.**  The amplitude `b ∈ (𝔤^c)^4` is one component `c ∈ ℂ^4` in an orthonormal basis
  of `𝔤`, `‖B̂‖² = Σ_μ |c_μ|² = nsq c`; the operators act on the components alike, and the bounds of
  this file for one component give those of the source by summing over the components.
* **Norms.**  `|p|` is `√(Σ_μ p_μ²)`; the weight `|p + l|^α` of `S-eq:alias-summability` is
  `(Σ_μ (p + l)_μ²)^{α/2}`.

## References

* Supplement `S-lem:alias-summability` (`S-eq:minimiser-curvature`, `S-eq:alias-summability`).
* Core `def:symbols`, `prop:momentum-space`(ii), (iii), `eq:phi-symbol`.
-/

@[expose] public section

open Finset CoreLean.MomentumSymbols CoreLean.MomentumMinimal

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The minimiser at the trivial background -/

section Alias

variable (r : ℕ) (p : Fin 4 → ℝ) (c : Fin 4 → ℂ)

/-- **`σ`** of Supplement `S-lem:alias-summability`(ii):
`σ = S⁻¹ Σ_λ \overline{∂¹_λ} φ_λ⁻¹ c_λ`, `S = Σ_λ |∂¹_λ|²/φ_λ`, with upstream's `φ_λ` (`phi`) and
`∂¹_λ = e^{ip_λ} - 1` (`d1sym`), for `L^k = 2r + 1`. -/
def aliasSigma : ℂ :=
  (∑ l, starRingEnd ℂ (d1sym p l) * c l / phi r l p) / ((∑ l, ‖d1sym p l‖ ^ 2 / phi r l p : ℝ) : ℂ)

/-- **`λ̂`** of Supplement `S-lem:alias-summability`(ii): `λ̂_μ = φ_μ⁻¹(c_μ - σ ∂¹_μ)`. -/
def aliasAmplitude (μ : Fin 4) : ℂ :=
  (c μ - aliasSigma r p c * d1sym p μ) / phi r μ p

/-- **The amplitude `â_*(l)` of the minimiser** at the alias `p + l`, `l = 2πm` (the proof of
Supplement `S-lem:alias-summability`(ii)):
`â_*(l) = Δ(p + l)⁻¹ (\overline{w_μ(p + l)} λ̂_μ)_μ + s(l) ∂(p + l)`, with
`w_μ = u_k v_μ`, `s(0) = σ/u_k(p)` and `s(l) = 0` for `l ≠ 0`; `∂`, `Δ`, `u_k`, `v_μ` are upstream's
`dsym`, `Del`, `uk`, `vs` for `L^k = 2r + 1`.  The field `A_* = Σ_l â_*(l) e^{i(p+l)·x}` minimises
`⟨∂A, ∂A⟩` under `Q_k A = c e^{ip·y}`: it is the minimiser of upstream's `fibre_minimum`
(`fibreAverage_aliasMinimiser`, `fibreEnergy_aliasMinimiser` in `Core/FibreMinimiser.lean`). -/
def aliasMinimiser (m : Fin 4 → ℤ) (μ : Fin 4) : ℂ :=
  starRingEnd ℂ (uk (2 * r + 1) (shift p m) * vs (2 * r + 1) (shift p m μ)) *
      aliasAmplitude r p c μ / Del (2 * r + 1) (shift p m) +
    (if m = 0 then aliasSigma r p c / uk (2 * r + 1) p else 0) * dsym (2 * r + 1) (shift p m) μ

/-- **The coefficients `ĉ_{μν}(l)` of the curvature of the minimiser** (Supplement
`S-eq:minimiser-curvature`):
`ĉ_{μν}(l) = (∂_μ(p + l) \overline{w_ν(p + l)} λ̂_ν - ∂_ν(p + l) \overline{w_μ(p + l)} λ̂_μ)
/ Δ(p + l)`, `l = 2πm`. -/
def aliasCurvature (m : Fin 4 → ℤ) (μ ν : Fin 4) : ℂ :=
  (dsym (2 * r + 1) (shift p m) μ *
        starRingEnd ℂ (uk (2 * r + 1) (shift p m) * vs (2 * r + 1) (shift p m ν)) *
        aliasAmplitude r p c ν -
      dsym (2 * r + 1) (shift p m) ν *
        starRingEnd ℂ (uk (2 * r + 1) (shift p m) * vs (2 * r + 1) (shift p m μ)) *
        aliasAmplitude r p c μ) / Del (2 * r + 1) (shift p m)

/-- **`ĉ(l)` is the curvature of the minimiser**: `ĉ_{μν}(l) = ∂_μ â_{*,ν}(l) - ∂_ν â_{*,μ}(l)`, the
gradient term `s(l) ∂` having the curvature zero (Supplement, the proof of
`S-lem:alias-summability`(ii)). -/
theorem aliasCurvature_eq (m : Fin 4 → ℤ) (μ ν : Fin 4) :
    aliasCurvature r p c m μ ν = dsym (2 * r + 1) (shift p m) μ * aliasMinimiser r p c m ν -
      dsym (2 * r + 1) (shift p m) ν * aliasMinimiser r p c m μ := by
  simp only [aliasCurvature, aliasMinimiser]
  ring

/-- **`‖ĉ(l)‖`** (Supplement `S-eq:alias-summability`): `‖ĉ(l)‖² = Σ_{μ<ν} |ĉ_{μν}(l)|²`, which is
`½ Σ_{μν}`, the coefficients being antisymmetric.  As `ĉ(l)` is the curvature of `â_*(l)`
(`aliasCurvature_eq`), this is the wedge norm `‖∂(p + l) ∧ â_*(l)‖`
(`aliasCurvatureNorm_eq_sqrt_wedgeNormSq`). -/
def aliasCurvatureNorm (m : Fin 4 → ℤ) : ℝ :=
  Real.sqrt (1 / 2 * ∑ μ, ∑ ν, ‖aliasCurvature r p c m μ ν‖ ^ 2)

/-- `‖ĉ(l)‖ ≥ 0`. -/
theorem aliasCurvatureNorm_nonneg (m : Fin 4 → ℤ) : 0 ≤ aliasCurvatureNorm r p c m :=
  Real.sqrt_nonneg _

/-- **`‖ĉ(l)‖ = ‖∂(p + l) ∧ â_*(l)‖`**: `ĉ(l)` is the curvature of the minimiser
(`aliasCurvature_eq`). -/
theorem aliasCurvatureNorm_eq_sqrt_wedgeNormSq (m : Fin 4 → ℤ) :
    aliasCurvatureNorm r p c m =
      √(wedgeNormSq (dsym (2 * r + 1) (shift p m)) (aliasMinimiser r p c m)) := by
  simp only [aliasCurvatureNorm, wedgeNormSq, aliasCurvature_eq]

/-- `‖ĉ(l)‖² = ‖∂(p + l) ∧ â_*(l)‖²`. -/
theorem sq_aliasCurvatureNorm (m : Fin 4 → ℤ) :
    aliasCurvatureNorm r p c m ^ 2 =
      wedgeNormSq (dsym (2 * r + 1) (shift p m)) (aliasMinimiser r p c m) := by
  rw [aliasCurvatureNorm_eq_sqrt_wedgeNormSq, Real.sq_sqrt (wedgeNormSq_nonneg _ _)]

end Alias

/-! ### The minimiser is linear in the amplitude -/

section Linear

variable (r : ℕ) (p : Fin 4 → ℝ)

/-- `σ` is additive in the amplitude `c`. -/
theorem aliasSigma_add (c c' : Fin 4 → ℂ) :
    aliasSigma r p (c + c') = aliasSigma r p c + aliasSigma r p c' := by
  simp only [aliasSigma, Pi.add_apply, mul_add, add_div, Finset.sum_add_distrib]

/-- `σ` is homogeneous in the amplitude `c`. -/
theorem aliasSigma_smul (z : ℂ) (c : Fin 4 → ℂ) :
    aliasSigma r p (z • c) = z * aliasSigma r p c := by
  have h : ∑ l, starRingEnd ℂ (d1sym p l) * (z * c l) / phi r l p =
      z * ∑ l, starRingEnd ℂ (d1sym p l) * c l / phi r l p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  simp only [aliasSigma, Pi.smul_apply, smul_eq_mul]
  rw [h, mul_div_assoc]

/-- **The minimiser is additive in the amplitude `c`** (Supplement `S-lem:alias-summability`(ii):
the minimiser of a quadratic form under a linear constraint is linear in the constraint). -/
theorem aliasMinimiser_add (c c' : Fin 4 → ℂ) (m : Fin 4 → ℤ) (μ : Fin 4) :
    aliasMinimiser r p (c + c') m μ = aliasMinimiser r p c m μ + aliasMinimiser r p c' m μ := by
  simp only [aliasMinimiser, aliasAmplitude, aliasSigma_add, Pi.add_apply]
  split_ifs <;> ring

/-- **The minimiser is homogeneous in the amplitude `c`.** -/
theorem aliasMinimiser_smul (z : ℂ) (c : Fin 4 → ℂ) (m : Fin 4 → ℤ) (μ : Fin 4) :
    aliasMinimiser r p (z • c) m μ = z * aliasMinimiser r p c m μ := by
  simp only [aliasMinimiser, aliasAmplitude, aliasSigma_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

/-- **The amplitude of the minimiser at the alias `p + 2πm`, as a linear map of the amplitude
`c`** (`aliasMinimiser_add`, `aliasMinimiser_smul`). -/
def aliasMinimiserLinearMap (m : Fin 4 → ℤ) : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) where
  toFun c := aliasMinimiser r p c m
  map_add' c c' := funext (aliasMinimiser_add r p c c' m)
  map_smul' z c := funext (aliasMinimiser_smul r p z c m)

@[simp]
theorem aliasMinimiserLinearMap_apply (m : Fin 4 → ℤ) (c : Fin 4 → ℂ) :
    aliasMinimiserLinearMap r p m c = aliasMinimiser r p c m :=
  rfl

end Linear

/-- `Z(α) = Σ_{n ∈ ℤ} (1 + |n|)^{-1-(1-α)/4}` of Supplement `S-lem:alias-summability`(iii). -/
def aliasZeta (α : ℝ) : ℝ :=
  ∑' n : ℤ, (1 + |(n : ℝ)|) ^ (-1 - (1 - α) / 4)

/-- **`C(α)`** of Supplement `S-eq:alias-summability`:
`C(α) = γ_0⁻¹ (π/2 (2π)^{1+α} + 2^{6-α} π^{2+α} Z(α)^4)`, with `γ_0 = (2/π)^{12}` of Core
`prop:momentum-space`(iii) (`MomentumSymbols.phi_bounds`). -/
def aliasConst (α : ℝ) : ℝ :=
  ((2 / Real.pi) ^ 12)⁻¹ * (Real.pi / 2 * (2 * Real.pi) ^ (1 + α) +
    2 ^ (6 - α) * Real.pi ^ (2 + α) * aliasZeta α ^ 4)

/-- The series `Z(α)` converges for `α < 1`. -/
theorem summable_aliasZeta {α : ℝ} (hα : α < 1) :
    Summable fun n : ℤ ↦ (1 + |(n : ℝ)|) ^ (-1 - (1 - α) / 4) := by
  have hb : 1 < 1 + (1 - α) / 4 := by linarith
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    ((Real.summable_abs_int_rpow hb).add (hasSum_ite_eq (0 : ℤ) (1 : ℝ)).summable)
  rw [show -1 - (1 - α) / 4 = -(1 + (1 - α) / 4) by ring]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Int.cast_zero, abs_zero, add_zero, Real.one_rpow, ite_true]
    linarith [Real.rpow_nonneg (le_refl (0 : ℝ)) (-(1 + (1 - α) / 4))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hn), add_zero]
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.2 (Int.cast_ne_zero.2 hn)) (by linarith)
      (by linarith)

/-- `Z(α) ≥ 0`. -/
theorem aliasZeta_nonneg (α : ℝ) : 0 ≤ aliasZeta α :=
  tsum_nonneg fun n ↦ by positivity

/-- `C(α) ≥ 0`. -/
theorem aliasConst_nonneg (α : ℝ) : 0 ≤ aliasConst α := by
  have := aliasZeta_nonneg α
  unfold aliasConst
  positivity

/-! ### The bounds of the amplitudes and of the curvatures -/

section Bounds

variable (r : ℕ) {p : Fin 4 → ℝ} (c : Fin 4 → ℂ)

/-- **`‖λ̂‖ ≤ γ_0⁻¹ |p|² ‖B̂‖`** (the proof of Supplement `S-lem:alias-summability`(iii)):
`(φ_μ^{1/2} λ̂_μ)_μ = (1 - P_x)(φ_μ^{-1/2} c_μ)_μ` with the orthogonal projection `P_x` onto
`x = (φ_μ^{-1/2} ∂¹_μ)_μ` (`Complex.sum_mul_norm_sub_div_mul_sq_le`), so that
`‖λ̂‖ ≤ max_μ φ_μ⁻¹ ‖c‖ ≤ γ_0⁻¹ Δ₀(p) ‖c‖ ≤ γ_0⁻¹ |p|² ‖c‖` (Core `prop:momentum-space`(ii), (iii)).
Stated for the squares. -/
theorem nsq_aliasAmplitude_le (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) :
    nsq (aliasAmplitude r p c) ≤ (((2 / Real.pi) ^ 12)⁻¹ * ∑ μ, p μ ^ 2) ^ 2 * nsq c := by
  set M : ℝ := ((2 / Real.pi) ^ 12)⁻¹ * Del0 p
  have hφ (μ : Fin 4) := phi_pos r μ hp hp0
  have hM (μ : Fin 4) : (phi r μ p)⁻¹ ≤ M := inv_phi_le r μ hp hp0
  have hM₀ : 0 ≤ M := (inv_nonneg.2 (hφ 0).le).trans (hM 0)
  have hMp : M ≤ ((2 / Real.pi) ^ 12)⁻¹ * ∑ μ, p μ ^ 2 := by
    have := Real.pi_pos
    exact mul_le_mul_of_nonneg_left (Del0_bounds hp).2 (by positivity)
  set w : Fin 4 → ℝ := fun μ ↦ (phi r μ p)⁻¹
  have hw (μ : Fin 4) : 0 ≤ w μ := inv_nonneg.2 (hφ μ).le
  have hσ : aliasSigma r p c = (∑ j, (w j : ℂ) * (starRingEnd ℂ (d1sym p j) * c j)) /
      ((∑ j, w j * ‖d1sym p j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [aliasSigma, w, Complex.ofReal_inv, div_eq_inv_mul, mul_comm]
  have hproj := Complex.sum_mul_norm_sub_div_mul_sq_le hw c (d1sym p)
  rw [← hσ] at hproj
  -- `|λ̂_μ|² = w_μ² |c_μ - σ ∂¹_μ|² ≤ M w_μ |c_μ - σ ∂¹_μ|²`
  have hterm (μ : Fin 4) : ‖aliasAmplitude r p c μ‖ ^ 2 ≤
      M * (w μ * ‖c μ - aliasSigma r p c * d1sym p μ‖ ^ 2) := by
    rw [aliasAmplitude, norm_div, Complex.norm_real, Real.norm_of_nonneg (hφ μ).le, div_pow,
      div_eq_mul_inv, mul_comm, ← mul_assoc, ← inv_pow, sq (phi r μ p)⁻¹]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hM μ) (hw μ)) (by positivity)
  calc nsq (aliasAmplitude r p c) ≤ M * ∑ μ, w μ * ‖c μ - aliasSigma r p c * d1sym p μ‖ ^ 2 := by
        rw [nsq, mul_sum]
        exact sum_le_sum fun μ _ ↦ hterm μ
    _ ≤ M * ∑ μ, w μ * ‖c μ‖ ^ 2 := mul_le_mul_of_nonneg_left hproj hM₀
    _ ≤ M * (M * nsq c) := by
        refine mul_le_mul_of_nonneg_left ?_ hM₀
        rw [nsq, mul_sum]
        exact sum_le_sum fun μ _ ↦ mul_le_mul_of_nonneg_right (hM μ) (sq_nonneg _)
    _ = M ^ 2 * nsq c := by ring
    _ ≤ _ := by have := nsq_nonneg c; gcongr

/-- **`‖ĉ(l)‖² ≤ |u_k(p + l)|² ‖λ̂‖² / Δ(p + l)`** (the proof of Supplement
`S-lem:alias-summability`(iii)): `ĉ_{μν}(l) = (∂_μ y_ν - ∂_ν y_μ)/Δ` with
`y_ν = \overline{w_ν} λ̂_ν`: `â_*(l) = Δ⁻¹ y + s(l) ∂`, and by Lagrange's identity
`‖∂ ∧ y‖² ≤ |∂|² |y|² = Δ |y|²` (`wedgeNormSq_le`), with `|v_ν| ≤ 1`. -/
theorem aliasCurvatureNorm_sq_le (p : Fin 4 → ℝ) (m : Fin 4 → ℤ) :
    aliasCurvatureNorm r p c m ^ 2 ≤
      uk (2 * r + 1) (shift p m) ^ 2 * nsq (aliasAmplitude r p c) /
        Del (2 * r + 1) (shift p m) := by
  set n := 2 * r + 1
  have hn : 1 ≤ n := by omega
  set x := dsym n (shift p m)
  set Δ := Del n (shift p m)
  set y : Fin 4 → ℂ := fun ν ↦
    starRingEnd ℂ (uk n (shift p m) * vs n (shift p m ν)) * aliasAmplitude r p c ν
  have hΔ : nsq x = Δ := nsq_dsym n hn _
  -- `â_*(l) = Δ⁻¹ y + s(l) ∂`, and the wedge norm does not see the multiples of `∂`
  have hmin : aliasMinimiser r p c m =
      (Δ : ℂ)⁻¹ • y + (if m = 0 then aliasSigma r p c / uk n p else 0) • x := by
    ext μ
    simp only [aliasMinimiser, Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, y, Δ, n]
    ring
  have hy : nsq y ≤ uk n (shift p m) ^ 2 * nsq (aliasAmplitude r p c) := by
    rw [nsq, nsq, mul_sum]
    refine sum_le_sum fun ν _ ↦ ?_
    rw [norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      mul_pow, sq_abs]
    have := pow_le_one₀ (norm_nonneg _) (vs_norm_le_one n hn (shift p m ν)) (n := 2)
    calc uk n (shift p m) ^ 2 * ‖vs n (shift p m ν)‖ ^ 2 * ‖aliasAmplitude r p c ν‖ ^ 2
        ≤ uk n (shift p m) ^ 2 * 1 * ‖aliasAmplitude r p c ν‖ ^ 2 := by gcongr
      _ = _ := by ring
  rw [sq_aliasCurvatureNorm, hmin, wedgeNormSq_add_smul_right, wedgeNormSq_smul_right, norm_inv,
    Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs]
  calc (Δ ^ 2)⁻¹ * wedgeNormSq x y ≤ (Δ ^ 2)⁻¹ * (Δ * nsq y) := by
        gcongr
        rw [← hΔ]
        exact wedgeNormSq_le_nsq_mul_nsq x y
    _ ≤ (Δ ^ 2)⁻¹ * (Δ * (uk n (shift p m) ^ 2 * nsq (aliasAmplitude r p c))) := by
        have : 0 ≤ Δ := hΔ ▸ nsq_nonneg x
        gcongr
    _ = _ := by
        rcases eq_or_ne Δ 0 with h | h
        · simp [h]
        · field_simp

/-- **`‖ĉ(l)‖ ≤ π/2 |p + l|⁻¹ |u_k(p + l)| γ_0⁻¹ |p|² ‖B̂‖`** for `p ∈ [-π, π]^4 \ {0}` and an
alias `m ∈ box r` (the proof of Supplement `S-lem:alias-summability`(iii)), from
`aliasCurvatureNorm_sq_le`, `nsq_aliasAmplitude_le` and `Δ(p + l) ≥ 4π⁻² |p + l|²` (Core
`prop:momentum-space`(ii), `Del_ge`). -/
theorem aliasCurvatureNorm_le (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) {m : Fin 4 → ℤ}
    (hm : m ∈ box r) :
    aliasCurvatureNorm r p c m ≤ Real.pi / 2 * |uk (2 * r + 1) (shift p m)| /
      √(∑ μ, shift p m μ ^ 2) * (((2 / Real.pi) ^ 12)⁻¹ * ∑ μ, p μ ^ 2) * √(nsq c) := by
  have hπ := Real.pi_pos
  set n := 2 * r + 1
  set s := ∑ μ, shift p m μ ^ 2
  have hs : 0 < s := Fintype.sum_sq_pos_iff.2 (shift_ne_zero hp hp0 m)
  have hΔ : 4 / Real.pi ^ 2 * s ≤ Del n (shift p m) :=
    Del_ge n (by omega) fun μ ↦ by simpa [n] using shift_range hp hm μ
  have hΔ₀ : 0 < Del n (shift p m) := Del_shift_pos r hp hp0 hm
  have hamp := nsq_aliasAmplitude_le r c hp hp0
  have hc := nsq_nonneg c
  rw [← Real.sqrt_sq (aliasCurvatureNorm_nonneg r p c m)]
  calc √(aliasCurvatureNorm r p c m ^ 2)
      ≤ √(uk n (shift p m) ^ 2 * nsq (aliasAmplitude r p c) / Del n (shift p m)) :=
        Real.sqrt_le_sqrt (aliasCurvatureNorm_sq_le r c p m)
    _ ≤ √(uk n (shift p m) ^ 2 * ((((2 / Real.pi) ^ 12)⁻¹ * ∑ μ, p μ ^ 2) ^ 2 * nsq c) /
          (4 / Real.pi ^ 2 * s)) := by
        gcongr
    _ = _ := by
        rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul' _ (by positivity),
          Real.sqrt_mul' _ (nsq_nonneg c), Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity),
          Real.sqrt_mul' _ hs.le, show (4 : ℝ) / Real.pi ^ 2 = (2 / Real.pi) ^ 2 by ring,
          Real.sqrt_sq (by positivity)]
        field_simp

end Bounds

/-! ### The summability of the curvatures -/

/-- `∏_μ (1 + |m_μ|) ≤ (2|m|)^4` for `m ∈ ℤ^4 \ {0}`, `|m| = √(Σ_μ m_μ²) ≥ 1` (the proof of
Supplement `S-lem:alias-summability`(iii)). -/
theorem prod_one_add_abs_le {m : Fin 4 → ℤ} (hm : m ≠ 0) :
    ∏ μ, (1 + |(m μ : ℝ)|) ≤ (2 * √(∑ μ, (m μ : ℝ) ^ 2)) ^ 4 := by
  set M := √(∑ μ, (m μ : ℝ) ^ 2)
  have hM : 1 ≤ M := by
    obtain ⟨ν, hν⟩ : ∃ ν, m ν ≠ 0 := by
      by_contra! h
      exact hm (funext h)
    refine Real.one_le_sqrt.2 (le_trans ?_ (single_le_sum (fun μ _ ↦ sq_nonneg (m μ : ℝ))
      (mem_univ ν)))
    rw [← sq_abs, ← Int.cast_abs]
    exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs hν)
  have hle (μ : Fin 4) : 1 + |(m μ : ℝ)| ≤ 2 * M := by
    have : |(m μ : ℝ)| ≤ M :=
      Real.abs_le_sqrt (single_le_sum (fun ν _ ↦ sq_nonneg (m ν : ℝ)) (mem_univ μ))
    linarith
  calc ∏ μ, (1 + |(m μ : ℝ)|) ≤ ∏ _μ : Fin 4, 2 * M :=
        prod_le_prod₀ (fun μ _ ↦ by positivity) fun μ _ ↦ hle μ
    _ = _ := by simp

/-- `|m|^{α-1} ≤ 2^{1-α} ∏_μ (1 + |m_μ|)^{-(1-α)/4}` for `m ∈ ℤ^4 \ {0}` and `α ≤ 1` (the proof of
Supplement `S-lem:alias-summability`(iii)), from `∏_μ (1 + |m_μ|) ≤ (2|m|)^4`. -/
theorem sqrt_sum_sq_rpow_le {m : Fin 4 → ℤ} (hm : m ≠ 0) {α : ℝ} (hα : α ≤ 1) :
    √(∑ μ, (m μ : ℝ) ^ 2) ^ (α - 1) ≤
      2 ^ (1 - α) * ∏ μ, (1 + |(m μ : ℝ)|) ^ (-((1 - α) / 4)) := by
  set M := √(∑ μ, (m μ : ℝ) ^ 2)
  have hM : 0 < M := Real.sqrt_pos.2 (by exact_mod_cast Fintype.sum_sq_pos_iff.2 hm)
  have hP : 0 < ∏ μ, (1 + |(m μ : ℝ)|) := prod_pos fun μ _ ↦ by positivity
  rw [Real.finsetProd_rpow _ _ fun μ _ ↦ by positivity]
  calc M ^ (α - 1) = 2 ^ (1 - α) * ((2 * M) ^ 4) ^ (-((1 - α) / 4)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Real.mul_rpow (by norm_num)
          hM.le, ← mul_assoc, ← Real.rpow_add (by norm_num),
          show 1 - α + ((4 : ℕ) : ℝ) * -((1 - α) / 4) = 0 by push_cast; ring,
          show ((4 : ℕ) : ℝ) * -((1 - α) / 4) = α - 1 by push_cast; ring, Real.rpow_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hP (prod_one_add_abs_le hm) (by linarith)) (by positivity)

/-- `Σ_{m ∈ box r} ∏_μ (1 + |m_μ|)^{-1-(1-α)/4} ≤ Z(α)^4` for `α < 1`. -/
theorem sum_box_prod_le_aliasZeta_pow (r : ℕ) {α : ℝ} (hα : α < 1) :
    ∑ m ∈ box r, ∏ μ, (1 + |(m μ : ℝ)|) ^ (-1 - (1 - α) / 4) ≤ aliasZeta α ^ 4 :=
  sum_box_prod_le_of_hasSum r (f := fun j : ℤ ↦ (1 + |(j : ℝ)|) ^ (-1 - (1 - α) / 4))
    (fun _ ↦ by positivity) (summable_aliasZeta hα).hasSum

/-- **The curvatures at the aliases are summable** (Supplement `S-lem:alias-summability`(iii),
`S-eq:alias-summability`): for `α ∈ [0, 1)`, a momentum `p ∈ [-π, π]^4 \ {0}` and an amplitude `c`,
`Σ_l ‖ĉ(l)‖ |p + l|^α ≤ C(α) ‖c‖`, the sum over the aliases `l = 2πm`, `m ∈ box r`.  The source
takes `p` a momentum of `T^{(k)}` and `2r + 1 = L^k`; the statement holds for every `r`. -/
theorem sum_rpow_mul_aliasCurvatureNorm_le (r : ℕ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    {p : Fin 4 → ℝ} (hp : ∀ μ, |p μ| ≤ Real.pi) (hp0 : p ≠ 0) (c : Fin 4 → ℂ) :
    ∑ m ∈ box r, (∑ μ, shift p m μ ^ 2) ^ (α / 2) * aliasCurvatureNorm r p c m ≤
      aliasConst α * Real.sqrt (nsq c) := by
  have hπ := Real.pi_pos
  set γ : ℝ := ((2 / Real.pi) ^ 12)⁻¹
  have hγ : 0 ≤ γ := by positivity
  set n := 2 * r + 1
  have hn : 1 ≤ n := by omega
  set C := √(nsq c)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hp2 : ∑ μ, p μ ^ 2 ≤ (2 * Real.pi) ^ 2 := by
    calc ∑ μ, p μ ^ 2 ≤ ∑ _μ : Fin 4, Real.pi ^ 2 := sum_le_sum fun μ _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hp μ) 2
      _ = _ := by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  -- one alias: `|p + l|^α ‖ĉ(l)‖ ≤ π/2 |u_k(p + l)| |p + l|^{α-1} γ_0⁻¹ |p|² ‖c‖`
  have hterm {m : Fin 4 → ℤ} (hm : m ∈ box r) :
      (∑ μ, shift p m μ ^ 2) ^ (α / 2) * aliasCurvatureNorm r p c m ≤
        Real.pi / 2 * |uk n (shift p m)| * √(∑ μ, shift p m μ ^ 2) ^ (α - 1) *
          (γ * ∑ μ, p μ ^ 2) * C := by
    rw [show (∑ μ, shift p m μ ^ 2) ^ (α / 2) = √(∑ μ, shift p m μ ^ 2) ^ α by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity), one_div_mul_eq_div]]
    set T := √(∑ μ, shift p m μ ^ 2)
    have hT : 0 < T := Real.sqrt_pos.2 (Fintype.sum_sq_pos_iff.2 (shift_ne_zero hp hp0 m))
    rw [Real.rpow_sub_one hT.ne']
    calc T ^ α * aliasCurvatureNorm r p c m ≤
        T ^ α * (Real.pi / 2 * |uk n (shift p m)| / T * (γ * ∑ μ, p μ ^ 2) * C) := by
          gcongr
          exact aliasCurvatureNorm_le r c hp hp0 hm
      _ = _ := by ring
  -- the alias `l = 0`: `|p|^α ‖ĉ(0)‖ ≤ γ_0⁻¹ π/2 (2π)^{1+α} ‖c‖`
  have h₀ : (∑ μ, shift p 0 μ ^ 2) ^ (α / 2) * aliasCurvatureNorm r p c 0 ≤
      γ * (Real.pi / 2 * (2 * Real.pi) ^ (1 + α)) * C := by
    refine (hterm (zero_mem_box r)).trans ?_
    rw [shift_zero]
    set t := √(∑ μ, p μ ^ 2)
    have ht : 0 < t := Real.sqrt_pos.2 (Fintype.sum_sq_pos_iff.2 hp0)
    have hu : |uk n p| ≤ 1 := abs_uk_le_one hn p
    have ht2 : t ≤ 2 * Real.pi := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      exact Real.sqrt_le_sqrt hp2
    have hpow : t ^ (α - 1) * ∑ μ, p μ ^ 2 = t ^ (1 + α) := by
      rw [← Real.sq_sqrt (sum_nonneg fun μ _ ↦ sq_nonneg (p μ)), ← Real.rpow_natCast,
        ← Real.rpow_add ht]
      congr 1
      push_cast
      ring
    calc Real.pi / 2 * |uk n p| * t ^ (α - 1) * (γ * ∑ μ, p μ ^ 2) * C
        = γ * (Real.pi / 2 * |uk n p| * (t ^ (α - 1) * ∑ μ, p μ ^ 2)) * C := by ring
      _ ≤ γ * (Real.pi / 2 * 1 * (2 * Real.pi) ^ (1 + α)) * C := by
          rw [hpow]
          gcongr
      _ = _ := by ring
  -- the aliases `l = 2πm ≠ 0`: `|p + l|^α ‖ĉ(l)‖ ≤ γ_0⁻¹ 2^{6-α} π^{2+α} ∏_μ (1 + |m_μ|)^{-1-β}`
  have h₁ {m : Fin 4 → ℤ} (hm : m ∈ box r) (hm0 : m ≠ 0) :
      (∑ μ, shift p m μ ^ 2) ^ (α / 2) * aliasCurvatureNorm r p c m ≤
        γ * (2 ^ (6 - α) * Real.pi ^ (2 + α)) *
          (∏ μ, (1 + |(m μ : ℝ)|) ^ (-1 - (1 - α) / 4)) * C := by
    refine (hterm hm).trans ?_
    set M := √(∑ μ, (m μ : ℝ) ^ 2)
    have hM : 0 < M := Real.sqrt_pos.2 (by exact_mod_cast Fintype.sum_sq_pos_iff.2 hm0)
    have hTM : Real.pi * M ≤ √(∑ μ, shift p m μ ^ 2) := by
      rw [← Real.sqrt_sq hπ.le, ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (pi_sq_mul_sum_sq_le_sum_shift_sq hp m)
    have hT : √(∑ μ, shift p m μ ^ 2) ^ (α - 1) ≤
        Real.pi ^ (α - 1) * (2 ^ (1 - α) * ∏ μ, (1 + |(m μ : ℝ)|) ^ (-((1 - α) / 4))) := by
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hTM (by linarith)).trans ?_
      rw [Real.mul_rpow hπ.le hM.le]
      exact mul_le_mul_of_nonneg_left (sqrt_sum_sq_rpow_le hm0 hα₁.le) (by positivity)
    have hu : |uk n (shift p m)| ≤ ∏ μ, 2 / (1 + |(m μ : ℝ)|) :=
      u_bound n hn hp m fun μ ↦ by have := mem_box hm μ; simp only [n]; push_cast; omega
    have hprod : (∏ μ, 2 / (1 + |(m μ : ℝ)|)) * ∏ μ, (1 + |(m μ : ℝ)|) ^ (-((1 - α) / 4)) =
        2 ^ 4 * ∏ μ, (1 + |(m μ : ℝ)|) ^ (-1 - (1 - α) / 4) := by
      rw [← prod_mul_distrib, show (2 : ℝ) ^ 4 = ∏ _μ : Fin 4, 2 by simp, ← prod_mul_distrib]
      refine prod_congr rfl fun μ _ ↦ ?_
      rw [show -1 - (1 - α) / 4 = -1 + -((1 - α) / 4) by ring,
        Real.rpow_add (by positivity), Real.rpow_neg_one]
      ring
    have h2 : (2 : ℝ) ^ (6 - α) = 2 ^ 5 * 2 ^ (1 - α) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    have hπ' : Real.pi ^ (2 + α) = Real.pi ^ 3 * Real.pi ^ (α - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hπ]
      congr 1
      push_cast
      ring
    calc Real.pi / 2 * |uk n (shift p m)| * √(∑ μ, shift p m μ ^ 2) ^ (α - 1) *
          (γ * ∑ μ, p μ ^ 2) * C
        ≤ Real.pi / 2 * (∏ μ, 2 / (1 + |(m μ : ℝ)|)) *
          (Real.pi ^ (α - 1) * (2 ^ (1 - α) * ∏ μ, (1 + |(m μ : ℝ)|) ^ (-((1 - α) / 4)))) *
          (γ * (2 * Real.pi) ^ 2) * C := by
          gcongr
      _ = γ * (2 ^ (6 - α) * Real.pi ^ (2 + α)) *
            (∏ μ, (1 + |(m μ : ℝ)|) ^ (-1 - (1 - α) / 4)) * C := by
          rw [h2, hπ']
          linear_combination
            (2 * Real.pi ^ 3 * Real.pi ^ (α - 1) * 2 ^ (1 - α) * γ * C) * hprod
  -- the sum over the aliases
  rw [← add_sum_erase _ _ (zero_mem_box r)]
  calc (∑ μ, shift p 0 μ ^ 2) ^ (α / 2) * aliasCurvatureNorm r p c 0 +
        ∑ m ∈ (box r).erase 0, (∑ μ, shift p m μ ^ 2) ^ (α / 2) * aliasCurvatureNorm r p c m
      ≤ γ * (Real.pi / 2 * (2 * Real.pi) ^ (1 + α)) * C +
        ∑ m ∈ (box r).erase 0, γ * (2 ^ (6 - α) * Real.pi ^ (2 + α)) *
          (∏ μ, (1 + |(m μ : ℝ)|) ^ (-1 - (1 - α) / 4)) * C :=
        add_le_add h₀ (sum_le_sum fun m hm ↦ h₁ (mem_of_mem_erase hm) (ne_of_mem_erase hm))
    _ ≤ γ * (Real.pi / 2 * (2 * Real.pi) ^ (1 + α)) * C +
        γ * (2 ^ (6 - α) * Real.pi ^ (2 + α)) * aliasZeta α ^ 4 * C := by
        have hsum := (sum_le_sum_of_subset_of_nonneg (erase_subset 0 (box r))
          fun m _ _ ↦ prod_nonneg fun μ _ ↦ by positivity).trans
          (sum_box_prod_le_aliasZeta_pow r hα₁)
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
          (by positivity : 0 ≤ γ * (2 ^ (6 - α) * Real.pi ^ (2 + α)))) hC
        rw [mul_sum, sum_mul] at this
        exact add_le_add_right this _
    _ = aliasConst α * C := by
        rw [aliasConst]
        ring

end CoreLean.WilsonLoop
