module

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.RCLike.Inner
import all Mathlib.Analysis.RCLike.Inner
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Algebra.Order.Star.Real
public meta import Mathlib.Tactic.Positivity.Core

/-!
# The squared norm of the wedge of two vectors, and Lagrange's identity

For two vectors `x y : ι → 𝕜` over `𝕜 = ℝ` or `ℂ`, the **wedge norm**
`wedgeNormSq x y = ½ Σ_{i,j} ‖x_i y_j - x_j y_i‖²` is the squared norm `‖x ∧ y‖²` of their wedge,
the sum over the unordered pairs `i < j` written as half the sum over all pairs.  On the lattice it
is the squared norm `|∂a|² = ½ Σ_{μν} |∂_μ a_ν - ∂_ν a_μ|²` of the curvature (the curl) of the
plane wave `a e^{ip·x}` with the difference symbol `∂`.

**Lagrange's identity** (`wedgeNormSq_eq`) expresses it through the Euclidean norms and the inner
product, `‖x ∧ y‖² = ‖x‖² ‖y‖² - |⟨x, y⟩|²`; this file proves it, in coordinates and on
`EuclideanSpace 𝕜 ι` (`wedgeNormSq_eq_norm_sq_mul_norm_sq_sub`), with the API that the uses need:
nonnegativity, symmetry, the homogeneity in each argument, the blindness to the multiples of the
other argument, the value on orthogonal vectors, the vanishing exactly on linearly dependent pairs,
and the agreement with the cross product of `ℝ³`.

Mathlib has the Cauchy–Schwarz inequality (`norm_inner_le_norm`,
`Finset.inner_mul_le_norm_mul_norm`, `Finset.sum_mul_sq_le_sq_mul_sq`) and the two-, four- and
eight-square identities (`Mathlib/Algebra/Ring/Identities.lean`), but not Lagrange's identity for a
finite family, nor the norm of a wedge in coordinates.  Mathlib candidate, for
`Mathlib/Analysis/InnerProductSpace/PiL2.lean`.

## Main definitions

* `wedgeNormSq x y`: `½ Σ_{i,j} ‖x_i y_j - x_j y_i‖²`.
* `weightedWedgeNormSq σ x y`: `½ Σ_{i,j} σ_{ij} ‖x_i y_j - x_j y_i‖²`, for weights `σ` on the pairs
  of indices.

## Main statements

* `wedgeNormSq_eq`: Lagrange's identity,
  `wedgeNormSq x y = (Σ_i ‖x_i‖²)(Σ_i ‖y_i‖²) - ‖x^* y‖²`.
* `wedgeNormSq_eq_norm_sq_mul_norm_sq_sub`: the same on `EuclideanSpace 𝕜 ι`,
  `‖x ∧ y‖² = ‖x‖² ‖y‖² - ‖⟪x, y⟫‖²`, and `wedgeNormSq_eq_det_gram`: it is the Gram determinant.
* `weightedWedgeNormSq_mul_eq`: the weighted Lagrange identity, for product weights `ρ_i ρ_j`,
  `½ Σ_{i,j} ρ_i ρ_j ‖x_i y_j - x_j y_i‖² = Re ⟪x, x⟫_ρ Re ⟪y, y⟫_ρ - ‖⟪x, y⟫_ρ‖²` with Mathlib's
  weighted inner product `⟪x, y⟫_ρ = Σ_i ρ_i x̄_i y_i` (`RCLike.wInner`, read in coordinates by
  `RCLike.wInner_eq_sum`, `RCLike.re_wInner_self`); `weightedWedgeNormSq_mul_eq_sum` in
  coordinates.
* `weightedWedgeNormSq_transpose`, `weightedWedgeNormSq_add`: only the symmetric part of the weights
  counts, and the weighted wedge norm is additive in them; hence
  `weightedWedgeNormSq_nonneg_of_add_nonneg`.
* `weightedWedgeNormSq_mono`, `mul_wedgeNormSq_le_weightedWedgeNormSq`,
  `weightedWedgeNormSq_le_mul_wedgeNormSq`: the comparison with the wedge norm for weights bounded
  below or above.
* `wedgeNormSq_smul_left`, `wedgeNormSq_smul_right`: `‖(c x) ∧ y‖² = ‖c‖² ‖x ∧ y‖²`.
* `wedgeNormSq_add_smul_right`, `wedgeNormSq_add_smul_left`: `(x + c y) ∧ y = x ∧ y`.
  These, and `_self`, `_zero_left`, `_zero_right`, `_neg_left`, `_neg_right`, `_sub_smul_left`,
  `_sub_smul_right`, hold for every weight (`weightedWedgeNormSq_smul_left`, …); the wedge norm's
  are the case `σ = 1` (`weightedWedgeNormSq_one`).
* `wedgeNormSq_le`, `wedgeNormSq_eq_of_inner_eq_zero`: `‖x ∧ y‖² ≤ ‖x‖² ‖y‖²`, with equality for
  orthogonal vectors.
* `wedgeNormSq_eq_zero_iff`, `wedgeNormSq_eq_zero_iff_not_linearIndependent`: `x ∧ y = 0` iff all
  the minors `x_i y_j - x_j y_i` vanish, iff `x` and `y` are linearly dependent.
* `wedgeNormSq_eq_cross_dotProduct_cross`: in `ℝ³`, `‖x ∧ y‖² = (x × y) ⬝ (x × y)`.
* `Mathlib.Meta.Positivity.evalWedgeNormSq`: the `positivity` extension, `0 ≤ wedgeNormSq x y`.

## References

* [J. M. Steele, *The Cauchy–Schwarz Master Class*, Cambridge University Press, 2004]: Lagrange's
  identity.
* <https://en.wikipedia.org/wiki/Lagrange%27s_identity>
-/

@[expose] public section

open Finset RCLike

open scoped ComplexConjugate

noncomputable section

variable {ι 𝕜 : Type*} [Fintype ι] [RCLike 𝕜]

/-- **The wedge norm** `‖x ∧ y‖² = ½ Σ_{i,j} ‖x_i y_j - x_j y_i‖²` of two vectors of `ι → 𝕜`: the
squared norm of their wedge, the sum over the pairs `i < j` written as half the sum over all pairs.
For a difference symbol `x = ∂` and an amplitude `y = a` it is the squared norm of the curvature
`∂_μ a_ν - ∂_ν a_μ` of the plane wave `a e^{ip·x}`. -/
def wedgeNormSq (x y : ι → 𝕜) : ℝ :=
  1 / 2 * ∑ i, ∑ j, ‖x i * y j - x j * y i‖ ^ 2

/-- `‖x ∧ y‖² ≥ 0`. -/
theorem wedgeNormSq_nonneg (x y : ι → 𝕜) : 0 ≤ wedgeNormSq x y :=
  mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)

/-! ### The weighted wedge norm -/

/-- **The weighted wedge norm** `½ Σ_{i,j} σ_{ij} ‖x_i y_j - x_j y_i‖²` of two vectors of `ι → 𝕜`,
for weights `σ_{ij}` on the pairs of indices: `wedgeNormSq` for `σ = 1`
(`weightedWedgeNormSq_one`).  For product weights `σ_{ij} = ρ_i ρ_j` it is the wedge norm for the
weighted inner product `⟪x, y⟫_ρ = Σ_i ρ_i x̄_i y_i` (`RCLike.wInner`; `weightedWedgeNormSq_mul_eq`,
the weighted Lagrange identity); for
general weights it is the curvature energy `½ Σ_{μν} σ_{μν} |∂_μ a_ν - ∂_ν a_μ|²` of a plane wave
with direction-dependent weights. -/
def weightedWedgeNormSq (σ : ι → ι → ℝ) (x y : ι → 𝕜) : ℝ :=
  1 / 2 * ∑ i, ∑ j, σ i j * ‖x i * y j - x j * y i‖ ^ 2

/-- `σ = 1` gives the wedge norm. -/
@[simp]
theorem weightedWedgeNormSq_one (x y : ι → 𝕜) : weightedWedgeNormSq 1 x y = wedgeNormSq x y := by
  simp [weightedWedgeNormSq, wedgeNormSq]

/-- Constant weights: `½ Σ_{i,j} a ‖x_i y_j - x_j y_i‖² = a ‖x ∧ y‖²`. -/
theorem weightedWedgeNormSq_const (a : ℝ) (x y : ι → 𝕜) :
    weightedWedgeNormSq (fun _ _ ↦ a) x y = a * wedgeNormSq x y := by
  simp only [weightedWedgeNormSq, wedgeNormSq, ← mul_sum]
  ring

/-- The weighted wedge norm is additive in the weights. -/
theorem weightedWedgeNormSq_add (σ τ : ι → ι → ℝ) (x y : ι → 𝕜) :
    weightedWedgeNormSq (σ + τ) x y = weightedWedgeNormSq σ x y + weightedWedgeNormSq τ x y := by
  simp only [weightedWedgeNormSq, Pi.add_apply, add_mul, sum_add_distrib, mul_add]

/-- **Only the symmetric part of the weights counts**: the transposed weights `σ_{ji}` give the
same weighted wedge norm.  (Not a `simp` lemma: its left side unifies with every weight.) -/
theorem weightedWedgeNormSq_transpose (σ : ι → ι → ℝ) (x y : ι → 𝕜) :
    weightedWedgeNormSq (fun i j ↦ σ j i) x y = weightedWedgeNormSq σ x y := by
  unfold weightedWedgeNormSq
  rw [sum_comm]
  refine congrArg (1 / 2 * ·) (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_)
  rw [← norm_neg (x i * y j - x j * y i)]
  congr 3
  ring

/-- The weighted wedge norm is nonnegative for nonnegative weights. -/
theorem weightedWedgeNormSq_nonneg {σ : ι → ι → ℝ} (hσ : ∀ i j, 0 ≤ σ i j) (x y : ι → 𝕜) :
    0 ≤ weightedWedgeNormSq σ x y :=
  mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦
    mul_nonneg (hσ i j) (sq_nonneg _))

/-- The weighted wedge norm is nonnegative if the symmetric part `σ_{ij} + σ_{ji}` of the weights
is. -/
theorem weightedWedgeNormSq_nonneg_of_add_nonneg {σ : ι → ι → ℝ}
    (hσ : ∀ i j, 0 ≤ σ i j + σ j i) (x y : ι → 𝕜) : 0 ≤ weightedWedgeNormSq σ x y := by
  have h := weightedWedgeNormSq_nonneg (σ := σ + fun i j ↦ σ j i) (fun i j ↦ hσ i j) x y
  rw [weightedWedgeNormSq_add, weightedWedgeNormSq_transpose σ] at h
  linarith

/-- The weighted wedge norm is monotone in the weights. -/
theorem weightedWedgeNormSq_mono {σ τ : ι → ι → ℝ} (h : ∀ i j, σ i j ≤ τ i j) (x y : ι → 𝕜) :
    weightedWedgeNormSq σ x y ≤ weightedWedgeNormSq τ x y :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_right (h i j) (sq_nonneg _)) (by norm_num)

/-- **Weights bounded below**: `a ≤ σ` gives
`a ‖x ∧ y‖² ≤ ½ Σ_{i,j} σ_{ij} ‖x_i y_j - x_j y_i‖²`. -/
theorem mul_wedgeNormSq_le_weightedWedgeNormSq {σ : ι → ι → ℝ} {a : ℝ} (h : ∀ i j, a ≤ σ i j)
    (x y : ι → 𝕜) : a * wedgeNormSq x y ≤ weightedWedgeNormSq σ x y := by
  rw [← weightedWedgeNormSq_const]
  exact weightedWedgeNormSq_mono h x y

/-- **Weights bounded above**: `σ ≤ b` gives
`½ Σ_{i,j} σ_{ij} ‖x_i y_j - x_j y_i‖² ≤ b ‖x ∧ y‖²`. -/
theorem weightedWedgeNormSq_le_mul_wedgeNormSq {σ : ι → ι → ℝ} {b : ℝ} (h : ∀ i j, σ i j ≤ b)
    (x y : ι → 𝕜) : weightedWedgeNormSq σ x y ≤ b * wedgeNormSq x y := by
  rw [← weightedWedgeNormSq_const]
  exact weightedWedgeNormSq_mono h x y

/-- The weighted wedge norm is symmetric, for every weight: each term is. -/
theorem weightedWedgeNormSq_comm (σ : ι → ι → ℝ) (x y : ι → 𝕜) :
    weightedWedgeNormSq σ y x = weightedWedgeNormSq σ x y := by
  refine congrArg (1 / 2 * ·) (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_)
  rw [← norm_neg (y i * x j - y j * x i)]
  congr 3
  ring

/-- **Homogeneity in the first argument**: the factor `‖c‖²`. -/
theorem weightedWedgeNormSq_smul_left (σ : ι → ι → ℝ) (c : 𝕜) (x y : ι → 𝕜) :
    weightedWedgeNormSq σ (c • x) y = ‖c‖ ^ 2 * weightedWedgeNormSq σ x y := by
  unfold weightedWedgeNormSq
  rw [mul_left_comm (‖c‖ ^ 2)]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, ← mul_pow, ← norm_mul]
  congr 3
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- **Homogeneity in the second argument**: the factor `‖c‖²`. -/
theorem weightedWedgeNormSq_smul_right (σ : ι → ι → ℝ) (c : 𝕜) (x y : ι → 𝕜) :
    weightedWedgeNormSq σ x (c • y) = ‖c‖ ^ 2 * weightedWedgeNormSq σ x y := by
  rw [← weightedWedgeNormSq_comm, weightedWedgeNormSq_smul_left, weightedWedgeNormSq_comm]

/-- **The multiples of the first argument in the second are invisible**, for every weight:
each minor `x_i y_j - x_j y_i` is. -/
@[simp]
theorem weightedWedgeNormSq_add_smul_right (σ : ι → ι → ℝ) (x y : ι → 𝕜) (c : 𝕜) :
    weightedWedgeNormSq σ x (y + c • x) = weightedWedgeNormSq σ x y := by
  refine congrArg (1 / 2 * ·) (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_)
  congr 3
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **The multiples of the second argument in the first are invisible**, for every weight. -/
@[simp]
theorem weightedWedgeNormSq_add_smul_left (σ : ι → ι → ℝ) (x y : ι → 𝕜) (c : 𝕜) :
    weightedWedgeNormSq σ (x + c • y) y = weightedWedgeNormSq σ x y := by
  rw [← weightedWedgeNormSq_comm, weightedWedgeNormSq_add_smul_right, weightedWedgeNormSq_comm]

/-- `x ∧ (y - c x) = x ∧ y`, for every weight. -/
@[simp]
theorem weightedWedgeNormSq_sub_smul_right (σ : ι → ι → ℝ) (x y : ι → 𝕜) (c : 𝕜) :
    weightedWedgeNormSq σ x (y - c • x) = weightedWedgeNormSq σ x y := by
  rw [sub_eq_add_neg, ← neg_smul, weightedWedgeNormSq_add_smul_right]

/-- `(x - c y) ∧ y = x ∧ y`, for every weight. -/
@[simp]
theorem weightedWedgeNormSq_sub_smul_left (σ : ι → ι → ℝ) (x y : ι → 𝕜) (c : 𝕜) :
    weightedWedgeNormSq σ (x - c • y) y = weightedWedgeNormSq σ x y := by
  rw [sub_eq_add_neg, ← neg_smul, weightedWedgeNormSq_add_smul_left]

/-- `x ∧ x = 0`, for every weight. -/
@[simp]
theorem weightedWedgeNormSq_self (σ : ι → ι → ℝ) (x : ι → 𝕜) : weightedWedgeNormSq σ x x = 0 := by
  simp [weightedWedgeNormSq, mul_comm]

/-- `0 ∧ y = 0`, for every weight. -/
@[simp]
theorem weightedWedgeNormSq_zero_left (σ : ι → ι → ℝ) (y : ι → 𝕜) :
    weightedWedgeNormSq σ 0 y = 0 := by
  simp [weightedWedgeNormSq]

/-- `x ∧ 0 = 0`, for every weight. -/
@[simp]
theorem weightedWedgeNormSq_zero_right (σ : ι → ι → ℝ) (x : ι → 𝕜) :
    weightedWedgeNormSq σ x 0 = 0 := by
  simp [weightedWedgeNormSq]

/-- `‖(-x) ∧ y‖² = ‖x ∧ y‖²`, for every weight. -/
@[simp]
theorem weightedWedgeNormSq_neg_left (σ : ι → ι → ℝ) (x y : ι → 𝕜) :
    weightedWedgeNormSq σ (-x) y = weightedWedgeNormSq σ x y := by
  simpa using weightedWedgeNormSq_smul_left σ (-1 : 𝕜) x y

/-- `‖x ∧ (-y)‖² = ‖x ∧ y‖²`, for every weight. -/
@[simp]
theorem weightedWedgeNormSq_neg_right (σ : ι → ι → ℝ) (x y : ι → 𝕜) :
    weightedWedgeNormSq σ x (-y) = weightedWedgeNormSq σ x y := by
  simpa using weightedWedgeNormSq_smul_right σ (-1 : 𝕜) x y

/-- **The weighted Lagrange identity** in coordinates: for product weights `σ_{ij} = ρ_i ρ_j`,
`ρ` real,
`½ Σ_{i,j} ρ_i ρ_j ‖x_i y_j - x_j y_i‖² = (Σ_i ρ_i ‖x_i‖²)(Σ_i ρ_i ‖y_i‖²) - ‖Σ_i ρ_i x̄_i y_i‖²`
(upstream's `MomentumMinimal.lagrange_w` for `ℂ^4`); `weightedWedgeNormSq_mul_eq` is the form
with Mathlib's weighted inner product `RCLike.wInner`. -/
theorem weightedWedgeNormSq_mul_eq_sum (ρ : ι → ℝ) (x y : ι → 𝕜) :
    weightedWedgeNormSq (fun i j ↦ ρ i * ρ j) x y =
      (∑ i, ρ i * ‖x i‖ ^ 2) * (∑ i, ρ i * ‖y i‖ ^ 2) -
        ‖∑ i, (ρ i : 𝕜) * (conj (x i) * y i)‖ ^ 2 := by
  apply ofReal_injective (K := 𝕜)
  -- in `𝕜`, `‖z‖² = z̄ z`, and the double sum is the symmetrisation of `g`
  set g : ι → ι → 𝕜 := fun i j ↦ ρ i * ρ j *
    (conj (x i) * x i * (conj (y j) * y j) - x i * conj (y i) * (conj (x j) * y j))
  have h (i j : ι) :
      (ρ i : 𝕜) * ρ j * ((‖x i * y j - x j * y i‖ ^ 2 : ℝ) : 𝕜) = g i j + g j i := by
    rw [ofReal_pow, ← RCLike.conj_mul]
    simp only [g, map_sub, map_mul]
    ring
  have hg : ∑ i, ∑ j, g j i = ∑ i, ∑ j, g i j := sum_comm
  calc ((weightedWedgeNormSq (fun i j ↦ ρ i * ρ j) x y : ℝ) : 𝕜) = ∑ i, ∑ j, g i j := by
        simp only [weightedWedgeNormSq, ofReal_mul, ofReal_sum, h, sum_add_distrib, hg]
        push_cast
        ring
    _ = _ := by
        simp only [ofReal_sub, ofReal_pow, ← RCLike.conj_mul, sum_mul_sum, map_sum, map_mul,
          conj_ofReal, conj_conj, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
        simp only [g]
        ring

/-- The weighted inner product `⟪x, y⟫_ρ = Σ_i ρ_i x̄_i y_i` of `ι → 𝕜` (`RCLike.wInner`) in
coordinates. -/
theorem RCLike.wInner_eq_sum (ρ : ι → ℝ) (x y : ι → 𝕜) :
    ⟪x, y⟫_[𝕜, ρ] = ∑ i, (ρ i : 𝕜) * (conj (x i) * y i) := by
  simp only [wInner, real_smul_eq_coe_mul, inner_apply, mul_comm (conj _)]

/-- `Re ⟪x, x⟫_ρ = Σ_i ρ_i ‖x_i‖²`. -/
theorem RCLike.re_wInner_self (ρ : ι → ℝ) (x : ι → 𝕜) :
    re ⟪x, x⟫_[𝕜, ρ] = ∑ i, ρ i * ‖x i‖ ^ 2 := by
  rw [wInner_eq_sum, map_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.conj_mul, ← ofReal_pow, ← ofReal_mul, ofReal_re]

/-- **The weighted Lagrange identity**: for product weights `σ_{ij} = ρ_i ρ_j`, `ρ` real, the
weighted wedge norm is `Re ⟪x, x⟫_ρ Re ⟪y, y⟫_ρ - ‖⟪x, y⟫_ρ‖²` with Mathlib's weighted inner
product `⟪x, y⟫_ρ = Σ_i ρ_i x̄_i y_i` (`RCLike.wInner`). -/
theorem weightedWedgeNormSq_mul_eq (ρ : ι → ℝ) (x y : ι → 𝕜) :
    weightedWedgeNormSq (fun i j ↦ ρ i * ρ j) x y =
      re ⟪x, x⟫_[𝕜, ρ] * re ⟪y, y⟫_[𝕜, ρ] - ‖⟪x, y⟫_[𝕜, ρ]‖ ^ 2 := by
  rw [weightedWedgeNormSq_mul_eq_sum, RCLike.re_wInner_self, RCLike.re_wInner_self,
    RCLike.wInner_eq_sum]

/-! ### The wedge norm -/

/-- `y ∧ x = -(x ∧ y)`: the wedge norm is symmetric. -/
theorem wedgeNormSq_comm (x y : ι → 𝕜) : wedgeNormSq y x = wedgeNormSq x y := by
  simp only [← weightedWedgeNormSq_one, weightedWedgeNormSq_comm]

/-- `x ∧ x = 0`. -/
@[simp]
theorem wedgeNormSq_self (x : ι → 𝕜) : wedgeNormSq x x = 0 := by
  rw [← weightedWedgeNormSq_one, weightedWedgeNormSq_self]

/-- `0 ∧ y = 0`. -/
@[simp]
theorem wedgeNormSq_zero_left (y : ι → 𝕜) : wedgeNormSq 0 y = 0 := by
  rw [← weightedWedgeNormSq_one, weightedWedgeNormSq_zero_left]

/-- `x ∧ 0 = 0`. -/
@[simp]
theorem wedgeNormSq_zero_right (x : ι → 𝕜) : wedgeNormSq x 0 = 0 := by
  rw [← weightedWedgeNormSq_one, weightedWedgeNormSq_zero_right]

/-- **Homogeneity in the first argument**: `‖(c x) ∧ y‖² = ‖c‖² ‖x ∧ y‖²`. -/
theorem wedgeNormSq_smul_left (c : 𝕜) (x y : ι → 𝕜) :
    wedgeNormSq (c • x) y = ‖c‖ ^ 2 * wedgeNormSq x y := by
  simp only [← weightedWedgeNormSq_one, weightedWedgeNormSq_smul_left]

/-- **Homogeneity in the second argument**: `‖x ∧ (c y)‖² = ‖c‖² ‖x ∧ y‖²`. -/
theorem wedgeNormSq_smul_right (c : 𝕜) (x y : ι → 𝕜) :
    wedgeNormSq x (c • y) = ‖c‖ ^ 2 * wedgeNormSq x y := by
  rw [← wedgeNormSq_comm, wedgeNormSq_smul_left, wedgeNormSq_comm]

/-- `‖(-x) ∧ y‖² = ‖x ∧ y‖²`. -/
@[simp]
theorem wedgeNormSq_neg_left (x y : ι → 𝕜) : wedgeNormSq (-x) y = wedgeNormSq x y := by
  simp only [← weightedWedgeNormSq_one, weightedWedgeNormSq_neg_left]

/-- `‖x ∧ (-y)‖² = ‖x ∧ y‖²`. -/
@[simp]
theorem wedgeNormSq_neg_right (x y : ι → 𝕜) : wedgeNormSq x (-y) = wedgeNormSq x y := by
  simp only [← weightedWedgeNormSq_one, weightedWedgeNormSq_neg_right]

/-- **The wedge norm does not see the multiples of the first argument in the second**:
`x ∧ (y + c x) = x ∧ y`. -/
@[simp]
theorem wedgeNormSq_add_smul_right (x y : ι → 𝕜) (c : 𝕜) :
    wedgeNormSq x (y + c • x) = wedgeNormSq x y := by
  simp only [← weightedWedgeNormSq_one, weightedWedgeNormSq_add_smul_right]

/-- **The wedge norm does not see the multiples of the second argument in the first**:
`(x + c y) ∧ y = x ∧ y`. -/
@[simp]
theorem wedgeNormSq_add_smul_left (x y : ι → 𝕜) (c : 𝕜) :
    wedgeNormSq (x + c • y) y = wedgeNormSq x y := by
  rw [← wedgeNormSq_comm, wedgeNormSq_add_smul_right, wedgeNormSq_comm]

/-- `x ∧ (y - c x) = x ∧ y`. -/
@[simp]
theorem wedgeNormSq_sub_smul_right (x y : ι → 𝕜) (c : 𝕜) :
    wedgeNormSq x (y - c • x) = wedgeNormSq x y := by
  simp only [← weightedWedgeNormSq_one, weightedWedgeNormSq_sub_smul_right]

/-- `(x - c y) ∧ y = x ∧ y`. -/
@[simp]
theorem wedgeNormSq_sub_smul_left (x y : ι → 𝕜) (c : 𝕜) :
    wedgeNormSq (x - c • y) y = wedgeNormSq x y := by
  simp only [← weightedWedgeNormSq_one, weightedWedgeNormSq_sub_smul_left]

/-- **Lagrange's identity**: `‖x ∧ y‖² = ‖x‖² ‖y‖² - |⟨x, y⟩|²`, in coordinates,
`½ Σ_{i,j} ‖x_i y_j - x_j y_i‖² = (Σ_i ‖x_i‖²)(Σ_i ‖y_i‖²) - ‖x^* y‖²`. -/
theorem wedgeNormSq_eq (x y : ι → 𝕜) :
    wedgeNormSq x y = (∑ i, ‖x i‖ ^ 2) * (∑ i, ‖y i‖ ^ 2) - ‖star x ⬝ᵥ y‖ ^ 2 := by
  have h := weightedWedgeNormSq_mul_eq_sum (𝕜 := 𝕜) 1 x y
  have h1 : (fun i j : ι ↦ (1 : ι → ℝ) i * (1 : ι → ℝ) j) = 1 := by
    ext
    simp
  rw [h1, weightedWedgeNormSq_one] at h
  simpa only [Pi.one_apply, one_mul, ofReal_one, dotProduct, Pi.star_apply, RCLike.star_def]
    using h

/-- **Lagrange's identity** on `EuclideanSpace 𝕜 ι`: `‖x ∧ y‖² = ‖x‖² ‖y‖² - ‖⟪x, y⟫‖²`. -/
theorem wedgeNormSq_eq_norm_sq_mul_norm_sq_sub (x y : EuclideanSpace 𝕜 ι) :
    wedgeNormSq x.ofLp y.ofLp = ‖x‖ ^ 2 * ‖y‖ ^ 2 - ‖inner 𝕜 x y‖ ^ 2 := by
  rw [wedgeNormSq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- **The wedge norm is the Gram determinant**: `‖x ∧ y‖² = det G(x, y)`, with the Gram matrix
`G(x, y) = (⟪v_i, v_j⟫)_{i,j}` of `v = (x, y)` (`Matrix.gram`). -/
theorem wedgeNormSq_eq_det_gram (x y : EuclideanSpace 𝕜 ι) :
    (wedgeNormSq x.ofLp y.ofLp : 𝕜) = (Matrix.gram 𝕜 ![x, y]).det := by
  rw [wedgeNormSq_eq_norm_sq_mul_norm_sq_sub, Matrix.det_fin_two]
  simp only [Matrix.gram_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    inner_self_eq_norm_sq_to_K, ← inner_conj_symm x y, RCLike.conj_mul, RCLike.norm_conj]
  push_cast
  ring

/-- `‖x ∧ y‖² ≤ ‖x‖² ‖y‖²`. -/
theorem wedgeNormSq_le (x y : ι → 𝕜) :
    wedgeNormSq x y ≤ (∑ i, ‖x i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2 := by
  rw [wedgeNormSq_eq]
  exact sub_le_self _ (sq_nonneg _)

/-- **For orthogonal vectors**, `‖x ∧ y‖² = ‖x‖² ‖y‖²`. -/
theorem wedgeNormSq_eq_of_inner_eq_zero {x y : ι → 𝕜} (h : star x ⬝ᵥ y = 0) :
    wedgeNormSq x y = (∑ i, ‖x i‖ ^ 2) * ∑ i, ‖y i‖ ^ 2 := by
  rw [wedgeNormSq_eq, h, norm_zero, sq, mul_zero, sub_zero]

/-- **`x ∧ y = 0` iff all the minors vanish**: `x_i y_j = x_j y_i` for all `i, j`. -/
theorem wedgeNormSq_eq_zero_iff {x y : ι → 𝕜} :
    wedgeNormSq x y = 0 ↔ ∀ i j, x i * y j = x j * y i := by
  have h (i : ι) : 0 ≤ ∑ j, ‖x i * y j - x j * y i‖ ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  simp [wedgeNormSq, sum_eq_zero_iff_of_nonneg, h, sub_eq_zero]

/-- **`x ∧ y = 0` iff `x` and `y` are linearly dependent.** -/
theorem wedgeNormSq_eq_zero_iff_not_linearIndependent {x y : ι → 𝕜} :
    wedgeNormSq x y = 0 ↔ ¬LinearIndependent 𝕜 ![x, y] := by
  rw [wedgeNormSq_eq_zero_iff, LinearIndependent.pair_iff]
  push Not
  constructor
  · intro h
    by_cases hx : x = 0
    · exact ⟨1, 0, by simp [hx], fun h ↦ absurd h one_ne_zero⟩
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
      refine ⟨y i, -x i, funext fun j ↦ ?_, fun _ ↦ neg_ne_zero.2 hi⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      linear_combination -h i j
  · rintro ⟨s, t, hst, hne⟩ i j
    have hk (k : ι) : s * x k + t * y k = 0 := by simpa using congrFun hst k
    have hs : s * (x i * y j - x j * y i) = 0 := by linear_combination y j * hk i - y i * hk j
    have ht : t * (x i * y j - x j * y i) = 0 := by linear_combination x i * hk j - x j * hk i
    rw [← sub_eq_zero]
    by_cases h0 : s = 0
    · exact (mul_eq_zero.1 ht).resolve_left (hne h0)
    · exact (mul_eq_zero.1 hs).resolve_left h0

/-- **In `ℝ³`, the wedge is the cross product**: `‖x ∧ y‖² = (x × y) ⬝ (x × y)`. -/
theorem wedgeNormSq_eq_cross_dotProduct_cross (x y : Fin 3 → ℝ) :
    wedgeNormSq x y = crossProduct x y ⬝ᵥ crossProduct x y := by
  rw [wedgeNormSq_eq]
  simp [Fin.sum_univ_three, crossProduct, dotProduct, Real.norm_eq_abs, sq_abs]
  ring

end

namespace Mathlib.Meta.Positivity

open Lean Meta Qq

/-- The `positivity` extension for `wedgeNormSq x y`: it is nonnegative. -/
@[positivity wedgeNormSq _ _]
meta def evalWedgeNormSq : PositivityExt where eval {u α} _zα pα? e :=
  match pα? with | none => pure .none | some _ => do
  match u, α, e with
  | 0, ~q(ℝ), ~q(@wedgeNormSq $ι $𝕜 $instι $inst𝕜 $x $y) =>
    assertInstancesCommute
    pure (.nonnegative q(wedgeNormSq_nonneg $x $y))
  | _, _, _ => throwError "not wedgeNormSq"

end Mathlib.Meta.Positivity
