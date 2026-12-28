module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Lagrange
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Matrix.Annihilates

/-!
# The curl matrix of a vector and the factorisation of the forms transverse to it

For a vector `v : n → R`, the *curl matrix* `d̂ = curlMatrix v` maps a vector `X` to the
antisymmetric array `(d̂ X)_{μν} = v_μ X_ν - v_ν X_μ`, indexed by all pairs `(μ, ν)`: the wedge
`v ∧ X` in coordinates.  With `v` the symbol of the gradient at a momentum it is the symbol of the
lattice curl of `1`-forms (Supplement `S-prop:bare-polarisation`), and half the squared norm of
`d̂ X` is the wedge norm `‖v ∧ X‖²` (`wedgeNormSq_eq_sum_curlMatrix_mulVec`).  Its Gram matrix is
`d̂ᴴ d̂ = 2 (|v|² - v vᴴ)` (`conjTranspose_curlMatrix_mul_curlMatrix`), `2 |v|²` times the
projection onto `v^⊥`: the matrix form of Lagrange's identity `wedgeNormSq_eq`.

A matrix `r` which annihilates `v` on both sides is therefore a form of the curl:
`r = ½ d̂ᴴ Ψ d̂` with `Ψ = (2 |v|⁴)⁻¹ d̂ r d̂ᴴ` on the range of `d̂`, and any multiple `a` of the
identity on its orthogonal complement (`curlFactor`,
`Matrix.Annihilates.half_smul_conjTranspose_curlMatrix_mul_curlFactor_mul_curlMatrix`).  This is
the step `Ψ_0 = d̂^* Ψ̃_0 d̂` of the proof of Supplement `S-prop:bare-polarisation` (Step 4); the
factor `½` is that of the indexing by all pairs, `Σ_{μ<ν} = ½ Σ_{μν}` on antisymmetric arrays.

## Main definitions

* `Matrix.curlMatrix v`: `(d̂ X)_{μν} = v_μ X_ν - v_ν X_μ`.
* `Matrix.curlFactor r a v`: `(2 |v|⁴)⁻¹ d̂ r d̂ᴴ + a (1 - (2 |v|²)⁻¹ d̂ d̂ᴴ)`.

## Main statements

* `Matrix.conjTranspose_curlMatrix_mul_curlMatrix`: `d̂ᴴ d̂ = 2 (|v|² - v vᴴ)`.
* `Matrix.wedgeNormSq_eq_sum_curlMatrix_mulVec`: `‖x ∧ y‖² = ½ Σ_{μν} ‖(d̂_x y)_{μν}‖²`.
* `Matrix.Annihilates.half_smul_conjTranspose_curlMatrix_mul_curlFactor_mul_curlMatrix`: if `r`
  annihilates `v` on both sides and `vᴴ v ≠ 0`, then `½ d̂ᴴ (curlFactor r a v) d̂ = r`.
-/

@[expose] public section

namespace Matrix

variable {n R : Type*}

section Def

variable [DecidableEq n] [Zero R] [Sub R]

/-- **The curl matrix of `v`**: the matrix `d̂` with `(d̂ X)_{μν} = v_μ X_ν - v_ν X_μ`, indexed by
all pairs `(μ, ν)` (`curlMatrix_mulVec`); its row `(μ, ν)` is `v_μ e_ν - v_ν e_μ`. -/
def curlMatrix (v : n → R) : Matrix (n × n) n R :=
  of fun x ↦ Pi.single x.2 (v x.1) - Pi.single x.1 (v x.2)

/-- The row `(μ, ν)` of the curl matrix is `v_μ e_ν - v_ν e_μ`. -/
theorem curlMatrix_apply (v : n → R) (x : n × n) :
    curlMatrix v x = Pi.single x.2 (v x.1) - Pi.single x.1 (v x.2) :=
  rfl

end Def

/-- `(d̂ X)_{μν} = v_μ X_ν - v_ν X_μ`. -/
@[simp]
theorem curlMatrix_mulVec [Fintype n] [DecidableEq n] [NonUnitalNonAssocRing R] (v X : n → R)
    (x : n × n) : (curlMatrix v *ᵥ X) x = v x.1 * X x.2 - v x.2 * X x.1 := by
  rw [mulVec, curlMatrix_apply, sub_dotProduct, single_dotProduct, single_dotProduct]

/-- **The curl matrix annihilates its vector**: `d̂ v = 0`, as `v_μ v_ν - v_ν v_μ = 0`. -/
@[simp]
theorem curlMatrix_mulVec_self [Fintype n] [DecidableEq n] [CommRing R] (v : n → R) :
    curlMatrix v *ᵥ v = 0 := by
  ext x
  rw [curlMatrix_mulVec, mul_comm, sub_self, Pi.zero_apply]

/-- **The Gram matrix of the curl matrix**: `d̂ᴴ d̂ = 2 (|v|² - v vᴴ)`, with `|v|² = vᴴ v`; the
matrix form of Lagrange's identity `wedgeNormSq_eq`. -/
theorem conjTranspose_curlMatrix_mul_curlMatrix [Fintype n] [DecidableEq n] [CommRing R]
    [StarRing R] (v : n → R) :
    (curlMatrix v)ᴴ * curlMatrix v =
      (2 * (star v ⬝ᵥ v)) • (1 : Matrix n n R) - (2 : R) • vecMulVec v (star v) := by
  ext α β
  simp only [Matrix.mul_apply, conjTranspose_apply, curlMatrix_apply, Fintype.sum_prod_type,
    Pi.sub_apply, Pi.single_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib,
    apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    vecMulVec_apply, dotProduct, Pi.star_apply, smul_eq_mul]
  rw [Finset.sum_comm (γ := n)]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_sub_distrib]
  by_cases h : α = β
  · subst h
    simp only [ite_true, mul_one]
    ring
  · simp only [h, ite_false, zero_sub, Finset.sum_const_zero]
    ring

/-- **The entries of the Gram matrix of the curl matrix**:
`(d̂ᴴ d̂)_{ab} = δ_{ab} Σ_μ 2 v̄_μ v_μ - 2 v_a v̄_b` (`conjTranspose_curlMatrix_mul_curlMatrix`). -/
theorem conjTranspose_curlMatrix_mul_curlMatrix_apply [Fintype n] [DecidableEq n] [CommRing R]
    [StarRing R] (v : n → R) (a b : n) :
    ((curlMatrix v)ᴴ * curlMatrix v) a b =
      (if a = b then ∑ μ, 2 * (star (v μ) * v μ) else 0) - 2 * (v a * star (v b)) := by
  rw [conjTranspose_curlMatrix_mul_curlMatrix]
  simp [Matrix.one_apply, vecMulVec_apply, dotProduct, Finset.mul_sum]

/-- **The wedge norm is half the squared norm of the curl**:
`‖x ∧ y‖² = ½ Σ_{μν} ‖(d̂_x y)_{μν}‖²` for the curl matrix `d̂_x` of `x` (`wedgeNormSq`). -/
theorem wedgeNormSq_eq_sum_curlMatrix_mulVec {𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
    (x y : n → 𝕜) :
    wedgeNormSq x y = 1 / 2 * ∑ μν : n × n, ‖(curlMatrix x *ᵥ y) μν‖ ^ 2 := by
  simp only [wedgeNormSq, curlMatrix_mulVec, Fintype.sum_prod_type]

variable [Fintype n] [DecidableEq n] [Field R] [StarRing R]

/-- **The factor of a form of the curl** (Supplement `S-prop:bare-polarisation`, Step 4:
`Ψ_0 = d̂^* Ψ̃_0 d̂` with `Ψ̃_0` acting on the range of `d̂`):
`Ψ = (2 |v|⁴)⁻¹ d̂ r d̂ᴴ + a (1 - (2 |v|²)⁻¹ d̂ d̂ᴴ)`, which is `(2 |v|⁴)⁻¹ d̂ r d̂ᴴ` on the range
of `d̂` and `a` on its orthogonal complement, `(2 |v|²)⁻¹ d̂ d̂ᴴ` being the projection onto the
range.  If `r` annihilates `v` on both sides, then `r = ½ d̂ᴴ Ψ d̂`
(`Annihilates.half_smul_conjTranspose_curlMatrix_mul_curlFactor_mul_curlMatrix`). -/
def curlFactor (r : Matrix n n R) (a : R) (v : n → R) : Matrix (n × n) (n × n) R :=
  (2 * (star v ⬝ᵥ v) ^ 2)⁻¹ • (curlMatrix v * r * (curlMatrix v)ᴴ) +
    a • (1 - (2 * (star v ⬝ᵥ v))⁻¹ • (curlMatrix v * (curlMatrix v)ᴴ))

/-- **A matrix which annihilates `v` is a form of the curl**: if `r v = 0`, `vᴴ r = 0` and
`|v|² = vᴴ v ≠ 0`, then `½ d̂ᴴ Ψ d̂ = r` for the factor `Ψ = curlFactor r a v`, whatever the
multiple `a` of the identity on the complement of the range of `d̂`. -/
theorem Annihilates.half_smul_conjTranspose_curlMatrix_mul_curlFactor_mul_curlMatrix
    {r : Matrix n n R} {v : n → R} [NeZero (2 : R)] (hr : r.Annihilates v)
    (hv : star v ⬝ᵥ v ≠ 0) (a : R) :
    (2⁻¹ : R) • ((curlMatrix v)ᴴ * curlFactor r a v * curlMatrix v) = r := by
  set s := star v ⬝ᵥ v
  set M := (curlMatrix v)ᴴ * curlMatrix v with hM_def
  have hM : M = (2 * s) • (1 : Matrix n n R) - (2 : R) • vecMulVec v (star v) :=
    conjTranspose_curlMatrix_mul_curlMatrix v
  have hMr : M * r = (2 * s) • r := by
    rw [hM, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, vecMulVec_mul,
      hr.star_vecMul_eq_zero]
    simp
  have hrM : r * M = (2 * s) • r := by
    rw [hM, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, mul_vecMulVec,
      hr.mulVec_eq_zero]
    simp
  have hMv : M *ᵥ v = 0 := by
    rw [hM, sub_mulVec, smul_mulVec, smul_mulVec, one_mulVec, vecMulVec_mulVec,
      op_smul_eq_smul, smul_smul]
    exact sub_self _
  have hMM : M * M = (2 * s) • M := by
    conv_lhs => arg 2; rw [hM]
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, mul_vecMulVec, hMv]
    simp
  have hexp : (curlMatrix v)ᴴ * curlFactor r a v * curlMatrix v =
      (2 * s ^ 2)⁻¹ • (M * r * M) + a • (M - (2 * s)⁻¹ • (M * M)) := by
    simp only [curlFactor, hM_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rfl
  have h2s : (2 * s : R) ≠ 0 := mul_ne_zero two_ne_zero hv
  rw [hexp, hMr, Matrix.smul_mul, hrM, hMM, smul_smul (2 * s)⁻¹, inv_mul_cancel₀ h2s, one_smul,
    sub_self, smul_zero, add_zero, smul_smul, smul_smul, smul_smul]
  convert one_smul R r using 2
  field_simp

/-- **The factor of a form of the curl minus a multiple of the identity**: for every `r` and `a`
and `|v|² = vᴴ v ≠ 0`, `curlFactor r a v - a = (2 |v|⁴)⁻¹ d̂ (r - a · ½ d̂ᴴ d̂) d̂ᴴ`.  So the factor
differs from `a` by the curl of the difference of `r` from `a` times the Gram form `½ d̂ᴴ d̂`
(Supplement `S-prop:bare-polarisation`, Step 5: `d̂^* R_0 d̂ = Ψ_0 - c ln(1/|ξ|²) d̂^* d̂`). -/
theorem curlFactor_sub_smul_one [NeZero (2 : R)] (r : Matrix n n R) (a : R) {v : n → R}
    (hv : star v ⬝ᵥ v ≠ 0) :
    curlFactor r a v - a • 1 = (2 * (star v ⬝ᵥ v) ^ 2)⁻¹ •
      (curlMatrix v * (r - a • ((2⁻¹ : R) • ((curlMatrix v)ᴴ * curlMatrix v))) *
        (curlMatrix v)ᴴ) := by
  set d := curlMatrix v
  -- `d̂ (d̂ᴴ d̂) d̂ᴴ = 2 |v|² d̂ d̂ᴴ`, since `d̂ v = 0`
  have hd : d * (dᴴ * d) * dᴴ = (2 * (star v ⬝ᵥ v)) • (d * dᴴ) := by
    rw [conjTranspose_curlMatrix_mul_curlMatrix, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, mul_vecMulVec, curlMatrix_mulVec_self]
    simp
  have h2 : (2 : R) ≠ 0 := two_ne_zero
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, hd, curlFactor]
  match_scalars <;> field_simp
  ring

end Matrix
