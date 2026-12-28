module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Basic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.SingularValues

/-!
# Diagonal operators on `ℓ^p`

A bounded sequence `c ∈ ℓ^∞(ι, 𝕜)` acts on `ℓ^p(ι, 𝕜)` by pointwise multiplication,
`(diag c f) i = c i * f i`.  This is a bounded operator of norm at most `‖c‖`, and it multiplies
each coordinate vector `e_i = lp.single p i 1` by `c i`: it is the operator which is diagonal in
the standard basis, with the eigenvalues `c i`.

## Main definitions

* `lp.diagonal p c : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) p`.

## Main statements

* `Memℓp.infty_mul_of_memℓp`: the product of an `ℓ^∞` and an `ℓ^p` sequence is in `ℓ^p`, the
  companion of `Memℓp.infty_mul`.
* `lp.diagonal_apply`, `lp.diagonal_single`, `lp.norm_diagonal`: `‖diag c‖ = ‖c‖`.
* `lp.diagonal_one`, `lp.diagonal_mul`: `c ↦ diag c` is multiplicative.
* `lp.adjoint_diagonal`: on `ℓ²`, the adjoint of `diag c` is `diag c̄`.
* `lp.isTraceClass_diagonal` (`sorry`): a diagonal operator with summable entries is trace class.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

/-- **The product of an `ℓ^∞` sequence and an `ℓ^p` sequence is in `ℓ^p`**: the companion of
`Memℓp.infty_mul`, for which both are bounded. -/
theorem Memℓp.infty_mul_of_memℓp {ι : Type*} {B : ι → Type*} [∀ i, NonUnitalNormedRing (B i)]
    {p : ℝ≥0∞} {c f : ∀ i, B i} (hc : Memℓp c ∞) (hf : Memℓp f p) : Memℓp (c * f) p := by
  obtain ⟨C, hC⟩ := hc.bddAbove
  refine (hf.norm.const_mul C).mono fun i ↦ ?_
  calc ‖(c * f) i‖ ≤ ‖c i‖ * ‖f i‖ := norm_mul_le _ _
    _ ≤ C * ‖f i‖ := mul_le_mul_of_nonneg_right (hC ⟨i, rfl⟩) (norm_nonneg _)

namespace lp

variable {ι 𝕜 : Type*} [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **The diagonal operator** of a bounded sequence `c` on `ℓ^p`: `(diag c f) i = c i * f i`. -/
def diagonal (c : lp (fun _ : ι ↦ 𝕜) ∞) : lp (fun _ : ι ↦ 𝕜) p →L[𝕜] lp (fun _ : ι ↦ 𝕜) p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun i ↦ c i * f i, c.2.infty_mul_of_memℓp f.2⟩
      map_add' := fun f g ↦ by ext i; exact mul_add _ _ _
      map_smul' := fun a f ↦ by ext i; simp [mul_left_comm] }
    ‖c‖ fun f ↦ by
      have hp : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
      have h := lp.norm_mono hp (x := (⟨fun i ↦ c i * f i, c.2.infty_mul_of_memℓp f.2⟩ :
        lp (fun _ : ι ↦ 𝕜) p)) (y := ((‖c‖ : ℝ) : 𝕜) • f) fun i ↦ by
          simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, norm_mul, RCLike.norm_ofReal,
            abs_norm]
          exact mul_le_mul_of_nonneg_right (lp.norm_apply_le_norm ENNReal.top_ne_zero c i)
            (norm_nonneg _)
      rwa [lp.norm_const_smul hp, RCLike.norm_ofReal, abs_norm] at h

variable {p}

@[simp]
theorem diagonal_apply (c : lp (fun _ : ι ↦ 𝕜) ∞) (f : lp (fun _ : ι ↦ 𝕜) p) (i : ι) :
    diagonal p c f i = c i * f i :=
  rfl

/-- The norm of a diagonal operator is at most the supremum of its entries. -/
theorem norm_diagonal_le (c : lp (fun _ : ι ↦ 𝕜) ∞) : ‖diagonal p c‖ ≤ ‖c‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg c) _

/-- A diagonal operator multiplies the coordinate vector `e_i` by `c i`. -/
theorem diagonal_single [DecidableEq ι] (c : lp (fun _ : ι ↦ 𝕜) ∞) (i : ι) (a : 𝕜) :
    diagonal p c (lp.single p i a) = lp.single p i (c i * a) := by
  ext j
  by_cases h : j = i
  · subst h
    simp
  · simp [lp.single_apply, h]

/-- The diagonal operator of `1` is the identity. -/
@[simp]
theorem diagonal_one : diagonal p (1 : lp (fun _ : ι ↦ 𝕜) ∞) = ContinuousLinearMap.id 𝕜 _ := by
  ext f i
  simp

/-- The diagonal operator of a product is the composite: `c ↦ diag c` is multiplicative. -/
theorem diagonal_mul (c c' : lp (fun _ : ι ↦ 𝕜) ∞) :
    diagonal p (c * c') = diagonal p c ∘L diagonal p c' := by
  ext f i
  simp [mul_assoc]

/-- **The norm of a diagonal operator is the supremum of its entries.** -/
theorem norm_diagonal (c : lp (fun _ : ι ↦ 𝕜) ∞) : ‖diagonal p c‖ = ‖c‖ := by
  classical
  have hp : (0 : ℝ≥0∞) < p := zero_lt_one.trans_le Fact.out
  refine le_antisymm (norm_diagonal_le c) (lp.norm_le_of_forall_le (norm_nonneg _) fun i ↦ ?_)
  simpa [diagonal_single, lp.norm_single hp] using (diagonal p c).le_opNorm (lp.single p i 1)

open scoped InnerProductSpace in
/-- **On `ℓ²`, the adjoint of a diagonal operator is the diagonal operator of the conjugate
entries.** -/
theorem adjoint_diagonal (c : lp (fun _ : ι ↦ 𝕜) ∞) :
    (diagonal 2 c).adjoint = diagonal 2 (star c) := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  simp only [lp.inner_eq_tsum, diagonal_apply, lp.star_apply, RCLike.inner_apply, map_mul,
    RCLike.star_def, RCLike.conj_conj]
  congr 1
  ext i
  ring

/-- **A diagonal operator with summable entries is trace class**: its singular values are the
decreasing rearrangement of `|c_i|`.  Indeed `s_k(diag c) ≤ sup_{i ∉ S} |c_i|` for every set `S` of
`k` indices (the diagonal operator of `c` restricted to `S` has rank at most `k`), and taking for
`S` the indices of the `k` largest `|c_i|` bounds `∑_k s_k` by `∑_i |c_i|`.  Functional analysis. -/
theorem isTraceClass_diagonal (c : lp (fun _ : ι ↦ 𝕜) ∞) (hc : Summable fun i ↦ ‖c i‖) :
    (diagonal p c).IsTraceClass := by
  sorry

end lp
