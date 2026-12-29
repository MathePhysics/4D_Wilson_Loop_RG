module

public import CoreLean.ConcretePairing
public import CoreLean.WilsonLoop.GaugeGroup.LieL2

/-!
# The pairing of the `𝔤`-valued `1`-forms at a spacing

Upstream's pairing of the `1`-forms at the spacing `a` is `⟨A, A'⟩ = Σ_{μ,x} a⁴ tr A_μ(x) A'_μ(x)`
(`pair1`, `ConcretePairing.pairForm1`, Core `eq:pairing`).  On the `ℓ²` space of the `𝔤`-valued
`1`-forms (`LieSpace.L2`) its real part is `a⁴` times the `ℓ²` scalar product, so that a gradient
for the `ℓ²` scalar product is `a⁴` times the gradient for the pairing.

## Main statements

* `CoreLean.pair1_eq_pow_mul_pair1_one`: `⟨A, A'⟩_a = a⁴ ⟨A, A'⟩_1`.
* `CoreLean.ConcretePairing.pairForm1_eq_wpair_uncurry`: the pairing of the `1`-forms is the
  weighted pairing of the uncurried forms.
* `CoreLean.GaugeGroup.LieSpace.inner_eq_re_pair1_one`: `⟪f, f'⟫ = Re ⟨val f, val f'⟩_1`.
* `CoreLean.GaugeGroup.LieSpace.re_pairForm1_valForm1L2`: `Re ⟨val f, val f'⟩_a = a⁴ ⟪f, f'⟫`
  for a real spacing `a`.
* `CoreLean.GaugeGroup.LieSpace.re_ntr_val_mul`: `Re tr X A = ⟪X, proj A⟫` for `X ∈ 𝔤`.
* `CoreLean.GaugeGroup.LieSpace.re_wpair_valL2`:
  `Re Σ_i w_i tr f(i) A(i) = Σ_i w_i ⟪f(i), proj A(i)⟫` for the weighted pairing with real weights
  and an arbitrary second argument.
* `CoreLean.GaugeGroup.LieSpace.re_wpair_const_valL2_proj`: `Re Σ_i w tr f(i) A(i) = w ⟪f, proj A⟫`
  for a constant real weight, and `CoreLean.GaugeGroup.LieSpace.re_wpair_const_valL2`:
  `Re Σ_i w tr f(i) g(i) = w ⟪f, g⟫` for `𝔤`-valued functions.
* `CoreLean.GaugeGroup.LieSpace.compressL2_restrictScalars_eq_smul_adjoint`: the real compression
  of the transpose of `T` for the pairings with constant weights `a`, `b` is `b / a` times the
  adjoint of that of `T`.

## References

* Core `eq:pairing`.
-/

@[expose] public section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The pairing at the spacing `a` is `a⁴` times the pairing at the spacing `1`.** -/
theorem pair1_eq_pow_mul_pair1_one {n : ℕ} [NeZero n] (a : ℂ) (A A' : Form1 N n) :
    pair1 a A A' = a ^ 4 * pair1 1 A A' := by
  simp only [pair1, pair0, one_pow, one_mul, Finset.mul_sum]

/-- **The pairing of the `1`-forms is the weighted pairing of the uncurried forms**, with the
constant weight `a⁴` on the bonds `(μ, x)`. -/
theorem ConcretePairing.pairForm1_eq_wpair_uncurry {n : ℕ} [NeZero n] (a : ℂ) (A A' : Form1 N n) :
    pairForm1 a A A' =
      wpair (fun _ : Fin 4 × Site n ↦ a ^ 4) (Function.uncurry A) (Function.uncurry A') := by
  rw [pairForm1_apply', wpair_apply, Fintype.sum_prod_type]
  rfl

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

/-- **The `ℓ²` scalar product of `𝔤`-valued `1`-forms is upstream's pairing at the spacing `1`**:
`⟪f, f'⟫ = Re ⟨val f, val f'⟩_1` (`inner_projForm1L2`). -/
theorem inner_eq_re_pair1_one (f f' : L2 hG (Fin 4 × Site n)) :
    inner ℝ f f' = (pair1 1 (valForm1L2 hG n f) (valForm1L2 hG n f')).re := by
  rw [← inner_projForm1L2, projForm1L2_valForm1L2]

/-- **The pairing of `𝔤`-valued `1`-forms at a real spacing `a` is `a⁴` times their `ℓ²` scalar
product**: `Re ⟨val f, val f'⟩_a = a⁴ ⟪f, f'⟫` for the pairing `ConcretePairing.pairForm1`. -/
theorem re_pairForm1_valForm1L2 (a : ℝ) (f f' : L2 hG (Fin 4 × Site n)) :
    (ConcretePairing.pairForm1 (a : ℂ) (valForm1L2 hG n f) (valForm1L2 hG n f')).re =
      a ^ 4 * inner ℝ f f' := by
  rw [ConcretePairing.pairForm1_apply, pair1_eq_pow_mul_pair1_one, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, inner_eq_re_pair1_one]

open scoped RealInnerProductSpace

/-- **The real part of `tr X A` for `X ∈ 𝔤` is the scalar product of `X` with the projection of
`A`**, the elements of `𝔤` being Hermitian (`inner_proj`). -/
theorem re_ntr_val_mul (X : LieSpace hG) (A : Mat) : (ntr (val X * A)).re = ⟪X, proj hG A⟫ := by
  rw [inner_proj, traceForm_apply, (val_mem X).1]

/-- **The real part of a weighted pairing with a `𝔤`-valued function**:
`Re Σ_i w_i tr f(i) A(i) = Σ_i w_i ⟨f(i), proj A(i)⟩` for real weights `w`. -/
theorem re_wpair_valL2 {ι : Type*} [Fintype ι] (w : ι → ℝ) (f : LieSpace.L2 hG ι) (A : ι → Mat) :
    (ConcretePairing.wpair (fun i ↦ (w i : ℂ)) (valL2 hG ι f) A).re =
      ∑ i, w i * ⟪f.ofLp i, proj hG (A i)⟫ := by
  simp only [ConcretePairing.wpair_apply, Complex.re_sum, Complex.re_ofReal_mul, valL2_apply,
    re_ntr_val_mul]

/-- **The real part of the pairing with a constant real weight `w` and a `𝔤`-valued function**:
`Re Σ_i w tr f(i) A(i) = w ⟪f, proj A⟫` for an arbitrary matrix-valued `A` (Core `eq:pairing`,
`re_wpair_valL2`). -/
theorem re_wpair_const_valL2_proj {ι : Type*} [Fintype ι] (w : ℝ) (f : L2 hG ι) (A : ι → Mat) :
    (ConcretePairing.wpair (fun _ ↦ (w : ℂ)) (valL2 hG ι f) A).re =
      w * inner ℝ f (projL2 hG ι A) := by
  rw [re_wpair_valL2 hG (fun _ ↦ w), PiLp.inner_apply, Finset.mul_sum]
  rfl

/-- **The weighted trace pairing of `𝔤`-valued functions with a constant real weight `w` is `w`
times their `ℓ²` scalar product**: `Re Σ_i w tr(f(i) g(i)) = w ⟪f, g⟫` (the values are
Hermitian). -/
theorem re_wpair_const_valL2 {ι : Type*} [Fintype ι] (w : ℝ) (f g : L2 hG ι) :
    (ConcretePairing.wpair (fun _ ↦ (w : ℂ)) (valL2 hG ι f) (valL2 hG ι g)).re =
      w * inner ℝ f g := by
  rw [re_wpair_const_valL2_proj, projL2_valL2]

/-- **The compressions of transposes for constant weights**: if `T'` is the transpose of `T` for
the weighted trace pairings `Σ_i a tr` and `Σ_k b tr` with constant real weights, `a ≠ 0`, then the
real compression of `T'` is `b / a` times the adjoint of that of `T`
(`re_wpair_const_valL2_proj`). -/
theorem compressL2_restrictScalars_eq_smul_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : (ι → Mat) →ₗ[ℂ] (κ → Mat)}
    {T' : (κ → Mat) →ₗ[ℂ] (ι → Mat)}
    {a b : ℝ} (ha : a ≠ 0)
    (h : ∀ g f, ConcretePairing.wpair (fun _ ↦ (a : ℂ)) (T' g) f =
      ConcretePairing.wpair (fun _ ↦ (b : ℂ)) g (T f)) :
    compressL2 hG (T'.restrictScalars ℝ) =
      (b / a) • (compressL2 hG (T.restrictScalars ℝ)).adjoint := by
  rw [← star_trivial (b / a), ← starRingEnd_apply, ← map_smulₛₗ LinearMap.adjoint,
    LinearMap.eq_adjoint_iff]
  intro g f
  have key := congrArg Complex.re (h (valL2 hG κ g) (valL2 hG ι f))
  rw [ConcretePairing.wpair_symm, re_wpair_const_valL2_proj, re_wpair_const_valL2_proj,
    real_inner_comm _ f] at key
  rw [LinearMap.smul_apply, real_inner_smul_right, div_mul_eq_mul_div, eq_div_iff ha, mul_comm]
  exact key

end GaugeGroup.LieSpace

end CoreLean
