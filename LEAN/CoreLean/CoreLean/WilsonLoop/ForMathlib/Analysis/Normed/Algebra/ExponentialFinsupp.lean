module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.Analysis.Normed.Group.Indicator
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Nat.Choose.Multinomial

/-!
# The exponential of a series as a sum over multiplicities

For an absolutely summable family `x : ι → 𝔸` in a complete normed commutative `ℚ`-algebra (for
instance over `ℝ` or `ℂ`),
`exp (∑' i, x i) = ∑_μ ∏_{i ∈ supp μ} x iᵐ⁽ⁱ⁾ / μ(i)!`,
the sum over the finitely supported multiplicities `μ : ι →₀ ℕ`, absolutely convergent.  This is
the expansion `exp (Σ_i x_i) = Π_i Σ_{n ≥ 0} x_iⁿ / n!` of an exponential into the occurrences of
its terms: the term `i` occurs `μ(i)` times.  It is the form in which a polymer expansion meets the
exponential of a cluster expansion (the old occurrences of [WL] `eq:old-occurrences`).

## Main statements

* `Finset.sum_finsuppAntidiag_prod_inv_factorial_smul_pow`: the multinomial theorem in exponential
  form, `Σ_{μ ∈ s.finsuppAntidiag n} ∏_i (μ(i)!)⁻¹ • x iᵐ⁽ⁱ⁾ = (n!)⁻¹ • (Σ_{i ∈ s} x i)ⁿ`;
  `Finset.sum_finsuppAntidiag_prod_pow_div_factorial` in a field.
* `NormedSpace.summable_norm_finsupp_prod_inv_factorial_smul_pow`: the terms are absolutely
  summable.  The algebra results are stated, as Mathlib's `NormedSpace.exp_sum`, in a complete
  normed commutative `ℚ`-algebra, with the `ℚ`-scalars `(n!)⁻¹`.
* `NormedSpace.hasSum_finsupp_prod_inv_factorial_smul_pow`: the exponential formula
  `HasSum (fun μ ↦ μ.prod fun i n ↦ (n!)⁻¹ • x i ^ n) (exp (∑' i, x i))`;
  `NormedSpace.hasSum_subtype_finsupp_prod_inv_factorial_smul_pow`,
  `NormedSpace.summable_norm_subtype_finsupp_prod_inv_factorial_smul_pow`: the same sum over the
  multiplicities supported in a set `S`, with the sum `Σ'_{i ∈ S} x i`.
* `Complex.hasSum_finsupp_prod_pow_div_factorial`, `Real.hasSum_finsupp_prod_pow_div_factorial`:
  `HasSum (fun μ ↦ ∏ i ∈ μ.support, x i ^ μ i / (μ i)!) (exp (∑' i, x i))`;
  `Complex.hasSum_subtype_finsupp_prod_pow_div_factorial` over the multiplicities supported in a
  set.
* `norm_finsupp_prod_pow_div_factorial`: the norm of a term is the term of the norms;
  `Finsupp.prod_graph`: a product over the support is a product over the graph, the occurrences
  `(i, μ(i))`.

## Implementation notes

The proof first takes a finite set `s` of indices: the multiplicities supported in `s` are graded
by their total `n`, the multiplicities of total `n` form `s.finsuppAntidiag n`, and the multinomial
theorem (`Finset.sum_pow_eq_sum_piAntidiag`) sums them to the `n`-th term of the exponential
series of `Σ_{i ∈ s} x i`.  The bound of the finite partial sums by `exp (Σ' i, ‖x i‖)` gives the
absolute summability, and dominated convergence (`tendsto_tsum_of_dominated_convergence`) lets `s`
exhaust `ι`.

A Mathlib candidate, for `Mathlib/Analysis/Normed/Algebra/Exponential.lean` or next to it.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `eq:old-occurrences`,
  `sec:count` (the occurrence vertices).
-/

@[expose] public section

open Finset Filter Topology

open scoped Nat

variable {ι 𝕂 𝔸 : Type*}

/-! ### The multinomial theorem in exponential form -/

namespace Finset

/-- A sum over the multiplicities supported in `s` of total `n`, of a product over the support
with factors `1` at `0`, is the sum over the functions `piAntidiag s n` of the product over `s`. -/
theorem sum_finsuppAntidiag_prod_eq_sum_piAntidiag {R : Type*} [CommSemiring R]
    [DecidableEq ι] (s : Finset ι) (n : ℕ) (g : ι → ℕ → R) (hg : ∀ i, g i 0 = 1) :
    ∑ μ ∈ s.finsuppAntidiag n, μ.prod g = ∑ k ∈ s.piAntidiag n, ∏ i ∈ s, g i (k i) := by
  calc ∑ μ ∈ s.finsuppAntidiag n, μ.prod g
      = ∑ μ ∈ s.finsuppAntidiag n, ∏ i ∈ s, g i (μ i) :=
        sum_congr rfl fun μ hμ ↦ by
          rw [Finsupp.prod_of_support_subset _ (mem_finsuppAntidiag.1 hμ).2 _ fun i _ ↦ hg i]
    _ = _ := by
        rw [finsuppAntidiag, sum_map]
        exact sum_attach (s.piAntidiag n) fun k ↦ ∏ i ∈ s, g i (k i)

variable [Field 𝕂] [CharZero 𝕂] [CommRing 𝔸] [Algebra 𝕂 𝔸]

/-- **The multinomial theorem in exponential form**: the terms `∏_i (μ(i)!)⁻¹ • x iᵐ⁽ⁱ⁾` of the
multiplicities `μ` supported in `s` of total `n` sum to the `n`-th term `(n!)⁻¹ • (Σ_{i ∈ s} x i)ⁿ`
of the exponential series of `Σ_{i ∈ s} x i`. -/
theorem sum_finsuppAntidiag_prod_inv_factorial_smul_pow [DecidableEq ι] (s : Finset ι)
    (x : ι → 𝔸) (n : ℕ) :
    ∑ μ ∈ s.finsuppAntidiag n, μ.prod (fun i k ↦ (k ! : 𝕂)⁻¹ • x i ^ k) =
      (n ! : 𝕂)⁻¹ • (∑ i ∈ s, x i) ^ n := by
  rw [sum_finsuppAntidiag_prod_eq_sum_piAntidiag s n _ fun i ↦ by simp,
    sum_pow_eq_sum_piAntidiag, smul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  obtain ⟨hsum, -⟩ := mem_piAntidiag.1 hk
  have hspec := Nat.multinomial_spec s k
  rw [hsum] at hspec
  have hfac : (n ! : 𝕂)⁻¹ * (Nat.multinomial s k : 𝕂) = ∏ i ∈ s, ((k i)! : 𝕂)⁻¹ := by
    have : (Nat.multinomial s k : 𝕂) ≠ 0 := Nat.cast_ne_zero.2 (Nat.multinomial_pos s k).ne'
    rw [← hspec, Nat.cast_mul, Nat.cast_prod, prod_inv_distrib, mul_inv, mul_assoc,
      inv_mul_cancel₀ this, mul_one]
  rw [prod_smul, ← hfac, mul_smul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

/-- **The multinomial theorem in exponential form, in a field**:
`Σ_{μ ∈ s.finsuppAntidiag n} ∏_i x iᵐ⁽ⁱ⁾ / μ(i)! = (Σ_{i ∈ s} x i)ⁿ / n!`. -/
theorem sum_finsuppAntidiag_prod_pow_div_factorial [DecidableEq ι] (s : Finset ι) (x : ι → 𝕂)
    (n : ℕ) :
    ∑ μ ∈ s.finsuppAntidiag n, μ.prod (fun i k ↦ x i ^ k / k !) = (∑ i ∈ s, x i) ^ n / n ! := by
  simpa only [smul_eq_mul, inv_mul_eq_div] using
    sum_finsuppAntidiag_prod_inv_factorial_smul_pow (𝕂 := 𝕂) s x n

end Finset

/-! ### Absolute summability -/

/-- **The terms of a nonnegative summable family are summable**: for `r ≥ 0` summable, the terms
`∏_i r_iᵐ⁽ⁱ⁾ / μ(i)!` are summable over the multiplicities `μ`, their finite partial sums being at
most `exp (Σ' i, r i)`. -/
theorem Real.summable_finsupp_prod_pow_div_factorial {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i)
    (hs : Summable r) : Summable fun μ : ι →₀ ℕ ↦ μ.prod fun i k ↦ r i ^ k / k ! := by
  classical
  have h0 : ∀ μ : ι →₀ ℕ, 0 ≤ μ.prod fun i k ↦ r i ^ k / k ! :=
    fun μ ↦ prod_nonneg fun i _ ↦ by have := hr i; positivity
  refine summable_of_sum_le (c := Real.exp (∑' i, r i)) h0 fun T ↦ ?_
  set s := T.biUnion Finsupp.support
  have hT : ∀ μ ∈ T, μ.support ⊆ s := fun μ hμ ↦ subset_biUnion_of_mem _ hμ
  calc ∑ μ ∈ T, μ.prod (fun i k ↦ r i ^ k / k !)
      = ∑ n ∈ range (T.sup (fun μ ↦ ∑ i ∈ s, μ i) + 1), ∑ μ ∈ T with ∑ i ∈ s, μ i = n,
          μ.prod (fun i k ↦ r i ^ k / k !) :=
        (sum_fiberwise_of_maps_to (fun μ hμ ↦ mem_range_succ_iff.2 (le_sup hμ)) _).symm
    _ ≤ ∑ n ∈ range (T.sup (fun μ ↦ ∑ i ∈ s, μ i) + 1), ∑ μ ∈ s.finsuppAntidiag n,
          μ.prod (fun i k ↦ r i ^ k / k !) := by
        refine sum_le_sum fun n _ ↦ sum_le_sum_of_subset_of_nonneg (fun μ hμ ↦ ?_)
          fun μ _ _ ↦ h0 μ
        obtain ⟨hμT, rfl⟩ := mem_filter.1 hμ
        exact mem_finsuppAntidiag.2 ⟨rfl, hT μ hμT⟩
    _ = ∑ n ∈ range (T.sup (fun μ ↦ ∑ i ∈ s, μ i) + 1), (∑ i ∈ s, r i) ^ n / n ! := by
        simp only [sum_finsuppAntidiag_prod_pow_div_factorial]
    _ ≤ Real.exp (∑ i ∈ s, r i) := Real.sum_le_exp_of_nonneg (sum_nonneg fun i _ ↦ hr i) _
    _ ≤ Real.exp (∑' i, r i) := Real.exp_le_exp.2 (hs.sum_le_tsum _ fun i _ ↦ hr i)

/-- The norms of `S.indicator x` are summable iff those of `x` on `S` are. -/
theorem summable_norm_indicator_iff_subtype {E : Type*} [SeminormedAddCommGroup E] {S : Set ι}
    {x : ι → E} : Summable (‖S.indicator x ·‖) ↔ Summable fun i : S ↦ ‖x i‖ := by
  simp_rw [norm_indicator_eq_indicator_norm]
  exact (summable_subtype_iff_indicator (f := (‖x ·‖))).symm

namespace NormedSpace

variable [NormedCommRing 𝔸] [NormedAlgebra ℚ 𝔸]

/-- At nonzero multiplicities, the norm of the term is at most the term of the norms. -/
theorem norm_finsupp_prod_inv_factorial_smul_pow_le {μ : ι →₀ ℕ} (hμ : μ ≠ 0) (x : ι → 𝔸) :
    ‖μ.prod fun i k ↦ (k ! : ℚ)⁻¹ • x i ^ k‖ ≤ μ.prod fun i k ↦ ‖x i‖ ^ k / k ! := by
  refine (norm_prod_le' _ (Finsupp.support_nonempty_iff.2 hμ) _).trans
    (prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i hi ↦ ?_)
  rw [norm_smul, norm_inv, ← Rat.norm_cast_real, Rat.cast_natCast, RCLike.norm_natCast,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right
    (norm_pow_le' _ (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hi))) (by positivity)

/-- **The terms of the exponential formula are absolutely summable**: for `x` with
`Σ' i, ‖x i‖ < ∞`, the norms of the terms `∏_i (μ(i)!)⁻¹ • x iᵐ⁽ⁱ⁾` are summable over the
multiplicities `μ`. -/
theorem summable_norm_finsupp_prod_inv_factorial_smul_pow {x : ι → 𝔸} (hx : Summable (‖x ·‖)) :
    Summable fun μ : ι →₀ ℕ ↦ ‖μ.prod fun i k ↦ (k ! : ℚ)⁻¹ • x i ^ k‖ :=
  Summable.of_norm_bounded_eventually
    (Real.summable_finsupp_prod_pow_div_factorial (fun i ↦ norm_nonneg _) hx)
    ((eventually_cofinite_ne 0).mono fun μ hμ ↦ by
      rw [norm_norm]
      exact norm_finsupp_prod_inv_factorial_smul_pow_le hμ x)

/-- On the multiplicities supported in `S`, the terms of `x` are those of `S.indicator x`. -/
theorem finsupp_prod_indicator_inv_factorial_smul_pow {S : Set ι} (x : ι → 𝔸)
    {μ : ι →₀ ℕ} (hμ : ↑μ.support ⊆ S) :
    (μ.prod fun i k ↦ (k ! : ℚ)⁻¹ • S.indicator x i ^ k) =
      μ.prod fun i k ↦ (k ! : ℚ)⁻¹ • x i ^ k :=
  Finsupp.prod_congr fun i hi ↦ by rw [Set.indicator_of_mem (hμ hi)]

/-- The terms of `S.indicator x` vanish off the multiplicities supported in `S`. -/
theorem support_finsupp_prod_indicator_inv_factorial_smul_pow_subset (S : Set ι) (x : ι → 𝔸) :
    Function.support (fun μ : ι →₀ ℕ ↦ μ.prod fun i k ↦ (k ! : ℚ)⁻¹ • S.indicator x i ^ k) ⊆
      {μ | ↑μ.support ⊆ S} := by
  intro μ hμ
  by_contra hμS
  obtain ⟨i, hi, hiS⟩ := Set.not_subset.1 hμS
  refine hμ (prod_eq_zero (Finset.mem_coe.1 hi) ?_)
  dsimp only
  rw [Set.indicator_of_notMem hiS, zero_pow (Finsupp.mem_support_iff.1 hi), smul_zero]

/-- **The terms of the exponential formula over the multiplicities supported in a set are
absolutely summable.** -/
theorem summable_norm_subtype_finsupp_prod_inv_factorial_smul_pow {S : Set ι} {x : ι → 𝔸}
    (hx : Summable fun i : S ↦ ‖x i‖) :
    Summable fun μ : {μ : ι →₀ ℕ // ↑μ.support ⊆ S} ↦
      ‖μ.1.prod fun i k ↦ (k ! : ℚ)⁻¹ • x i ^ k‖ :=
  ((summable_norm_finsupp_prod_inv_factorial_smul_pow
    (summable_norm_indicator_iff_subtype.2 hx)).subtype fun μ : ι →₀ ℕ ↦ ↑μ.support ⊆ S).congr
    fun μ ↦ by simp only [Function.comp_apply, finsupp_prod_indicator_inv_factorial_smul_pow x μ.2]

variable [CompleteSpace 𝔸]

/-- **The exponential formula over a finite set of indices**: the terms of the multiplicities
supported in a finite set `s` sum to `exp (Σ_{i ∈ s} x i)`. -/
theorem tsum_indicator_finsupp_prod_inv_factorial_smul_pow {x : ι → 𝔸} (hx : Summable (‖x ·‖))
    (s : Finset ι) :
    ∑' μ, {μ : ι →₀ ℕ | μ.support ⊆ s}.indicator
      (fun μ ↦ μ.prod fun i k ↦ (k ! : ℚ)⁻¹ • x i ^ k) μ = exp (∑ i ∈ s, x i) := by
  classical
  set t : (ι →₀ ℕ) → 𝔸 := fun μ ↦ μ.prod fun i k ↦ (k ! : ℚ)⁻¹ • x i ^ k
  have hf : Summable ({μ : ι →₀ ℕ | μ.support ⊆ s}.indicator t) :=
    (summable_norm_finsupp_prod_inv_factorial_smul_pow hx).of_norm.indicator _
  have hn : ∀ n, ∑' μ : (fun μ : ι →₀ ℕ ↦ ∑ i ∈ s, μ i) ⁻¹' {n},
      {μ : ι →₀ ℕ | μ.support ⊆ s}.indicator t μ = (n ! : ℚ)⁻¹ • (∑ i ∈ s, x i) ^ n := by
    intro n
    rw [_root_.tsum_subtype, ← sum_finsuppAntidiag_prod_inv_factorial_smul_pow,
      tsum_eq_sum (s := s.finsuppAntidiag n) fun μ hμ ↦ ?_]
    · refine sum_congr rfl fun μ hμ ↦ ?_
      obtain ⟨hμn, hμ⟩ := mem_finsuppAntidiag.1 hμ
      simp [hμ, hμn, t]
    · rw [mem_finsuppAntidiag, not_and'] at hμ
      by_cases hμs : μ.support ⊆ s
      · simp [hμ hμs]
      · simp [Set.indicator_apply, hμs]
  have := hf.hasSum.tsum_fiberwise fun μ ↦ ∑ i ∈ s, μ i
  simp only [hn] at this
  exact this.unique (exp_series_hasSum_exp' _)

/-- **The exponential formula**: for a family `x` with `Σ' i, ‖x i‖ < ∞` in a complete normed
commutative `ℚ`-algebra, the terms `∏_{i ∈ supp μ} (μ(i)!)⁻¹ • x iᵐ⁽ⁱ⁾` of the finitely
supported multiplicities `μ : ι →₀ ℕ` sum to `exp (Σ' i, x i)`.  The sum converges absolutely
(`summable_norm_finsupp_prod_inv_factorial_smul_pow`). -/
theorem hasSum_finsupp_prod_inv_factorial_smul_pow {x : ι → 𝔸} (hx : Summable (‖x ·‖)) :
    HasSum (fun μ : ι →₀ ℕ ↦ μ.prod fun i k ↦ (k ! : ℚ)⁻¹ • x i ^ k) (exp (∑' i, x i)) := by
  classical
  have ht := summable_norm_finsupp_prod_inv_factorial_smul_pow hx
  convert ht.of_norm.hasSum
  -- let the finite set `s` of `tsum_indicator_finsupp_prod_inv_factorial_smul_pow` exhaust `ι`
  refine tendsto_nhds_unique ((exp_continuous.tendsto _).comp hx.of_norm.hasSum) ?_
  refine (tendsto_tsum_of_dominated_convergence (𝓕 := atTop) ht (fun μ ↦ ?_)
    (.of_forall fun s μ ↦ norm_indicator_le_norm_self _ _)).congr
    (tsum_indicator_finsupp_prod_inv_factorial_smul_pow hx)
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop μ.support).mono fun s hs ↦
    (Set.indicator_of_mem (s := {μ : ι →₀ ℕ | μ.support ⊆ s}) hs _).symm)

/-- **The exponential formula over the multiplicities supported in a set**: for `x` with
`Σ'_{i ∈ S} ‖x i‖ < ∞`, the terms of the multiplicities `μ` supported in `S` sum to
`exp (Σ'_{i ∈ S} x i)`. -/
theorem hasSum_subtype_finsupp_prod_inv_factorial_smul_pow {S : Set ι} {x : ι → 𝔸}
    (hx : Summable fun i : S ↦ ‖x i‖) :
    HasSum (fun μ : {μ : ι →₀ ℕ // ↑μ.support ⊆ S} ↦ μ.1.prod fun i k ↦ (k ! : ℚ)⁻¹ • x i ^ k)
      (exp (∑' i : S, x i)) := by
  have h := (hasSum_subtype_iff_of_support_subset
    (support_finsupp_prod_indicator_inv_factorial_smul_pow_subset S x)).2
    (hasSum_finsupp_prod_inv_factorial_smul_pow
      (summable_norm_indicator_iff_subtype.2 hx))
  rw [← _root_.tsum_subtype] at h
  exact h.congr_fun fun μ ↦ (finsupp_prod_indicator_inv_factorial_smul_pow x μ.2).symm

end NormedSpace

/-! ### Scalars -/

namespace NormedSpace

variable [RCLike 𝕂]

/-- `(k!)⁻¹ • y = y / k!` for the `ℚ`-scalar `(k!)⁻¹`. -/
theorem inv_factorial_smul_eq_div (k : ℕ) (y : 𝕂) : (k ! : ℚ)⁻¹ • y = y / k ! := by
  rw [Algebra.smul_def, eq_ratCast, Rat.cast_inv, Rat.cast_natCast, inv_mul_eq_div]

/-- **The terms of the exponential formula are absolutely summable**, for scalars. -/
theorem summable_norm_finsupp_prod_pow_div_factorial {x : ι → 𝕂} (hx : Summable (‖x ·‖)) :
    Summable fun μ : ι →₀ ℕ ↦ ‖μ.prod (fun i k ↦ x i ^ k / k !)‖ := by
  simpa only [inv_factorial_smul_eq_div] using
    summable_norm_finsupp_prod_inv_factorial_smul_pow hx

/-- **The terms of the exponential formula over the multiplicities supported in a set are
absolutely summable**, for scalars. -/
theorem summable_norm_subtype_finsupp_prod_pow_div_factorial {S : Set ι} {x : ι → 𝕂}
    (hx : Summable fun i : S ↦ ‖x i‖) :
    Summable fun μ : {μ : ι →₀ ℕ // ↑μ.support ⊆ S} ↦ ‖μ.1.prod (fun i k ↦ x i ^ k / k !)‖ := by
  simpa only [inv_factorial_smul_eq_div] using
    summable_norm_subtype_finsupp_prod_inv_factorial_smul_pow hx

/-- **The exponential formula for scalars**: for `x : ι → 𝕂` with `Σ' i, ‖x i‖ < ∞`, `𝕂 = ℝ` or
`ℂ`,
`HasSum (fun μ ↦ ∏_{i ∈ supp μ} x iᵐ⁽ⁱ⁾ / μ(i)!) (exp (Σ' i, x i))`. -/
theorem hasSum_finsupp_prod_pow_div_factorial {x : ι → 𝕂} (hx : Summable (‖x ·‖)) :
    HasSum (fun μ : ι →₀ ℕ ↦ μ.prod fun i k ↦ x i ^ k / k !) (exp (∑' i, x i)) := by
  simpa only [inv_factorial_smul_eq_div] using hasSum_finsupp_prod_inv_factorial_smul_pow hx

/-- **The exponential formula for scalars, over the multiplicities supported in a set** `S`, with
the sum `Σ'_{i ∈ S} x i`. -/
theorem hasSum_subtype_finsupp_prod_pow_div_factorial {S : Set ι} {x : ι → 𝕂}
    (hx : Summable fun i : S ↦ ‖x i‖) :
    HasSum (fun μ : {μ : ι →₀ ℕ // ↑μ.support ⊆ S} ↦ μ.1.prod fun i k ↦ x i ^ k / k !)
      (exp (∑' i : S, x i)) := by
  simpa only [inv_factorial_smul_eq_div] using
    hasSum_subtype_finsupp_prod_inv_factorial_smul_pow hx

end NormedSpace

/-- **A product over the support is a product over the graph**:
`f.prod g = ∏_{(a, m) ∈ f.graph} g a m`.  For multiplicities `μ`, the pairs `(i, μ(i))` of the
graph are the occurrences of the indices. -/
theorem Finsupp.prod_graph {α M N : Type*} [Zero M] [CommMonoid N] (f : α →₀ M) (g : α → M → N) :
    ∏ p ∈ f.graph, g p.1 p.2 = f.prod g := by
  rw [Finsupp.graph, prod_map]
  rfl

/-- **The norm of a term is the term of the norms**:
`‖∏_{i ∈ supp μ} x iᵐ⁽ⁱ⁾ / μ(i)!‖ = ∏_{i ∈ supp μ} ‖x i‖ᵐ⁽ⁱ⁾ / μ(i)!`.  In the cluster expansion
these are the activities of the occurrences `(i, μ(i))` ([WL] `sec:count`). -/
theorem norm_finsupp_prod_pow_div_factorial [RCLike 𝕂] (μ : ι →₀ ℕ) (x : ι → 𝕂) :
    ‖μ.prod (fun i k ↦ x i ^ k / k !)‖ = μ.prod fun i k ↦ ‖x i‖ ^ k / k ! := by
  simp only [Finsupp.prod, norm_prod, norm_div, norm_pow, RCLike.norm_natCast]

/-- **The exponential formula** for complex numbers: for `x : ι → ℂ` with `Σ' i, ‖x i‖ < ∞`,
`HasSum (fun μ ↦ ∏_{i ∈ supp μ} x iᵐ⁽ⁱ⁾ / μ(i)!) (exp (Σ' i, x i))` over `μ : ι →₀ ℕ`. -/
theorem Complex.hasSum_finsupp_prod_pow_div_factorial {x : ι → ℂ} (hx : Summable (‖x ·‖)) :
    HasSum (fun μ : ι →₀ ℕ ↦ μ.prod fun i k ↦ x i ^ k / k !) (Complex.exp (∑' i, x i)) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.hasSum_finsupp_prod_pow_div_factorial hx

/-- **The exponential formula for complex numbers, over the multiplicities supported in a set**:
for `x : ι → ℂ` with `Σ'_{i ∈ S} ‖x i‖ < ∞`, the terms `∏_{i ∈ supp μ} x iᵐ⁽ⁱ⁾ / μ(i)!` of the
multiplicities `μ` supported in `S` sum to `exp (Σ'_{i ∈ S} x i)`. -/
theorem Complex.hasSum_subtype_finsupp_prod_pow_div_factorial {S : Set ι} {x : ι → ℂ}
    (hx : Summable fun i : S ↦ ‖x i‖) :
    HasSum (fun μ : {μ : ι →₀ ℕ // ↑μ.support ⊆ S} ↦ μ.1.prod fun i k ↦ x i ^ k / k !)
      (Complex.exp (∑' i : S, x i)) := by
  rw [Complex.exp_eq_exp_ℂ]
  exact NormedSpace.hasSum_subtype_finsupp_prod_pow_div_factorial hx

/-- **The exponential formula** for real numbers: for `x : ι → ℝ` with `Σ' i, |x i| < ∞`,
`HasSum (fun μ ↦ ∏_{i ∈ supp μ} x iᵐ⁽ⁱ⁾ / μ(i)!) (exp (Σ' i, x i))` over `μ : ι →₀ ℕ`. -/
theorem Real.hasSum_finsupp_prod_pow_div_factorial {x : ι → ℝ} (hx : Summable (‖x ·‖)) :
    HasSum (fun μ : ι →₀ ℕ ↦ μ.prod fun i k ↦ x i ^ k / k !) (Real.exp (∑' i, x i)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.hasSum_finsupp_prod_pow_div_factorial hx
