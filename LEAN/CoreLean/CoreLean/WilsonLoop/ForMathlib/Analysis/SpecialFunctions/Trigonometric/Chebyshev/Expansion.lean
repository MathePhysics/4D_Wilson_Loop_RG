module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.CircleAverage
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Topology.Algebra.Polynomial

/-!
# The Chebyshev expansion of a holomorphic function

For a function `g` with values in a complex Banach space, holomorphic on a disc about zero of radius
larger than one, and `x ∈ [-1, 1]`,
`g^{(k)}(x) = ∑_{m ∈ ℤ} T_m^{(k)}(x) a_m(g)`, where `T_m` is the Chebyshev polynomial and
`a_m(g)` is the `m`-th Fourier coefficient of `φ ↦ g (cos φ)`.  A coefficient has two bounds: the
supremum of `g` over `[-1, 1]`, for any continuous seminorm, and `ρ^{-|m|}` times the supremum of
the norm over a disc which contains the ellipse `{(z + z⁻¹) / 2 : |z| = ρ}`.

## Main definitions

* `Polynomial.Chebyshev.expansionCoeff g m`: the coefficient `a_m(g)`, `m ∈ ℤ`.
* `Polynomial.Chebyshev.derivSum k q`: the majorant `∑_{m ∈ ℤ} |m|^{2k} q^{|m|}` of the series of
  the `k`-th derivative.
* `Polynomial.Chebyshev.derivConst k`: the constant `C_k = 2^k ∑_{m ∈ ℤ} |m|^{2k} 2^{-|m|/2}`.

## Main statements

* `apply_expansionCoeff_le`, `norm_expansionCoeff_le`: the two bounds of a coefficient.
* `abs_iterate_derivative_T_real_le_pow`: `|T_m^{(k)}(x)| ≤ |m|^{2k}` on `[-1, 1]`.
* `hasSum_expansionCoeff`: the expansion and its derivatives.

## Implementation notes

The sum over `ℤ` treats all degrees alike, since `T_{-m} = T_m` and `a_{-m} = a_m`.  The coefficient
of degree `m ≥ 1` in the sum over `ℕ` is `2 a_m`, whence the factors `2` and `2^{1-m}` of the
source, for `ρ = 2`.

In Mathlib the file would stand beside
`Mathlib/Analysis/SpecialFunctions/Trigonometric/Chebyshev/RootsExtrema.lean`.  Of the general
lemmas, `Polynomial.iteratedDeriv_eval_smul` would go to
`Mathlib/Analysis/Calculus/Deriv/Polynomial.lean` and `Int.summable_abs_pow_mul_pow_natAbs` to
`Mathlib/Analysis/SpecificLimits/Normed.lean`.

## References

Supplement, "Choice of radii": the expansion of `f ((r/2) x)` on `[-1, 1]`.
-/

@[expose] public section

open Complex Metric Set Filter

open scoped Polynomial Topology

/-! ### General lemmas -/

/-- On the unit circle `(z + z⁻¹) / 2` is the real part. -/
theorem Complex.add_inv_div_two_eq_re {z : ℂ} (hz : ‖z‖ = 1) : (z + z⁻¹) / 2 = (z.re : ℂ) := by
  rw [inv_eq_conj hz, re_eq_add_conj]

/-- The derivatives of a polynomial with a vector coefficient. -/
theorem Polynomial.iteratedDeriv_eval_smul {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (p : 𝕜[X]) (w : E) (k : ℕ) :
    iteratedDeriv k (fun z ↦ p.eval z • w) = fun z ↦ (derivative^[k] p).eval z • w := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply, ← ih]
    congr 1
    ext z
    exact ((Polynomial.hasDerivAt p z).smul_const w).deriv

/-- The series `∑_{m ∈ ℤ} |m|^k q^{|m|}` converges for `0 ≤ q < 1`. -/
theorem Int.summable_abs_pow_mul_pow_natAbs (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun m : ℤ ↦ |(m : ℝ)| ^ k * q ^ m.natAbs := by
  have h : Summable fun n : ℕ ↦ (n : ℝ) ^ k * q ^ n :=
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hq0])
  exact .of_nat_of_neg (by simpa using h) (by simpa using h)

namespace Polynomial.Chebyshev

/-! ### The polynomials -/

/-- `T_n((z + z⁻¹) / 2) = (z^n + z^{-n}) / 2`. -/
theorem eval_T_add_inv_div_two (n : ℤ) {z : ℂ} (hz : z ≠ 0) :
    (T ℂ n).eval ((z + z⁻¹) / 2) = (z ^ n + z ^ (-n)) / 2 := by
  have h (m : ℤ) : cexp (m * log z) = z ^ m := by rw [exp_int_mul, exp_log hz]
  have h1 := T_complex_cosh (log z) n
  rwa [cosh, cosh, exp_neg, exp_log hz, h, ← neg_mul, ← Int.cast_neg, h] at h1

/-- The Chebyshev polynomials span all polynomials. -/
theorem mem_span_range_T (p : ℂ[X]) : p ∈ Submodule.span ℂ (range fun m : ℤ ↦ T ℂ m) := by
  refine Submodule.span_mono ?_ ((chebyshevTSequence ℂ).span
    (fun i ↦ by simp [chebyshevTSequence, leadingCoeff_T]) ▸ Submodule.mem_top)
  rintro _ ⟨n, rfl⟩
  exact ⟨n, rfl⟩

/-- **The derivatives of the Chebyshev polynomials on `[-1, 1]`**: `|T_m^{(k)}(x)| ≤ |m|^{2k}`. -/
theorem abs_iterate_derivative_T_real_le_pow (m : ℤ) (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    |(derivative^[k] (T ℝ m)).eval x| ≤ |(m : ℝ)| ^ (2 * k) := by
  refine (abs_iterate_derivative_T_real_le m k hx).trans ?_
  have h0 (k : ℕ) : 0 ≤ (derivative^[k] (T ℝ m)).eval 1 :=
    (abs_nonneg _).trans (abs_iterate_derivative_T_real_le m k (abs_one (α := ℝ)).le)
  induction k with
  | zero => simp
  | succ k ih =>
    have h := iterate_derivative_T_eval_one_recurrence (R := ℝ) m k
    calc (derivative^[k + 1] (T ℝ m)).eval 1
        ≤ (2 * k + 1) * (derivative^[k + 1] (T ℝ m)).eval 1 :=
          le_mul_of_one_le_left (h0 _) (by linarith [k.cast_nonneg (α := ℝ)])
      _ ≤ m ^ 2 * (derivative^[k] (T ℝ m)).eval 1 := by
          rw [h]
          exact mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) (h0 k)
      _ ≤ m ^ 2 * |(m : ℝ)| ^ (2 * k) := by gcongr
      _ = |(m : ℝ)| ^ (2 * (k + 1)) := by rw [← sq_abs]; ring

/-- `|T_m^{(k)}(x)| ≤ |m|^{2k}` for `x ∈ [-1, 1]`, for the complex polynomial. -/
theorem norm_iterate_derivative_T_complex_le_pow (m : ℤ) (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    ‖(derivative^[k] (T ℂ m)).eval (x : ℂ)‖ ≤ |(m : ℝ)| ^ (2 * k) := by
  rw [← map_T ofRealHom, iterate_derivative_map, ← ofRealHom_eq_coe, eval_map_apply,
    ofRealHom_eq_coe, norm_real]
  exact abs_iterate_derivative_T_real_le_pow m k hx

/-! ### The coefficients -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **The Chebyshev coefficients** of a function `g`, indexed by the integers: the mean of
`z^{-m} g((z + z⁻¹) / 2)` over the unit circle, which is the Fourier coefficient of
`φ ↦ g (cos φ)`.  The coefficients of `m` and `-m` agree, as do `T_m` and `T_{-m}`; the coefficient
of degree `m ≥ 1` in the usual normalisation is the sum of these two. -/
noncomputable def expansionCoeff (g : ℂ → E) (m : ℤ) : E :=
  Real.circleAverage (fun z ↦ z ^ (-m) • g ((z + z⁻¹) / 2)) 0 1

variable {g g₁ g₂ : ℂ → E}

/-- The coefficients of `m` and `-m` agree. -/
@[simp]
theorem expansionCoeff_neg (g : ℂ → E) (m : ℤ) : expansionCoeff g (-m) = expansionCoeff g m := by
  rw [expansionCoeff, expansionCoeff, ← Real.circleAverage_zero_one_congr_inv]
  simp [add_comm]

/-- The ellipse of parameter `ρ > 1` has its larger half axis longer than one. -/
theorem one_lt_add_inv_div_two {ρ : ℝ} (hρ : 1 < ρ) : 1 < (ρ + ρ⁻¹) / 2 := by
  have hρ0 : 0 < ρ := one_pos.trans hρ
  have h : ρ + ρ⁻¹ - 2 = (ρ - 1) ^ 2 / ρ := by field_simp; ring
  linarith [div_pos (pow_pos (sub_pos.2 hρ) 2) hρ0]

/-- In the annulus `1 ≤ |z| ≤ ρ` the map `z ↦ (z + z⁻¹) / 2` has norm at most
`(ρ + ρ⁻¹) / 2`. -/
theorem norm_add_inv_div_two_le {z : ℂ} {ρ : ℝ} (h1 : 1 ≤ ‖z‖) (hρ : ‖z‖ ≤ ρ) :
    ‖(z + z⁻¹) / 2‖ ≤ (ρ + ρ⁻¹) / 2 := by
  have hz : 0 < ‖z‖ := one_pos.trans_le h1
  have hρ' : 0 < ρ := hz.trans_le hρ
  have h : ‖z‖ + ‖z‖⁻¹ ≤ ρ + ρ⁻¹ := by
    have : ρ + ρ⁻¹ - (‖z‖ + ‖z‖⁻¹) = (ρ - ‖z‖) * (ρ * ‖z‖ - 1) / (ρ * ‖z‖) := by
      field_simp
      ring
    have h2 : 1 ≤ ρ * ‖z‖ := one_le_mul_of_one_le_of_one_le (h1.trans hρ) h1
    have := div_nonneg (mul_nonneg (sub_nonneg.2 hρ) (sub_nonneg.2 h2)) (zero_le_one.trans h2)
    linarith
  rw [norm_div, Complex.norm_ofNat]
  have := (norm_add_le z z⁻¹).trans_eq (by rw [norm_inv])
  gcongr
  linarith

/-- **The cost of a coefficient at real arguments**: a continuous seminorm which is at most `C` on
the values of `g` on `[-1, 1]` is at most `C` on every coefficient. -/
theorem apply_expansionCoeff_le [CompleteSpace E] {p : Seminorm ℂ E} (hp : Continuous p) {C : ℝ}
    (h : ∀ x : ℝ, |x| ≤ 1 → p (g x) ≤ C) (m : ℤ) : p (expansionCoeff g m) ≤ C := by
  refine Seminorm.circleAverage_le (p := p.restrictScalars ℝ) hp fun z hz ↦ ?_
  have hz : ‖z‖ = 1 := by simpa using hz
  change p (z ^ (-m) • _) ≤ C
  rw [map_smul_eq_mul, norm_zpow, hz, one_zpow, one_mul, add_inv_div_two_eq_re hz]
  exact h _ (hz ▸ abs_re_le_norm z)

/-- **The cost of a coefficient at complex arguments**: `‖a_m‖ ≤ ρ^{-|m|} C` if `g` is holomorphic
and bounded by `C` on a disc which contains the ellipse `{(z + z⁻¹) / 2 : |z| = ρ}`. -/
theorem norm_expansionCoeff_le [CompleteSpace E] {ρ s C : ℝ} (hρ : 1 ≤ ρ)
    (hs : (ρ + ρ⁻¹) / 2 < s) (hg : DifferentiableOn ℂ g (ball 0 s))
    (hC : ∀ z ∈ ball 0 s, ‖g z‖ ≤ C) (m : ℤ) : ‖expansionCoeff g m‖ ≤ ρ⁻¹ ^ m.natAbs * C := by
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  wlog hm : 0 ≤ m generalizing m
  · simpa [expansionCoeff_neg] using this (-m) (by omega)
  lift m to ℕ using hm
  have hmem {z : ℂ} (h1 : 1 ≤ ‖z‖) (h2 : ‖z‖ ≤ ρ) : (z + z⁻¹) / 2 ∈ ball (0 : ℂ) s := by
    rw [mem_ball_zero_iff]
    exact (norm_add_inv_div_two_le h1 h2).trans_lt hs
  rw [expansionCoeff, ← Real.circleAverage_eq_of_differentiableOn_annulus one_pos hρ]
  · refine Seminorm.circleAverage_le (p := normSeminorm ℝ E) continuous_norm fun z hz ↦ ?_
    have hz : ‖z‖ = ρ := by simpa [abs_of_pos hρ0] using hz
    rw [coe_normSeminorm, norm_smul, norm_zpow, hz, zpow_neg, zpow_natCast, inv_pow]
    exact mul_le_mul_of_nonneg_left (hC _ (hmem (hz ▸ hρ) hz.le)) (by positivity)
  · intro z h1 h2
    rw [sub_zero] at h1 h2
    have hz : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
    have hd := (hg.differentiableAt (isOpen_ball.mem_nhds (hmem h1 h2))).comp z
      (f := fun z ↦ (z + z⁻¹) / 2) (by fun_prop (disch := assumption))
    exact (differentiableAt_zpow.2 (.inl hz)).smul hd

/-- The integrand of a coefficient is integrable for `g` continuous on `[-1, 1]`. -/
theorem circleIntegrable_expansionCoeff (hg : ContinuousOn g (closedBall 0 1)) (m : ℤ) :
    CircleIntegrable (fun z ↦ z ^ (-m) • g ((z + z⁻¹) / 2)) 0 1 := by
  refine ContinuousOn.circleIntegrable zero_le_one fun z hz ↦ ?_
  have hz : ‖z‖ = 1 := by simpa using hz
  have hz0 : z ≠ 0 := norm_pos_iff.1 (by simp [hz])
  refine ((continuousAt_zpow₀ z _ (.inl hz0)).continuousWithinAt).smul ?_
  refine (hg.comp (t := closedBall 0 1) (s := sphere 0 1) (f := fun z ↦ (z + z⁻¹) / 2) ?_ ?_) z
    (by simpa using hz)
  · intro w hw
    have hw : w ≠ 0 := norm_pos_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hw]; exact one_pos)
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  · intro w hw
    have hw := mem_sphere_zero_iff_norm.1 hw
    simpa using norm_add_inv_div_two_le hw.ge hw.le

/-- The coefficients are additive on functions which are continuous on the unit disc. -/
theorem expansionCoeff_add (h₁ : ContinuousOn g₁ (closedBall 0 1))
    (h₂ : ContinuousOn g₂ (closedBall 0 1)) (m : ℤ) :
    expansionCoeff (g₁ + g₂) m = expansionCoeff g₁ m + expansionCoeff g₂ m := by
  simp only [expansionCoeff, Pi.add_apply, smul_add]
  exact Real.circleAverage_fun_add (circleIntegrable_expansionCoeff h₁ m)
    (circleIntegrable_expansionCoeff h₂ m)

/-- The coefficients are homogeneous. -/
@[simp]
theorem expansionCoeff_smul (c : ℂ) (g : ℂ → E) (m : ℤ) :
    expansionCoeff (c • g) m = c • expansionCoeff g m := by
  simp only [expansionCoeff, Pi.smul_apply, smul_comm _ c]
  exact Real.circleAverage_fun_smul

/-- The coefficients of `T_n`: one half at `n` and at `-n`. -/
theorem expansionCoeff_eval_T [CompleteSpace E] (n m : ℤ) (w : E) :
    expansionCoeff (fun z ↦ (T ℂ n).eval z • w) m =
      (2⁻¹ : ℂ) • ((if m = n then w else 0) + if m = -n then w else 0) := by
  have h : EqOn (fun z : ℂ ↦ z ^ (-m) • (T ℂ n).eval ((z + z⁻¹) / 2) • w)
      (fun z ↦ (2⁻¹ : ℂ) • (z ^ (n - m) • w + z ^ (-n - m) • w)) (sphere 0 |1|) := by
    intro z hz
    have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hz]; simp)
    simp only [eval_T_add_inv_div_two n hz0, sub_eq_add_neg, zpow_add₀ hz0]
    module
  have hi (j : ℤ) : CircleIntegrable (fun z ↦ z ^ j • w) 0 1 :=
    ContinuousOn.circleIntegrable zero_le_one fun z hz ↦ by
      have hz0 : z ≠ 0 := norm_pos_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hz]; simp)
      exact ((continuousAt_zpow₀ z j (.inl hz0)).smul continuousAt_const).continuousWithinAt
  rw [expansionCoeff, Real.circleAverage_congr_sphere h, Real.circleAverage_fun_smul,
    Real.circleAverage_fun_add (hi _) (hi _), Real.circleAverage_zpow_smul,
    Real.circleAverage_zpow_smul]
  simp only [sub_eq_zero, eq_comm]

/-! ### The expansion -/

/-- The expansion of a polynomial. -/
theorem hasSum_expansionCoeff_eval [CompleteSpace E] (p : ℂ[X]) (w : E) (k : ℕ) (x : ℂ) :
    HasSum (fun m : ℤ ↦ (derivative^[k] (T ℂ m)).eval x • expansionCoeff (fun z ↦ p.eval z • w) m)
      ((derivative^[k] p).eval x • w) := by
  have hc (p : ℂ[X]) : ContinuousOn (fun z ↦ p.eval z • w) (closedBall 0 1) :=
    (by fun_prop : Continuous fun z ↦ p.eval z • w).continuousOn
  induction mem_span_range_T p using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨n, rfl⟩ := hp
    have h1 := hasSum_ite_eq n ((2⁻¹ : ℂ) • (derivative^[k] (T ℂ n)).eval x • w)
    have h2 := hasSum_ite_eq (-n) ((2⁻¹ : ℂ) • (derivative^[k] (T ℂ n)).eval x • w)
    convert h1.add h2 using 1
    · ext m
      rw [expansionCoeff_eval_T]
      by_cases h : m = n <;> by_cases h' : m = -n <;> simp [h, h', smul_comm (2⁻¹ : ℂ)]
    · module
  | zero => simp [expansionCoeff, Real.circleAverage]
  | add p q _ _ hp hq =>
    have h (m : ℤ) : expansionCoeff (fun z ↦ (p + q).eval z • w) m =
        expansionCoeff (fun z ↦ p.eval z • w) m + expansionCoeff (fun z ↦ q.eval z • w) m := by
      rw [← expansionCoeff_add (hc p) (hc q)]
      simp only [eval_add, add_smul, Pi.add_def]
    rw [iterate_map_add, eval_add, add_smul]
    refine (hp.add hq).congr_fun fun m ↦ ?_
    rw [h, smul_add]
  | smul a p _ hp =>
    have h (m : ℤ) : expansionCoeff (fun z ↦ (a • p).eval z • w) m =
        a • expansionCoeff (fun z ↦ p.eval z • w) m := by
      rw [← expansionCoeff_smul]
      simp only [eval_smul, smul_assoc, Pi.smul_def]
    rw [iterate_derivative_smul, eval_smul, smul_assoc]
    refine (hp.const_smul a).congr_fun fun m ↦ ?_
    rw [h, smul_comm]

/-- **The majorant of the `k`-th derivative of the expansion**, `∑_{m ∈ ℤ} |m|^{2k} q^{|m|}`: the
bound `|m|^{2k}` of `T_m^{(k)}` on `[-1, 1]` against the decay `q^{|m|}` of the coefficients. -/
noncomputable def derivSum (k : ℕ) (q : ℝ) : ℝ :=
  ∑' m : ℤ, |(m : ℝ)| ^ (2 * k) * q ^ m.natAbs

/-- The series of `derivSum` converges for `0 ≤ q < 1`. -/
theorem summable_derivSum (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable fun m : ℤ ↦ |(m : ℝ)| ^ (2 * k) * q ^ m.natAbs :=
  Int.summable_abs_pow_mul_pow_natAbs (2 * k) hq0 hq1

/-- The majorant is nonnegative. -/
theorem derivSum_nonneg (k : ℕ) {q : ℝ} (hq : 0 ≤ q) : 0 ≤ derivSum k q :=
  tsum_nonneg fun _ ↦ by positivity

/-- The majorant is monotone in the rate `q ∈ [0, 1)`. -/
theorem derivSum_mono (k : ℕ) {q q' : ℝ} (hq : 0 ≤ q) (hqq' : q ≤ q') (hq' : q' < 1) :
    derivSum k q ≤ derivSum k q' :=
  (summable_derivSum k hq (hqq'.trans_lt hq')).tsum_le_tsum (fun _ ↦ by gcongr)
    (summable_derivSum k (hq.trans hqq') hq')

/-- **The constant `C_k = 2^k ∑_{m ∈ ℤ} |m|^{2k} 2^{-|m|/2}`** of the `k`-th derivative (Supplement,
"Choice of radii"): the factor `2^k` comes from the half ball, and the rate `2^{-1/2}` bounds
`2^{-(1-θ)}` for `θ ≤ 1 / 2`. -/
noncomputable def derivConst (k : ℕ) : ℝ :=
  2 ^ k * derivSum k (2 ^ (-(1 / 2) : ℝ))

/-- The constant is nonnegative. -/
theorem derivConst_nonneg (k : ℕ) : 0 ≤ derivConst k :=
  mul_nonneg (by positivity) (derivSum_nonneg k (by positivity))

/-- The bound of a term of the expansion, differentiated `k` times:
`‖T_m^{(k)}(x) a_m(g)‖ ≤ |m|^{2k} ρ^{-|m|} C`. -/
theorem norm_iterate_derivative_smul_expansionCoeff_le [CompleteSpace E] {ρ s C : ℝ}
    (hρ : 1 ≤ ρ) (hs : (ρ + ρ⁻¹) / 2 < s) (hg : DifferentiableOn ℂ g (ball 0 s))
    (hC : ∀ z ∈ ball 0 s, ‖g z‖ ≤ C) (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) (m : ℤ) :
    ‖(derivative^[k] (T ℂ m)).eval (x : ℂ) • expansionCoeff g m‖ ≤
      |(m : ℝ)| ^ (2 * k) * ρ⁻¹ ^ m.natAbs * C := by
  rw [norm_smul, mul_assoc]
  exact mul_le_mul (norm_iterate_derivative_T_complex_le_pow m k hx)
    (norm_expansionCoeff_le hρ hs hg hC m) (norm_nonneg _) (by positivity)

/-- Between `[-1, 1]` and the disc of radius `s > 1` there is an ellipse with a disc about it. -/
private theorem exists_ellipse {s : ℝ} (hs : 1 < s) :
    ∃ ρ σ : ℝ, 1 < ρ ∧ 1 < σ ∧ σ < s ∧ (ρ + ρ⁻¹) / 2 < σ := by
  obtain ⟨ρ, hρ1, hρs⟩ := exists_between hs
  obtain ⟨σ, hρσ, hσs⟩ := exists_between hρs
  exact ⟨ρ, σ, hρ1, hρ1.trans hρσ, hσs, by linarith [inv_le_one_of_one_le₀ hρ1.le]⟩

/-- The expansion of a function which is holomorphic near `[-1, 1]`, differentiated `k` times,
converges absolutely. -/
theorem summable_expansionCoeff [CompleteSpace E] {s : ℝ} (hs : 1 < s)
    (hg : DifferentiableOn ℂ g (ball 0 s)) (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    Summable fun m : ℤ ↦ (derivative^[k] (T ℂ m)).eval (x : ℂ) • expansionCoeff g m := by
  obtain ⟨ρ, σ, hρ1, -, hσs, hρσ⟩ := exists_ellipse hs
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) σ).exists_bound_of_continuousOn
    (hg.continuousOn.mono (closedBall_subset_ball hσs))
  exact .of_norm_bounded ((summable_derivSum k (by positivity)
    (inv_lt_one_of_one_lt₀ hρ1)).mul_right C) (norm_iterate_derivative_smul_expansionCoeff_le
      hρ1.le hρσ (hg.mono (ball_subset_ball hσs.le))
      (fun z hz ↦ hC z (ball_subset_closedBall hz)) k hx)

/-- The defect of the expansion; it is zero by `hasSum_expansionCoeff`. -/
private noncomputable def expansionDefect (k : ℕ) (x : ℝ) (g : ℂ → E) : E :=
  iteratedDeriv k g x - ∑' m : ℤ, (derivative^[k] (T ℂ m)).eval (x : ℂ) • expansionCoeff g m

private theorem expansionDefect_add [CompleteSpace E] {s : ℝ} (hs : 1 < s)
    (h₁ : DifferentiableOn ℂ g₁ (ball 0 s)) (h₂ : DifferentiableOn ℂ g₂ (ball 0 s)) (k : ℕ)
    {x : ℝ} (hx : |x| ≤ 1) :
    expansionDefect k x (g₁ + g₂) = expansionDefect k x g₁ + expansionDefect k x g₂ := by
  have hxs : ball (0 : ℂ) s ∈ 𝓝 (x : ℂ) := isOpen_ball.mem_nhds (by simpa using hx.trans_lt hs)
  have hc {h : ℂ → E} (hh : DifferentiableOn ℂ h (ball 0 s)) : ContinuousOn h (closedBall 0 1) :=
    hh.continuousOn.mono (closedBall_subset_ball hs)
  simp only [expansionDefect, expansionCoeff_add (hc h₁) (hc h₂), smul_add,
    (summable_expansionCoeff hs h₁ k hx).tsum_add (summable_expansionCoeff hs h₂ k hx),
    iteratedDeriv_add ((h₁.contDiffOn isOpen_ball).contDiffAt hxs)
      ((h₂.contDiffOn isOpen_ball).contDiffAt hxs)]
  abel

private theorem expansionDefect_eval [CompleteSpace E] (k : ℕ) (x : ℝ) (p : ℂ[X]) (w : E) :
    expansionDefect k x (fun z ↦ p.eval z • w) = 0 := by
  rw [expansionDefect, (hasSum_expansionCoeff_eval p w k x).tsum_eq, iteratedDeriv_eval_smul,
    sub_self]

/-- The partial sums of a power series are polynomials. -/
private theorem expansionDefect_partialSum [CompleteSpace E] (k : ℕ) {x : ℝ} (hx : |x| ≤ 1)
    (p : FormalMultilinearSeries ℂ ℂ E) (n : ℕ) :
    Differentiable ℂ (p.partialSum n) ∧ expansionDefect k x (p.partialSum n) = 0 := by
  induction n with
  | zero =>
    have : p.partialSum 0 = fun z ↦ (0 : ℂ[X]).eval z • (0 : E) := by
      ext; simp [FormalMultilinearSeries.partialSum]
    rw [this]
    exact ⟨by fun_prop, expansionDefect_eval ..⟩
  | succ n ih =>
    have h : p.partialSum (n + 1) =
        p.partialSum n + fun z ↦ (X ^ n : ℂ[X]).eval z • p.coeff n := by
      ext; simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
    have hd : Differentiable ℂ fun z ↦ (X ^ n : ℂ[X]).eval z • p.coeff n := by
      simp only [eval_pow, eval_X]
      fun_prop
    rw [h, expansionDefect_add one_lt_two ih.1.differentiableOn hd.differentiableOn k hx, ih.2,
      expansionDefect_eval, add_zero]
    exact ⟨ih.1.add hd, rfl⟩

/-- The defect is bounded by the supremum on a disc about an ellipse, by Cauchy's estimate and the
bound of the coefficients. -/
private theorem norm_expansionDefect_le [CompleteSpace E] {ρ σ C : ℝ} (hρ : 1 < ρ) (hσ : 1 < σ)
    (hρσ : (ρ + ρ⁻¹) / 2 < σ) (hg : DifferentiableOn ℂ g (ball 0 σ))
    (hC : ∀ z ∈ ball 0 σ, ‖g z‖ ≤ C) (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    ‖expansionDefect k x g‖ ≤ (k.factorial / ((σ - 1) / 2) ^ k + derivSum k ρ⁻¹) * C := by
  have hsub : closedBall (x : ℂ) ((σ - 1) / 2) ⊆ ball 0 σ := closedBall_subset_ball' (by
    rw [dist_zero_right, norm_real, Real.norm_eq_abs]
    linarith)
  have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k (by linarith)
    (hg.diffContOnCl_ball hsub) fun z hz ↦ hC z (hsub (sphere_subset_closedBall hz))
  have h2 := tsum_of_norm_bounded ((summable_derivSum k (by positivity)
    (inv_lt_one_of_one_lt₀ hρ)).mul_right C).hasSum
    (norm_iterate_derivative_smul_expansionCoeff_le hρ.le hρσ hg hC k hx)
  rw [tsum_mul_right, ← derivSum] at h2
  refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  ring

/-- **The Chebyshev expansion of a holomorphic function, differentiated `k` times**: for `g`
holomorphic on a disc of radius larger than one and `x ∈ [-1, 1]`,
`g^{(k)}(x) = ∑_{m ∈ ℤ} T_m^{(k)}(x) a_m(g)`.  Both sides are continuous for the supremum on a
smaller disc, and they agree on the Taylor polynomials. -/
theorem hasSum_expansionCoeff [CompleteSpace E] {s : ℝ} (hs : 1 < s)
    (hg : DifferentiableOn ℂ g (ball 0 s)) (k : ℕ) {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun m : ℤ ↦ (derivative^[k] (T ℂ m)).eval (x : ℂ) • expansionCoeff g m)
      (iteratedDeriv k g x) := by
  suffices h : expansionDefect k x g = 0 from
    (sub_eq_zero.1 h) ▸ (summable_expansionCoeff hs hg k hx).hasSum
  obtain ⟨ρ, σ, hρ1, hσ1, hσs, hρσ⟩ := exists_ellipse hs
  lift σ to NNReal using by linarith
  obtain ⟨p, hp⟩ : ∃ p : FormalMultilinearSeries ℂ ℂ E, TendstoUniformlyOn
      (fun n z ↦ p.partialSum n z) g atTop (ball 0 σ) := by
    obtain ⟨σ', h1, h2⟩ := exists_between hσs
    lift σ' to NNReal using σ.2.trans h1.le
    have h := ((hg.mono (closedBall_subset_ball h2)).hasFPowerSeriesOnBall
      (σ.2.trans_lt h1)).tendstoUniformlyOn (r' := σ) (by exact_mod_cast h1)
    exact ⟨_, by simpa using h⟩
  set K := k.factorial / (((σ : ℝ) - 1) / 2) ^ k + derivSum k ρ⁻¹
  have hK : 0 ≤ K := add_nonneg (div_nonneg (by positivity) (pow_nonneg (by linarith) _))
    (derivSum_nonneg k (by positivity))
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hp (ε / (K + 1)) (by positivity)).exists
  obtain ⟨hpd, hp0⟩ := expansionDefect_partialSum k hx p n
  have hd := hg.sub hpd.differentiableOn
  have h := expansionDefect_add hs hd hpd.differentiableOn k hx
  rw [sub_add_cancel, hp0, add_zero] at h
  rw [h, zero_add]
  refine (norm_expansionDefect_le hρ1 hσ1 hρσ (hd.mono (ball_subset_ball hσs.le))
    (fun z hz ↦ by simpa [dist_eq_norm] using (hn z hz).le) k hx).trans ?_
  rw [mul_div_left_comm]
  exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).2 (by linarith))

end Polynomial.Chebyshev
