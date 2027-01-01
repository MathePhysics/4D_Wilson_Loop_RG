module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpSub
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Comparing two integrals with exponential weights

Two integrals `∫ p e^S f` and `∫ q e^T g` against the same measure, with cutoffs `p, q ≥ 0`, are
compared by the difference of the exponents on the common part and by the shells on which the
cutoffs differ.

## Main statements

* `MeasureTheory.norm_integral_mul_exp_smul_sub_le_of_abs_sub_le`: the tool "integrating" of the
  Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`, `lem:quantitative-tools`(ii)):
  for real exponents with `|T - S| ≤ D` where `p + q > 0` and a common factor `‖f‖ ≤ 1`, the
  difference is at most `(e^D - 1) ∫ p e^S + e^D ∫ |q - p| e^S`.
  `MeasureTheory.abs_integral_mul_exp_sub_le_of_abs_sub_le` is the case without the factor.
* `MeasureTheory.norm_integral_ofReal_mul_exp_smul_sub_le`: `eq:common-integral` of the Supplement,
  for complex exponents and two factors `f, g` bounded by `M`: with `p₀ = min p q`, the difference
  is at most `∫ p₀ e^{Re S} ‖g - f‖ + M ∫ p₀ |T - S| (e^{Re S} + e^{Re T})` plus `M` times the
  integrals of the two excesses `(p - p₀) e^{Re S}` and `(q - p₀) e^{Re T}`.
* `MeasureTheory.norm_integral_ofReal_mul_exp_smul_sub_le_of_common_bounds`: the same with
  `‖T - S‖ ≤ D` and `‖g - f‖ ≤ B` on the common support, in terms of the integrals `∫ p e^{Re S}`,
  `∫ q e^{Re T}` and the excesses `(p - q)⁺`, `(q - p)⁺`.

## Implementation notes

* The upper bound `1` of the cutoffs in the source is not used.
* The exponents enter only where the cutoffs do not vanish, and the factors `f`, `g` are bounded
  only on the supports of `p` and `q`: in the source the exponents are logarithms on these supports.
* The factors take values in a normed space (complex-valued in `lem:quantitative-tools`(ii)).
* In `eq:common-integral` the integral with `|T - S|` is not bounded by the absolute integrals
  `∫ p e^{Re S}` and `∫ q e^{Re T}`, and its finiteness is a hypothesis: a divergent integral is `0`
  in Mathlib.  With common bounds of the differences it follows from that of the two integrals.
* `MeasureTheory.norm_integral_smul_sub_le` (`Weighted.lean`) compares two weighted integrals with
  the `L¹` distance of the weights; here the weights are resolved into cutoff and exponential.

A Mathlib candidate, for `Mathlib/MeasureTheory/Integral/Bochner/Basic.lean`.
-/

public section

open Real Complex

/-! ### The pointwise bounds -/

/-- The integrand of `lem:quantitative-tools`(ii): for `p, q ≥ 0` and `|y - x| ≤ D` unless
`p = q = 0`, `|q e^y - p e^x| ≤ (e^D - 1) (p e^x) + e^D (|q - p| e^x)`. -/
theorem Real.abs_mul_exp_sub_mul_exp_le {p q x y D : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : 0 < p + q → |y - x| ≤ D) :
    |q * rexp y - p * rexp x| ≤ (rexp D - 1) * (p * rexp x) + rexp D * (|q - p| * rexp x) := by
  rcases (add_nonneg hp hq).eq_or_lt with h₀ | h₀
  · obtain ⟨rfl, rfl⟩ := (add_eq_zero_iff_of_nonneg hp hq).1 h₀.symm
    simp
  have hD : 0 ≤ rexp D - 1 := sub_nonneg.2 (one_le_exp ((abs_nonneg _).trans (h h₀)))
  calc |q * rexp y - p * rexp x| = |q * (rexp y - rexp x) + (q - p) * rexp x| := by ring_nf
    _ ≤ q * |rexp y - rexp x| + |q - p| * rexp x := by
        simpa only [abs_mul, abs_exp, abs_of_nonneg hq] using
          abs_add_le (q * (rexp y - rexp x)) ((q - p) * rexp x)
    _ ≤ (p + |q - p|) * ((rexp D - 1) * rexp x) + |q - p| * rexp x := by
        gcongr
        · linarith [le_abs_self (q - p)]
        · exact abs_exp_sub_exp_le_of_abs_sub_le (h h₀)
    _ = _ := by ring

/-- A bound `a ≤ b` which holds where neither of two cutoffs `p, q ≥ 0` vanishes, multiplied by
their common part `min p q`. -/
theorem Real.min_mul_le_min_mul_of_ne_zero {p q a b : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h : p ≠ 0 → q ≠ 0 → a ≤ b) : min p q * a ≤ min p q * b := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · simp [hq]
  rcases eq_or_ne q 0 with rfl | hq₀
  · simp [hp]
  · exact mul_le_mul_of_nonneg_left (h hp₀ hq₀) (le_min hp hq)

/-- A vector which is bounded by `M` where a cutoff `d` does not vanish, multiplied by a weight
`0 ≤ c ≤ d` and by a number `a` with `‖a‖ ≤ A`, is at most `M c A`. -/
theorem Complex.norm_ofReal_mul_smul_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    {c d A M : ℝ} {a : ℂ} {x : E} (hc : 0 ≤ c) (hcd : c ≤ d) (hx : d ≠ 0 → ‖x‖ ≤ M)
    (ha : ‖a‖ ≤ A) : ‖((c : ℂ) * a) • x‖ ≤ M * (c * A) := by
  rcases hc.eq_or_lt with rfl | hc'
  · simp
  have hxM := hx (hc'.trans_le hcd).ne'
  have hA : 0 ≤ A := (norm_nonneg a).trans ha
  rw [norm_smul, norm_mul, Complex.norm_of_nonneg hc, mul_comm M]
  gcongr

/-- The integrand of `eq:common-integral`: the common part `min p q` of the cutoffs, on which the
factors and the exponentials are compared, and the two excesses. -/
theorem Complex.norm_ofReal_mul_exp_smul_sub_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℂ E] {p q M : ℝ} {z w : ℂ} {u v : E} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hu : p ≠ 0 → ‖u‖ ≤ M) (hv : q ≠ 0 → ‖v‖ ≤ M) :
    ‖((q : ℂ) * cexp w) • v - ((p : ℂ) * cexp z) • u‖ ≤
      min p q * rexp z.re * ‖v - u‖ + M * (min p q * ‖w - z‖ * (rexp z.re + rexp w.re)) +
        M * ((p - min p q) * rexp z.re + (q - min p q) * rexp w.re) := by
  set m := min p q
  have hm : 0 ≤ m := le_min hp hq
  have hsplit : ((q : ℂ) * cexp w) • v - ((p : ℂ) * cexp z) • u =
      ((m : ℂ) * cexp z) • (v - u) + ((m : ℂ) * (cexp w - cexp z)) • v +
        ((((q - m : ℝ) : ℂ) * cexp w) • v - (((p - m : ℝ) : ℂ) * cexp z) • u) := by
    push_cast
    module
  -- the change of the factor and of the exponential on the common part
  have h₁ : ‖((m : ℂ) * cexp z) • (v - u)‖ = m * rexp z.re * ‖v - u‖ := by
    rw [norm_smul, norm_mul, norm_exp, Complex.norm_of_nonneg hm]
  have h₂ : ‖((m : ℂ) * (cexp w - cexp z)) • v‖ ≤
      M * (m * (‖w - z‖ * (rexp w.re + rexp z.re))) :=
    norm_ofReal_mul_smul_le hm (min_le_right p q) hv (norm_exp_sub_exp_le w z)
  -- the two excesses
  have h₃ : ‖(((q - m : ℝ) : ℂ) * cexp w) • v‖ ≤ M * ((q - m) * rexp w.re) :=
    norm_ofReal_mul_smul_le (sub_nonneg.2 (min_le_right p q)) (sub_le_self q hm) hv (norm_exp w).le
  have h₄ : ‖(((p - m : ℝ) : ℂ) * cexp z) • u‖ ≤ M * ((p - m) * rexp z.re) :=
    norm_ofReal_mul_smul_le (sub_nonneg.2 (min_le_left p q)) (sub_le_self p hm) hu (norm_exp z).le
  rw [hsplit]
  refine (norm_add₃_le.trans (add_le_add (add_le_add h₁.le h₂)
    ((norm_sub_le _ _).trans (add_le_add h₃ h₄)))).trans_eq ?_
  ring

/-! ### The integrals -/

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p q : Ω → ℝ}

section RealExponent

variable {S T : Ω → ℝ} {D : ℝ}

/-- The shell integral of `lem:quantitative-tools`(ii) is finite if the integrals of the two runs
are. -/
theorem integrable_abs_sub_mul_exp (hpm : AEMeasurable p μ) (hqm : AEMeasurable q μ)
    (hSm : AEMeasurable S μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hq : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hST : ∀ᵐ x ∂μ, 0 < p x + q x → |T x - S x| ≤ D)
    (hpS : Integrable (fun x ↦ p x * rexp (S x)) μ)
    (hqT : Integrable (fun x ↦ q x * rexp (T x)) μ) :
    Integrable (fun x ↦ |q x - p x| * rexp (S x)) μ := by
  have hm : AEMeasurable (fun x ↦ |q x - p x|) μ :=
    continuous_abs.measurable.comp_aemeasurable (hqm.sub hpm)
  refine (hpS.add (hqT.const_mul (rexp D))).mono' (hm.mul hSm.exp).aestronglyMeasurable ?_
  filter_upwards [hp, hq, hST] with x hpx hqx hx
  rw [Real.norm_of_nonneg (by positivity)]
  have h₁ : |q x - p x| ≤ q x + p x := by
    simpa only [abs_of_nonneg, hpx, hqx] using abs_sub (q x) (p x)
  have h₂ : q x * rexp (S x) ≤ rexp D * (q x * rexp (T x)) := by
    rcases hqx.eq_or_lt with h₀ | h₀
    · simp [← h₀]
    rw [mul_left_comm, ← Real.exp_add]
    gcongr
    linarith [neg_le_of_abs_le (hx (by positivity))]
  calc |q x - p x| * rexp (S x) ≤ (q x + p x) * rexp (S x) := by gcongr
    _ ≤ p x * rexp (S x) + rexp D * (q x * rexp (T x)) := by linarith

/-- The integral of the common part `min p q` of two cutoffs is finite if that of `p` is. -/
theorem integrable_min_mul_exp (hpm : AEMeasurable p μ) (hqm : AEMeasurable q μ)
    (hSm : AEMeasurable S μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hq : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hpS : Integrable (fun x ↦ p x * rexp (S x)) μ) :
    Integrable (fun x ↦ min (p x) (q x) * rexp (S x)) μ := by
  refine hpS.mono' ((hpm.min hqm).mul hSm.exp).aestronglyMeasurable ?_
  filter_upwards [hp, hq] with x hpx hqx
  rw [Real.norm_of_nonneg (by positivity)]
  gcongr
  exact min_le_left _ _

/-- The integral of the excess `p - min p q` of a cutoff is finite if that of `p` is. -/
theorem integrable_sub_min_mul_exp (hpm : AEMeasurable p μ) (hqm : AEMeasurable q μ)
    (hSm : AEMeasurable S μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hq : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hpS : Integrable (fun x ↦ p x * rexp (S x)) μ) :
    Integrable (fun x ↦ (p x - min (p x) (q x)) * rexp (S x)) μ := by
  simp only [sub_mul]
  exact hpS.sub (integrable_min_mul_exp hpm hqm hSm hp hq hpS)

/-- **Integrating** (Supplement, `lem:quantitative-tools`(ii), with a common factor): let `p, q ≥ 0`
and `|T - S| ≤ D` where `p + q > 0`, let `∫ p e^S` and `∫ q e^T` be finite, and let `‖f‖ ≤ 1`.  Then
`‖∫ q e^T f - ∫ p e^S f‖ ≤ (e^D - 1) ∫ p e^S + e^D ∫ |q - p| e^S`. -/
theorem norm_integral_mul_exp_smul_sub_le_of_abs_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : Ω → E} (hpm : AEMeasurable p μ) (hqm : AEMeasurable q μ)
    (hSm : AEMeasurable S μ) (hfm : AEStronglyMeasurable f μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hST : ∀ᵐ x ∂μ, 0 < p x + q x → |T x - S x| ≤ D)
    (hf : ∀ᵐ x ∂μ, ‖f x‖ ≤ 1) (hpS : Integrable (fun x ↦ p x * rexp (S x)) μ)
    (hqT : Integrable (fun x ↦ q x * rexp (T x)) μ) :
    ‖(∫ x, (q x * rexp (T x)) • f x ∂μ) - ∫ x, (p x * rexp (S x)) • f x ∂μ‖ ≤
      (rexp D - 1) * (∫ x, p x * rexp (S x) ∂μ) + rexp D * ∫ x, |q x - p x| * rexp (S x) ∂μ := by
  have hshell := integrable_abs_sub_mul_exp hpm hqm hSm hp hq hST hpS hqT
  have hsmul : ∀ {g : Ω → ℝ}, Integrable g μ → Integrable (fun x ↦ g x • f x) μ := fun {g} hg ↦
    hg.mono (hg.1.smul hfm) <| hf.mono fun x hx ↦ by
      simpa only [norm_smul] using mul_le_of_le_one_right (norm_nonneg (g x)) hx
  rw [← integral_sub (hsmul hqT) (hsmul hpS), ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hpS.const_mul _) (hshell.const_mul _)]
  refine norm_integral_le_of_norm_le ((hpS.const_mul _).add (hshell.const_mul _)) ?_
  filter_upwards [hp, hq, hST, hf] with x hpx hqx hx hfx
  rw [← sub_smul, norm_smul]
  exact (mul_le_of_le_one_right (norm_nonneg _) hfx).trans (abs_mul_exp_sub_mul_exp_le hpx hqx hx)

/-- **Integrating** (Supplement, `lem:quantitative-tools`(ii)): for `p, q ≥ 0` and `|T - S| ≤ D`
where `p + q > 0`, `|∫ q e^T - ∫ p e^S| ≤ (e^D - 1) ∫ p e^S + e^D ∫ |q - p| e^S` if `∫ p e^S` and
`∫ q e^T` are finite. -/
theorem abs_integral_mul_exp_sub_le_of_abs_sub_le (hpm : AEMeasurable p μ)
    (hqm : AEMeasurable q μ) (hSm : AEMeasurable S μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hST : ∀ᵐ x ∂μ, 0 < p x + q x → |T x - S x| ≤ D)
    (hpS : Integrable (fun x ↦ p x * rexp (S x)) μ)
    (hqT : Integrable (fun x ↦ q x * rexp (T x)) μ) :
    |(∫ x, q x * rexp (T x) ∂μ) - ∫ x, p x * rexp (S x) ∂μ| ≤
      (rexp D - 1) * (∫ x, p x * rexp (S x) ∂μ) + rexp D * ∫ x, |q x - p x| * rexp (S x) ∂μ := by
  simpa using norm_integral_mul_exp_smul_sub_le_of_abs_sub_le (f := fun _ ↦ (1 : ℝ)) hpm hqm hSm
    aestronglyMeasurable_const hp hq hST (by simp) hpS hqT

end RealExponent

section ComplexExponent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S T : Ω → ℂ} {f g : Ω → E} {M : ℝ}

/-- An integral `∫ p e^S f` converges absolutely if `∫ p e^{Re S}` does and `f` is bounded on the
support of `p ≥ 0`. -/
theorem integrable_ofReal_mul_exp_smul (hpm : AEMeasurable p μ) (hSm : AEMeasurable S μ)
    (hfm : AEStronglyMeasurable f μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hf : ∀ᵐ x ∂μ, p x ≠ 0 → ‖f x‖ ≤ M) (hpS : Integrable (fun x ↦ p x * rexp (S x).re) μ) :
    Integrable (fun x ↦ ((p x : ℂ) * cexp (S x)) • f x) μ := by
  refine (hpS.const_mul M).mono' ((((Complex.measurable_ofReal.comp_aemeasurable hpm).mul
    hSm.cexp).aestronglyMeasurable).smul hfm) ?_
  filter_upwards [hp, hf] with x hpx hfx
  exact Complex.norm_ofReal_mul_smul_le hpx le_rfl hfx (Complex.norm_exp _).le

/-- The integral `∫ p₀ e^{Re S} ‖g - f‖` of `eq:common-integral`, `p₀ = min p q`, is finite if
`∫ p e^{Re S}` is and `f`, `g` are bounded on the supports of `p`, `q`. -/
theorem integrable_min_mul_exp_mul_norm_sub (hpm : AEMeasurable p μ) (hqm : AEMeasurable q μ)
    (hSm : AEMeasurable S μ) (hfm : AEStronglyMeasurable f μ) (hgm : AEStronglyMeasurable g μ)
    (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hq : ∀ᵐ x ∂μ, 0 ≤ q x) (hf : ∀ᵐ x ∂μ, p x ≠ 0 → ‖f x‖ ≤ M)
    (hg : ∀ᵐ x ∂μ, q x ≠ 0 → ‖g x‖ ≤ M) (hpS : Integrable (fun x ↦ p x * rexp (S x).re) μ) :
    Integrable (fun x ↦ min (p x) (q x) * rexp (S x).re * ‖g x - f x‖) μ := by
  have hm : AEMeasurable (fun x ↦ min (p x) (q x)) μ := hpm.min hqm
  have hm₀ : ∀ᵐ x ∂μ, 0 ≤ min (p x) (q x) := by filter_upwards [hp, hq] with x using le_min
  have hi := integrable_min_mul_exp hpm hqm (measurable_re.comp_aemeasurable hSm) hp hq hpS
  have hf' : ∀ᵐ x ∂μ, min (p x) (q x) ≠ 0 → ‖f x‖ ≤ M := by
    filter_upwards [hf, hm₀] with x hfx hx h₀
    exact hfx ((hx.lt_of_ne' h₀).trans_le (min_le_left _ _)).ne'
  have hg' : ∀ᵐ x ∂μ, min (p x) (q x) ≠ 0 → ‖g x‖ ≤ M := by
    filter_upwards [hg, hm₀] with x hgx hx h₀
    exact hgx ((hx.lt_of_ne' h₀).trans_le (min_le_right _ _)).ne'
  refine ((integrable_ofReal_mul_exp_smul hm hSm hgm hm₀ hg' hi).sub
    (integrable_ofReal_mul_exp_smul hm hSm hfm hm₀ hf' hi)).norm.congr ?_
  filter_upwards [hm₀] with x hx
  rw [Pi.sub_apply, ← smul_sub, norm_smul, norm_mul, Complex.norm_exp, Complex.norm_of_nonneg hx]

/-- **The change of an integral on the common part and on the excesses** (Supplement,
`eq:common-integral`): let `p, q ≥ 0`, `p₀ = min p q`, let `f` and `g` be bounded by `M` on the
supports of `p` and `q`, and let `∫ p e^{Re S}`, `∫ q e^{Re T}` and
`∫ p₀ |T - S| (e^{Re S} + e^{Re T})` be finite.  Then `‖∫ q e^T g - ∫ p e^S f‖` is at most
`∫ p₀ e^{Re S} ‖g - f‖ + M ∫ p₀ |T - S| (e^{Re S} + e^{Re T})
  + M (∫ (p - p₀) e^{Re S} + ∫ (q - p₀) e^{Re T})`.

The finiteness `hcommon` of the third integral is needed: a divergent integral is `0` in Mathlib,
while in the source the bound is then empty.  The exponents `S`, `T` are functions on the whole
space, a.e. measurable; for the logarithms of the source, which are defined on the supports of `p`
and `q`, take any measurable extension, e.g. by `0`: the values off the supports do not enter. -/
theorem norm_integral_ofReal_mul_exp_smul_sub_le (hpm : AEMeasurable p μ) (hqm : AEMeasurable q μ)
    (hSm : AEMeasurable S μ) (hTm : AEMeasurable T μ) (hfm : AEStronglyMeasurable f μ)
    (hgm : AEStronglyMeasurable g μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hq : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hf : ∀ᵐ x ∂μ, p x ≠ 0 → ‖f x‖ ≤ M) (hg : ∀ᵐ x ∂μ, q x ≠ 0 → ‖g x‖ ≤ M)
    (hpS : Integrable (fun x ↦ p x * rexp (S x).re) μ)
    (hqT : Integrable (fun x ↦ q x * rexp (T x).re) μ)
    (hcommon : Integrable (fun x ↦
      min (p x) (q x) * ‖T x - S x‖ * (rexp (S x).re + rexp (T x).re)) μ) :
    ‖(∫ x, ((q x : ℂ) * cexp (T x)) • g x ∂μ) -
        ∫ x, ((p x : ℂ) * cexp (S x)) • f x ∂μ‖ ≤
      (∫ x, min (p x) (q x) * rexp (S x).re * ‖g x - f x‖ ∂μ) +
        M * (∫ x, min (p x) (q x) * ‖T x - S x‖ * (rexp (S x).re + rexp (T x).re) ∂μ) +
        M * ((∫ x, (p x - min (p x) (q x)) * rexp (S x).re ∂μ) +
          ∫ x, (q x - min (p x) (q x)) * rexp (T x).re ∂μ) := by
  -- the integrands on the right
  have h₁ := integrable_min_mul_exp_mul_norm_sub hpm hqm hSm hfm hgm hp hq hf hg hpS
  have hSre : AEMeasurable (fun x ↦ (S x).re) μ := measurable_re.comp_aemeasurable hSm
  have hTre : AEMeasurable (fun x ↦ (T x).re) μ := measurable_re.comp_aemeasurable hTm
  have h₂ := integrable_sub_min_mul_exp hpm hqm hSre hp hq hpS
  have h₃ := integrable_sub_min_mul_exp hqm hpm hTre hq hp hqT
  simp only [min_comm (q _) (p _)] at h₃
  have h₁₂ := h₁.fun_add (hcommon.const_mul M)
  have h₂₃ := (h₂.fun_add h₃).const_mul M
  rw [← integral_sub (integrable_ofReal_mul_exp_smul hqm hTm hgm hq hg hqT)
      (integrable_ofReal_mul_exp_smul hpm hSm hfm hp hf hpS),
    ← integral_add h₂ h₃, ← integral_const_mul, ← integral_const_mul,
    ← integral_add h₁ (hcommon.const_mul M), ← integral_add h₁₂ h₂₃]
  refine norm_integral_le_of_norm_le (h₁₂.fun_add h₂₃) ?_
  filter_upwards [hp, hq, hf, hg] with x hpx hqx hfx hgx
  exact Complex.norm_ofReal_mul_exp_smul_sub_le hpx hqx hfx hgx

/-- **The change of an integral with common bounds on the common part** (Supplement,
`eq:common-integral`, after taking the suprema of the differences): let `p, q ≥ 0`, let `f` and `g`
be bounded by `M` on the supports of `p` and `q`, and let `∫ p e^{Re S}` and `∫ q e^{Re T}` be
finite.  If `‖T - S‖ ≤ D` and `‖g - f‖ ≤ B` where neither `p` nor `q` vanishes, then
`‖∫ q e^T g - ∫ p e^S f‖` is at most
`(B + M D) ∫ p e^{Re S} + M D ∫ q e^{Re T} + M (∫ (p - q)⁺ e^{Re S} + ∫ (q - p)⁺ e^{Re T})`.

The nonnegative bounds `D` and `B` apply only on the common support.  Each excess keeps its own
exponential, so the exponents themselves need no bound.  If `M < 0`, the support bounds on the
nonnegative norms of `f` and `g` force both cutoffs to vanish a.e. -/
theorem norm_integral_ofReal_mul_exp_smul_sub_le_of_common_bounds {D B : ℝ}
    (hD : 0 ≤ D) (hB : 0 ≤ B) (hpm : AEMeasurable p μ) (hqm : AEMeasurable q μ)
    (hSm : AEMeasurable S μ) (hTm : AEMeasurable T μ) (hfm : AEStronglyMeasurable f μ)
    (hgm : AEStronglyMeasurable g μ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x) (hq : ∀ᵐ x ∂μ, 0 ≤ q x)
    (hf : ∀ᵐ x ∂μ, p x ≠ 0 → ‖f x‖ ≤ M) (hg : ∀ᵐ x ∂μ, q x ≠ 0 → ‖g x‖ ≤ M)
    (hpS : Integrable (fun x ↦ p x * rexp (S x).re) μ)
    (hqT : Integrable (fun x ↦ q x * rexp (T x).re) μ)
    (hST : ∀ᵐ x ∂μ, p x ≠ 0 → q x ≠ 0 → ‖T x - S x‖ ≤ D)
    (hfg : ∀ᵐ x ∂μ, p x ≠ 0 → q x ≠ 0 → ‖g x - f x‖ ≤ B) :
    ‖(∫ x, ((q x : ℂ) * cexp (T x)) • g x ∂μ) -
        ∫ x, ((p x : ℂ) * cexp (S x)) • f x ∂μ‖ ≤
      (B + M * D) * (∫ x, p x * rexp (S x).re ∂μ) +
        M * D * (∫ x, q x * rexp (T x).re ∂μ) +
        M * ((∫ x, (p x - q x)⁺ * rexp (S x).re ∂μ) +
          ∫ x, (q x - p x)⁺ * rexp (T x).re ∂μ) := by
  have hSre : AEMeasurable (fun x ↦ (S x).re) μ := measurable_re.comp_aemeasurable hSm
  have hTre : AEMeasurable (fun x ↦ (T x).re) μ := measurable_re.comp_aemeasurable hTm
  have hdom : Integrable (fun x ↦ D * (p x * rexp (S x).re + q x * rexp (T x).re)) μ :=
    (hpS.fun_add hqT).const_mul D
  -- the two differences on the common part
  have hexp : ∀ᵐ x ∂μ, min (p x) (q x) * ‖T x - S x‖ * (rexp (S x).re + rexp (T x).re) ≤
      D * (p x * rexp (S x).re + q x * rexp (T x).re) := by
    filter_upwards [hp, hq, hST] with x hpx hqx hx
    calc min (p x) (q x) * ‖T x - S x‖ * (rexp (S x).re + rexp (T x).re)
        ≤ min (p x) (q x) * D * (rexp (S x).re + rexp (T x).re) := by
          gcongr ?_ * _
          exact Real.min_mul_le_min_mul_of_ne_zero hpx hqx hx
      _ = D * (min (p x) (q x) * rexp (S x).re + min (p x) (q x) * rexp (T x).re) := by ring
      _ ≤ _ := by
          gcongr
          exacts [min_le_left _ _, min_le_right _ _]
  have hfac : ∀ᵐ x ∂μ, min (p x) (q x) * rexp (S x).re * ‖g x - f x‖ ≤
      B * (p x * rexp (S x).re) := by
    filter_upwards [hp, hq, hfg] with x hpx hqx hx
    calc min (p x) (q x) * rexp (S x).re * ‖g x - f x‖
        = min (p x) (q x) * ‖g x - f x‖ * rexp (S x).re := by ring
      _ ≤ p x * B * rexp (S x).re := by
          gcongr ?_ * _
          exact (Real.min_mul_le_min_mul_of_ne_zero hpx hqx hx).trans
            (mul_le_mul_of_nonneg_right (min_le_left _ _) hB)
      _ = B * (p x * rexp (S x).re) := by ring
  have hcommon : Integrable (fun x ↦
      min (p x) (q x) * ‖T x - S x‖ * (rexp (S x).re + rexp (T x).re)) μ := by
    refine hdom.mono' (((hpm.min hqm).mul (hTm.sub hSm).norm).mul
      (hSre.exp.add hTre.exp)).aestronglyMeasurable ?_
    filter_upwards [hp, hq, hexp] with x hpx hqx hx
    rwa [Real.norm_of_nonneg (by positivity)]
  -- the two integrals over the common part
  have h₁ := integral_mono_ae
    (integrable_min_mul_exp_mul_norm_sub hpm hqm hSm hfm hgm hp hq hf hg hpS) (hpS.const_mul B) hfac
  have h₂ := integral_mono_ae (hcommon.const_mul M) (hdom.const_mul M) (by
    filter_upwards [hf, hg, hexp] with x hfx hgx hx
    by_cases hm : 0 ≤ M
    · exact mul_le_mul_of_nonneg_left hx hm
    · have hpx : p x = 0 := of_not_not fun h ↦ hm ((norm_nonneg _).trans (hfx h))
      have hqx : q x = 0 := of_not_not fun h ↦ hm ((norm_nonneg _).trans (hgx h))
      simp [hpx, hqx])
  rw [integral_const_mul] at h₁
  rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_add hpS hqT] at h₂
  have h := norm_integral_ofReal_mul_exp_smul_sub_le hpm hqm hSm hTm hfm hgm hp hq hf hg hpS hqT
    hcommon
  have hpos (a b : ℝ) : a - min a b = (a - b)⁺ := by rw [inf_eq_sub_posPart_sub, sub_sub_cancel]
  have hpos' (a b : ℝ) : b - min a b = (b - a)⁺ := by rw [min_comm, hpos]
  simp only [hpos, hpos'] at h
  linarith only [h, h₁, h₂]

end ComplexExponent

end MeasureTheory
