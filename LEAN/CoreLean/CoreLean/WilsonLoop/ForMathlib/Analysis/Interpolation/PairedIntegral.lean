module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.PairedReadings
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Complex.ExpMulProd
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving

/-!
# The interpolation distance of an integral

An integral `∫ e^S ∏ f_i dμ` of readings against a measure which is common to the two runs has an
interpolation distance which is linear in those of the exponent `S` and of the insertions `f_i`:
`D_θ(∫ e^S ∏ f_i dμ) ≤ 2 e L₀ m (D_θ(S) + ∑ D_θ(f_i) / m_i)`, where `L₀` bounds `∫ e^{Re S} dμ` at
every test, `‖f_i‖ ≤ m_i` and `m = ∏ m_i`.  This is `eq:integral-distance` of the Supplement, whose
constant `2 e²` is larger.

## Main definitions

* `expProdIntegral μ s b p`: the integral `∫ e^{s(p, x)} ∏ b_i(p, x) dμ(x)`.
* `IntegralReadings μ V₀ V W Q Q'`: the spaces of approximants and the real paired readings of the
  integrand and of the integral are compatible with integration.

## Main statements

* `norm_integral_exp_mul_prod_sub_le`: the difference of two such integrals, near two reference
  exponents.
* `pairedDist_integral_le`: `eq:integral-distance`.

## Implementation notes

The tests of the integrand are the pairs `(p, x)` of a test `p` of the integral and a point `x` of
the integration space.  The density `p₀` of the source is part of `μ`.  At a real paired reading
`(p, p')` the substitution of the source is a map `τ` which preserves `μ`; it may depend on
`(p, p')`.

The exponent `S` is a bounded function on the tests, since `D_θ(S)` is finite in the source only for
such an `S`.  If there is a test, the bound of `∫ e^{Re S} dμ` then forces `μ` to be finite, of mass
at most `L₀ e^{‖S‖}`.  So an unbounded weight which is common to the two runs, such as a Gaussian,
goes into `μ` and not into `S`.

In Mathlib the file would stand next to `Mathlib/MeasureTheory/Integral/Bochner/`.

## References

Supplement, `eq:integral-distance`, `eq:common-integral`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [Fintype ι]

/-- `e^{u₀} ∏ (m_i (1 + u_i)) ≤ e ∏ m_i` for `u₀ + ∑ u_i ≤ 1`. -/
private theorem exp_mul_prod_mul_one_add_le {u₀ : ℝ} {m u : ι → ℝ} (hm : ∀ i, 0 ≤ m i)
    (hu : ∀ i, 0 ≤ u i) (h1 : u₀ + ∑ i, u i ≤ 1) :
    Real.exp u₀ * ∏ i, m i * (1 + u i) ≤ Real.exp 1 * ∏ i, m i := by
  have hm' : 0 ≤ ∏ i, m i := prod_nonneg fun i _ ↦ hm i
  calc Real.exp u₀ * ∏ i, m i * (1 + u i)
      = Real.exp u₀ * (∏ i, (1 + u i)) * ∏ i, m i := by rw [prod_mul_distrib]; ring
    _ ≤ Real.exp u₀ * Real.exp (∑ i, u i) * ∏ i, m i := by
        gcongr
        exact Real.prod_one_add_le_exp_sum _ hu
    _ ≤ Real.exp 1 * ∏ i, m i := by
        rw [← Real.exp_add]
        gcongr

/-- Integrability of `e^s ∏ b_i` for bounded insertions and an exponential with a majorant. -/
private theorem integrable_exp_mul_prod {s : X → ℂ} {b : ι → X → ℂ} {H : X → ℝ} {c : ι → ℝ}
    (hs : AEStronglyMeasurable s μ) (hb : ∀ i, AEStronglyMeasurable (b i) μ)
    (hH : Integrable H μ) (hsH : ∀ x, Real.exp (s x).re ≤ H x) (hbc : ∀ i x, ‖b i x‖ ≤ c i) :
    Integrable (fun x ↦ Complex.exp (s x) * ∏ i, b i x) μ := by
  refine (hH.mul_const (∏ i, c i)).mono' ((Complex.continuous_exp.comp_aestronglyMeasurable hs).mul
    (Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦ hb i)) (.of_forall fun x ↦ ?_)
  rw [norm_mul, Complex.norm_exp, norm_prod]
  exact mul_le_mul (hsH x) (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i _ ↦ hbc i x)
    (prod_nonneg fun _ _ ↦ norm_nonneg _) ((Real.exp_pos _).le.trans (hsH x))

/-- **The difference of two integrals `∫ e^{s_k} ∏ b_{k,i} dμ`** (Supplement, the proof of
`eq:integral-distance`).  The exponents `s_k` are within `u₀` of reference exponents with real
parts `σ_k`, the insertions `b_{k,i}` exceed `m_i` by the factor `1 + u_i` at most, and
`u₀ + ∑ u_i ≤ 1`.  Then differences `δ` of the exponents and `m_i d_i` of the insertions cost
`2 e L₀ (∏ m_i) (δ + ∑ d_i)`. -/
theorem norm_integral_exp_mul_prod_sub_le {s₁ s₂ : X → ℂ} {b₁ b₂ : ι → X → ℂ} {σ₁ σ₂ : X → ℝ}
    {L₀ u₀ δ : ℝ} {m u d : ι → ℝ} (hs₁ : AEStronglyMeasurable s₁ μ)
    (hs₂ : AEStronglyMeasurable s₂ μ) (hb₁ : ∀ i, AEStronglyMeasurable (b₁ i) μ)
    (hb₂ : ∀ i, AEStronglyMeasurable (b₂ i) μ) (hσ₁ : Integrable (fun x ↦ Real.exp (σ₁ x)) μ)
    (hσ₂ : Integrable (fun x ↦ Real.exp (σ₂ x)) μ) (hL₁ : ∫ x, Real.exp (σ₁ x) ∂μ ≤ L₀)
    (hL₂ : ∫ x, Real.exp (σ₂ x) ∂μ ≤ L₀) (hm : ∀ i, 0 ≤ m i) (hu : ∀ i, 0 ≤ u i)
    (hd : ∀ i, 0 ≤ d i) (hδ : 0 ≤ δ) (h1 : u₀ + ∑ i, u i ≤ 1)
    (hsσ₁ : ∀ x, (s₁ x).re ≤ σ₁ x + u₀) (hsσ₂ : ∀ x, (s₂ x).re ≤ σ₂ x + u₀)
    (hbm₁ : ∀ i x, ‖b₁ i x‖ ≤ m i * (1 + u i)) (hbm₂ : ∀ i x, ‖b₂ i x‖ ≤ m i * (1 + u i))
    (hs : ∀ x, ‖s₁ x - s₂ x‖ ≤ δ) (hb : ∀ i x, ‖b₁ i x - b₂ i x‖ ≤ m i * d i) :
    ‖∫ x, Complex.exp (s₁ x) * ∏ i, b₁ i x ∂μ - ∫ x, Complex.exp (s₂ x) * ∏ i, b₂ i x ∂μ‖ ≤
      2 * Real.exp 1 * L₀ * (∏ i, m i) * (δ + ∑ i, d i) := by
  have hΔ : 0 ≤ δ + ∑ i, d i := add_nonneg hδ (sum_nonneg fun i _ ↦ hd i)
  have hc : 0 ≤ ∏ i, m i * (1 + u i) :=
    prod_nonneg fun i _ ↦ mul_nonneg (hm i) (by linarith [hu i])
  have hL₀ : 0 ≤ L₀ := (integral_nonneg fun _ ↦ (Real.exp_pos _).le).trans hL₁
  have hH : Integrable (fun x ↦ Real.exp u₀ * (Real.exp (σ₁ x) + Real.exp (σ₂ x))) μ :=
    (hσ₁.add hσ₂).const_mul _
  have hexp {z : ℂ} {a y : ℝ} (hz : z.re ≤ a + u₀) (ha : Real.exp a ≤ y) :
      Real.exp z.re ≤ Real.exp u₀ * y := by
    refine (Real.exp_le_exp.2 hz).trans ?_
    rw [Real.exp_add, mul_comm]
    gcongr
  have hH₁ (x) := hexp (hsσ₁ x) (le_add_of_nonneg_right (Real.exp_pos (σ₂ x)).le)
  have hH₂ (x) := hexp (hsσ₂ x) (le_add_of_nonneg_left (Real.exp_pos (σ₁ x)).le)
  have hbd (i x) : ‖b₁ i x - b₂ i x‖ ≤ m i * (1 + u i) * d i :=
    (hb i x).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (hm i) (by linarith [hu i])) (hd i))
  rw [← integral_sub (integrable_exp_mul_prod hs₁ hb₁ hH hH₁ hbm₁)
    (integrable_exp_mul_prod hs₂ hb₂ hH hH₂ hbm₂)]
  calc _ ≤ ∫ x, Real.exp u₀ * (Real.exp (σ₁ x) + Real.exp (σ₂ x)) *
          ((∏ i, m i * (1 + u i)) * (δ + ∑ i, d i)) ∂μ := by
        refine norm_integral_le_of_norm_le (hH.mul_const _) (.of_forall fun x ↦ ?_)
        rw [← mul_assoc]
        exact Complex.norm_exp_mul_prod_sub_le univ (hH₁ x) (hH₂ x) (hs x) (fun i _ ↦ hbm₁ i x)
          (fun i _ ↦ hbm₂ i x) fun i _ ↦ hbd i x
    _ = (∫ x, Real.exp (σ₁ x) ∂μ + ∫ x, Real.exp (σ₂ x) ∂μ) *
          (Real.exp u₀ * ∏ i, m i * (1 + u i)) * (δ + ∑ i, d i) := by
        rw [integral_mul_const, integral_const_mul, integral_add hσ₁ hσ₂]
        ring
    _ ≤ (L₀ + L₀) * (Real.exp 1 * ∏ i, m i) * (δ + ∑ i, d i) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul (add_le_add hL₁ hL₂)
          (exp_mul_prod_mul_one_add_le hm hu h1) (mul_nonneg (Real.exp_pos _).le hc)
          (add_nonneg hL₀ hL₀)) hΔ
    _ = _ := by ring

/-- `‖∫ e^s ∏ b_i dμ‖ ≤ L₀ ∏ m_i` if `∫ e^{Re s} dμ ≤ L₀` and `‖b_i‖ ≤ m_i`. -/
theorem norm_integral_exp_mul_prod_le {s : X → ℂ} {b : ι → X → ℂ} {L₀ : ℝ} {m : ι → ℝ}
    (hs : Integrable (fun x ↦ Real.exp (s x).re) μ) (hL : ∫ x, Real.exp (s x).re ∂μ ≤ L₀)
    (hm : ∀ i, 0 ≤ m i) (hb : ∀ i x, ‖b i x‖ ≤ m i) :
    ‖∫ x, Complex.exp (s x) * ∏ i, b i x ∂μ‖ ≤ L₀ * ∏ i, m i := by
  have hm' : 0 ≤ ∏ i, m i := prod_nonneg fun i _ ↦ hm i
  refine (norm_integral_le_of_norm_le (hs.mul_const (∏ i, m i)) (.of_forall fun x ↦ ?_)).trans ?_
  · rw [norm_mul, Complex.norm_exp, norm_prod]
    gcongr with i
    exact hb i x
  · rw [integral_mul_const]
    gcongr

section PairedDist

variable {P : Type*}

/-- **The integral `∫ e^{s(p, x)} ∏ b_i(p, x) dμ(x)`** at the test `p` (Supplement,
`eq:integral-distance`, with the density `p₀` in `μ`). -/
noncomputable def expProdIntegral (μ : Measure X) (s : lp (fun _ : P × X ↦ ℂ) ∞)
    (b : ι → lp (fun _ : P × X ↦ ℂ) ∞) (p : P) : ℂ :=
  ∫ x, Complex.exp (s (p, x)) * ∏ i, b i (p, x) ∂μ

/-- **Readings which can be integrated** (Supplement, "Comparison on Real and Complex Arguments").
The approximants of the exponent (`V₀`) and of the insertions (`V i`) are measurable in the
integration variable, integration maps them to the approximants `W` of the integral, and at every
real paired reading in `Q` a substitution which preserves `μ` gives real paired readings of the
integrand, in `Q'`. -/
structure IntegralReadings (μ : Measure X) (V₀ : Submodule ℂ (lp (fun _ : P × X ↦ ℂ) ∞))
    (V : ι → Submodule ℂ (lp (fun _ : P × X ↦ ℂ) ∞)) (W : Submodule ℂ (lp (fun _ : P ↦ ℂ) ∞))
    (Q : Set (P × P)) (Q' : Set ((P × X) × (P × X))) : Prop where
  /-- The substitution at a real paired reading; it may depend on the pair. -/
  exists_measurePreserving : ∀ p p', (p, p') ∈ Q →
    ∃ τ : X → X, MeasurePreserving τ μ μ ∧ ∀ x, ((p, x), (p', τ x)) ∈ Q'
  /-- The approximants of the exponent are measurable in the integration variable. -/
  aestronglyMeasurable_exponent : ∀ s ∈ V₀, ∀ p, AEStronglyMeasurable (fun x ↦ s (p, x)) μ
  /-- The approximants of the insertions are measurable in the integration variable. -/
  aestronglyMeasurable_insertion :
    ∀ i, ∀ b ∈ V i, ∀ p, AEStronglyMeasurable (fun x ↦ b (p, x)) μ
  /-- Integration gives an admissible approximant. -/
  exists_integral : ∀ (s : V₀) (b : ∀ i, V i),
    ∃ w ∈ W, ∀ p, w p = expProdIntegral μ s (fun i ↦ b i) p

variable {V₀ : Submodule ℂ (lp (fun _ : P × X ↦ ℂ) ∞)}
  {V : ι → Submodule ℂ (lp (fun _ : P × X ↦ ℂ) ∞)} {W : Submodule ℂ (lp (fun _ : P ↦ ℂ) ∞)}
  {Q : Set (P × P)} {Q' : Set ((P × X) × (P × X))} {θ L₀ t : ℝ} {m : ι → ℝ}

section Pointwise

variable {Y : Type*} {U : Submodule ℂ (lp (fun _ : Y ↦ ℂ) ∞)}

private theorem norm_apply_sub_apply_le (g h : U) (y : Y) :
    ‖(g : lp (fun _ : Y ↦ ℂ) ∞) y - (h : lp (fun _ : Y ↦ ℂ) ∞) y‖ ≤ ‖g - h‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero ((g - h : U) : lp (fun _ : Y ↦ ℂ) ∞) y

/-- The real part of an approximant exceeds that of the reading by the error at most. -/
private theorem re_apply_le_add (g h : U) (y : Y) : ((h : lp (fun _ : Y ↦ ℂ) ∞) y).re ≤
    ((g : lp (fun _ : Y ↦ ℂ) ∞) y).re + ‖g - h‖ := by
  have := (Complex.abs_re_le_norm _).trans (norm_apply_sub_apply_le g h y)
  rw [Complex.sub_re] at this
  linarith [neg_abs_le (((g : lp (fun _ : Y ↦ ℂ) ∞) y).re - ((h : lp (fun _ : Y ↦ ℂ) ∞) y).re)]

/-- An approximant exceeds the bound of the reading by the relative error at most. -/
private theorem norm_apply_le_mul_one_add {g h : U} {m : ℝ} (hm : 0 < m) (hg : ‖g‖ ≤ m) (y : Y) :
    ‖(h : lp (fun _ : Y ↦ ℂ) ∞) y‖ ≤ m * (1 + m⁻¹ * ‖g - h‖) := by
  rw [mul_add, mul_one, mul_inv_cancel_left₀ hm.ne']
  refine (lp.norm_apply_le_norm ENNReal.top_ne_zero _ y).trans ?_
  have := norm_le_insert' h g
  rw [norm_sub_rev] at this
  change ‖h‖ ≤ _
  linarith

end Pointwise

section Approximants

variable {S s : V₀} {f b : ∀ i, V i} {F w : W} (I : IntegralReadings μ V₀ V W Q Q')
  (hS : ∀ p, Integrable (fun x ↦ Real.exp ((S : lp (fun _ : P × X ↦ ℂ) ∞) (p, x)).re) μ)
  (hSL : ∀ p, ∫ x, Real.exp ((S : lp (fun _ : P × X ↦ ℂ) ∞) (p, x)).re ∂μ ≤ L₀)
  (hL₀ : 0 ≤ L₀) (hm : ∀ i, 0 < m i) (hf : ∀ i, ‖f i‖ ≤ m i)
  (hw : ∀ p, (w : lp (fun _ : P ↦ ℂ) ∞) p = expProdIntegral μ s (fun i ↦ b i) p)

include I hS hSL hL₀ hm hf hw

/-- If the approximants `s`, `b_i` are close to `S`, `f_i`, the integral of the approximants has a
small oscillation over the real paired readings. -/
private theorem pairedOsc_integral_le (h1 : ‖S - s‖ + ∑ i, (m i)⁻¹ * ‖f i - b i‖ ≤ 1) :
    pairedOsc W Q w ≤ 2 * Real.exp 1 * L₀ * (∏ i, m i) *
      (pairedOsc V₀ Q' s + ∑ i, (m i)⁻¹ * pairedOsc (V i) Q' (b i)) := by
  have hm₀ (i) : 0 ≤ m i := (hm i).le
  have hm' : 0 ≤ ∏ i, m i := prod_nonneg fun i _ ↦ hm₀ i
  have hu (i) : 0 ≤ (m i)⁻¹ * ‖f i - b i‖ := mul_nonneg (inv_nonneg.2 (hm₀ i)) (norm_nonneg _)
  have hv (i) : 0 ≤ (m i)⁻¹ * pairedOsc (V i) Q' (b i) :=
    mul_nonneg (inv_nonneg.2 (hm₀ i)) (apply_nonneg _ _)
  have hR : 0 ≤ pairedOsc V₀ Q' s + ∑ i, (m i)⁻¹ * pairedOsc (V i) Q' (b i) :=
    add_nonneg (apply_nonneg _ _) (sum_nonneg fun i _ ↦ hv i)
  have hs := I.aestronglyMeasurable_exponent s s.2
  have hb (i) := I.aestronglyMeasurable_insertion i (b i) (b i).2
  refine (pairedOsc_le_iff (by positivity)).2 fun p p' hpp ↦ ?_
  obtain ⟨τ, hτ, hτQ⟩ := I.exists_measurePreserving p p' hpp
  have hmeas : AEStronglyMeasurable (fun x ↦ Complex.exp ((s : lp (fun _ : P × X ↦ ℂ) ∞) (p', x)) *
      ∏ i, (b i : lp (fun _ : P × X ↦ ℂ) ∞) (p', x)) μ :=
    (Complex.continuous_exp.comp_aestronglyMeasurable (hs p')).mul
      (Finset.aestronglyMeasurable_fun_prod _ fun i _ ↦ hb i p')
  rw [hw p, hw p', expProdIntegral, expProdIntegral,
    ← hτ.integral_comp_of_aestronglyMeasurable hmeas]
  refine norm_integral_exp_mul_prod_sub_le (hs p) ((hs p').comp_measurePreserving hτ)
    (fun i ↦ hb i p) (fun i ↦ (hb i p').comp_measurePreserving hτ) (hS p)
    (hτ.integrable_comp_of_integrable (hS p')) (hSL p)
    ((hτ.integral_comp_of_aestronglyMeasurable (hS p').aestronglyMeasurable).trans_le (hSL p'))
    hm₀ hu hv (apply_nonneg _ _) h1 (fun x ↦ re_apply_le_add S s _) (fun x ↦ re_apply_le_add S s _)
    (fun i x ↦ norm_apply_le_mul_one_add (hm i) (hf i) _)
    (fun i x ↦ norm_apply_le_mul_one_add (hm i) (hf i) _)
    (fun x ↦ norm_sub_le_pairedOsc (hτQ x) s) fun i x ↦ ?_
  rw [mul_inv_cancel_left₀ (hm i).ne']
  exact norm_sub_le_pairedOsc (hτQ x) (b i)

variable (hF : ∀ p, (F : lp (fun _ : P ↦ ℂ) ∞) p = expProdIntegral μ S (fun i ↦ f i) p)

include hF

/-- If the approximants `s`, `b_i` are close to `S`, `f_i`, the integrals are close. -/
private theorem norm_integral_sub_le (h1 : ‖S - s‖ + ∑ i, (m i)⁻¹ * ‖f i - b i‖ ≤ 1) :
    ‖F - w‖ ≤ 2 * Real.exp 1 * L₀ * (∏ i, m i) *
      (‖S - s‖ + ∑ i, (m i)⁻¹ * ‖f i - b i‖) := by
  have hm₀ (i) : 0 ≤ m i := (hm i).le
  have hm' : 0 ≤ ∏ i, m i := prod_nonneg fun i _ ↦ hm₀ i
  have hu (i) : 0 ≤ (m i)⁻¹ * ‖f i - b i‖ := mul_nonneg (inv_nonneg.2 (hm₀ i)) (norm_nonneg _)
  have hM : 0 ≤ ∑ i, (m i)⁻¹ * ‖f i - b i‖ := sum_nonneg fun i _ ↦ hu i
  refine lp.norm_le_of_forall_le (by positivity) fun p ↦ ?_
  refine (congrArg norm (congrArg₂ (· - ·) (hF p) (hw p))).trans_le ?_
  refine norm_integral_exp_mul_prod_sub_le (I.aestronglyMeasurable_exponent S S.2 p)
    (I.aestronglyMeasurable_exponent s s.2 p)
    (fun i ↦ I.aestronglyMeasurable_insertion i (f i) (f i).2 p)
    (fun i ↦ I.aestronglyMeasurable_insertion i (b i) (b i).2 p) (hS p) (hS p) (hSL p) (hSL p)
    hm₀ hu hu (norm_nonneg _) h1 (fun x ↦ le_add_of_nonneg_right (norm_nonneg _))
    (fun x ↦ re_apply_le_add S s _)
    (fun i x ↦ ((lp.norm_apply_le_norm ENNReal.top_ne_zero _ _).trans (hf i)).trans
      (le_mul_of_one_le_right (hm₀ i) (by linarith [hu i])))
    (fun i x ↦ norm_apply_le_mul_one_add (hm i) (hf i) _)
    (fun x ↦ norm_apply_sub_apply_le S s _) fun i x ↦ ?_
  rw [mul_inv_cancel_left₀ (hm i).ne']
  exact norm_apply_sub_apply_le (f i) (b i) _

/-- One choice of approximants `s`, `b_i` bounds the K-functional of the integral. -/
private theorem kFunctional_integral_le_cost (ht : 0 ≤ t) :
    kFunctional (normSeminorm ℂ W) (pairedOsc W Q) t F ≤
      2 * Real.exp 1 * L₀ * (∏ i, m i) * ((‖S - s‖ + t * pairedOsc V₀ Q' s) +
        ∑ i, (m i)⁻¹ * (‖f i - b i‖ + t * pairedOsc (V i) Q' (b i))) := by
  have hm' : 0 ≤ ∏ i, m i := prod_nonneg fun i _ ↦ (hm i).le
  have hcost : (‖S - s‖ + t * pairedOsc V₀ Q' s) +
      ∑ i, (m i)⁻¹ * (‖f i - b i‖ + t * pairedOsc (V i) Q' (b i)) =
        (‖S - s‖ + ∑ i, (m i)⁻¹ * ‖f i - b i‖) +
          t * (pairedOsc V₀ Q' s + ∑ i, (m i)⁻¹ * pairedOsc (V i) Q' (b i)) := by
    simp only [mul_add, sum_add_distrib, mul_sum, mul_left_comm t]
    ring
  have hv : 0 ≤ pairedOsc V₀ Q' s + ∑ i, (m i)⁻¹ * pairedOsc (V i) Q' (b i) :=
    add_nonneg (apply_nonneg _ _) (sum_nonneg fun i _ ↦
      mul_nonneg (inv_nonneg.2 (hm i).le) (apply_nonneg _ _))
  rw [hcost]
  rcases le_total (‖S - s‖ + ∑ i, (m i)⁻¹ * ‖f i - b i‖) 1 with h1 | h1
  · have hM := norm_integral_sub_le I hS hSL hL₀ hm hf hw hF h1
    have hR := pairedOsc_integral_le I hS hSL hL₀ hm hf hw h1
    refine (kFunctional_le ht F w).trans
      ((add_le_add hM (mul_le_mul_of_nonneg_left hR ht)).trans_eq ?_)
    ring
  · -- The approximant zero suffices.
    have hFn : ‖F‖ ≤ L₀ * ∏ i, m i := lp.norm_le_of_forall_le (by positivity) fun p ↦
      (congrArg norm (hF p)).trans_le (norm_integral_exp_mul_prod_le (hS p) (hSL p)
        (fun i ↦ (hm i).le)
        fun i x ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero _ _).trans (hf i))
    refine (kFunctional_le_left ht F).trans (hFn.trans ?_)
    have he : 1 ≤ 2 * Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    calc L₀ * ∏ i, m i = 1 * (L₀ * ∏ i, m i) * 1 := by ring
      _ ≤ 2 * Real.exp 1 * (L₀ * ∏ i, m i) * ((‖S - s‖ + ∑ i, (m i)⁻¹ * ‖f i - b i‖) +
          t * (pairedOsc V₀ Q' s + ∑ i, (m i)⁻¹ * pairedOsc (V i) Q' (b i))) := by
        gcongr
        exact h1.trans (le_add_of_nonneg_right (mul_nonneg ht hv))
      _ = _ := by ring

end Approximants

/-- **The interpolation distance of an integral** (Supplement, `eq:integral-distance`):
`D_θ(∫ e^S ∏ f_i dμ) ≤ 2 e L₀ (∏ m_i) (D_θ(S) + ∑ D_θ(f_i) / m_i)`, where `L₀` bounds
`∫ e^{Re S} dμ` at every test and `m_i` bounds `f_i`.  The constant of the source is
`2 e² L₀ ∏ m_i`.

The exponent `S` is bounded, so `hS` forces `μ` to be finite if there is a test: a Gaussian weight
common to the two runs goes into `μ`. -/
theorem pairedDist_integral_le (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (I : IntegralReadings μ V₀ V W Q Q') (S : V₀) (f : ∀ i, V i) (hL₀ : 0 ≤ L₀)
    (hS : ∀ p, Integrable (fun x ↦ Real.exp ((S : lp (fun _ : P × X ↦ ℂ) ∞) (p, x)).re) μ)
    (hSL : ∀ p, ∫ x, Real.exp ((S : lp (fun _ : P × X ↦ ℂ) ∞) (p, x)).re ∂μ ≤ L₀)
    (hf : ∀ i, ‖f i‖ ≤ m i) (F : W)
    (hF : ∀ p, (F : lp (fun _ : P ↦ ℂ) ∞) p = expProdIntegral μ S (fun i ↦ f i) p) :
    pairedDist W Q θ F ≤ 2 * Real.exp 1 * L₀ * (∏ i, m i) *
      (pairedDist V₀ Q' θ S + ∑ i, pairedDist (V i) Q' θ (f i) / m i) := by
  have hm₀ (i) : 0 ≤ m i := (norm_nonneg _).trans (hf i)
  by_cases h0 : ∃ i, m i = 0
  · -- An insertion which vanishes.
    obtain ⟨i, hi⟩ := h0
    have hfi : f i = 0 := norm_le_zero_iff.1 (hi ▸ hf i)
    have hF0 : F = 0 := Subtype.ext <| lp.ext <| funext fun p ↦ by
      rw [hF p]
      simp [expProdIntegral, prod_eq_zero (mem_univ i), hfi]
    rw [hF0, prod_eq_zero (mem_univ i) hi, mul_zero, zero_mul, pairedDist_zero]
  push Not at h0
  have hm (i) : 0 < m i := (hm₀ i).lt_of_ne' (h0 i)
  have hC : 0 ≤ 2 * Real.exp 1 * L₀ * ∏ i, m i :=
    mul_nonneg (by positivity) (prod_nonneg fun i _ ↦ hm₀ i)
  set C := 2 * Real.exp 1 * L₀ * ∏ i, m i
  have hCm (i) : 0 ≤ C * (m i)⁻¹ := mul_nonneg hC (inv_nonneg.2 (hm₀ i))
  refine pairedDist_le fun t ht ↦ ?_
  -- The infima over the approximants, at fixed `t`.
  have hK : kFunctional (normSeminorm ℂ W) (pairedOsc W Q) t F ≤
      C * kFunctional (normSeminorm ℂ V₀) (pairedOsc V₀ Q') t S +
        ∑ i, C * (m i)⁻¹ * kFunctional (normSeminorm ℂ (V i)) (pairedOsc (V i) Q') t (f i) := by
    rw [← sub_le_iff_le_add']
    refine le_sum_mul_kFunctional hCm fun b ↦ ?_
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
    refine le_mul_kFunctional hC fun s ↦ ?_
    obtain ⟨w, hwW, hw⟩ := I.exists_integral s b
    rw [sub_le_iff_le_add]
    refine (kFunctional_integral_le_cost (w := ⟨w, hwW⟩) I hS hSL hL₀ hm hf hw hF
      ht.le).trans_eq ?_
    rw [mul_add, mul_sum]
    exact congrArg₂ _ rfl (sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm)
  calc _ ≤ C * (t ^ θ * pairedDist V₀ Q' θ S) +
        ∑ i, C * (m i)⁻¹ * (t ^ θ * pairedDist (V i) Q' θ (f i)) :=
        hK.trans <| add_le_add
          (mul_le_mul_of_nonneg_left (kFunctional_le_rpow_mul_pairedDist hθ ht.le S) hC)
          (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (kFunctional_le_rpow_mul_pairedDist hθ ht.le (f i)) (hCm i))
    _ = _ := by
        simp only [mul_add, mul_sum, div_eq_mul_inv]
        refine congrArg₂ _ (by ring) (sum_congr rfl fun i _ ↦ by ring)

end PairedDist
