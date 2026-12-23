import CoreLean.ActivityGauss
import CoreLean.AnalyticIntegral
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! # The conditioned Gaussian integral of an activity: bound and holomorphy

BALABAN_CORE.tex, `def:fluctuation-activities`(iv) and the step E of the proof of `lem:activity-term`. For a form `Q ∈ 𝒬`, a
source `v`, and a function `Φ` with values in a complex Banach space,
`condI Q v Φ = e^{-½⟨v, Q⁻¹v⟩}∫e^{-⟨A, v⟩}Φ(A) dν_Q(A)` (`eq:conditioned-term`).
* `condI_eq`: `condI Q v Φ = Z(Q, v)⁻¹∫e^{-½⟨A, QA⟩ - ⟨A, v⟩}Φ(A) dA`, `Z(Q, v)` the same integral with `Φ = 1`;
* `condI_le`: with the source `v = BX + r` and the numbers of `ActivityGauss`,
  `‖condI Q v Φ‖ ≤ We^{#ι(α + η)/q}e^{2(c₁ + c₂)|r|²}e^{|𝓜X|²}`, `c₁ = (α + η)/q²`, `c₂ = 1/(2q)`, `𝓜 = (√(2c₁)B₁, √(2(c₁ + c₂))B₂)`;
* `condI_integral_le`: the integral over `X` with the standard Gaussian measure exists and is at most
  `We^{#ι(α + η)/q}e^{2(c₁ + c₂)|r|²}e^{4t#ι}`, `t = 4(c₁b² + (c₁ + c₂)b₂²) ≤ ¼`;
* `condI_analytic`: the integral is holomorphic in parameters on which `Q`, `B`, `r`, `Φ` depend holomorphically. -/

open Matrix Complex MeasureTheory Real ProbabilityTheory WithLp Metric Set

noncomputable section

namespace CoreLean
namespace ComplexGauss

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The Gaussian integral with a source, `∫e^{-½⟨A, QA⟩ - ⟨A, v⟩}Φ(A) dA`. -/
def srcI (Q : Matrix ι ι ℂ) (v : ι → ℂ) (Φ : (ι → ℝ) → F) : F :=
  ∫ x, cexp (-(1 / 2) * qf Q x - cV x ⬝ᵥ v) • Φ x

/-- **`eq:conditioned-term`**: `e^{-½⟨v, Q⁻¹v⟩}∫e^{-⟨A, v⟩}Φ(A) dν_Q(A)`. -/
def condI (Q : Matrix ι ι ℂ) (v : ι → ℂ) (Φ : (ι → ℝ) → F) : F :=
  cexp (-(1 / 2) * (v ⬝ᵥ (Q⁻¹ *ᵥ v))) • ∫ x, (root Q * cexp (-(1 / 2) * qf Q x - cV x ⬝ᵥ v)) • Φ x

theorem Zv_ne {Q : Matrix ι ι ℂ} (hQ : Q ∈ QSet) (v : ι → ℂ) : Zv Q v ≠ 0 := by
  rw [Zv_eq hQ v]; exact mul_ne_zero (Zv_zero_ne hQ) (Complex.exp_ne_zero _)

theorem condI_eq {Q : Matrix ι ι ℂ} (hQ : Q ∈ QSet) (v : ι → ℂ) (Φ : (ι → ℝ) → F) :
    condI Q v Φ = (Zv Q v)⁻¹ • srcI Q v Φ := by
  have h1 : ∀ x : ι → ℝ, (root Q * cexp (-(1 / 2) * qf Q x - cV x ⬝ᵥ v)) • Φ x =
      root Q • (cexp (-(1 / 2) * qf Q x - cV x ⬝ᵥ v) • Φ x) := fun x => mul_smul _ _ _
  rw [condI, srcI]
  simp only [h1]
  rw [integral_smul, smul_smul]
  congr 1
  rw [Zv_eq hQ v, root, mul_inv, ← Complex.exp_neg, mul_comm]
  congr 2; ring

/-! ### The bound -/

/-- The operator `𝓜 = (√(2c₁)B₁, √(2(c₁ + c₂))B₂)`. -/
def srcM (B : Matrix ι ι' ℂ) (c₁ c₂ : ℝ) : Matrix (ι ⊕ ι) ι' ℝ :=
  fromRows (√(2 * c₁) • B.map Complex.re) (√(2 * (c₁ + c₂)) • B.map Complex.im)

omit [DecidableEq ι] in
lemma nsq_smul (c : ℝ) (x : ι → ℝ) : nsq (c • x) = c ^ 2 * nsq x := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

omit [DecidableEq ι] in
lemma nsq_add_le (x y : ι → ℝ) : nsq (x + y) ≤ 2 * nsq x + 2 * nsq y := by
  simp only [nsq, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  refine Finset.sum_le_sum fun i _ => ?_
  have := sq_nonneg (x i - y i)
  linarith only [this]

lemma nsq_srcM (B : Matrix ι ι' ℂ) {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (X : ι' → ℝ) :
    nsq (srcM B c₁ c₂ *ᵥ X) = 2 * c₁ * nsq (B.map Complex.re *ᵥ X) + 2 * (c₁ + c₂) * nsq (B.map Complex.im *ᵥ X) := by
  have h : nsq (srcM B c₁ c₂ *ᵥ X) = nsq (√(2 * c₁) • (B.map Complex.re *ᵥ X)) +
      nsq (√(2 * (c₁ + c₂)) • (B.map Complex.im *ᵥ X)) := by
    rw [srcM, fromRows_mulVec, ← smul_mulVec, ← smul_mulVec]
    exact Fintype.sum_sum_type _
  rw [h, nsq_smul, nsq_smul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]

lemma nsq_srcM_transpose (B : Matrix ι ι' ℂ) {c₁ c₂ b b₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hB : ∀ z, nsq ((B.map Complex.re)ᵀ *ᵥ z) ≤ b ^ 2 * nsq z) (hB₂ : ∀ z, nsq ((B.map Complex.im)ᵀ *ᵥ z) ≤ b₂ ^ 2 * nsq z)
    (z : ι ⊕ ι → ℝ) :
    nsq ((srcM B c₁ c₂)ᵀ *ᵥ z) ≤ 4 * (c₁ * b ^ 2 + (c₁ + c₂) * b₂ ^ 2) * nsq z := by
  have h : (srcM B c₁ c₂)ᵀ *ᵥ z = √(2 * c₁) • ((B.map Complex.re)ᵀ *ᵥ (z ∘ Sum.inl)) +
      √(2 * (c₁ + c₂)) • ((B.map Complex.im)ᵀ *ᵥ (z ∘ Sum.inr)) := by
    rw [srcM, transpose_fromRows, transpose_smul, transpose_smul, ← smul_mulVec, ← smul_mulVec]
    conv_lhs => rw [← Sum.elim_comp_inl_inr z]
    exact fromCols_mulVec_sumElim _ _ _ _
  have hz : nsq z = nsq (z ∘ Sum.inl) + nsq (z ∘ Sum.inr) := Fintype.sum_sum_type _
  have h1 := nsq_nonneg (z ∘ Sum.inl)
  have h2 := nsq_nonneg (z ∘ Sum.inr)
  have h3 := mul_le_mul_of_nonneg_left (hB (z ∘ Sum.inl)) (by positivity : 0 ≤ 2 * (2 * c₁))
  have h4 := mul_le_mul_of_nonneg_left (hB₂ (z ∘ Sum.inr)) (by positivity : 0 ≤ 2 * (2 * (c₁ + c₂)))
  rw [h]
  refine (nsq_add_le _ _).trans ?_
  rw [nsq_smul, nsq_smul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hz]
  have h5 : 0 ≤ c₁ * b ^ 2 * nsq (z ∘ Sum.inr) := by positivity
  have h6 : 0 ≤ (c₁ + c₂) * b₂ ^ 2 * nsq (z ∘ Sum.inl) := by positivity
  linarith only [h3, h4, h5, h6]

/-- The hypotheses on the form: `Q ∈ 𝒬`, `Re Q ≥ q`, `|Im Q| ≤ η`. -/
structure FormAt (Q : Matrix ι ι ℂ) (q η : ℝ) : Prop where
  mem : Q ∈ QSet
  low : ∀ x, q * nsq x ≤ x ⬝ᵥ (reM Q *ᵥ x)
  im : ∀ x, len (imM Q *ᵥ x) ≤ η * len x

/-- **The bound of the conditioned term** (see the module documentation). -/
theorem condI_le {Q : Matrix ι ι ℂ} {q α η W : ℝ} (hQ : FormAt Q q η) (hq : 0 < q) (hα : 0 ≤ α) (hαq : α ≤ q / 2)
    (hη : 0 ≤ η) (Φ : (ι → ℝ) → F) (hΦm : AEStronglyMeasurable Φ volume)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (1 / 2 * α * nsq x)) (B : Matrix ι ι' ℂ) (r : ι → ℂ) (X : ι' → ℝ) :
    ‖condI Q (B *ᵥ cV X + r) Φ‖ ≤ W * Real.exp (Fintype.card ι * ((α + η) / q)) *
      Real.exp (2 * ((α + η) / q ^ 2 + 1 / (2 * q)) * (nsq (reV r) + nsq (imV r))) *
        Real.exp (nsq (srcM B ((α + η) / q ^ 2) (1 / (2 * q)) *ᵥ X)) := by
  have hW : 0 ≤ W := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hΦ 0)) (Real.exp_pos _)
  obtain ⟨hR, hdet⟩ := det_ratio_le hQ.mem hq hα hαq hη hQ.low hQ.im
  obtain ⟨v, hv⟩ : ∃ v, v = B *ᵥ cV X + r := ⟨_, rfl⟩
  have h1 := (complex_gaussian_bound hQ.mem hR Φ hΦm hΦ v).2
  have h2 := exponent_le hQ.mem hq hα hαq hη hQ.low hQ.im v
  have hc₁ : 0 ≤ (α + η) / q ^ 2 := by positivity
  have hc₂ : 0 ≤ 1 / (2 * q) := by positivity
  generalize (α + η) / q ^ 2 = c₁ at hc₁ h2 ⊢
  generalize 1 / (2 * q) = c₂ at hc₂ h2 ⊢
  have hv1 : reV v = B.map Complex.re *ᵥ X + reV r := by
    rw [hv]; funext i
    simp only [reV, Pi.add_apply, mulVec, dotProduct, map_apply, Complex.add_re, Complex.re_sum, Complex.re_mul_ofReal]
  have hv2 : imV v = B.map Complex.im *ᵥ X + imV r := by
    rw [hv]; funext i
    simp only [imV, Pi.add_apply, mulVec, dotProduct, map_apply, Complex.add_im, Complex.im_sum, Complex.im_mul_ofReal]
  have h3 := mul_le_mul_of_nonneg_left (nsq_add_le (B.map Complex.re *ᵥ X) (reV r)) hc₁
  have h4 := mul_le_mul_of_nonneg_left (nsq_add_le (B.map Complex.im *ᵥ X) (imV r)) (add_nonneg hc₁ hc₂)
  rw [← hv1] at h3
  rw [← hv2] at h4
  have h5 := mul_nonneg hc₂ (nsq_nonneg (reV r))
  rw [← hv, condI, norm_smul, Complex.norm_exp]
  have h6 : (-(1 / 2) * (v ⬝ᵥ (Q⁻¹ *ᵥ v))).re = -(1 / 2 * (v ⬝ᵥ (Q⁻¹ *ᵥ v))).re := by
    rw [← Complex.neg_re]; congr 1; ring
  rw [h6]
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le).trans ?_
  have h7 := mul_le_mul_of_nonneg_left hdet hW
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc (W * _)]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hW (Real.exp_pos _).le)
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  rw [nsq_srcM B hc₁ hc₂ X]
  linarith only [h2, h3, h4, h5]

/-! ### Holomorphy -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

lemma re_qf_eq (Q : Matrix ι ι ℂ) (x : ι → ℝ) : (qf Q x).re = x ⬝ᵥ (reM Q *ᵥ x) := re_qf Q x

/-- `∫e^{-½⟨A, QA⟩ - ⟨A, v⟩}Φ(A) dA` is holomorphic in parameters. -/
theorem srcI_analytic {O : Set E} (hO : IsOpen O) {Q : E → Matrix ι ι ℂ} {v : E → ι → ℂ} {Φ : E → (ι → ℝ) → F}
    {q α W : ℝ} (hq : 0 < q) (hαq : α ≤ q / 2) (hQl : ∀ p ∈ O, ∀ x, q * nsq x ≤ x ⬝ᵥ (reM (Q p) *ᵥ x))
    (hQ : ∀ i j, AnalyticOnNhd ℂ (fun p => Q p i j) O) (hv : ∀ i, AnalyticOnNhd ℂ (fun p => v p i) O)
    (hΦ : ∀ x, AnalyticOnNhd ℂ (fun p => Φ p x) O) (hΦm : ∀ p ∈ O, AEStronglyMeasurable (Φ p) volume)
    (hΦb : ∀ p ∈ O, ∀ x, ‖Φ p x‖ ≤ W * Real.exp (1 / 2 * α * nsq x)) :
    AnalyticOnNhd ℂ (fun p => srcI (Q p) (v p) (Φ p)) O := by
  intro p₀ hp₀
  have hW : 0 ≤ W := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hΦb p₀ hp₀ 0)) (Real.exp_pos _)
  have hvc : ContinuousAt v p₀ := continuousAt_pi.2 fun i => (hv i p₀ hp₀).continuousAt
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (hO.mem_nhds hp₀) (hvc.norm.preimage_mem_nhds (Iio_mem_nhds (lt_add_one ‖v p₀‖))))
  obtain ⟨V, hV⟩ : ∃ V, V = ‖v p₀‖ + 1 := ⟨_, rfl⟩
  refine AnalyticIntegral.analyticAt_integral (M := fun x => W * (Real.exp (Fintype.card ι * (V ^ 2 / (q / 2))) *
    ∏ i, Real.exp (-(q / 2 / 4) * x i ^ 2))) hR (Filter.Eventually.of_forall fun x p hp => ?_)
    (Filter.Eventually.of_forall fun x p hp => ?_) ((integrable_dom (half_pos hq) _).const_mul W) fun p hp => ?_
  · have hpO := (hball hp).1
    refine AnalyticAt.smul (AnalyticAt.cexp ?_) (hΦ x p hpO)
    refine (analyticAt_const.mul ?_).sub ?_
    · simp only [qf, dotProduct, mulVec]
      exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
        (Finset.analyticAt_fun_sum _ fun j _ => (hQ i j p hpO).mul analyticAt_const)
    · simp only [dotProduct]
      exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hv i p hpO)
  · have hpO := (hball hp).1
    have hpV : ‖v p‖ ≤ V := hV ▸ (hball hp).2.le
    rw [norm_smul, Complex.norm_exp]
    have h1 : (-(1 / 2) * qf (Q p) x - cV x ⬝ᵥ v p).re ≤ -(1 / 2) * (q * nsq x) + V * l1 x := by
      have h2 : (-(1 / 2) * qf (Q p) x).re = -(1 / 2) * (qf (Q p) x).re := by
        rw [show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
      have h3 := (Complex.abs_re_le_norm _).trans (norm_dot_le x (v p))
      have h4 := mul_le_mul_of_nonneg_left hpV (l1_nonneg x)
      have h5 := hQl p hpO x
      rw [Complex.sub_re, h2, re_qf]
      linarith only [neg_abs_le (cV x ⬝ᵥ v p).re, h3, h4, h5]
    refine (mul_le_mul (Real.exp_le_exp.2 h1) (hΦb p hpO x) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 ?_).trans (dom_le (half_pos hq) V x)) hW
    have h6 := mul_le_mul_of_nonneg_right hαq (nsq_nonneg x)
    linarith only [h6]
  · have hpO := (hball hp).1
    refine AEStronglyMeasurable.smul (Continuous.aestronglyMeasurable ?_) (hΦm p hpO)
    simp only [qf, dotProduct, mulVec]
    fun_prop

/-- `X ↦ condI Q (BX + r) Φ` is continuous. -/
theorem condI_continuous {Q : Matrix ι ι ℂ} {q α W : ℝ} (hQm : Q ∈ QSet) (hq : 0 < q) (hαq : α ≤ q / 2)
    (hQl : ∀ x, q * nsq x ≤ x ⬝ᵥ (reM Q *ᵥ x)) (Φ : (ι → ℝ) → F) (hΦm : AEStronglyMeasurable Φ volume)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (1 / 2 * α * nsq x)) (B : Matrix ι ι' ℂ) (r : ι → ℂ) :
    Continuous fun X : ι' → ℝ => condI Q (B *ᵥ cV X + r) Φ := by
  have hsrc : Continuous fun v : ι → ℂ => srcI Q v Φ := by
    rw [← continuousOn_univ]
    exact (srcI_analytic (E := ι → ℂ) isOpen_univ (Q := fun _ => Q) (v := fun v => v) (Φ := fun _ => Φ) hq hαq
      (fun _ _ => hQl) (fun _ _ _ _ => analyticAt_const)
      (fun i p _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt p)
      (fun _ _ _ => analyticAt_const) (fun _ _ => hΦm) (fun _ _ => hΦ)).continuousOn
  have hmul : Continuous fun X : ι' → ℝ => B *ᵥ cV X + r := by
    refine continuous_pi fun i => ?_
    show Continuous fun X : ι' → ℝ => ∑ j, B i j * (X j : ℂ) + r i
    fun_prop
  have hZ : Continuous fun v : ι → ℂ => (Zv Q v)⁻¹ := by
    have h1 : ∀ v : ι → ℂ, (Zv Q v)⁻¹ = (Zv Q 0 * cexp (1 / 2 * (v ⬝ᵥ (Q⁻¹ *ᵥ v))))⁻¹ := fun v => by rw [Zv_eq hQm v]
    simp only [h1]
    refine Continuous.inv₀ (continuous_const.mul (Complex.continuous_exp.comp ?_)) fun v =>
      mul_ne_zero (Zv_zero_ne hQm) (Complex.exp_ne_zero _)
    simp only [dotProduct, mulVec]
    fun_prop
  simp only [condI_eq hQm]
  exact (hZ.comp hmul).smul (hsrc.comp hmul)

/-- **The integral over the standard Gaussian field** (see the module documentation). -/
theorem condI_integral_le {Q : Matrix ι ι ℂ} {q α η W b b₂ t : ℝ} (hQ : FormAt Q q η) (hq : 0 < q) (hα : 0 ≤ α)
    (hαq : α ≤ q / 2) (hη : 0 ≤ η) (Φ : (ι → ℝ) → F) (hΦm : AEStronglyMeasurable Φ volume)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (1 / 2 * α * nsq x)) (B : Matrix ι ι' ℂ) (r : ι → ℂ)
    (hB : ∀ z, nsq ((B.map Complex.re)ᵀ *ᵥ z) ≤ b ^ 2 * nsq z) (hB₂ : ∀ z, nsq ((B.map Complex.im)ᵀ *ᵥ z) ≤ b₂ ^ 2 * nsq z)
    (ht : 4 * ((α + η) / q ^ 2 * b ^ 2 + ((α + η) / q ^ 2 + 1 / (2 * q)) * b₂ ^ 2) ≤ t) (ht4 : t ≤ 1 / 4) :
    Integrable (fun X => condI Q (B *ᵥ cV X + r) Φ) (gam ι') ∧
      ‖∫ X, condI Q (B *ᵥ cV X + r) Φ ∂(gam ι')‖ ≤ W * Real.exp (Fintype.card ι * ((α + η) / q)) *
        Real.exp (2 * ((α + η) / q ^ 2 + 1 / (2 * q)) * (nsq (reV r) + nsq (imV r))) *
          Real.exp (4 * t * Fintype.card ι) := by
  have hle := condI_le hQ hq hα hαq hη Φ hΦm hΦ B r
  have hcont := condI_continuous hQ.mem hq hαq hQ.low Φ hΦm hΦ B r
  have hW : 0 ≤ W := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hΦ 0)) (Real.exp_pos _)
  have hc₁ : 0 ≤ (α + η) / q ^ 2 := by positivity
  have hc₂ : 0 ≤ 1 / (2 * q) := by positivity
  generalize (α + η) / q ^ 2 = c₁ at hc₁ ht hle ⊢
  generalize 1 / (2 * q) = c₂ at hc₂ ht hle ⊢
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hM : ∀ z, nsq ((srcM B c₁ c₂)ᵀ *ᵥ z) ≤ t * nsq z := fun z =>
    (nsq_srcM_transpose B hc₁ hc₂ hB hB₂ z).trans (mul_le_mul_of_nonneg_right ht (nsq_nonneg z))
  have hl := lintegral_exp_nsq (srcM B c₁ c₂) ht0 ht4 hM
  have hGc : Continuous fun X : ι' → ℝ => Real.exp (nsq (srcM B c₁ c₂ *ᵥ X)) := by
    simp only [nsq, mulVec, dotProduct]; fun_prop
  have hGi : Integrable (fun X : ι' → ℝ => Real.exp (nsq (srcM B c₁ c₂ *ᵥ X))) (gam ι') := by
    refine ⟨hGc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun X => (Real.exp_pos _).le)]
    exact hl.trans_lt ENNReal.ofReal_lt_top
  have hGl : ∫ X, Real.exp (nsq (srcM B c₁ c₂ *ᵥ X)) ∂(gam ι') ≤ Real.exp (4 * t * Fintype.card ι) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
      ofReal_integral_eq_lintegral_ofReal hGi (Filter.Eventually.of_forall fun X => (Real.exp_pos _).le)]
    refine hl.trans_eq ?_
    rw [Fintype.card_sum]; push_cast; congr 2; ring
  refine ⟨(hGi.const_mul _).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall hle), ?_⟩
  refine (norm_integral_le_of_norm_le (hGi.const_mul _) (Filter.Eventually.of_forall hle)).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hGl (by positivity)

/-- **Holomorphy of the integral of the conditioned term** (see the module documentation). -/
theorem condI_integral_analytic {O : Set E} (hO : IsOpen O) {Q : E → Matrix ι ι ℂ} {B : E → Matrix ι ι' ℂ}
    {r : E → ι → ℂ} {Φ : E → (ι → ℝ) → F} {q α η W b b₂ t ϱ : ℝ} (hQ : ∀ p ∈ O, FormAt (Q p) q η) (hq : 0 < q)
    (hα : 0 ≤ α) (hαq : α ≤ q / 2) (hη : 0 ≤ η) (hΦm : ∀ p ∈ O, AEStronglyMeasurable (Φ p) volume)
    (hΦ : ∀ p ∈ O, ∀ x, ‖Φ p x‖ ≤ W * Real.exp (1 / 2 * α * nsq x))
    (hB : ∀ p ∈ O, ∀ z, nsq (((B p).map Complex.re)ᵀ *ᵥ z) ≤ b ^ 2 * nsq z)
    (hB₂ : ∀ p ∈ O, ∀ z, nsq (((B p).map Complex.im)ᵀ *ᵥ z) ≤ b₂ ^ 2 * nsq z)
    (hr : ∀ p ∈ O, nsq (reV (r p)) + nsq (imV (r p)) ≤ ϱ)
    (ht : 4 * ((α + η) / q ^ 2 * b ^ 2 + ((α + η) / q ^ 2 + 1 / (2 * q)) * b₂ ^ 2) ≤ t) (ht4 : t ≤ 1 / 4)
    (hQa : ∀ i j, AnalyticOnNhd ℂ (fun p => Q p i j) O) (hBa : ∀ i j, AnalyticOnNhd ℂ (fun p => B p i j) O)
    (hra : ∀ i, AnalyticOnNhd ℂ (fun p => r p i) O) (hΦa : ∀ x, AnalyticOnNhd ℂ (fun p => Φ p x) O) :
    AnalyticOnNhd ℂ (fun p => ∫ X, condI (Q p) (B p *ᵥ cV X + r p) (Φ p) ∂(gam ι')) O := by
  intro p₀ hp₀
  have hW : 0 ≤ W := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hΦ p₀ hp₀ 0)) (Real.exp_pos _)
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 hO p₀ hp₀
  have hc₁ : 0 ≤ (α + η) / q ^ 2 := by positivity
  have hc₂ : 0 ≤ 1 / (2 * q) := by positivity
  have hle := fun p (hp : p ∈ O) => condI_le (hQ p hp) hq hα hαq hη (Φ p) (hΦm p hp) (hΦ p hp) (B p) (r p)
  generalize (α + η) / q ^ 2 = c₁ at hc₁ ht hle
  generalize 1 / (2 * q) = c₂ at hc₂ ht hle
  have ht0 : 0 ≤ t := le_trans (by positivity) ht
  have hM : ∀ p ∈ O, ∀ X, nsq (srcM (B p) c₁ c₂ *ᵥ X) ≤ t * nsq X := fun p hp X => by
    have hT := fun z => (nsq_srcM_transpose (B p) hc₁ hc₂ (hB p hp) (hB₂ p hp) z).trans
      (mul_le_mul_of_nonneg_right ht (nsq_nonneg z))
    obtain ⟨Y, hY⟩ : ∃ Y, Y = srcM (B p) c₁ c₂ *ᵥ X := ⟨_, rfl⟩
    rw [← hY]
    -- `|Y|² = ⟨X, 𝓜ᵀY⟩ ≤ |X|·√t|Y|`
    have h1 : nsq Y = X ⬝ᵥ ((srcM (B p) c₁ c₂)ᵀ *ᵥ Y) := by
      rw [nsq_eq_dot]
      conv_lhs => rw [hY]
      rw [mulVec_transpose, dotProduct_comm X, ← dotProduct_mulVec, hY, dotProduct_comm]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ X ((srcM (B p) c₁ c₂)ᵀ *ᵥ Y)
    have h3 : nsq Y ^ 2 ≤ nsq X * (t * nsq Y) := by
      refine (le_of_eq (by rw [h1]; rfl)).trans (h2.trans ?_)
      exact mul_le_mul_of_nonneg_left (hT Y) (Finset.sum_nonneg fun i _ => sq_nonneg _)
    rcases (nsq_nonneg Y).eq_or_lt with h | h
    · rw [← h]; exact mul_nonneg ht0 (Finset.sum_nonneg fun i _ => sq_nonneg _)
    · exact le_of_mul_le_mul_left (by linarith only [h3] : nsq Y * nsq Y ≤ nsq Y * (t * nsq X)) h
  refine AnalyticIntegral.analyticAt_integral (M := fun X => W * Real.exp (Fintype.card ι * ((α + η) / q)) *
    Real.exp (2 * (c₁ + c₂) * ϱ) * Real.exp (t * nsq X)) hR (Filter.Eventually.of_forall fun X p hp => ?_)
    (Filter.Eventually.of_forall fun X p hp => (hle p (hball hp) X).trans ?_) ((exp_nsq ht0 ht4).1.const_mul _)
    fun p hp => (condI_continuous (hQ p (hball hp)).mem hq hαq (hQ p (hball hp)).low (Φ p) (hΦm p (hball hp))
      (hΦ p (hball hp)) (B p) (r p)).aestronglyMeasurable
  · have hpO := hball hp
    have hva : ∀ i, AnalyticOnNhd ℂ (fun p => (B p *ᵥ cV X + r p) i) O := fun i p hp => by
      show AnalyticAt ℂ (fun p => ∑ j, B p i j * (X j : ℂ) + r p i) p
      exact (Finset.analyticAt_fun_sum _ fun j _ => (hBa i j p hp).mul analyticAt_const).add (hra i p hp)
    have h1 : AnalyticAt ℂ (fun p => (Zv (Q p) (B p *ᵥ cV X + r p))⁻¹ • srcI (Q p) (B p *ᵥ cV X + r p) (Φ p)) p := by
      refine AnalyticAt.smul (AnalyticAt.inv ?_ (Zv_ne (hQ p hpO).mem _)) (srcI_analytic hO hq hαq
        (fun p hp => (hQ p hp).low) hQa hva hΦa hΦm hΦ p hpO)
      have h2 := srcI_analytic (F := ℂ) hO (Φ := fun _ _ => (1 : ℂ)) (α := 0) (W := 1) hq (half_pos hq).le
        (fun p hp => (hQ p hp).low) hQa hva (fun _ _ _ => analyticAt_const) (fun _ _ => aestronglyMeasurable_const)
        (fun _ _ x => by simp) p hpO
      exact h2.congr (Filter.Eventually.of_forall fun p => by simp only [srcI, smul_eq_mul, mul_one]; rfl)
    refine h1.congr ?_
    filter_upwards [hO.mem_nhds hpO] with p' hp'
    exact (condI_eq (hQ p' hp').mem _ _).symm
  · refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
      (Real.exp_le_exp.2 (hM p (hball hp) X)) (Real.exp_pos _).le (by positivity)
    exact mul_le_mul_of_nonneg_left (hr p (hball hp)) (by positivity)

end ComplexGauss
end CoreLean

end
