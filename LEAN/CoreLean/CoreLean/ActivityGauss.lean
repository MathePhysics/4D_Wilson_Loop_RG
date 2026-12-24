module

public import CoreLean.GaussCond
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

@[expose] public section

/-! # The conditioned Gaussian integral at a complex form (step E of the proof of `lem:activity-term`)

BALABAN_CORE.tex, `lem:activity-term`, the step "The Gaussian integrals", and the source of `lem:data-mean`(iii). For a
symmetric complex form `Q = Q₁ + iQ₂` on `ℝ^ι` with `Q₁ ≥ q > 0` and `|Q₂x| ≤ η|x|`, a source `v = BX + r`, `B = B₁ + iB₂`,
and a function `Φ` with `‖Φ(A)‖ ≤ We^{½α|A|²}`, `α ≤ q/2`:
* `exponent_le`: `½⟨v₁, (Q₁ - α)⁻¹v₁⟩ - ½Re⟨v, Q⁻¹v⟩ ≤ (α + η)q⁻²|v|² + (2q)⁻¹|v₂|²`. With `w = Q⁻¹v` and `u = (Q₁ - α)⁻¹v₁`,
  `Q₁(u - w₁) = αu - Q₂w₂`, `Q₁w₂ = v₂ - Q₂w₁`, and `Re⟨w̄, v⟩ ≥ q|w|²`.
* `det_ratio_le`: `|det Q|^{½}det(Q₁ - α)^{-½} ≤ e^{#ι(α + η)/q}`, the eigenvalues of `(Q₁ - α)⁻¹Q` being at most
  `1 + 2(α + η)/q` in modulus.
* `lintegral_exp_nsq`: `∫e^{|MX|²}dμ₀(X) ≤ e^{2t#m}` for a matrix with `m` rows and `|M^Tz|² ≤ t|z|²`, `t ≤ ¼`: `e^{|y|²}` is the
  integral of `e^{√2⟨y, z⟩}` over the standard Gaussian `z ∈ ℝ^m`, and the two integrals are exchanged.
* `conditioned_bound`: the bound of `∫e^{-½⟨v, Q⁻¹v⟩}∫e^{-⟨A, v⟩}Φ(A)dν_Q(A)dμ₀(X)`. -/

open Matrix Complex MeasureTheory Real ProbabilityTheory WithLp
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean
namespace ComplexGauss

variable {ι ι' κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [Fintype κ]

/-- The Euclidean length. -/
def len (x : ι → ℝ) : ℝ := √(nsq x)

lemma len_nonneg (x : ι → ℝ) : 0 ≤ len x := Real.sqrt_nonneg _

lemma len_sq (x : ι → ℝ) : len x ^ 2 = nsq x := Real.sq_sqrt (nsq_nonneg x)

lemma nsq_eq_dot (x : ι → ℝ) : nsq x = x ⬝ᵥ x := Finset.sum_congr rfl fun i _ => sq (x i)

/-- Cauchy–Schwarz. -/
lemma dot_le_len (x y : ι → ℝ) : x ⬝ᵥ y ≤ len x * len y := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  refine (le_abs_self _).trans (Real.abs_le_sqrt h |>.trans (Real.sqrt_mul (nsq_nonneg x) _).le)

lemma len_add_le (x y : ι → ℝ) : len (x + y) ≤ len x + len y := by
  refine Real.sqrt_le_iff.2 ⟨add_nonneg (len_nonneg x) (len_nonneg y), ?_⟩
  have h : nsq (x + y) = nsq x + 2 * (x ⬝ᵥ y) + nsq y := by
    simp only [nsq_eq_dot, add_dotProduct, dotProduct_add, dotProduct_comm y x]; ring
  have h1 := dot_le_len x y
  have h2 := len_sq x
  have h3 := len_sq y
  calc nsq (x + y) = nsq x + 2 * (x ⬝ᵥ y) + nsq y := h
    _ ≤ len x ^ 2 + 2 * (len x * len y) + len y ^ 2 := by linarith only [h1, h2, h3]
    _ = (len x + len y) ^ 2 := by ring

lemma len_smul (c : ℝ) (x : ι → ℝ) : len (c • x) = |c| * len x := by
  have h : nsq (c • x) = c ^ 2 * nsq x := by
    simp only [nsq, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [len, h, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, len]

lemma len_neg (x : ι → ℝ) : len (-x) = len x := by
  have h := len_smul (-1) x
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h

/-- A form with `⟨x, Px⟩ ≥ q|x|²` has `q|x| ≤ |Px|`. -/
lemma len_le_of_lower {P : Matrix ι ι ℝ} {q : ℝ} (hq : 0 < q) (hP : ∀ x, q * nsq x ≤ x ⬝ᵥ (P *ᵥ x)) (x : ι → ℝ) :
    len x ≤ len (P *ᵥ x) / q := by
  rw [le_div_iff₀ hq]
  rcases (len_nonneg x).eq_or_lt with h | h
  · rw [← h, zero_mul]; exact len_nonneg _
  · have h1 := (hP x).trans (dot_le_len x _)
    rw [← len_sq] at h1
    exact le_of_mul_le_mul_left (by linarith only [h1] : len x * (len x * q) ≤ len x * len (P *ᵥ x)) h

/-- The imaginary part of a complex vector. -/
def imV (v : ι → ℂ) : ι → ℝ := fun i => (v i).im

/-- **The exponent of the conditioned integral** (see the module documentation). -/
theorem exponent_le {Q : Matrix ι ι ℂ} (hQ : Q ∈ QSet) {q α η : ℝ} (hq : 0 < q) (hα : 0 ≤ α) (hαq : α ≤ q / 2)
    (hη : 0 ≤ η) (hQ1 : ∀ x, q * nsq x ≤ x ⬝ᵥ (reM Q *ᵥ x)) (hQ2 : ∀ x, len (imM Q *ᵥ x) ≤ η * len x) (v : ι → ℂ) :
    1 / 2 * (reV v ⬝ᵥ ((reM Q - α • 1)⁻¹ *ᵥ reV v)) - (1 / 2 * (v ⬝ᵥ (Q⁻¹ *ᵥ v))).re ≤
      (α + η) / q ^ 2 * (nsq (reV v) + nsq (imV v)) + 1 / (2 * q) * nsq (imV v) := by
  have hR : ∀ x, q / 2 * nsq x ≤ x ⬝ᵥ ((reM Q - α • 1) *ᵥ x) := fun x => by
    have h1 := hQ1 x
    have h2 := mul_le_mul_of_nonneg_right hαq (nsq_nonneg x)
    rw [sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← nsq_eq_dot]
    linarith only [h1, h2]
  have hRd : (reM Q - α • 1).det ≠ 0 := fun h => by
    obtain ⟨x, hx, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have h1 := hR x
    rw [hx0, dotProduct_zero] at h1
    have h2 : 0 < nsq x := lt_of_le_of_ne (nsq_nonneg x) fun h0 => hx (by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).1 h0.symm i (Finset.mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.1 this)
    linarith only [h1, mul_pos (half_pos hq) h2]
  obtain ⟨u, hu⟩ : ∃ u, u = (reM Q - α • 1)⁻¹ *ᵥ reV v := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = Q⁻¹ *ᵥ v := ⟨_, rfl⟩
  have hRu : (reM Q - α • 1) *ᵥ u = reV v := by
    rw [hu, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hRd), one_mulVec]
  have hQw : Q *ᵥ w = v := by
    rw [hw, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_ne_zero hQ)), one_mulVec]
  obtain ⟨w₁, hw₁⟩ : ∃ y, y = reV w := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂⟩ : ∃ y, y = imV w := ⟨_, rfl⟩
  obtain ⟨v₁, hv₁⟩ : ∃ y, y = reV v := ⟨_, rfl⟩
  obtain ⟨v₂, hv₂⟩ : ∃ y, y = imV v := ⟨_, rfl⟩
  have e1 : v₁ = reM Q *ᵥ w₁ - imM Q *ᵥ w₂ := by
    rw [hv₁, ← hQw, hw₁, hw₂]; funext i
    simp only [reV, imV, mulVec, dotProduct, reM, imM, map_apply, Complex.re_sum, Complex.mul_re, Pi.sub_apply,
      Finset.sum_sub_distrib]
  have e2 : v₂ = reM Q *ᵥ w₂ + imM Q *ᵥ w₁ := by
    rw [hv₂, ← hQw, hw₁, hw₂]; funext i
    simp only [reV, imV, mulVec, dotProduct, reM, imM, map_apply, Complex.im_sum, Complex.mul_im, Pi.add_apply,
      Finset.sum_add_distrib]
  have hre : (v ⬝ᵥ w).re = v₁ ⬝ᵥ w₁ - v₂ ⬝ᵥ w₂ := by
    rw [hv₁, hv₂, hw₁, hw₂]
    simp only [dotProduct, reV, imV, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
  rw [← hw, ← hu, ← hv₁, ← hv₂, show ((1 / 2 : ℂ) * (v ⬝ᵥ w)).re = 1 / 2 * (v ⬝ᵥ w).re by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul], hre]
  rw [← hv₁] at hRu
  -- the length `V` of `v`
  obtain ⟨V, hV⟩ : ∃ V, V = √(nsq v₁ + nsq v₂) := ⟨_, rfl⟩
  have hV0 : 0 ≤ V := hV ▸ Real.sqrt_nonneg _
  have hVsq : V ^ 2 = nsq v₁ + nsq v₂ := hV ▸ Real.sq_sqrt (add_nonneg (nsq_nonneg _) (nsq_nonneg _))
  have hv1V : len v₁ ≤ V := hV ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_right (nsq_nonneg _))
  have hv2V : len v₂ ≤ V := hV ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_left (nsq_nonneg _))
  -- `|w| ≤ |v|/q`
  have hsym2 : w₁ ⬝ᵥ (imM Q *ᵥ w₂) = w₂ ⬝ᵥ (imM Q *ᵥ w₁) := by
    have h : (imM Q)ᵀ = imM Q := by rw [← imM_transpose, hQ.1]
    rw [dotProduct_comm, dot_mulVec_real, h]
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = √(nsq w₁ + nsq w₂) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := hΛ ▸ Real.sqrt_nonneg _
  have hΛsq : Λ ^ 2 = nsq w₁ + nsq w₂ := hΛ ▸ Real.sq_sqrt (add_nonneg (nsq_nonneg _) (nsq_nonneg _))
  have hw1Λ : len w₁ ≤ Λ := hΛ ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_right (nsq_nonneg _))
  have hw2Λ : len w₂ ≤ Λ := hΛ ▸ Real.sqrt_le_sqrt (le_add_of_nonneg_left (nsq_nonneg _))
  have hΛV : Λ ≤ V / q := by
    rw [le_div_iff₀ hq]
    rcases hΛ0.eq_or_lt with h | h
    · rw [← h, zero_mul]; exact hV0
    · have h1 : w₁ ⬝ᵥ v₁ + w₂ ⬝ᵥ v₂ = w₁ ⬝ᵥ (reM Q *ᵥ w₁) + w₂ ⬝ᵥ (reM Q *ᵥ w₂) := by
        rw [e1, e2, dotProduct_sub, dotProduct_add, hsym2]; ring
      have h2 := hQ1 w₁
      have h3 := hQ1 w₂
      have h4 : len w₁ * len v₁ + len w₂ * len v₂ ≤ Λ * V := by
        rw [hΛ, hV, ← Real.sqrt_mul (add_nonneg (nsq_nonneg _) (nsq_nonneg _))]
        refine Real.le_sqrt_of_sq_le ?_
        rw [← len_sq w₁, ← len_sq w₂, ← len_sq v₁, ← len_sq v₂]
        have := sq_nonneg (len w₁ * len v₂ - len w₂ * len v₁)
        linarith only [this]
      have h5 : Λ * (Λ * q) ≤ Λ * V := by
        have h6 := dot_le_len w₁ v₁
        have h7 := dot_le_len w₂ v₂
        have h8 : Λ * (Λ * q) = q * nsq w₁ + q * nsq w₂ := by rw [← mul_add, ← hΛsq]; ring
        linarith only [h1, h2, h3, h4, h6, h7, h8]
      exact le_of_mul_le_mul_left h5 h
  -- `u - w₁` and `w₂`
  have hu1 : len u ≤ V / (q / 2) := (len_le_of_lower (half_pos hq) hR u).trans (by
    rw [hRu]; exact div_le_div_of_nonneg_right hv1V (half_pos hq).le)
  have hd1 : len (u - w₁) ≤ (α * (V / (q / 2)) + η * (V / q)) / q := by
    refine (len_le_of_lower hq hQ1 _).trans (div_le_div_of_nonneg_right ?_ hq.le)
    have h1 : reM Q *ᵥ (u - w₁) = α • u + -(imM Q *ᵥ w₂) := by
      have h2 : reM Q *ᵥ u - α • u = reM Q *ᵥ w₁ - imM Q *ᵥ w₂ := by
        rw [← e1, ← hRu, sub_mulVec, smul_mulVec, one_mulVec]
      rw [mulVec_sub]
      linear_combination (exp := 1) h2
    rw [h1]
    refine (len_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [len_smul, abs_of_nonneg hα]; exact mul_le_mul_of_nonneg_left hu1 hα
    · rw [len_neg]; exact (hQ2 _).trans (mul_le_mul_of_nonneg_left (hw2Λ.trans hΛV) hη)
  have hd2 : len w₂ ≤ (len v₂ + η * (V / q)) / q := by
    refine (len_le_of_lower hq hQ1 _).trans (div_le_div_of_nonneg_right ?_ hq.le)
    have h1 : reM Q *ᵥ w₂ = v₂ + -(imM Q *ᵥ w₁) := by rw [e2]; abel
    rw [h1]
    refine (len_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [len_neg]; exact (hQ2 _).trans (mul_le_mul_of_nonneg_left (hw1Λ.trans hΛV) hη)
  -- the sum
  have h1 : v₁ ⬝ᵥ u - v₁ ⬝ᵥ w₁ ≤ V * ((α * (V / (q / 2)) + η * (V / q)) / q) := by
    rw [← dotProduct_sub]
    exact (dot_le_len _ _).trans (mul_le_mul hv1V hd1 (len_nonneg _) hV0)
  have h2 : v₂ ⬝ᵥ w₂ ≤ len v₂ * (len v₂ / q) + V * (η * (V / q) / q) := by
    refine (dot_le_len _ _).trans ((mul_le_mul_of_nonneg_left hd2 (len_nonneg _)).trans ?_)
    rw [add_div, mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hv2V (by positivity))
  have h3 : V * ((α * (V / (q / 2)) + η * (V / q)) / q) + V * (η * (V / q) / q) = 2 * ((α + η) / q ^ 2 * V ^ 2) := by
    field_simp; ring
  have h4 : len v₂ * (len v₂ / q) = 2 * (1 / (2 * q) * nsq v₂) := by rw [← len_sq]; field_simp
  rw [← hVsq]
  linarith only [h1, h2, h3, h4]

/-! ### The determinants -/

lemma nsq_pos_of_ne {x : ι → ℝ} (hx : x ≠ 0) : 0 < nsq x := lt_of_le_of_ne (nsq_nonneg x) fun h0 => hx (by
  funext i
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (x i)).1 h0.symm i (Finset.mem_univ i)
  exact pow_eq_zero_iff two_ne_zero |>.1 this)

/-- `⟨w̄, Pw⟩ = ⟨w₁, Pw₁⟩ + ⟨w₂, Pw₂⟩` for a real symmetric `P`. -/
lemma star_dot_real {P : Matrix ι ι ℝ} (hP : Pᵀ = P) (w : ι → ℂ) :
    star w ⬝ᵥ (cM P *ᵥ w) = ((reV w ⬝ᵥ (P *ᵥ reV w) + imV w ⬝ᵥ (P *ᵥ imV w) : ℝ) : ℂ) := by
  have hw : w = cV (reV w) + Complex.I • cV (imV w) := by
    funext i; simp only [reV, imV, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]; exact (Complex.re_add_im (w i)).symm
  have hs : star w = cV (reV w) - Complex.I • cV (imV w) := by
    funext i
    simp only [Pi.star_apply, reV, imV, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    apply Complex.ext <;> simp [reV, imV]
  have hx : imV w ⬝ᵥ (P *ᵥ reV w) = reV w ⬝ᵥ (P *ᵥ imV w) := by
    rw [dotProduct_comm, dot_mulVec_real, hP]
  rw [hs, show cM P *ᵥ w = cM P *ᵥ (cV (reV w) + Complex.I • cV (imV w)) from congrArg _ hw]
  generalize reV w = a at hx ⊢
  generalize imV w = b at hx ⊢
  rw [mulVec_add, mulVec_smul, ← cV_mulVec, ← cV_mulVec]
  simp only [sub_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, dot_cV, smul_eq_mul, hx]
  push_cast
  linear_combination (-((b ⬝ᵥ (P *ᵥ b) : ℝ) : ℂ)) * Complex.I_sq

/-- **The ratio of the determinants** (see the module documentation). -/
theorem det_ratio_le {Q : Matrix ι ι ℂ} (hQ : Q ∈ QSet) {q α η : ℝ} (hq : 0 < q) (hα : 0 ≤ α) (hαq : α ≤ q / 2)
    (hη : 0 ≤ η) (hQ1 : ∀ x, q * nsq x ≤ x ⬝ᵥ (reM Q *ᵥ x)) (hQ2 : ∀ x, len (imM Q *ᵥ x) ≤ η * len x) :
    (reM Q - α • 1).PosDef ∧
      Real.sqrt ‖Q.det‖ / Real.sqrt (reM Q - α • 1).det ≤ Real.exp (Fintype.card ι * ((α + η) / q)) := by
  obtain ⟨R, hR⟩ : ∃ R, R = reM Q - α • (1 : Matrix ι ι ℝ) := ⟨_, rfl⟩
  have hRl : ∀ x, q / 2 * nsq x ≤ x ⬝ᵥ (R *ᵥ x) := fun x => by
    have h1 := hQ1 x
    have h2 := mul_le_mul_of_nonneg_right hαq (nsq_nonneg x)
    rw [hR, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, ← nsq_eq_dot]
    linarith only [h1, h2]
  have hsQ1 : (reM Q)ᵀ = reM Q := by rw [← reM_transpose, hQ.1]
  have hsQ2 : (imM Q)ᵀ = imM Q := by rw [← imM_transpose, hQ.1]
  have hRs : Rᵀ = R := by rw [hR, transpose_sub, hsQ1, transpose_smul, transpose_one]
  have hRp : R.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos (isHermitian_of_symm hRs) fun x hx => ?_
    rw [star_trivial]
    exact lt_of_lt_of_le (mul_pos (half_pos hq) (nsq_pos_of_ne hx)) (hRl x)
  rw [← hR]
  refine ⟨hRp, ?_⟩
  have hRd : 0 < R.det := hRp.det_pos
  have hcR : IsUnit (cM R).det := by
    rw [det_cM]; exact isUnit_iff_ne_zero.2 (Complex.ofReal_ne_zero.2 hRd.ne')
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = 2 * ((α + η) / q) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  -- the eigenvalues of `R⁻¹Q`
  have hev : ∀ μ ∈ (((cM R)⁻¹ * Q).charpoly.roots), ‖μ‖ ≤ Real.exp ρ := by
    intro μ hμ
    have h1 : ((cM R)⁻¹ * Q).charpoly.IsRoot μ := (Polynomial.mem_roots'.1 hμ).2
    rw [Polynomial.IsRoot, Matrix.eval_charpoly] at h1
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h1
    have h2 : Q *ᵥ w = μ • (cM R *ᵥ w) := by
      have h3 : ((cM R)⁻¹ * Q) *ᵥ w = μ • w := by
        rw [sub_mulVec, sub_eq_zero] at hw0
        rw [← hw0, scalar_apply, ← smul_one_eq_diagonal, smul_mulVec, one_mulVec]
      have h4 := congrArg (fun z => cM R *ᵥ z) h3
      simp only [mulVec_mulVec, mulVec_smul] at h4
      rwa [← Matrix.mul_assoc, mul_nonsing_inv _ hcR, Matrix.one_mul] at h4
    have hQR : Q = cM R + (cM (α • 1) + Complex.I • cM (imM Q)) := by
      conv_lhs => rw [re_add_im_M Q]
      rw [hR, ← add_assoc]; congr 1
      ext i j; simp [Matrix.one_apply]
    obtain ⟨S, hS⟩ : ∃ S, S = nsq (reV w) + nsq (imV w) := ⟨_, rfl⟩
    have hS0 : 0 < S := by
      rcases eq_or_ne (reV w) 0 with h | h
      · have h' : imV w ≠ 0 := fun h' => hw (by
          funext i; exact Complex.ext (congrFun h i) (congrFun h' i))
        rw [hS]; exact add_pos_of_nonneg_of_pos (nsq_nonneg _) (nsq_pos_of_ne h')
      · rw [hS]; exact add_pos_of_pos_of_nonneg (nsq_pos_of_ne h) (nsq_nonneg _)
    obtain ⟨ϱ, hϱ⟩ : ∃ ϱ, ϱ = reV w ⬝ᵥ (R *ᵥ reV w) + imV w ⬝ᵥ (R *ᵥ imV w) := ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β, β = reV w ⬝ᵥ (imM Q *ᵥ reV w) + imV w ⬝ᵥ (imM Q *ᵥ imV w) := ⟨_, rfl⟩
    have hϱl : q / 2 * S ≤ ϱ := by
      have h5 := hRl (reV w); have h6 := hRl (imV w)
      rw [hϱ, hS, mul_add]; exact add_le_add h5 h6
    have hβl : |β| ≤ η * S := by
      have key : ∀ x, |x ⬝ᵥ (imM Q *ᵥ x)| ≤ η * nsq x := fun x => by
        have h5 : |x ⬝ᵥ (imM Q *ᵥ x)| ≤ len x * len (imM Q *ᵥ x) :=
          (Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (imM Q *ᵥ x))).trans_eq
            (Real.sqrt_mul (nsq_nonneg x) _)
        refine h5.trans ((mul_le_mul_of_nonneg_left (hQ2 x) (len_nonneg x)).trans_eq ?_)
        rw [← len_sq]; ring
      rw [hβ, hS, mul_add]; exact (abs_add_le _ _).trans (add_le_add (key _) (key _))
    have h7 : (ϱ : ℂ) + (α * S + Complex.I * β) = μ * ϱ := by
      have h8 := congrArg (fun z => star w ⬝ᵥ z) h2
      simp only [dotProduct_smul, smul_eq_mul] at h8
      rw [star_dot_real hRs, ← hϱ] at h8
      rw [← h8]
      conv_rhs => rw [hQR]
      rw [add_mulVec, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul, star_dot_real hRs,
        star_dot_real hsQ2, star_dot_real (by rw [transpose_smul, transpose_one]), ← hϱ, ← hβ, smul_eq_mul]
      simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, ← nsq_eq_dot]
      rw [← mul_add, ← hS, Complex.ofReal_mul]
    have hϱ0 : 0 < ϱ := lt_of_lt_of_le (mul_pos (half_pos hq) hS0) hϱl
    have h9 : μ = 1 + (α * S + Complex.I * β) / ϱ := by
      have : (ϱ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hϱ0.ne'
      field_simp; linear_combination -h7
    have h10 : ‖((α : ℂ) * S + Complex.I * β) / ϱ‖ ≤ ρ := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hϱ0.le, div_le_iff₀ hϱ0]
      have h11 : ‖(α : ℂ) * S + Complex.I * β‖ ≤ (α + η) * S := by
        refine (norm_add_le _ _).trans ?_
        rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hα hS0.le), norm_mul,
          Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, add_mul]
        exact add_le_add le_rfl hβl
      refine h11.trans ((mul_le_mul_of_nonneg_left hϱl hρ0).trans' (le_of_eq ?_))
      rw [hρ]; field_simp
    rw [h9]
    refine (norm_add_le _ _).trans ?_
    rw [norm_one]
    linarith only [h10, Real.add_one_le_exp ρ]
  -- the determinant
  have hdet : ‖Q.det‖ ≤ Real.exp ρ ^ Fintype.card ι * R.det := by
    have h1 : Q.det = (cM R).det * ((cM R)⁻¹ * Q).det := by
      rw [← det_mul, ← Matrix.mul_assoc, mul_nonsing_inv _ hcR, Matrix.one_mul]
    have h2 : ‖((cM R)⁻¹ * Q).det‖ ≤ Real.exp ρ ^ Fintype.card ι := by
      rw [Matrix.det_eq_prod_roots_charpoly]
      have h3 : ‖((cM R)⁻¹ * Q).charpoly.roots.prod‖ = (((cM R)⁻¹ * Q).charpoly.roots.map fun z => ‖z‖).prod :=
        map_multiset_prod (normHom (α := ℂ)) _
      have h4 : ∀ m : Multiset ℂ, (∀ z ∈ m, ‖z‖ ≤ Real.exp ρ) →
          (m.map fun z => ‖z‖).prod ≤ Real.exp ρ ^ Multiset.card m := by
        intro m
        induction m using Multiset.induction_on with
        | empty => intro _; simp
        | cons a s ih =>
          intro h
          rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
          exact mul_le_mul (h a (Multiset.mem_cons_self a s)) (ih fun z hz => h z (Multiset.mem_cons_of_mem hz))
            (Multiset.prod_nonneg fun x hx => by obtain ⟨z, -, rfl⟩ := Multiset.mem_map.1 hx; exact norm_nonneg _)
            (Real.exp_pos ρ).le
      rw [h3]
      refine (h4 _ hev).trans (pow_le_pow_right₀ (Real.one_le_exp hρ0) ?_)
      exact (Polynomial.card_roots' _).trans_eq (Matrix.charpoly_natDegree_eq_dim _)
    rw [h1, norm_mul, det_cM, Complex.norm_real, Real.norm_of_nonneg hRd.le, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 hRd.le
  rw [← Real.sqrt_div (norm_nonneg _)]
  refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
  rw [div_le_iff₀ hRd]
  refine hdet.trans_eq ?_
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, hρ]
  congr 2; push_cast; ring

/-! ### The Gaussian integral of `e^{|MX|²}` -/

/-- The standard Gaussian measure in coordinates. -/
def gam (κ : Type*) [Fintype κ] : Measure (κ → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure (gam κ) := by unfold gam; infer_instance

lemma exp_dot (a : κ → ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (a ⬝ᵥ x)) ∂(gam κ) = ENNReal.ofReal (Real.exp (1 / 2 * nsq a)) := by
  have h1 : ∀ x : κ → ℝ, Real.exp (a ⬝ᵥ x) = ∏ i, Real.exp (a i * x i) := fun x => Real.exp_sum _ _
  have hint : Integrable (fun x : κ → ℝ => ∏ i, Real.exp (a i * x i)) (gam κ) :=
    Integrable.fintype_prod (f := fun i (y : ℝ) => Real.exp (a i * y)) (μ := fun _ : κ => gaussianReal 0 1)
      fun i => integrable_exp_mul_gaussianReal (a i)
  simp only [h1]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
  congr 1
  refine (integral_fintype_prod_eq_prod (μ := fun _ : κ => gaussianReal 0 1)
    (fun i (y : ℝ) => Real.exp (a i * y))).trans ?_
  rw [nsq, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h2 := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) (a i)
  rw [mgf] at h2
  refine h2.trans ?_
  congr 1; simp; ring

lemma exp_sq_one {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) :
    Integrable (fun y : ℝ => Real.exp (t * y ^ 2)) (gaussianReal 0 1) ∧
      ∫ y, Real.exp (t * y ^ 2) ∂(gaussianReal 0 1) ≤ Real.exp (2 * t) := by
  have hv : (1 : NNReal) ≠ 0 := one_ne_zero
  have hb : 0 < 1 / 2 - t := by linarith only [ht]
  have he : ∀ y : ℝ, gaussianPDFReal 0 1 y * Real.exp (t * y ^ 2) =
      (√(2 * π))⁻¹ * Real.exp (-(1 / 2 - t) * y ^ 2) := fun y => by
    rw [gaussianPDFReal, mul_assoc, ← Real.exp_add]
    congr 2 <;> [simp; (simp; ring)]
  constructor
  · rw [gaussianReal_of_var_ne_zero 0 hv, integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (Filter.Eventually.of_forall fun x => gaussianPDF_lt_top)]
    refine ((integrable_exp_neg_mul_sq hb).const_mul (√(2 * π))⁻¹).congr (Filter.Eventually.of_forall fun y => ?_)
    simp only [toReal_gaussianPDF, smul_eq_mul]
    exact (he y).symm
  · rw [integral_gaussianReal_eq_integral_smul hv]
    simp only [smul_eq_mul, he]
    rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨(Real.exp_pos _).le, ?_⟩
    have h1 : (2 * π)⁻¹ * (π / (1 / 2 - t)) = (1 - 2 * t)⁻¹ := by
      have := Real.pi_pos.ne'; have h2 : 1 - 2 * t ≠ 0 := by linarith only [hb]
      field_simp
    have h3 : 0 < 1 - 2 * t := by linarith only [hb]
    rw [h1, ← Real.exp_nat_mul, inv_le_comm₀ h3 (Real.exp_pos _), ← Real.exp_neg]
    have h4 := Real.exp_bound_div_one_sub_of_interval (x := 2 * t) (by positivity) (by linarith only [ht])
    -- `e^{-4t} ≤ 1 - 2t`
    have h5 : (1 + 4 * t) ≤ Real.exp (4 * t) := by linarith only [Real.add_one_le_exp (4 * t)]
    have h6 : 1 ≤ (1 - 2 * t) * (1 + 4 * t) := by
      have := mul_nonneg ht0 (by linarith only [ht] : 0 ≤ 1 / 4 - t)
      linarith only [this]
    have h7 : 1 ≤ (1 - 2 * t) * Real.exp (4 * t) := h6.trans (mul_le_mul_of_nonneg_left h5 h3.le)
    have h8 : ((2 : ℕ) : ℝ) * (2 * t) = 4 * t := by push_cast; ring
    rw [h8, Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    exact h7

lemma exp_nsq {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4) :
    Integrable (fun x : κ → ℝ => Real.exp (t * nsq x)) (gam κ) ∧
      ∫ x, Real.exp (t * nsq x) ∂(gam κ) ≤ Real.exp (2 * t * Fintype.card κ) := by
  have h1 : ∀ x : κ → ℝ, Real.exp (t * nsq x) = ∏ i, Real.exp (t * x i ^ 2) := fun x => by
    rw [nsq, Finset.mul_sum, Real.exp_sum]
  simp only [h1]
  refine ⟨Integrable.fintype_prod (f := fun _ (y : ℝ) => Real.exp (t * y ^ 2)) (μ := fun _ : κ => gaussianReal 0 1)
    fun i => (exp_sq_one ht0 ht).1, ?_⟩
  refine (integral_fintype_prod_eq_prod (μ := fun _ : κ => gaussianReal 0 1)
    (fun _ (y : ℝ) => Real.exp (t * y ^ 2))).trans_le ?_
  rw [Finset.prod_const, Finset.card_univ]
  refine (pow_le_pow_left₀ (integral_nonneg fun y => (Real.exp_pos _).le) (exp_sq_one ht0 ht).2 _).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1; ring

lemma half_nsq_sqrt_two (y : κ → ℝ) : 1 / 2 * nsq (√2 • y) = nsq y := by
  simp only [nsq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sq_sqrt (by norm_num)]; ring

/-- **The integral of `e^{|MX|²}`** (see the module documentation). -/
theorem lintegral_exp_nsq (M : Matrix κ ι' ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht : t ≤ 1 / 4)
    (hM : ∀ z, nsq (Mᵀ *ᵥ z) ≤ t * nsq z) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (nsq (M *ᵥ x))) ∂(gam ι') ≤ ENNReal.ofReal (Real.exp (2 * t * Fintype.card κ)) := by
  calc ∫⁻ x, ENNReal.ofReal (Real.exp (nsq (M *ᵥ x))) ∂(gam ι')
      = ∫⁻ x, ∫⁻ z, ENNReal.ofReal (Real.exp ((√2 • (M *ᵥ x)) ⬝ᵥ z)) ∂(gam κ) ∂(gam ι') := by
        refine lintegral_congr fun x => ?_
        rw [exp_dot, half_nsq_sqrt_two]
    _ = ∫⁻ z, ∫⁻ x, ENNReal.ofReal (Real.exp ((√2 • (M *ᵥ x)) ⬝ᵥ z)) ∂(gam ι') ∂(gam κ) := by
        refine lintegral_lintegral_swap (Continuous.aemeasurable ?_)
        refine ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp ?_)
        simp only [dotProduct, mulVec, Pi.smul_apply]
        fun_prop
    _ = ∫⁻ z, ENNReal.ofReal (Real.exp (nsq (Mᵀ *ᵥ z))) ∂(gam κ) := by
        refine lintegral_congr fun z => ?_
        refine Eq.trans ?_ ((exp_dot (√2 • (Mᵀ *ᵥ z))).trans
          (congrArg (fun c => ENNReal.ofReal (Real.exp c)) (half_nsq_sqrt_two (Mᵀ *ᵥ z))))
        refine lintegral_congr fun x => ?_
        congr 2
        rw [smul_dotProduct, smul_dotProduct, dotProduct_comm (Mᵀ *ᵥ z), mulVec_transpose, dotProduct_comm (M *ᵥ x), dotProduct_mulVec, dotProduct_comm]
    _ ≤ ∫⁻ z, ENNReal.ofReal (Real.exp (t * nsq z)) ∂(gam κ) :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hM z))
    _ = ENNReal.ofReal (∫ z, Real.exp (t * nsq z) ∂(gam κ)) :=
        (ofReal_integral_eq_lintegral_ofReal (exp_nsq ht0 ht).1
          (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (exp_nsq ht0 ht).2

end ComplexGauss
end CoreLean

end
