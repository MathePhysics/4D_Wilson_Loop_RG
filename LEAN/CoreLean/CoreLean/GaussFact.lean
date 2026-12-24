/-
The factorisation of the conditioned Gaussian integrals of `def:fluctuation-activities`(iv) of BALABAN_CORE.tex over a
decomposition of the variables on which the form is a direct sum (the proof of `lem:fluctuation-identity`(iii)).

* `integral_indep`: the integral over the standard Gaussian measure of a product of two functions of disjoint sets of
  variables;
* `srcI_split`, `condI_split`: the inner integral; `gauss_fact`: both integrals.
-/
module

public import CoreLean.ActivityCond

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped Matrix Classical

noncomputable section

namespace CoreLean
namespace ComplexGauss

variable {ι ι₁ ι₂ ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype ι'] {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

omit [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- A product of functions of two groups of variables, for the Lebesgue measure. -/
lemma integral_split (e : ι₁ ⊕ ι₂ ≃ ι) {g₁ : (ι₁ → ℝ) → 𝔸} {g₂ : (ι₂ → ℝ) → 𝔸} (h₁ : Integrable g₁) (h₂ : Integrable g₂) :
    ∫ x : ι → ℝ, g₁ (fun i => x (e (Sum.inl i))) * g₂ (fun i => x (e (Sum.inr i))) = (∫ x, g₁ x) * ∫ x, g₂ x := by
  have hm := (measurePreserving_piCongrLeft (α := fun _ : ι => ℝ) (fun _ => (volume : Measure ℝ)) e)
  have hm' := (measurePreserving_sumPiEquivProdPi (X := fun _ : ι₁ ⊕ ι₂ => ℝ) (fun _ => (volume : Measure ℝ)))
  have e1 : ∫ x : ι → ℝ, g₁ (fun i => x (e (Sum.inl i))) * g₂ (fun i => x (e (Sum.inr i))) =
      ∫ y : ι₁ ⊕ ι₂ → ℝ, g₁ (fun i => y (Sum.inl i)) * g₂ (fun i => y (Sum.inr i))
        ∂(Measure.pi fun _ => (volume : Measure ℝ)) := by
    have h := hm.integral_comp' (g := fun x : ι → ℝ => g₁ (fun i => x (e (Sum.inl i))) * g₂ (fun i => x (e (Sum.inr i))))
    refine h.symm.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
    have hy : ∀ j, (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) y (e j) = y j := fun j =>
      Equiv.piCongrLeft_apply_apply (fun _ : ι => ℝ) e y j
    show g₁ (fun i => (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) y (e (Sum.inl i))) *
      g₂ (fun i => (MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e) y (e (Sum.inr i))) = _
    simp only [hy]
  have e2 := hm'.integral_comp' (g := fun p : (ι₁ → ℝ) × (ι₂ → ℝ) => g₁ p.1 * g₂ p.2)
  rw [e1]
  refine Eq.trans e2 ((integral_prod (fun z : (ι₁ → ℝ) × (ι₂ → ℝ) => g₁ z.1 * g₂ z.2) (h₁.mul_prod h₂)).trans ?_)
  have e3 : ∀ x : ι₁ → ℝ, ∫ y : ι₂ → ℝ, g₁ x * g₂ y = g₁ x * ∫ y, g₂ y := fun x =>
    integral_const_mul_of_integrable h₂
  refine (integral_congr_ae (Eventually.of_forall e3)).trans (integral_mul_const_of_integrable h₁)

/-- **Functions of disjoint sets of variables are independent** for the standard Gaussian measure. -/
lemma integral_indep (J : Set ι') {g₁ g₂ : (ι' → ℝ) → 𝔸} (h₁ : Integrable g₁ (gam ι')) (h₂ : Integrable g₂ (gam ι'))
    (d₁ : ∀ X Y : ι' → ℝ, (∀ j ∈ J, X j = Y j) → g₁ X = g₁ Y) (d₂ : ∀ X Y : ι' → ℝ, (∀ j, j ∉ J → X j = Y j) → g₂ X = g₂ Y) :
    ∫ X, g₁ X * g₂ X ∂(gam ι') = (∫ X, g₁ X ∂(gam ι')) * ∫ X, g₂ X ∂(gam ι') := by
  have hm := (measurePreserving_piEquivPiSubtypeProd (α := fun _ : ι' => ℝ) (fun _ => gaussianReal 0 1) (· ∈ J))
  obtain ⟨T, hT⟩ : ∃ T, T = MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι' => ℝ) (· ∈ J) := ⟨_, rfl⟩
  rw [← hT] at hm
  obtain ⟨μ₁, hμ₁⟩ : ∃ μ₁, μ₁ = Measure.pi (fun _ : {j // j ∈ J} => gaussianReal 0 1) := ⟨_, rfl⟩
  obtain ⟨μ₂, hμ₂⟩ : ∃ μ₂, μ₂ = Measure.pi (fun _ : {j // j ∉ J} => gaussianReal 0 1) := ⟨_, rfl⟩
  haveI : IsProbabilityMeasure μ₁ := by rw [hμ₁]; infer_instance
  haveI : IsProbabilityMeasure μ₂ := by rw [hμ₂]; infer_instance
  have hm : MeasurePreserving T (gam ι') (μ₁.prod μ₂) := by rw [hμ₁, hμ₂]; exact hm
  have hTs : MeasurePreserving T.symm (μ₁.prod μ₂) (gam ι') := hm.symm T
  have a₁ : ∀ p : ({j // j ∈ J} → ℝ) × ({j // j ∉ J} → ℝ), ∀ j (hj : j ∈ J), T.symm p j = p.1 ⟨j, hj⟩ := fun p j hj => by
    have h := congrArg (fun q => q.1 ⟨j, hj⟩) (T.apply_symm_apply p)
    rw [← h, hT]; rfl
  have a₂ : ∀ p : ({j // j ∈ J} → ℝ) × ({j // j ∉ J} → ℝ), ∀ j (hj : j ∉ J), T.symm p j = p.2 ⟨j, hj⟩ := fun p j hj => by
    have h := congrArg (fun q => q.2 ⟨j, hj⟩) (T.apply_symm_apply p)
    rw [← h, hT]; rfl
  have b₁ : ∀ p, g₁ (T.symm p) = g₁ (T.symm (p.1, 0)) := fun p => d₁ _ _ fun j hj => by rw [a₁ _ j hj, a₁ _ j hj]
  have b₂ : ∀ p, g₂ (T.symm p) = g₂ (T.symm (0, p.2)) := fun p => d₂ _ _ fun j hj => by rw [a₂ _ j hj, a₂ _ j hj]
  have i₁ : Integrable (fun x => g₁ (T.symm (x, 0))) μ₁ := by
    have h := ((hTs.integrable_comp_emb T.symm.measurableEmbedding).2 h₁).prod_left_ae
    obtain ⟨y, hy⟩ := h.exists
    exact hy.congr (Eventually.of_forall fun x => b₁ (x, y))
  have i₂ : Integrable (fun y => g₂ (T.symm (0, y))) μ₂ := by
    have h := ((hTs.integrable_comp_emb T.symm.measurableEmbedding).2 h₂).prod_right_ae
    obtain ⟨x, hx⟩ := h.exists
    exact hx.congr (Eventually.of_forall fun y => b₂ (x, y))
  have c₁ : ∫ X, g₁ X ∂(gam ι') = ∫ x, g₁ (T.symm (x, 0)) ∂μ₁ := by
    rw [← hTs.integral_comp T.symm.measurableEmbedding g₁]
    refine (integral_congr_ae (Eventually.of_forall b₁)).trans ((integral_fun_fst (μ := μ₁) (ν := μ₂)
      fun x => g₁ (T.symm (x, 0))).trans ?_)
    rw [probReal_univ, one_smul]
  have c₂ : ∫ X, g₂ X ∂(gam ι') = ∫ y, g₂ (T.symm (0, y)) ∂μ₂ := by
    rw [← hTs.integral_comp T.symm.measurableEmbedding g₂]
    refine (integral_congr_ae (Eventually.of_forall b₂)).trans ((integral_fun_snd (μ := μ₁) (ν := μ₂)
      fun y => g₂ (T.symm (0, y))).trans ?_)
    rw [probReal_univ, one_smul]
  rw [c₁, c₂, ← hTs.integral_comp T.symm.measurableEmbedding fun X => g₁ X * g₂ X]
  have c₃ : ∀ p, g₁ (T.symm p) * g₂ (T.symm p) = g₁ (T.symm (p.1, 0)) * g₂ (T.symm (0, p.2)) := fun p => by
    rw [b₁ p, b₂ p]
  refine (integral_congr_ae (Eventually.of_forall c₃)).trans ?_
  rw [integral_prod _ (i₁.mul_prod i₂)]
  have e3 : ∀ x, ∫ y, g₁ (T.symm (x, 0)) * g₂ (T.symm (0, y)) ∂μ₂ = g₁ (T.symm (x, 0)) * ∫ y, g₂ (T.symm (0, y)) ∂μ₂ :=
    fun x => integral_const_mul_of_integrable i₂
  exact (integral_congr_ae (Eventually.of_forall e3)).trans (integral_mul_const_of_integrable i₁)

/-- The integrand of `srcI` is integrable. -/
lemma src_integrable {Q : Matrix ι ι ℂ} {q α η W : ℝ} (hQ : FormAt Q q η) (hq : 0 < q) (hα : 0 ≤ α) (hαq : α ≤ q / 2)
    (hη : 0 ≤ η) {Φ : (ι → ℝ) → 𝔸} (hΦm : AEStronglyMeasurable Φ volume)
    (hΦ : ∀ x, ‖Φ x‖ ≤ W * Real.exp (1 / 2 * α * nsq x)) (v : ι → ℂ) :
    Integrable fun x => Complex.exp (-(1 / 2) * qf Q x - cV x ⬝ᵥ v) • Φ x := by
  have hR := (det_ratio_le hQ.mem hq hα hαq hη hQ.low hQ.im).1
  have h := ((complex_gaussian_bound hQ.mem hR Φ hΦm hΦ v).1).smul (root Q)⁻¹
  refine h.congr (Eventually.of_forall fun x => ?_)
  show (root Q)⁻¹ • ((root Q * _) • Φ x) = _
  have h0 : root Q ≠ 0 := inv_ne_zero (Zv_ne hQ.mem 0)
  rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ h0, one_mul]

variable (e : ι₁ ⊕ ι₂ ≃ ι) {Q : Matrix ι ι ℂ} {Q₁ : Matrix ι₁ ι₁ ℂ} {Q₂ : Matrix ι₂ ι₂ ℂ}
  (h11 : ∀ i j, Q (e (Sum.inl i)) (e (Sum.inl j)) = Q₁ i j) (h22 : ∀ i j, Q (e (Sum.inr i)) (e (Sum.inr j)) = Q₂ i j)
  (h12 : ∀ i j, Q (e (Sum.inl i)) (e (Sum.inr j)) = 0) (h21 : ∀ i j, Q (e (Sum.inr i)) (e (Sum.inl j)) = 0)

include h11 h22 h12 h21 in
omit [DecidableEq ι] [DecidableEq ι₁] [DecidableEq ι₂] in
/-- The exponent is a sum. -/
lemma exponent_split (x : ι → ℝ) (v : ι → ℂ) : -(1 / 2) * qf Q x - cV x ⬝ᵥ v =
    (-(1 / 2) * qf Q₁ (fun i => x (e (Sum.inl i))) - cV (fun i => x (e (Sum.inl i))) ⬝ᵥ fun i => v (e (Sum.inl i))) +
      (-(1 / 2) * qf Q₂ (fun i => x (e (Sum.inr i))) - cV (fun i => x (e (Sum.inr i))) ⬝ᵥ fun i => v (e (Sum.inr i))) := by
  have h1 : qf Q x = qf Q₁ (fun i => x (e (Sum.inl i))) + qf Q₂ fun i => x (e (Sum.inr i)) := by
    simp only [qf, Matrix.mulVec, dotProduct]
    rw [← e.sum_comp, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp only [h11, h12, zero_mul, Finset.sum_const_zero, add_zero]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e.sum_comp, Fintype.sum_sum_type]
      simp only [h21, h22, zero_mul, Finset.sum_const_zero, zero_add]
  have h2 : cV x ⬝ᵥ v = (cV (fun i => x (e (Sum.inl i))) ⬝ᵥ fun i => v (e (Sum.inl i))) +
      cV (fun i => x (e (Sum.inr i))) ⬝ᵥ fun i => v (e (Sum.inr i)) := by
    simp only [dotProduct]
    rw [← e.sum_comp, Fintype.sum_sum_type]
  rw [h1, h2]; ring

include h11 h22 h12 h21 in
omit [DecidableEq ι] in
/-- **The inner integral of a product**, without the normalisation. -/
lemma srcI_split {q η α W₁ W₂ : ℝ} (hQ₁ : FormAt Q₁ q η) (hQ₂ : FormAt Q₂ q η) (hq : 0 < q) (hα : 0 ≤ α) (hαq : α ≤ q / 2)
    (hη : 0 ≤ η) {Φ₁ : (ι₁ → ℝ) → 𝔸} {Φ₂ : (ι₂ → ℝ) → 𝔸} (m₁ : AEStronglyMeasurable Φ₁ volume)
    (m₂ : AEStronglyMeasurable Φ₂ volume) (b₁ : ∀ x, ‖Φ₁ x‖ ≤ W₁ * Real.exp (1 / 2 * α * nsq x))
    (b₂ : ∀ x, ‖Φ₂ x‖ ≤ W₂ * Real.exp (1 / 2 * α * nsq x)) (v : ι → ℂ) :
    srcI Q v (fun x => Φ₁ (fun i => x (e (Sum.inl i))) * Φ₂ fun i => x (e (Sum.inr i))) =
      srcI Q₁ (fun i => v (e (Sum.inl i))) Φ₁ * srcI Q₂ (fun i => v (e (Sum.inr i))) Φ₂ := by
  unfold srcI
  rw [← integral_split e (src_integrable hQ₁ hq hα hαq hη m₁ b₁ _) (src_integrable hQ₂ hq hα hαq hη m₂ b₂ _)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  show Complex.exp (-(1 / 2) * qf Q x - cV x ⬝ᵥ v) • _ = _
  rw [exponent_split e h11 h22 h12 h21, Complex.exp_add]
  exact (smul_mul_smul_comm _ _ _ _).symm

include h11 h22 h12 h21 in
/-- **The conditioned integral of a product.** -/
theorem condI_split {q η α W₁ W₂ : ℝ} (hQ : Q ∈ QSet) (hQ₁ : FormAt Q₁ q η) (hQ₂ : FormAt Q₂ q η) (hq : 0 < q) (hα : 0 ≤ α)
    (hαq : α ≤ q / 2) (hη : 0 ≤ η) {Φ₁ : (ι₁ → ℝ) → 𝔸} {Φ₂ : (ι₂ → ℝ) → 𝔸} (m₁ : AEStronglyMeasurable Φ₁ volume)
    (m₂ : AEStronglyMeasurable Φ₂ volume) (b₁ : ∀ x, ‖Φ₁ x‖ ≤ W₁ * Real.exp (1 / 2 * α * nsq x))
    (b₂ : ∀ x, ‖Φ₂ x‖ ≤ W₂ * Real.exp (1 / 2 * α * nsq x)) (v : ι → ℂ) :
    condI Q v (fun x => Φ₁ (fun i => x (e (Sum.inl i))) * Φ₂ fun i => x (e (Sum.inr i))) =
      condI Q₁ (fun i => v (e (Sum.inl i))) Φ₁ * condI Q₂ (fun i => v (e (Sum.inr i))) Φ₂ := by
  have h1 := srcI_split e h11 h22 h12 h21 hQ₁ hQ₂ hq hα hαq hη (Φ₁ := fun _ => (1 : ℂ)) (Φ₂ := fun _ => (1 : ℂ))
    aestronglyMeasurable_const aestronglyMeasurable_const (W₁ := 1) (W₂ := 1) (fun x => by
      rw [norm_one, one_mul]; exact Real.one_le_exp (mul_nonneg (by positivity) (nsq_nonneg x))) (fun x => by
      rw [norm_one, one_mul]; exact Real.one_le_exp (mul_nonneg (by positivity) (nsq_nonneg x))) v
  have z0 : Zv Q v = Zv Q₁ (fun i => v (e (Sum.inl i))) * Zv Q₂ fun i => v (e (Sum.inr i)) := by
    simpa [Zv, srcI] using h1
  rw [condI_eq hQ, condI_eq hQ₁.mem, condI_eq hQ₂.mem,
    srcI_split e h11 h22 h12 h21 hQ₁ hQ₂ hq hα hαq hη m₁ m₂ b₁ b₂ v, z0, smul_mul_smul_comm, mul_inv]

include h11 h22 h12 h21 in
/-- **The factorisation of both integrals**: the form is a direct sum, and the sources of the two groups of variables
depend on disjoint sets `J`, `Jᶜ` of the variables `X`. -/
theorem gauss_fact {q η α W₁ W₂ b b₂ t : ℝ} (hQ : Q ∈ QSet) (hQ₁ : FormAt Q₁ q η) (hQ₂ : FormAt Q₂ q η) (hq : 0 < q)
    (hα : 0 ≤ α) (hαq : α ≤ q / 2) (hη : 0 ≤ η) {Φ₁ : (ι₁ → ℝ) → 𝔸} {Φ₂ : (ι₂ → ℝ) → 𝔸}
    (m₁ : AEStronglyMeasurable Φ₁ volume) (m₂ : AEStronglyMeasurable Φ₂ volume)
    (g₁ : ∀ x, ‖Φ₁ x‖ ≤ W₁ * Real.exp (1 / 2 * α * nsq x)) (g₂ : ∀ x, ‖Φ₂ x‖ ≤ W₂ * Real.exp (1 / 2 * α * nsq x))
    {B : Matrix ι ι' ℂ} {B₁ : Matrix ι₁ ι' ℂ} {B₂ : Matrix ι₂ ι' ℂ} (hB1 : ∀ i j, B (e (Sum.inl i)) j = B₁ i j)
    (hB2 : ∀ i j, B (e (Sum.inr i)) j = B₂ i j) (J : Set ι') (hJ1 : ∀ i j, j ∉ J → B₁ i j = 0) (hJ2 : ∀ i, ∀ j ∈ J, B₂ i j = 0)
    (hb₁ : ∀ z, nsq ((B₁.map Complex.re)ᵀ *ᵥ z) ≤ b ^ 2 * nsq z) (hb₁' : ∀ z, nsq ((B₁.map Complex.im)ᵀ *ᵥ z) ≤ b₂ ^ 2 * nsq z)
    (hb₂ : ∀ z, nsq ((B₂.map Complex.re)ᵀ *ᵥ z) ≤ b ^ 2 * nsq z) (hb₂' : ∀ z, nsq ((B₂.map Complex.im)ᵀ *ᵥ z) ≤ b₂ ^ 2 * nsq z)
    (ht : 4 * ((α + η) / q ^ 2 * b ^ 2 + ((α + η) / q ^ 2 + 1 / (2 * q)) * b₂ ^ 2) ≤ t) (ht4 : t ≤ 1 / 4) :
    ∫ X, condI Q (B *ᵥ cV X + 0) (fun x => Φ₁ (fun i => x (e (Sum.inl i))) * Φ₂ fun i => x (e (Sum.inr i))) ∂(gam ι') =
      (∫ X, condI Q₁ (B₁ *ᵥ cV X + 0) Φ₁ ∂(gam ι')) * ∫ X, condI Q₂ (B₂ *ᵥ cV X + 0) Φ₂ ∂(gam ι') := by
  have i₁ := (condI_integral_le hQ₁ hq hα hαq hη Φ₁ m₁ g₁ B₁ 0 hb₁ hb₁' ht ht4).1
  have i₂ := (condI_integral_le hQ₂ hq hα hαq hη Φ₂ m₂ g₂ B₂ 0 hb₂ hb₂' ht ht4).1
  rw [← integral_indep J i₁ i₂ (fun X Y h => ?_) fun X Y h => ?_]
  · refine integral_congr_ae (Eventually.of_forall fun X => ?_)
    refine (condI_split e h11 h22 h12 h21 hQ hQ₁ hQ₂ hq hα hαq hη m₁ m₂ g₁ g₂ (B *ᵥ cV X + 0)).trans ?_
    have e1 : (fun i => (B *ᵥ cV X + 0) (e (Sum.inl i))) = B₁ *ᵥ cV X + 0 := funext fun i => by
      simp only [add_zero, Matrix.mulVec, dotProduct, hB1]
    have e2 : (fun i => (B *ᵥ cV X + 0) (e (Sum.inr i))) = B₂ *ᵥ cV X + 0 := funext fun i => by
      simp only [add_zero, Matrix.mulVec, dotProduct, hB2]
    rw [e1, e2]
  · have e1 : B₁ *ᵥ cV X = B₁ *ᵥ cV Y := funext fun i => Finset.sum_congr rfl fun j _ => by
      by_cases hj : j ∈ J
      · rw [show cV X j = cV Y j from congrArg _ (h j hj)]
      · show B₁ i j * _ = B₁ i j * _; rw [hJ1 i j hj, zero_mul, zero_mul]
    rw [e1]
  · have e1 : B₂ *ᵥ cV X = B₂ *ᵥ cV Y := funext fun i => Finset.sum_congr rfl fun j _ => by
      by_cases hj : j ∈ J
      · show B₂ i j * _ = B₂ i j * _; rw [hJ2 i j hj, zero_mul, zero_mul]
      · rw [show cV X j = cV Y j from congrArg _ (h j hj)]
    rw [e1]

end ComplexGauss
end CoreLean

end
