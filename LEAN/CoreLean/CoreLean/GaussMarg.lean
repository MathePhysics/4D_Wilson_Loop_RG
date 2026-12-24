module

public import CoreLean.GaussOrth
public import CoreLean.GaussFact

@[expose] public section

/-! # The conditioned Gaussian average under a bijection of the variables that it reads

BALABAN_CORE.tex, proof of `prop:activity-locality`: the source `v(s; X)` of `eq:conditioned-term` depends only on the
variables `X` on a set of bonds which the grid map carries, so that the average over `X` is that over these variables, and the
two averages agree after the bijection of the bonds.
* `perm σ`: the matrix of a bijection between two sets of indices, `perm_orth`;
* `gam_marg`: the average of a function of some of the variables; `condI_gam_marg`: the conditioned term. -/

open MeasureTheory Filter ProbabilityTheory
open scoped Matrix Classical

noncomputable section

namespace CoreLean
namespace ComplexGauss

variable {ι₁ ι₂ κ κ₁ κ₂ : Type*} [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂] [Fintype κ] [Fintype κ₁]
  [Fintype κ₂] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The matrix of a bijection between two sets of indices. -/
def perm (σ : ι₁ ≃ ι₂) : Matrix ι₂ ι₁ ℝ := fun i j => if i = σ j then 1 else 0

omit [Fintype ι₁] [Fintype ι₂] in
lemma perm_apply (σ : ι₁ ≃ ι₂) (i : ι₂) (j : ι₁) : perm σ i j = if j = σ.symm i then 1 else 0 := by
  unfold perm
  by_cases h : i = σ j
  · rw [ite_eq_left h, ite_eq_left (by rw [h, Equiv.symm_apply_apply])]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (by rw [h', Equiv.apply_symm_apply])]

omit [Fintype ι₂] in
lemma perm_mulVec (σ : ι₁ ≃ ι₂) (x : ι₁ → ℝ) : perm σ *ᵥ x = fun i => x (σ.symm i) := by
  funext i
  show ∑ j, perm σ i j * x j = _
  simp only [perm_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype ι₂] in
lemma cR_perm_mulVec (σ : ι₁ ≃ ι₂) (x : ι₁ → ℂ) : cR (perm σ) *ᵥ x = fun i => x (σ.symm i) := by
  funext i
  show ∑ j, ((perm σ i j : ℝ) : ℂ) * x j = _
  simp only [perm_apply, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem perm_orth (σ : ι₁ ≃ ι₂) : IsOrth (perm σ) := by
  constructor
  · ext j j'
    show ∑ i, perm σ i j * perm σ i j' = _
    simp only [perm, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply,
      σ.injective.eq_iff]
  · ext i i'
    show ∑ j, perm σ i j * perm σ i' j = _
    simp only [perm_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Matrix.one_apply,
      σ.symm.injective.eq_iff]

/-- Two matrices with corresponding entries are intertwined by the matrices of the bijections. -/
lemma perm_intertwine {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂] (σ : ι₁ ≃ ι₂) (e : κ₁ ≃ κ₂) {M₁ : Matrix ι₁ κ₁ ℂ} {M₂ : Matrix ι₂ κ₂ ℂ}
    (h : ∀ i k, M₂ (σ i) (e k) = M₁ i k) : M₂ * cR (perm e) = cR (perm σ) * M₁ := by
  ext i k
  obtain ⟨i, rfl⟩ := σ.surjective i
  have h1 : (M₂ * cR (perm e)) (σ i) k = M₂ (σ i) (e k) := by
    show ∑ k', M₂ (σ i) k' * ((perm e k' k : ℝ) : ℂ) = _
    simp only [perm, apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h2 : (cR (perm σ) * M₁) (σ i) k = M₁ i k := by
    have h3 := congrFun (cR_perm_mulVec σ fun j => M₁ j k) (σ i)
    rw [Equiv.symm_apply_apply] at h3
    exact h3
  rw [h1, h2, h i k]

/-- **The average of a function of some of the variables** for the standard Gaussian measure. -/
theorem gam_marg (p : κ → Prop) (g : ({k // p k} → ℝ) → E) :
    ∫ X, g (fun k => X k.1) ∂(gam κ) = ∫ y, g y ∂(gam {k // p k}) := by
  have hm := measurePreserving_piEquivPiSubtypeProd (α := fun _ : κ => ℝ) (fun _ => gaussianReal 0 1) p
  haveI : IsProbabilityMeasure (Measure.pi fun _ : {k // ¬ p k} => gaussianReal 0 1) := by infer_instance
  haveI : IsProbabilityMeasure (Measure.pi fun _ : {k // p k} => gaussianReal 0 1) := by infer_instance
  refine (hm.integral_comp' (g := fun q : ({k // p k} → ℝ) × ({k // ¬ p k} → ℝ) => g q.1)).trans ?_
  refine (integral_fun_fst (μ := Measure.pi fun _ : {k // p k} => gaussianReal 0 1)
    (ν := Measure.pi fun _ : {k // ¬ p k} => gaussianReal 0 1) g).trans ?_
  rw [probReal_univ, one_smul]
  rfl

/-- A source which reads some of the variables. -/
lemma mulVec_marg {B : Matrix ι₁ κ ℂ} {p : κ → Prop} (h0 : ∀ i k, ¬ p k → B i k = 0) (X : κ → ℝ) :
    B *ᵥ cV X = (B.submatrix id fun k : {k // p k} => k.1) *ᵥ cV fun k : {k // p k} => X k.1 := by
  funext i
  show ∑ k, B i k * cV X k = ∑ k : {k // p k}, B i k.1 * ((X k.1 : ℝ) : ℂ)
  have h1 : ∑ k ∈ Finset.univ.filter p, B i k * cV X k = ∑ k, B i k * cV X k :=
    Finset.sum_filter_of_ne fun k _ hk => by
      by_contra hp
      exact hk (by rw [h0 i k hp, zero_mul])
  rw [← h1]
  exact Finset.sum_subtype _ (fun k => by simp) fun k => B i k * cV X k

/-- **The average of the conditioned term over the variables which the source reads**, under bijections of these
variables and of the variables of the form. -/
theorem condI_gam_marg {p₁ : κ₁ → Prop} {p₂ : κ₂ → Prop} (σ : ι₁ ≃ ι₂) (e : {k // p₁ k} ≃ {k // p₂ k})
    {Q₁ : Matrix ι₁ ι₁ ℂ} {Q₂ : Matrix ι₂ ι₂ ℂ} (hQ : ∀ i j, Q₂ (σ i) (σ j) = Q₁ i j) {B₁ : Matrix ι₁ κ₁ ℂ}
    {B₂ : Matrix ι₂ κ₂ ℂ} (hB : ∀ i k, B₂ (σ i) (e k).1 = B₁ i k.1) (h₁ : ∀ i k, ¬ p₁ k → B₁ i k = 0)
    (h₂ : ∀ i k, ¬ p₂ k → B₂ i k = 0) {r₁ : ι₁ → ℂ} {r₂ : ι₂ → ℂ} (hr : ∀ i, r₂ (σ i) = r₁ i) (Φ : (ι₂ → ℝ) → E) :
    ∫ X, condI Q₂ (B₂ *ᵥ cV X + r₂) Φ ∂(gam κ₂) =
      ∫ X, condI Q₁ (B₁ *ᵥ cV X + r₁) (fun x => Φ fun i => x (σ.symm i)) ∂(gam κ₁) := by
  obtain ⟨g₁, hg₁⟩ : ∃ g : ({k // p₁ k} → ℝ) → E, g = fun y => condI Q₁ ((B₁.submatrix id fun k : {k // p₁ k} => k.1) *ᵥ
    cV y + r₁) (fun x => Φ fun i => x (σ.symm i)) := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂⟩ : ∃ g : ({k // p₂ k} → ℝ) → E, g = fun y => condI Q₂ ((B₂.submatrix id fun k : {k // p₂ k} => k.1) *ᵥ
    cV y + r₂) Φ := ⟨_, rfl⟩
  have e₁ : ∀ X : κ₁ → ℝ, condI Q₁ (B₁ *ᵥ cV X + r₁) (fun x => Φ fun i => x (σ.symm i)) = g₁ fun k => X k.1 := fun X => by
    rw [mulVec_marg h₁, hg₁]
  have e₂ : ∀ X : κ₂ → ℝ, condI Q₂ (B₂ *ᵥ cV X + r₂) Φ = g₂ fun k => X k.1 := fun X => by rw [mulVec_marg h₂, hg₂]
  rw [integral_congr_ae (Eventually.of_forall e₁), integral_congr_ae (Eventually.of_forall e₂), gam_marg p₂ g₂,
    gam_marg p₁ g₁, hg₁, hg₂]
  have h := (perm_orth σ).condI_gam (E := E) (perm_intertwine σ σ hQ) (perm_orth e)
    (B₁ := B₁.submatrix id fun k : {k // p₁ k} => k.1) (B₂ := B₂.submatrix id fun k : {k // p₂ k} => k.1)
    (perm_intertwine σ e hB) r₁ Φ
  have hr' : cR (perm σ) *ᵥ r₁ = r₂ := by
    rw [cR_perm_mulVec]
    funext i
    rw [← hr, Equiv.apply_symm_apply]
  rw [hr'] at h
  refine h.trans ?_
  simp only [perm_mulVec]

end ComplexGauss
end CoreLean

end
