module

public import CoreLean.WilsonLoop.Core.ParameterCoefficientMultilinear

/-!
# The coefficient of a product in separate parameters — Core `lem:fluctuation-identity`(iii)

The proof of the Core's `lem:fluctuation-identity`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`)
writes the function of the parameters of a union of linked classes as the product of the functions
of the classes, each of which reads only the parameters of its class, and concludes that "the
derivatives in the parameters of `σ` factorise": the coefficient `f_σ` of `lem:parameter-expansion`
(`ParamExp.coeff`) of the product is the product of the coefficients of the factors in the
parameters of their classes.  This file proves it for any continuous bilinear product `J`, in
three forms.

## Main statements

* `ParamExp.coeff_union_bilin`: for disjoint `σ₁`, `σ₂`, `f₁` blind to the parameters of `σ₂` and
  `f₂` to those of `σ₁` (`Function.DependsOn`), `(J(f₁, f₂))_{σ₁ ∪ σ₂} = J((f₁)_{σ₁}, (f₂)_{σ₂})`.
* `ParamExp.coeff_bilin_of_disjoint`: if `f₁` reads only the parameters of `A₁` and `f₂` only those
  of `A₂`, `A₁ ∩ A₂ = ∅` and `σ ⊆ A₁ ∪ A₂`, then
  `(J(f₁, f₂))_σ = J((f₁)_{σ ∩ A₁}, (f₂)_{σ ∩ A₂})`.
* `ParamExp.coeff_eq_bilin_of_eqOn`: **the Core's form, local to the box**: if
  `f(p) = J(f₁(pⁱ), f₂(p²))` at the points `p` of the box of `σ`, where `pⁱ` is `p` on `σ ∩ Aᵢ` and
  the base point elsewhere, then `f_σ = J((f₁)_{σ ∩ A₁}, (f₂)_{σ ∩ A₂})`.  The factors themselves
  may read every parameter; only their values at the restricted points enter.
* `ParamExp.analyticOnNhd_unitBox_union_bilin`: the product is analytic on the box of the union.

## Implementation notes

All three forms are the case `K = Fin 2` of the multilinear statements of
`CoreLean.WilsonLoop.Core.ParameterCoefficientMultilinear` (`ParamExp.coeff_biUnion_multilinear`,
`ParamExp.coeff_eq_multilinear_of_eqOn`), applied to the multilinear form
`J.uncurryBilinear : E₁ × E₂ [×2]→L[ℂ] E`, `m ↦ J (m 0).1 (m 1).2`, and to the factors
`p ↦ (f₁ p, 0)` and `p ↦ (0, f₂ p)`.  The coefficient is the alternating sum over the corners of
the box (`ParamExp.coeff_eq_boxDiff`), so no Fubini on the box and no mixed derivatives are needed;
the analyticity is asked of each factor on its own box only.

## References

* Core, `lem:fluctuation-identity`(iii), `lem:parameter-expansion`.
-/

@[expose] public section

open Set Function

noncomputable section

namespace CoreLean

namespace ParamExp

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {E E₁ E₂ : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℂ E₂]

/-! ### The two factors as a family over `Fin 2` -/

section FinTwo

variable {σ₁ σ₂ : Finset ι}

omit [DecidableEq ι] [Fintype ι] in
/-- Two disjoint sets as a pairwise disjoint family over `Fin 2`. -/
private theorem pairwise_disjoint_vecCons (hσ : Disjoint σ₁ σ₂) :
    Pairwise (Disjoint on ![σ₁, σ₂]) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [onFun, hσ.symm]

omit [Fintype ι] in
private theorem biUnion_vecCons : Finset.univ.biUnion ![σ₁, σ₂] = σ₁ ∪ σ₂ := by
  ext
  simp [Fin.exists_fin_two]

/-- Two factors as a family over `Fin 2` with values in `E₁ × E₂`, on which the multilinear form
`J.uncurryBilinear` of a bilinear `J` is `J` of the factors. -/
def pairFactors (f₁ : (ι → ℂ) → E₁) (f₂ : (ι → ℂ) → E₂) : Fin 2 → (ι → ℂ) → E₁ × E₂ :=
  ![fun p => (f₁ p, 0), fun p => (0, f₂ p)]

omit [DecidableEq ι] [Fintype ι] in
private theorem uncurryBilinear_pairFactors (J : E₁ →L[ℂ] E₂ →L[ℂ] E) (f₁ : (ι → ℂ) → E₁)
    (f₂ : (ι → ℂ) → E₂) (q : Fin 2 → ι → ℂ) :
    (J.uncurryBilinear fun k => pairFactors f₁ f₂ k (q k)) = J (f₁ (q 0)) (f₂ (q 1)) := by
  simp [pairFactors, ContinuousLinearMap.uncurryBilinear_apply]

omit [DecidableEq ι] in
/-- The two factors are analytic on their boxes if `f₁` and `f₂` are. -/
private theorem analyticOnNhd_pairFactors {f₁ : (ι → ℂ) → E₁} {f₂ : (ι → ℂ) → E₂} {s : ι → ℂ}
    (hf₁ : AnalyticOnNhd ℂ f₁ (unitBox σ₁ s)) (hf₂ : AnalyticOnNhd ℂ f₂ (unitBox σ₂ s)) :
    ∀ k, AnalyticOnNhd ℂ (pairFactors f₁ f₂ k) (unitBox (![σ₁, σ₂] k) s) :=
  Fin.forall_fin_two.2 ⟨fun p hp => (hf₁ p hp).prod analyticAt_const,
    fun p hp => analyticAt_const.prod (hf₂ p hp)⟩

omit [Fintype ι] [NormedSpace ℂ E₁] [NormedSpace ℂ E₂] in
/-- Each of the two factors is blind to the parameters of the other set. -/
private theorem dependsOn_pairFactors (hσ : Disjoint σ₁ σ₂) {f₁ : (ι → ℂ) → E₁}
    {f₂ : (ι → ℂ) → E₂} (hd₁ : DependsOn f₁ (↑σ₂)ᶜ) (hd₂ : DependsOn f₂ (↑σ₁)ᶜ) :
    ∀ k, DependsOn (pairFactors f₁ f₂ k)
      (↑(Finset.univ.biUnion ![σ₁, σ₂] \ ![σ₁, σ₂] k))ᶜ := by
  rw [biUnion_vecCons, Fin.forall_fin_two]
  refine ⟨fun x y h => ?_, fun x y h => ?_⟩
  · rw [Matrix.cons_val_zero, Finset.union_sdiff_cancel_left hσ] at h
    exact Prod.ext (hd₁ h) rfl
  · rw [Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.union_sdiff_cancel_right hσ] at h
    exact Prod.ext rfl (hd₂ h)

end FinTwo

/-! ### Analyticity on the box of the union -/

/-- **The product of functions of separate parameters is analytic on the box of the union**, each
factor being analytic on its own box. -/
theorem analyticOnNhd_unitBox_union_bilin (J : E₁ →L[ℂ] E₂ →L[ℂ] E) {σ₁ σ₂ : Finset ι}
    (hσ : Disjoint σ₁ σ₂) {f₁ : (ι → ℂ) → E₁} {f₂ : (ι → ℂ) → E₂} {s : ι → ℂ}
    (hf₁ : AnalyticOnNhd ℂ f₁ (unitBox σ₁ s)) (hf₂ : AnalyticOnNhd ℂ f₂ (unitBox σ₂ s))
    (hd₁ : DependsOn f₁ (↑σ₂)ᶜ) (hd₂ : DependsOn f₂ (↑σ₁)ᶜ) :
    AnalyticOnNhd ℂ (fun p => J (f₁ p) (f₂ p)) (unitBox (σ₁ ∪ σ₂) s) := by
  have h := analyticOnNhd_unitBox_biUnion_multilinear J.uncurryBilinear
    (dependsOn_pairFactors hσ hd₁ hd₂) (analyticOnNhd_pairFactors hf₁ hf₂)
  simpa only [biUnion_vecCons, uncurryBilinear_pairFactors] using h

/-! ### The coefficient of a product -/

variable [CompleteSpace E] [CompleteSpace E₁] [CompleteSpace E₂]

omit [CompleteSpace E] in
/-- The coefficients of the two factors as a family over `Fin 2`, under `J.uncurryBilinear`. -/
private theorem uncurryBilinear_coeff_pairFactors (J : E₁ →L[ℂ] E₂ →L[ℂ] E) {σ₁ σ₂ : Finset ι}
    {f₁ : (ι → ℂ) → E₁} {f₂ : (ι → ℂ) → E₂} {s : ι → ℂ} (hf₁ : AnalyticOnNhd ℂ f₁ (unitBox σ₁ s))
    (hf₂ : AnalyticOnNhd ℂ f₂ (unitBox σ₂ s)) :
    (J.uncurryBilinear fun k => coeff (![σ₁, σ₂] k) (pairFactors f₁ f₂ k) s) =
      J (coeff σ₁ f₁ s) (coeff σ₂ f₂ s) := by
  simp [pairFactors, ContinuousLinearMap.uncurryBilinear_apply,
    coeff_prodMk hf₁ (g := fun _ => (0 : E₂)) analyticOnNhd_const,
    coeff_prodMk (f := fun _ => (0 : E₁)) analyticOnNhd_const hf₂]

/-- **The coefficient of a product in separate parameters is the product of the coefficients**
(the proof of the Core's `lem:fluctuation-identity`(iii): "the derivatives in the parameters of
`σ` factorise"): for disjoint `σ₁`, `σ₂`, a function `f₁` analytic on the box of `σ₁` which does
not depend on the parameters of `σ₂`, a function `f₂` analytic on the box of `σ₂` which does not
depend on those of `σ₁`, and a continuous bilinear `J`,
`(J(f₁, f₂))_{σ₁ ∪ σ₂} = J((f₁)_{σ₁}, (f₂)_{σ₂})` at every base point. -/
theorem coeff_union_bilin (J : E₁ →L[ℂ] E₂ →L[ℂ] E) {σ₁ σ₂ : Finset ι} (hσ : Disjoint σ₁ σ₂)
    {f₁ : (ι → ℂ) → E₁} {f₂ : (ι → ℂ) → E₂} {s : ι → ℂ}
    (hf₁ : AnalyticOnNhd ℂ f₁ (unitBox σ₁ s)) (hf₂ : AnalyticOnNhd ℂ f₂ (unitBox σ₂ s))
    (hd₁ : DependsOn f₁ (↑σ₂)ᶜ) (hd₂ : DependsOn f₂ (↑σ₁)ᶜ) :
    coeff (σ₁ ∪ σ₂) (fun p => J (f₁ p) (f₂ p)) s = J (coeff σ₁ f₁ s) (coeff σ₂ f₂ s) := by
  have h := coeff_biUnion_multilinear J.uncurryBilinear (pairwise_disjoint_vecCons hσ)
    (dependsOn_pairFactors hσ hd₁ hd₂) (analyticOnNhd_pairFactors hf₁ hf₂)
  simpa only [biUnion_vecCons, uncurryBilinear_pairFactors,
    uncurryBilinear_coeff_pairFactors J hf₁ hf₂] using h

/-- **The coefficient of a product of functions of disjoint sets of parameters** (the proof of the
Core's `lem:fluctuation-identity`(iii)): if `f₁` reads only the parameters of `A₁` and `f₂` only
those of `A₂`, `A₁ ∩ A₂ = ∅` and `σ ⊆ A₁ ∪ A₂`, then the coefficient of `σ` of
`p ↦ J (f₁ p) (f₂ p)` is `J` of the coefficient of `σ ∩ A₁` of `f₁` and that of `σ ∩ A₂` of `f₂`,
for every continuous bilinear `J`, at every base point at which `f₁` and `f₂` are analytic on the
boxes. -/
theorem coeff_bilin_of_disjoint (J : E₁ →L[ℂ] E₂ →L[ℂ] E) {A₁ A₂ : Finset ι}
    (hA : Disjoint A₁ A₂) {σ : Finset ι} (hσ : σ ⊆ A₁ ∪ A₂) {f₁ : (ι → ℂ) → E₁}
    {f₂ : (ι → ℂ) → E₂} {s : ι → ℂ} (hd₁ : DependsOn f₁ ↑A₁) (hd₂ : DependsOn f₂ ↑A₂)
    (hf₁ : AnalyticOnNhd ℂ f₁ (unitBox (σ ∩ A₁) s))
    (hf₂ : AnalyticOnNhd ℂ f₂ (unitBox (σ ∩ A₂) s)) :
    coeff σ (fun p => J (f₁ p) (f₂ p)) s = J (coeff (σ ∩ A₁) f₁ s) (coeff (σ ∩ A₂) f₂ s) := by
  have hu : σ ∩ A₁ ∪ σ ∩ A₂ = σ := by
    rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hσ]
  have h₁ : (↑A₁ : Set ι) ⊆ (↑(σ ∩ A₂))ᶜ :=
    (Finset.disjoint_coe.2 (hA.mono_right Finset.inter_subset_right)).subset_compl_right
  have h₂ : (↑A₂ : Set ι) ⊆ (↑(σ ∩ A₁))ᶜ :=
    (Finset.disjoint_coe.2 (hA.symm.mono_right Finset.inter_subset_right)).subset_compl_right
  have h := coeff_union_bilin J (hA.mono Finset.inter_subset_right Finset.inter_subset_right) hf₁
    hf₂ (hd₁.mono h₁) (hd₂.mono h₂)
  rwa [hu] at h

/-- **The coefficient of a product, in the Core's form local to the box** (the proof of
`lem:fluctuation-identity`(iii): "`f(Z₀; s) = ⊗ᵢ f_{𝔊(Cⁱ)}(Z₀ⁱ; sⁱ)`, with the restrictions `sⁱ`
of `s`"): if `A₁ ∩ A₂ = ∅`, `σ ⊆ A₁ ∪ A₂`, and at every point `p` of the box of `σ` at `s`,
`f(p) = J(f₁(p¹), f₂(p²))` with `pⁱ = (σ ∩ Aᵢ).piecewise p s`, the point which is `p` on `σ ∩ Aᵢ`
and `s` elsewhere, then `f_σ = J((f₁)_{σ ∩ A₁}, (f₂)_{σ ∩ A₂})`.  No independence of the factors is
asked: they are read at the restricted points only. -/
theorem coeff_eq_bilin_of_eqOn (J : E₁ →L[ℂ] E₂ →L[ℂ] E) {A₁ A₂ : Finset ι}
    (hA : Disjoint A₁ A₂) {σ : Finset ι} (hσ : σ ⊆ A₁ ∪ A₂) {f : (ι → ℂ) → E}
    {f₁ : (ι → ℂ) → E₁} {f₂ : (ι → ℂ) → E₂} {s : ι → ℂ} (hf : AnalyticOnNhd ℂ f (unitBox σ s))
    (hf₁ : AnalyticOnNhd ℂ f₁ (unitBox (σ ∩ A₁) s))
    (hf₂ : AnalyticOnNhd ℂ f₂ (unitBox (σ ∩ A₂) s))
    (h : ∀ p ∈ unitBox σ s,
      f p = J (f₁ ((σ ∩ A₁).piecewise p s)) (f₂ ((σ ∩ A₂).piecewise p s))) :
    coeff σ f s = J (coeff (σ ∩ A₁) f₁ s) (coeff (σ ∩ A₂) f₂ s) := by
  have hu : Finset.univ.biUnion ![σ ∩ A₁, σ ∩ A₂] = σ := by
    rw [biUnion_vecCons, ← Finset.inter_union_distrib_left, Finset.inter_eq_left.2 hσ]
  have key := coeff_eq_multilinear_of_eqOn J.uncurryBilinear
    (pairwise_disjoint_vecCons (hA.mono Finset.inter_subset_right Finset.inter_subset_right))
    (hu ▸ hf) (analyticOnNhd_pairFactors hf₁ hf₂) fun p hp => by
      rw [uncurryBilinear_pairFactors]
      exact h p (hu ▸ hp)
  rwa [hu, uncurryBilinear_coeff_pairFactors J hf₁ hf₂] at key

end ParamExp

end CoreLean
