module

public import CoreLean.WilsonLoop.Core.ParameterCoefficient

/-!
# The coefficient of a multilinear map of factors in separate parameters

If the parameters of `σ` are split into pairwise disjoint sets `σ k`, `k ∈ K`, and a function is
a multilinear map `J` of factors `f k` each of which reads, among the parameters of `σ`, only those
of `σ k`, then its coefficient of `σ` in the expansion in parameters (Core,
`lem:parameter-expansion`) is `J` of the coefficients of the factors:
`(J ∘ (f k)_k)_σ = J(((f k)_{σ k})_k)`.  This is the step of `[WL]` `lem:word-expansion` in which
"the operations `∫_0^1 ds(Δ) ∂_{s(Δ)}` of the cubes of a component act only on the factors of its
group, and the word is multilinear in its factors"; it generalises the Core's
`lem:fluctuation-identity`(iii), whose bilinear case `ParamExp.coeff_union_bilin` is derived from
it in `CoreLean.WilsonLoop.Core.ParameterCoefficientProd`.

## Main statements

* `ParamExp.analyticOnNhd_unitBox_biUnion_of_dependsOn`: a factor blind to the other parameters is
  analytic on the box of `σ` if it is analytic on the box of its own parameters;
  `ParamExp.analyticOnNhd_unitBox_biUnion_multilinear`: so is a continuous multilinear map of such
  factors.
* `ParamExp.coeff_biUnion_multilinear`: `(J ∘ (f k)_k)_σ = J(((f k)_{σ k})_k)` for factors blind to
  the parameters of the other sets.
* `ParamExp.coeff_eq_multilinear_of_eqOn`: the form local to the box: if `f(p) = J((f k)(p_k))_k`
  at the points `p` of the box, `p_k` the point which is `p` on `σ k` and the base point elsewhere,
  then `f_σ = J(((f k)_{σ k})_k)`.

## Implementation notes

The coefficient is the alternating sum over the corners of the box (`ParamExp.coeff_eq_boxDiff`);
the corners of the box of `σ = ⋃_k σ k` are the families of corners of the boxes of the `σ k`, and
the sign of a corner is the product of the signs of its parts, so the identity is the expansion of
`J` of sums (`ParamExp.boxDiff_biUnion_multilinear`, by `MultilinearMap.map_sum_finset`).

## References

* `[WL]` (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), the proof of
  `lem:word-expansion`.
* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:parameter-expansion`,
  `lem:fluctuation-identity`(iii).
-/

@[expose] public section

open Function Finset

noncomputable section

namespace CoreLean.ParamExp

/-! ### The coefficients -/

section Coeff

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {K : Type*} [Fintype K] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℂ E] {F : K → Type*} [∀ k, NormedAddCommGroup (F k)]
  [∀ k, NormedSpace ℂ (F k)] {σ : K → Finset ι}

/-- **A factor blind to the other parameters is analytic on the box of all of them**: if `f` is
analytic on the box of `σ k` and does not read the parameters of `⋃_l σ l` outside `σ k`, it is
analytic on the box of `⋃_l σ l`. -/
theorem analyticOnNhd_unitBox_biUnion_of_dependsOn {k : K} {f : (ι → ℂ) → E} {s : ι → ℂ}
    (hd : DependsOn f (↑(univ.biUnion σ \ σ k))ᶜ) (hf : AnalyticOnNhd ℂ f (unitBox (σ k) s)) :
    AnalyticOnNhd ℂ f (unitBox (univ.biUnion σ) s) := by
  have h := analyticOnNhd_unitBox_union_of_dependsOn disjoint_sdiff_self_right hd hf
  rwa [union_sdiff_of_subset (subset_biUnion_of_mem σ (mem_univ k))] at h

/-- **A continuous multilinear map of factors blind to the parameters of the other sets is analytic
on the box of all of them.** -/
theorem analyticOnNhd_unitBox_biUnion_multilinear (J : ContinuousMultilinearMap ℂ F E)
    {f : ∀ k, (ι → ℂ) → F k} {s : ι → ℂ} (hd : ∀ k, DependsOn (f k) (↑(univ.biUnion σ \ σ k))ᶜ)
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) (unitBox (σ k) s)) :
    AnalyticOnNhd ℂ (fun p ↦ J fun k ↦ f k p) (unitBox (univ.biUnion σ) s) := fun p hp ↦
  ContinuousMultilinearMap.analyticAt_apply.comp₂ analyticAt_const
    (AnalyticAt.pi fun k ↦ analyticOnNhd_unitBox_biUnion_of_dependsOn (hd k) (hf k) p hp)

variable [CompleteSpace E] [∀ k, CompleteSpace (F k)]

/-- **The coefficient of a multilinear map of factors in separate parameters** (the proof of
`[WL]` `lem:word-expansion`; Core, `lem:fluctuation-identity`(iii)): for pairwise disjoint sets
`σ k` of parameters, factors `f k` analytic on the boxes of the `σ k` and blind to the parameters
of the other sets, and a continuous multilinear `J`,
`(J ∘ (f k)_k)_{⋃_k σ k} = J(((f k)_{σ k})_k)` at every base point. -/
theorem coeff_biUnion_multilinear (J : ContinuousMultilinearMap ℂ F E)
    (hσ : Pairwise (Disjoint on σ)) {f : ∀ k, (ι → ℂ) → F k} {s : ι → ℂ}
    (hd : ∀ k, DependsOn (f k) (↑(univ.biUnion σ \ σ k))ᶜ)
    (hf : ∀ k, AnalyticOnNhd ℂ (f k) (unitBox (σ k) s)) :
    coeff (univ.biUnion σ) (fun p ↦ J fun k ↦ f k p) s = J fun k ↦ coeff (σ k) (f k) s := by
  rw [coeff_eq_boxDiff (analyticOnNhd_unitBox_biUnion_multilinear J hd hf),
    funext fun k ↦ coeff_eq_boxDiff (hf k)]
  exact boxDiff_biUnion_multilinear J.toMultilinearMap hσ hd s

/-- **The coefficient of a multilinear map of factors, in the form local to the box** (the proof
of `[WL]` `lem:word-expansion`: "the operations `∫_0^1 ds(Δ) ∂_{s(Δ)}` of the cubes of a component
act only on the factors of its group, and the word is multilinear in its factors"): for pairwise
disjoint sets `σ k` of parameters, if at every point `p` of the box of `⋃_k σ k` at `s`,
`f(p) = J((f k)(p_k))_k)` with `p_k = (σ k).piecewise p s`, the point which is `p` on `σ k` and `s`
elsewhere, then `f_{⋃_k σ k} = J(((f k)_{σ k})_k)`.  No independence of the factors is asked:
they are read at the restricted points only. -/
theorem coeff_eq_multilinear_of_eqOn (J : ContinuousMultilinearMap ℂ F E)
    (hσ : Pairwise (Disjoint on σ)) {f : (ι → ℂ) → E} {g : ∀ k, (ι → ℂ) → F k} {s : ι → ℂ}
    (hf : AnalyticOnNhd ℂ f (unitBox (univ.biUnion σ) s))
    (hg : ∀ k, AnalyticOnNhd ℂ (g k) (unitBox (σ k) s))
    (h : ∀ p ∈ unitBox (univ.biUnion σ) s, f p = J fun k ↦ g k ((σ k).piecewise p s)) :
    coeff (univ.biUnion σ) f s = J fun k ↦ coeff (σ k) (g k) s := by
  have hg' k := analyticOnNhd_comp_piecewise (hg k)
  have hd k : DependsOn (fun p ↦ g k ((σ k).piecewise p s)) (↑(univ.biUnion σ \ σ k))ᶜ :=
    (dependsOn_comp_piecewise (g k) s).mono fun i hi ↦ by simp [hi]
  rw [coeff_congr_of_eqOn hf (analyticOnNhd_unitBox_biUnion_multilinear J hd hg') h,
    coeff_biUnion_multilinear J hσ hd hg']
  exact congrArg J (funext fun k ↦ coeff_comp_piecewise (hg k))

end Coeff

end CoreLean.ParamExp
