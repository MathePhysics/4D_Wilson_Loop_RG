module

public import CoreLean.WilsonLoop.Core.ExactDecompositionProof

/-!
# The one-loop factors of two averages which differ by coarse gauge directions

Supplement `S-sec:symbols`, (ii): "`Q - Q̃` takes values in `ran D̄` … Hence
`{QA ∈ z + ran D̄} = {Q̃A ∈ z + ran D̄}`, and `Δ_k` and `F_k` are the same for `Q` and for `Q̃`".
The form of a level depends on the average `Q` only through the affine constraints
`Q A ∈ z + ran D̄` (`levelForm_eq_of_sub_mem_range`), so that two averages whose difference takes
values in the coarse gauge directions have the same form of the level, and functionals of the
level which differ only by the normalisation `-½ log det(D̄ᵀ D̄)` of the coarse gauge action.

With the exact decomposition `log Z_k[h] = F_k - F_0` (`IsLinearGaugeSetting.log_oneLoopFactor`,
`S-prop:exact-decomposition`) this compares the one-loop factors of two settings
`S-eq:linear-setting` with the same `D` and `h`, whatever their coarse gauge averages `P`, `P'`:
`log Z[h] - log Z'[h] = ½ log det(D̄'ᵀ D̄') - ½ log det(D̄ᵀ D̄)`
(`IsLinearGaugeSetting.log_oneLoopFactor_sub_log_oneLoopFactor`).  This is the comparison of the
two linear settings of the steps: §2.1 of the Supplement takes the plain linear part `Q^{pl}` of
the average with the restriction to the coarse sites, `S-sec:symbols` the linear part `Q` of the
relative average with the block average `Q'`, and `Q^{pl} = Q - D̄ Λ` (Core
`prop:relative-average`(iii), `RelativeAverage.two_linear_parts`).

## Main statements

* `CoreLean.WilsonLoop.levelForm_eq_of_sub_mem_range`,
  `CoreLean.WilsonLoop.levelFunctional_add_eq_of_sub_mem_range`: the form and the functional of a
  level depend on the average only modulo the coarse gauge directions.
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.log_oneLoopFactor_sub_log_oneLoopFactor`,
  `CoreLean.WilsonLoop.IsLinearGaugeSetting.oneLoopFactor_eq_of_sub_mem_range`: the one-loop
  factors of two such settings.

## References

* Supplement `S-sec:symbols` ((i), (ii)), `S-eq:linear-setting` and its application paragraph,
  `S-prop:exact-decomposition`, `S-cor:one-step`.
* Core `prop:relative-average`(iii).
-/

@[expose] public section

open Function LinearMap Module Submodule
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {X Y Z Ybar Ybar' : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar]
  [NormedAddCommGroup Ybar'] [InnerProductSpace ℝ Ybar'] [FiniteDimensional ℝ Ybar']
  {h : X →ₗ[ℝ] X} {Q Q' : X →ₗ[ℝ] Z} {Dbar : Ybar →ₗ[ℝ] Z} {Dbar' : Ybar' →ₗ[ℝ] Z}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Ybar]
  [FiniteDimensional ℝ Ybar'] in
/-- **The values of the form of a level depend on the average only modulo the coarse gauge
directions** (Supplement `S-sec:symbols`, (ii): "`{QA ∈ z + ran D̄} = {Q̃A ∈ z + ran D̄}`"): if
`ran D̄ = ran D̄'` and `Q - Q'` takes values in `ran D̄`, the constraints `Q A ∈ z + ran D̄` and
`Q' A ∈ z + ran D̄'` are the same. -/
theorem levelFormValues_eq_of_sub_mem_range (hR : range Dbar = range Dbar')
    (hQ : ∀ x, Q x - Q' x ∈ range Dbar) (z : Z) :
    levelFormValues h Q Dbar z = levelFormValues h Q' Dbar' z := by
  have hA (A : X) : Q' A - z ∈ range Dbar' ↔ Q A - z ∈ range Dbar := by
    rw [← hR, show Q' A - z = (Q A - z) - (Q A - Q' A) by abel]
    exact Submodule.sub_mem_iff_left _ (hQ A)
  simp only [levelFormValues, hA]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Ybar]
  [FiniteDimensional ℝ Ybar'] in
/-- **A form of a level for an average is one for every average which differs from it by coarse
gauge directions** (`levelFormValues_eq_of_sub_mem_range`). -/
theorem isLevelForm_iff_of_sub_mem_range (hR : range Dbar = range Dbar')
    (hQ : ∀ x, Q x - Q' x ∈ range Dbar) {Δ : Z →ₗ[ℝ] Z} :
    IsLevelForm h Q Dbar Δ ↔ IsLevelForm h Q' Dbar' Δ := by
  have he := levelFormValues_eq_of_sub_mem_range (h := h) hR hQ
  exact ⟨fun hΔ ↦ ⟨hΔ.isSymmetric, fun z ↦ he z ▸ hΔ.isLeast z⟩,
    fun hΔ ↦ ⟨hΔ.isSymmetric, fun z ↦ (he z).symm ▸ hΔ.isLeast z⟩⟩

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Ybar]
  [FiniteDimensional ℝ Ybar'] in
/-- **The form of a level depends on the average only modulo the coarse gauge directions**
(Supplement `S-sec:symbols`, (ii): "`Δ_k` … the same for `Q` and for `Q̃`"): `Δ = Δ'` if
`ran D̄ = ran D̄'` and `Q - Q'` takes values in `ran D̄`. -/
theorem levelForm_eq_of_sub_mem_range (hR : range Dbar = range Dbar')
    (hQ : ∀ x, Q x - Q' x ∈ range Dbar) : levelForm h Q Dbar = levelForm h Q' Dbar' := by
  have he : IsLevelForm h Q Dbar = IsLevelForm h Q' Dbar' :=
    funext fun _ ↦ propext (isLevelForm_iff_of_sub_mem_range hR hQ)
  unfold levelForm
  rw [he]

omit [FiniteDimensional ℝ X] in
/-- **The functional of a level depends on the average only modulo the coarse gauge directions,
up to the normalisation of the coarse gauge action** (Supplement `S-sec:symbols`, (ii): "`F_k` …
the same for `Q` and for `Q̃`", with the same `D̄`):
`F + ½ log det(D̄ᵀ D̄) = F' + ½ log det(D̄'ᵀ D̄')`. -/
theorem levelFunctional_add_eq_of_sub_mem_range (hR : range Dbar = range Dbar')
    (hQ : ∀ x, Q x - Q' x ∈ range Dbar) :
    levelFunctional h Q Dbar + Real.log (LinearMap.det (Dbar.adjoint ∘ₗ Dbar)) / 2 =
      levelFunctional h Q' Dbar' + Real.log (LinearMap.det (Dbar'.adjoint ∘ₗ Dbar')) / 2 := by
  have hK {K K' : Submodule ℝ Z} (hK : K = K') (T : Z →ₗ[ℝ] Z) :
      LinearMap.det (T.compress K) = LinearMap.det (T.compress K') := hK ▸ rfl
  simp only [levelFunctional, levelForm_eq_of_sub_mem_range hR hQ, sub_add_cancel,
    hK (congrArg _ hR)]

namespace IsLinearGaugeSetting

variable {D : Y →ₗ[ℝ] X} {P : Y →ₗ[ℝ] Ybar} {P' : Y →ₗ[ℝ] Ybar'}

/-- **The one-loop factors of two settings whose averages differ by coarse gauge directions**
(Supplement `S-sec:symbols`, (ii), with `S-prop:exact-decomposition`): for two settings
`S-eq:linear-setting` with the same `D` and `h`, averages `Q`, `Q'` with `Q - Q'` in `ran D̄`,
coarse gauge averages `P`, `P'` and coarse gauge actions `D̄`, `D̄'` of the same range,
`log Z[h] - log Z'[h] = ½ log det(D̄'ᵀ D̄') - ½ log det(D̄ᵀ D̄)`.  Both are `F_k - F_0`
(`log_oneLoopFactor`), and the functionals `F_k` of the two levels differ by the normalisations
of `D̄` and `D̄'` (`levelFunctional_add_eq_of_sub_mem_range`). -/
theorem log_oneLoopFactor_sub_log_oneLoopFactor (hS : IsLinearGaugeSetting D h Q P Dbar)
    (hS' : IsLinearGaugeSetting D h Q' P' Dbar') (hR : range Dbar = range Dbar')
    (hQ : ∀ x, Q x - Q' x ∈ range Dbar) :
    Real.log (oneLoopFactor D h Q P) - Real.log (oneLoopFactor D h Q' P') =
      (Real.log (LinearMap.det (Dbar'.adjoint ∘ₗ Dbar')) -
        Real.log (LinearMap.det (Dbar.adjoint ∘ₗ Dbar))) / 2 := by
  have := levelFunctional_add_eq_of_sub_mem_range (h := h) hR hQ
  rw [hS.log_oneLoopFactor, hS'.log_oneLoopFactor]
  linarith

/-- **The one-loop factor is positive** in a setting: its three determinants are
(`det_compress_adjoint_comp_self_ker_pos`, `det_compress_ker_inf_orthogonal_pos`). -/
theorem oneLoopFactor_pos (hS : IsLinearGaugeSetting D h Q P Dbar) :
    0 < oneLoopFactor D h Q P := by
  have hg := hS.det_compress_adjoint_comp_self_ker_pos
  have hw := hS.det_compress_ker_inf_orthogonal_pos
  have ha := det_self_comp_adjoint_pos hS.surjective_Q
  rw [oneLoopFactor]
  positivity

/-- **Two settings with the same coarse gauge action whose averages differ by coarse gauge
directions have the same one-loop factor** (Supplement `S-sec:symbols`, (ii)), whatever their
coarse gauge averages `P`, `P₂` (`log_oneLoopFactor_sub_log_oneLoopFactor`).  The coarse gauge
action `D̄` must be the same: where the two settings have different coarse gauge actions of the
same range (for instance multiples of each other, as the normalisations of the plain and the
relative averages may make them), `log_oneLoopFactor_sub_log_oneLoopFactor` gives the difference.
-/
theorem oneLoopFactor_eq_of_sub_mem_range {P₂ : Y →ₗ[ℝ] Ybar}
    (hS : IsLinearGaugeSetting D h Q P Dbar) (hS' : IsLinearGaugeSetting D h Q' P₂ Dbar)
    (hQ : ∀ x, Q x - Q' x ∈ range Dbar) :
    oneLoopFactor D h Q P = oneLoopFactor D h Q' P₂ := by
  have := hS.log_oneLoopFactor_sub_log_oneLoopFactor hS' rfl hQ
  rw [sub_self, zero_div, sub_eq_zero] at this
  exact Real.log_injOn_pos hS.oneLoopFactor_pos hS'.oneLoopFactor_pos this

end IsLinearGaugeSetting

end CoreLean.WilsonLoop
