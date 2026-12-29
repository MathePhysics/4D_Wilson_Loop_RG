module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Compression
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.NormDet
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SymmetricExt
public import CoreLean.WilsonLoop.Core.LinearGaugeIdentities

/-!
# The exact decomposition of the one-loop factor into the functionals of the levels

Supplement `S-sec:exact-decomposition` (`BALABAN_SUPPLEMENT.tex` §2.1) proves, in finite-dimensional
linear algebra, that the logarithm of the one-loop factor of a `k`-fold average is the difference
`F_k - F_0` of the functionals of the levels `k` and `0`, and that it telescopes over the steps.
The setting (`S-eq:linear-setting`) consists of finite-dimensional real inner product spaces
`X`, `Y`, `Z`, `Ȳ` and linear maps

`D : Y → X`, `h : X → X`, `Q : X → Z`, `P : Y → Ȳ`, `D̄ : Ȳ → Z`

with `D`, `D̄` injective, `h` symmetric and nonnegative with `h D = 0` and positive definite on
`(ran D)^⊥`, `Q` onto, `P Pᵀ = 1` and `Q D = D̄ P` (`S-eq:covariance-of-average`).  In the
application `X` is the space of the fine Lie-algebra-valued `1`-forms, `D = D_U` the linearised
gauge action at a background `U`, `h` the gauge invariant compression of the Hessian of the action,
`Q` the linearised `k`-fold average, `P` the restriction to the coarse sites and `D̄` the coarse
gauge action.

## Main definitions

* `CoreLean.WilsonLoop.levelFormValues h Q D̄ z`: the values `⟪A, h A⟫` at the `A` with
  `Q A ∈ z + ran D̄`.
* `CoreLean.WilsonLoop.IsLevelForm h Q D̄ Δ`: `Δ` is symmetric and `⟪z, Δ z⟫` is the minimum of
  these values for every `z`; `CoreLean.WilsonLoop.levelForm h Q D̄`: **the form `Δ` of a level**
  (`S-eq:level-form`), `⟪z, Δ z⟫ = min {⟪A, h A⟫ | Q A ∈ z + ran D̄}`.
* `CoreLean.WilsonLoop.levelFunctional h Q D̄`: **the functional of a level**
  (`S-eq:level-functional`), `F = ½ log det_⊥ Δ - ½ log det(D̄ᵀ D̄)`, `det_⊥` the determinant on
  `(ran D̄)^⊥`.
* `CoreLean.WilsonLoop.oneLoopFactor D h Q P`: **the one-loop factor** (`S-eq:one-loop-factor`),
  `Z_k[h] = det(Q Qᵀ)^{-1/2} det(h|_W)^{-1/2} det(D_0ᵀ D_0)^{1/2}`, with `Y_0 = ker P`,
  `D_0 = D|_{Y_0}` and `W = ker Q ⊖ D(Y_0)`.
* `CoreLean.WilsonLoop.residualGauge D P`: the residual gauge action `D_0 = D|_{Y_0}`.
* `CoreLean.WilsonLoop.IsLinearGaugeSetting D h Q P D̄`: the hypotheses of `S-eq:linear-setting`.
* `CoreLean.WilsonLoop.seqComp f j`: the composite `f_{j-1} ∘ ⋯ ∘ f_0` of a sequence of maps, the
  `j`-fold average `Q_j = Q̃_{j-1} ⋯ Q̃_0` and restriction `P_j` of `S-cor:one-step`; the
  identities of the steps pass to the composites (`seqComp_comp_of_comp_eq`,
  `seqComp_comp_adjoint`), and so do the properties they preserve (`seqComp_apply_mem`), the
  scalars (`seqComp_smul`, `seqComp_restrictScalars`) and the compressions (`seqComp_compress`).

## Main statements

* `CoreLean.WilsonLoop.isLevelForm_levelForm`: the minimum defining the form of a level is attained
  and is a quadratic form (`S-def:level-functionals`, the remark after it); the minimiser depends
  linearly on `z` (`LinearMap.IsPositive.exists_linear_forall_le_of_sub_mem`).
* `CoreLean.WilsonLoop.levelForm_id`, `levelFunctional_id`: the level `0`, `Δ_0 = h` and
  `F_0 = ½ log det_⊥ h - ½ log det(Dᵀ D)` (`S-def:level-functionals`).
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.levelForm_comp_Dbar`,
  `IsLinearGaugeSetting.inner_levelForm_pos`, `IsLinearGaugeSetting.levelFunctional_eq`: **the form
  on the whole space** (`S-lem:full-space-form`), `Δ_k` vanishes on `ran D̄_k`, is positive
  definite on its complement, and `F_k = ½ log det 𝒟_k - log det(D̄_kᵀ D̄_k)`,
  `𝒟_k = Δ_k + D̄_k D̄_kᵀ`.
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.isLinearGaugeSetting_levelForm`,
  `IsLinearGaugeSetting.levelForm_levelForm`: **the setting of one step** (`S-cor:one-step`, the
  first part of its proof), and its levels.

The exact decomposition itself (`S-prop:exact-decomposition`,
`IsLinearGaugeSetting.log_oneLoopFactor`), and its consequences over the steps (`S-cor:one-step`,
`IsLinearGaugeSetting.log_oneLoopFactor_step` and `sum_log_oneLoopFactor`), are proved in
`Core/ExactDecompositionProof.lean`.

## Implementation notes

* **Transposes** are adjoints (`LinearMap.adjoint`), and restrictions of forms to subspaces are
  compressions (`LinearMap.compress`): `det(h|_W)` is `det (h.compress W)` and `det(D_0ᵀ D_0)` is
  `det ((Dᵀ D).compress (ker P))`.
* **The form of a level** is defined by its minimum property: `levelForm h Q D̄` is the symmetric
  operator whose form is the minimum, when the minimum is attained and quadratic (always, for `h`
  nonnegative and `Q` onto, `isLevelForm_levelForm`), and `0` otherwise (a junk value).
* **The levels of `S-cor:one-step`** are the spaces `Z j`, `Ȳ j` of a sequence, with `Z 0 = X`,
  `Ȳ 0 = Y` and `D̄_0 = D`, and the maps `Q̃ j : Z j → Z (j + 1)`, `P̃ j : Ȳ j → Ȳ (j + 1)`.
* **Not here.**  The application on the tori of the chain (Supplement `S-sec:symbols`, cosets of
  the momentum, and Step 1 of `S-prop:one-loop-window`) needs the linearised gauge action `D_U`,
  the gauge invariant Hessian `h` (`S-eq:gauge-invariant-hessian`), the linearised averages `Q_j(U)`
  and the coarse gauge actions `D̄_j` on our lattice, and their restriction to the Bloch cosets of a
  momentum.

## References

* Supplement `S-sec:exact-decomposition`: `S-eq:linear-setting`, `S-eq:covariance-of-average`,
  `S-def:level-functionals` (`S-eq:one-loop-factor`, `S-eq:level-form`, `S-eq:level-functional`),
  `S-prop:exact-decomposition` (`S-eq:feynman-determinant`), `S-cor:one-step`,
  `S-lem:full-space-form` (`S-eq:level-functional-full`).
-/

@[expose] public section

open Function LinearMap Module Submodule
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {X Y Z Ybar : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar]

/-! ### The form and the functional of a level -/

section Level

variable (h : X →ₗ[ℝ] X) (Q : X →ₗ[ℝ] Z) (Dbar : Ybar →ₗ[ℝ] Z)

/-- **The values of the form of a level** at `z` (Supplement `S-eq:level-form`): the numbers
`⟪A, h A⟫` at the `A` with `Q A ∈ z + ran D̄`. -/
def levelFormValues (z : Z) : Set ℝ :=
  (fun A ↦ ⟪A, h A⟫) '' {A | Q A - z ∈ range Dbar}

/-- `Δ` is **a form of the level** (Supplement `S-eq:level-form`): `Δ` is symmetric, and
`⟪z, Δ z⟫ = min {⟪A, h A⟫ | Q A ∈ z + ran D̄}`, the minimum being attained, for every `z`. -/
structure IsLevelForm (Δ : Z →ₗ[ℝ] Z) : Prop where
  isSymmetric : Δ.IsSymmetric
  isLeast (z : Z) : IsLeast (levelFormValues h Q Dbar z) ⟪z, Δ z⟫

open Classical in
/-- **The form `Δ` of a level** (Supplement `S-def:level-functionals`, `S-eq:level-form`): the
symmetric operator with `⟪z, Δ z⟫ = min {⟪A, h A⟫ | Q A ∈ z + ran D̄}`, which depends on `z` modulo
`ran D̄`.  The minimum is attained and quadratic for `h` nonnegative and `Q` onto
(`isLevelForm_levelForm`), and `levelForm` is `0` when no such operator exists (a junk value). -/
def levelForm : Z →ₗ[ℝ] Z :=
  if hΔ : ∃ Δ, IsLevelForm h Q Dbar Δ then hΔ.choose else 0

/-- **The functional of a level** (Supplement `S-def:level-functionals`, `S-eq:level-functional`):
`F = ½ log det_⊥ Δ - ½ log det(D̄ᵀ D̄)`, with `det_⊥` the determinant on `(ran D̄)^⊥` of the form
`Δ` of the level (`levelForm`). -/
def levelFunctional : ℝ :=
  Real.log (LinearMap.det ((levelForm h Q Dbar).compress (range Dbar)ᗮ)) / 2 -
    Real.log (LinearMap.det (Dbar.adjoint ∘ₗ Dbar)) / 2

variable {h Q Dbar}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Ybar] in
/-- A form of a level is unique: two symmetric operators with the same form are equal. -/
theorem IsLevelForm.unique {Δ Δ' : Z →ₗ[ℝ] Z} (hΔ : IsLevelForm h Q Dbar Δ)
    (hΔ' : IsLevelForm h Q Dbar Δ') : Δ = Δ' := by
  refine hΔ.isSymmetric.ext_of_inner_map_self hΔ'.isSymmetric fun z ↦ ?_
  rw [real_inner_comm z, real_inner_comm z, (hΔ.isLeast z).unique (hΔ'.isLeast z)]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Ybar] in
/-- A form of a level (Supplement `S-def:level-functionals`, `S-eq:level-form`) is the form
`levelForm` of the level. -/
theorem IsLevelForm.levelForm_eq {Δ : Z →ₗ[ℝ] Z} (hΔ : IsLevelForm h Q Dbar Δ) :
    levelForm h Q Dbar = Δ := by
  have hex : ∃ Δ, IsLevelForm h Q Dbar Δ := ⟨Δ, hΔ⟩
  rw [levelForm, dite_eq_left hex]
  exact hex.choose_spec.unique hΔ

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Ybar] in
/-- The values of the form of a level at `z` depend on `z` modulo `ran D̄` only. -/
theorem levelFormValues_add_apply (z : Z) (ω : Ybar) :
    levelFormValues h Q Dbar (z + Dbar ω) = levelFormValues h Q Dbar z := by
  have (A : X) : Q A - (z + Dbar ω) ∈ range Dbar ↔ Q A - z ∈ range Dbar := by
    rw [show Q A - (z + Dbar ω) = Q A - z - Dbar ω by abel]
    exact ⟨fun hA ↦ by simpa using add_mem hA (mem_range_self Dbar ω),
      fun hA ↦ sub_mem hA (mem_range_self Dbar ω)⟩
  simp only [levelFormValues, this]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Ybar] in
/-- The form of a level depends on `z` modulo `ran D̄` only. -/
theorem IsLevelForm.inner_add_apply {Δ : Z →ₗ[ℝ] Z} (hΔ : IsLevelForm h Q Dbar Δ) (z : Z)
    (ω : Ybar) : ⟪z + Dbar ω, Δ (z + Dbar ω)⟫ = ⟪z, Δ z⟫ :=
  (hΔ.isLeast (z + Dbar ω)).unique (by rw [levelFormValues_add_apply]; exact hΔ.isLeast z)

omit [FiniteDimensional ℝ Ybar] in
/-- **The minimum defining the form of a level is attained and quadratic** (Supplement
`S-def:level-functionals` and the remark after it) for `h` nonnegative and `Q` onto: on the
affine space `{A | Q A ∈ z + ran D̄}`, the coset `s z + Q⁻¹(ran D̄)` for a right inverse `s` of
`Q`, the minimiser of `⟪A, h A⟫` can be chosen linear in `z`
(`LinearMap.IsPositive.exists_linear_forall_le_of_sub_mem`), and the form is `⟪a z, h (a z)⟫`. -/
theorem exists_isLevelForm (hh : h.IsPositive) (hQ : Surjective Q) :
    ∃ Δ, IsLevelForm h Q Dbar Δ := by
  obtain ⟨s, hs⟩ := Q.exists_rightInverse_of_surjective (range_eq_top.2 hQ)
  have hQs (z : Z) : Q (s z) = z := LinearMap.congr_fun hs z
  obtain ⟨a, haK, ha⟩ := hh.exists_linear_forall_le_of_sub_mem ((range Dbar).comap Q) s
  refine ⟨a.adjoint ∘ₗ h ∘ₗ a, (hh.adjoint_conj a).isSymmetric, fun z ↦ ⟨⟨a z, ?_, ?_⟩, ?_⟩⟩
  · simpa [hQs] using haK z
  · simp [adjoint_inner_right]
  · rintro _ ⟨A, hA, rfl⟩
    change ⟪z, a.adjoint (h (a z))⟫ ≤ ⟪A, h A⟫
    rw [adjoint_inner_right]
    exact ha z A (by simpa [hQs] using hA)

omit [FiniteDimensional ℝ Ybar] in
/-- **The form of a level** (Supplement `S-def:level-functionals` and the remark after it):
for `h` nonnegative and `Q` onto, `levelForm h Q D̄` is symmetric and its form is the attained
minimum `min {⟪A, h A⟫ | Q A ∈ z + ran D̄}` (`exists_isLevelForm`). -/
theorem isLevelForm_levelForm (hh : h.IsPositive) (hQ : Surjective Q) :
    IsLevelForm h Q Dbar (levelForm h Q Dbar) := by
  obtain ⟨Δ, hΔ⟩ := exists_isLevelForm (Dbar := Dbar) hh hQ
  rwa [hΔ.levelForm_eq]

omit [FiniteDimensional ℝ Ybar] in
/-- The form of a level is nonnegative. -/
theorem isPositive_levelForm (hh : h.IsPositive) (hQ : Surjective Q) :
    (levelForm h Q Dbar).IsPositive := by
  have hΔ := isLevelForm_levelForm (Dbar := Dbar) hh hQ
  refine ⟨hΔ.isSymmetric, fun z ↦ ?_⟩
  obtain ⟨A, -, hA⟩ := (hΔ.isLeast z).1
  simpa [← hA, real_inner_comm] using hh.inner_nonneg_right A

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
/-- **The level `0`** (Supplement `S-def:level-functionals`): for `Q_0 = 1` and `D̄_0 = D`,
`Δ_0 = h`, because `h D = 0`. -/
theorem levelForm_id {D : Y →ₗ[ℝ] X} (hh : h.IsSymmetric) (hD : h ∘ₗ D = 0) :
    levelForm h LinearMap.id D = h := by
  refine IsLevelForm.levelForm_eq ⟨hh, fun z ↦ ⟨⟨z, ⟨0, by simp⟩, rfl⟩, ?_⟩⟩
  rintro _ ⟨A, ⟨ω, hω⟩, rfl⟩
  have hA : A = z + D ω := by rw [hω]; simp
  rw [hA]
  exact (hh.inner_add_apply_add_of_apply_eq_zero (LinearMap.congr_fun hD ω) z).ge

/-- **The functional of the level `0`** (Supplement `S-def:level-functionals`):
`F_0 = ½ log det_⊥ h - ½ log det(Dᵀ D)`. -/
theorem levelFunctional_id {D : Y →ₗ[ℝ] X} (hh : h.IsSymmetric) (hD : h ∘ₗ D = 0) :
    levelFunctional h LinearMap.id D = Real.log (LinearMap.det (h.compress (range D)ᗮ)) / 2 -
      Real.log (LinearMap.det (D.adjoint ∘ₗ D)) / 2 := by
  rw [levelFunctional, levelForm_id hh hD]

end Level

section NextLevel

variable {Z' Ybar' : Type*}
  [NormedAddCommGroup Z'] [InnerProductSpace ℝ Z'] [FiniteDimensional ℝ Z']
  [NormedAddCommGroup Ybar'] [InnerProductSpace ℝ Ybar']
  {h : X →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z} {Dbar : Ybar →ₗ[ℝ] Z}
  {Qs : Z →ₗ[ℝ] Z'} {Ps : Ybar →ₗ[ℝ] Ybar'} {Dbar' : Ybar' →ₗ[ℝ] Z'}

omit [FiniteDimensional ℝ Ybar] in
/-- **The form of the next level from the form of a level** (Supplement `S-cor:one-step`, in its
proof): for `h` nonnegative, `Q` and `Q̃` onto and `Q̃ D̄ = D̄' P̃`,
`min {⟪z', Δ z'⟫ | Q̃ z' ∈ z + ran D̄'}` is `min {⟪A, h A⟫ | Q̃ Q A ∈ z + ran D̄'}`: the form of a
level of the average `Q̃` of the forms `Δ` of the level of `Q` is the form of the level of
`Q̃ Q`. -/
theorem levelForm_levelForm (hh : h.IsPositive) (hQ : Surjective Q) (hQs : Surjective Qs)
    (hQD' : Qs ∘ₗ Dbar = Dbar' ∘ₗ Ps) :
    levelForm (levelForm h Q Dbar) Qs Dbar' = levelForm h (Qs ∘ₗ Q) Dbar' := by
  have hΔ := isLevelForm_levelForm (Dbar := Dbar) hh hQ
  have hΔ' := isLevelForm_levelForm (Dbar := Dbar') hh
    (by rw [coe_comp]; exact hQs.comp hQ : Surjective (Qs ∘ₗ Q))
  have hQD (ω : Ybar) : Qs (Dbar ω) = Dbar' (Ps ω) := LinearMap.congr_fun hQD' ω
  -- every `z'` with `Q̃ z' ∈ z + ran D̄_{k+1}` bounds the form of the level `k + 1` at `z`
  have hle (z : Z') (z' : Z) (hz' : Qs z' - z ∈ range Dbar') :
      ⟪z, levelForm h (Qs ∘ₗ Q) Dbar' z⟫ ≤ ⟪z', levelForm h Q Dbar z'⟫ := by
    obtain ⟨A, ⟨ω, hω⟩, hA⟩ := (hΔ.isLeast z').1
    rw [← hA]
    refine (hΔ'.isLeast z).2 ⟨A, ?_, rfl⟩
    have : (Qs ∘ₗ Q) A - z = Dbar' (Ps ω) + (Qs z' - z) := by
      rw [← hQD, hω, coe_comp, Function.comp_apply, map_sub]; abel
    change (Qs ∘ₗ Q) A - z ∈ range Dbar'
    rw [this]
    exact add_mem (mem_range_self _ _) hz'
  refine IsLevelForm.levelForm_eq ⟨hΔ'.isSymmetric, fun z ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨A, hA, hAz⟩ := (hΔ'.isLeast z).1
    refine ⟨Q A, hA, le_antisymm ?_ (hle z (Q A) hA)⟩
    rw [← hAz]
    exact (hΔ.isLeast (Q A)).2 ⟨A, ⟨0, by simp⟩, rfl⟩
  · rintro _ ⟨z', hz', rfl⟩
    exact hle z z' hz'

end NextLevel

/-! ### The one-loop factor and the setting -/

/-- **The one-loop factor of an average** (Supplement `S-def:level-functionals`,
`S-eq:one-loop-factor`): `Z_k[h] = det(Q Qᵀ)^{-1/2} det(h|_W)^{-1/2} det(D_0ᵀ D_0)^{1/2}`, with the
residual gauge transformations `Y_0 = ker P`, `D_0 = D|_{Y_0}` and the fields
`W = ker Q ⊖ D(Y_0)` of the kernel of the average transverse to the residual gauge orbits.  Up to a
constant it is the constrained Gaussian integral of `e^{-⟪A, h A⟫/2} δ(Q A)` over a slice of the
residual gauge orbits. -/
def oneLoopFactor (D : Y →ₗ[ℝ] X) (h : X →ₗ[ℝ] X) (Q : X →ₗ[ℝ] Z) (P : Y →ₗ[ℝ] Ybar) : ℝ :=
  √(LinearMap.det ((D.adjoint ∘ₗ D).compress (ker P))) /
    (√(LinearMap.det (Q ∘ₗ Q.adjoint)) * √(LinearMap.det (h.compress (ker Q ⊓ ((ker P).map D)ᗮ))))

/-- **The residual gauge action** `D_0 = D|_{Y_0}` (Supplement `S-eq:linear-setting`, the paragraph
after it): the action of the gauge transformations `Y_0 = ker P` which are trivial at the coarse
sites. -/
def residualGauge (D : Y →ₗ[ℝ] X) (P : Y →ₗ[ℝ] Ybar) : ker P →ₗ[ℝ] X :=
  D ∘ₗ (ker P).subtype

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Ybar] in
@[simp]
theorem residualGauge_apply (D : Y →ₗ[ℝ] X) (P : Y →ₗ[ℝ] Ybar) (ω : ker P) :
    residualGauge D P ω = D ω :=
  rfl

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] [FiniteDimensional ℝ Ybar] in
/-- The residual gauge directions: `ran D_0 = D(Y_0)`. -/
theorem range_residualGauge (D : Y →ₗ[ℝ] X) (P : Y →ₗ[ℝ] Ybar) :
    range (residualGauge D P) = (ker P).map D := by
  rw [residualGauge, range_comp, range_subtype]

omit [FiniteDimensional ℝ Ybar] in
/-- The Gram operator of the residual gauge action is the compression of that of `D`:
`D_0ᵀ D_0 = (Dᵀ D)|_{Y_0}`, the operator of the factor `det(D_0ᵀ D_0)^{1/2}` of `oneLoopFactor`. -/
theorem adjoint_comp_self_residualGauge (D : Y →ₗ[ℝ] X) (P : Y →ₗ[ℝ] Ybar) :
    (residualGauge D P).adjoint ∘ₗ residualGauge D P = (D.adjoint ∘ₗ D).compress (ker P) :=
  (compress_adjoint_comp_self D (ker P)).symm

/-- **The setting of the exact decomposition** (Supplement `S-eq:linear-setting`,
`S-eq:covariance-of-average`): the identities `h ≥ 0`, `h D = 0`, `P Pᵀ = 1` and `Q D = D̄ P`
(`IsLinearGaugeIdentities`), with `D` and `D̄` injective, `h` positive definite on `(ran D)^⊥`,
and `Q` onto. -/
structure IsLinearGaugeSetting (D : Y →ₗ[ℝ] X) (h : X →ₗ[ℝ] X) (Q : X →ₗ[ℝ] Z) (P : Y →ₗ[ℝ] Ybar)
    (Dbar : Ybar →ₗ[ℝ] Z) : Prop extends IsLinearGaugeIdentities D h Q P Dbar where
  injective_D : Injective D
  injective_Dbar : Injective Dbar
  inner_pos : ∀ x ∈ (range D)ᗮ, x ≠ 0 → 0 < ⟪x, h x⟫
  surjective_Q : Surjective Q

namespace IsLinearGaugeSetting

variable {D : Y →ₗ[ℝ] X} {h : X →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z} {P : Y →ₗ[ℝ] Ybar}
  {Dbar : Ybar →ₗ[ℝ] Z}

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
/-- The residual gauge action `D_0 = D|_{Y_0}` is injective. -/
theorem injective_residualGauge (hS : IsLinearGaugeSetting D h Q P Dbar) :
    Injective (residualGauge D P) := by
  rw [residualGauge, coe_comp]
  exact hS.injective_D.comp (ker P).injective_subtype

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] in
/-- The kernel of `h` is the range of `D`: `⟪x, h x⟫ = 0` forces `x ∈ ran D`. -/
theorem mem_range_D_of_inner_eq_zero (hS : IsLinearGaugeSetting D h Q P Dbar) {x : X}
    (hx : ⟪x, h x⟫ = 0) : x ∈ range D := by
  set p := (range D).starProjection x
  have hp : h p = 0 := by
    obtain ⟨ω, hω⟩ := (range D).starProjection_apply_mem x
    rw [show p = D ω from hω.symm]
    exact LinearMap.congr_fun hS.h_comp_D ω
  have hq : x - p ∈ (range D)ᗮ := (range D).sub_starProjection_mem_orthogonal x
  have hxq : ⟪x - p, h (x - p)⟫ = 0 := by
    rw [map_sub, hp, sub_zero, inner_sub_left, ← hS.isPositive_h.isSymmetric p, hp,
      inner_zero_left, sub_zero, hx]
  have : x - p = 0 := by_contra fun hne ↦ (hS.inner_pos _ hq hne).ne' hxq
  rw [sub_eq_zero.1 this]
  exact (range D).starProjection_apply_mem x

/-- **The form vanishes on the gauge directions** (Supplement `S-lem:full-space-form`):
`Δ_k D̄_k = 0`, since `⟪z, Δ_k z⟫` depends on `z` modulo `ran D̄_k` only and `Δ_k ≥ 0`. -/
theorem levelForm_comp_Dbar (hS : IsLinearGaugeSetting D h Q P Dbar) :
    levelForm h Q Dbar ∘ₗ Dbar = 0 := by
  have hΔ := isLevelForm_levelForm (Dbar := Dbar) hS.isPositive_h hS.surjective_Q
  ext ω
  refine (isPositive_levelForm hS.isPositive_h hS.surjective_Q).apply_eq_zero_of_inner_self_eq_zero
    ?_
  simpa using hΔ.inner_add_apply 0 ω

/-- **The form is positive definite transversally to the gauge directions** (Supplement
`S-lem:full-space-form`): `⟪z, Δ_k z⟫ > 0` for `0 ≠ z ⊥ ran D̄_k`.  A minimiser of a vanishing form
is a gauge direction `D ω`, and then `z ∈ Q_k D ω + ran D̄_k = ran D̄_k`. -/
theorem inner_levelForm_pos (hS : IsLinearGaugeSetting D h Q P Dbar) :
    ∀ z ∈ (range Dbar)ᗮ, z ≠ 0 → 0 < ⟪z, levelForm h Q Dbar z⟫ := by
  intro z hz hz0
  have hΔ := isLevelForm_levelForm (Dbar := Dbar) hS.isPositive_h hS.surjective_Q
  refine ((isPositive_levelForm hS.isPositive_h hS.surjective_Q).inner_nonneg_right z).lt_of_ne
    fun h0 ↦ hz0 ?_
  obtain ⟨A, hA, hAz⟩ := (hΔ.isLeast z).1
  obtain ⟨ω, rfl⟩ := hS.mem_range_D_of_inner_eq_zero (hAz.trans h0.symm)
  have hQD : Q (D ω) = Dbar (P ω) := LinearMap.congr_fun hS.Q_comp_D ω
  have hzR : z ∈ range Dbar := by
    have := sub_mem (mem_range_self Dbar (P ω)) hA
    rwa [hQD, sub_sub_cancel] at this
  exact inner_self_eq_zero.1 (hz z hzR)

/-- **The functional of a level from the form on the whole space** (Supplement
`S-lem:full-space-form`, `S-eq:level-functional-full`): `F_k = ½ log det 𝒟_k - log det(D̄_kᵀ D̄_k)`
with `𝒟_k = Δ_k + D̄_k D̄_kᵀ`, by the block form `det 𝒟_k = det(D̄_kᵀ D̄_k) det_⊥ Δ_k`
(`LinearMap.IsSymmetric.det_add_comp_adjoint`, the general form of `S-eq:feynman-determinant`). -/
theorem levelFunctional_eq (hS : IsLinearGaugeSetting D h Q P Dbar) :
    levelFunctional h Q Dbar =
      Real.log (LinearMap.det (levelForm h Q Dbar + Dbar ∘ₗ Dbar.adjoint)) / 2 -
        Real.log (LinearMap.det (Dbar.adjoint ∘ₗ Dbar)) := by
  have hΔ := isPositive_levelForm (Dbar := Dbar) hS.isPositive_h hS.surjective_Q
  have h₁ : 0 < LinearMap.det (Dbar.adjoint ∘ₗ Dbar) := det_adjoint_comp_self_pos hS.injective_Dbar
  have h₂ : 0 < LinearMap.det ((levelForm h Q Dbar).compress (range Dbar)ᗮ) :=
    (hΔ.compress _).det_pos (isUnit_of_forall_inner_self_pos fun z hz ↦ by
      rw [inner_compress]
      exact hS.inner_levelForm_pos z z.2 fun h0 ↦ hz (Subtype.ext h0))
  rw [levelFunctional, hΔ.isSymmetric.det_add_comp_adjoint hS.injective_Dbar hS.levelForm_comp_Dbar,
    Real.log_mul h₁.ne' h₂.ne']
  ring

variable {Z' Ybar' : Type*}
  [NormedAddCommGroup Z'] [InnerProductSpace ℝ Z'] [FiniteDimensional ℝ Z']
  [NormedAddCommGroup Ybar'] [InnerProductSpace ℝ Ybar'] [FiniteDimensional ℝ Ybar']
  {Qs : Z →ₗ[ℝ] Z'} {Ps : Ybar →ₗ[ℝ] Ybar'} {Dbar' : Ybar' →ₗ[ℝ] Z'}

omit [FiniteDimensional ℝ Z'] in
/-- **The setting of one step** (Supplement `S-cor:one-step`, the first part of the proof): if the
averages `Q` and `Q̃ Q` with the restrictions `P` and `P̃ P` are settings, then so is the step
`(Z_k, Δ_k, Ȳ_k, D̄_k, Q̃, P̃, D̄_{k+1})`. -/
theorem isLinearGaugeSetting_levelForm (hS : IsLinearGaugeSetting D h Q P Dbar)
    (hS' : IsLinearGaugeSetting D h (Qs ∘ₗ Q) (Ps ∘ₗ P) Dbar') :
    IsLinearGaugeSetting Dbar (levelForm h Q Dbar) Qs Ps Dbar' where
  injective_D := hS.injective_Dbar
  injective_Dbar := hS'.injective_Dbar
  isPositive_h := isPositive_levelForm hS.isPositive_h hS.surjective_Q
  h_comp_D := hS.levelForm_comp_Dbar
  inner_pos := hS.inner_levelForm_pos
  surjective_Q := by
    have := hS'.surjective_Q
    rw [coe_comp] at this
    exact this.of_comp
  P_comp_adjoint := by
    have := hS'.P_comp_adjoint
    rwa [adjoint_comp, LinearMap.comp_assoc, ← LinearMap.comp_assoc (adjoint Ps) (adjoint P) P,
      hS.P_comp_adjoint, LinearMap.id_comp] at this
  Q_comp_D := by
    ext y
    obtain ⟨x, rfl⟩ := hS.surjective_P y
    have h₁ := LinearMap.congr_fun hS.Q_comp_D x
    have h₂ := LinearMap.congr_fun hS'.Q_comp_D x
    simp only [coe_comp, Function.comp_apply] at h₁ h₂ ⊢
    rw [← h₁, h₂]

/-- **The form of the next level from the form of a level** in the setting (Supplement
`S-cor:one-step`, in its proof): the form of the level `1` of the step is `Δ_{k+1}`
(`CoreLean.WilsonLoop.levelForm_levelForm`). -/
theorem levelForm_levelForm (hS : IsLinearGaugeSetting D h Q P Dbar)
    (hS' : IsLinearGaugeSetting D h (Qs ∘ₗ Q) (Ps ∘ₗ P) Dbar') :
    levelForm (levelForm h Q Dbar) Qs Dbar' = levelForm h (Qs ∘ₗ Q) Dbar' :=
  _root_.CoreLean.WilsonLoop.levelForm_levelForm hS.isPositive_h hS.surjective_Q
    (hS.isLinearGaugeSetting_levelForm hS').surjective_Q
    (hS.isLinearGaugeSetting_levelForm hS').Q_comp_D

end IsLinearGaugeSetting

/-! ### The composite of a sequence of maps -/

/-- **The composite of a sequence of maps** `E 0 → E 1 → ⋯ → E j`,
`seqComp f j = f (j - 1) ∘ ⋯ ∘ f 0`: the `j`-fold average `Q_j = Q̃_{j-1} ⋯ Q̃_0` and restriction
`P_j` of Supplement `S-cor:one-step`. -/
def seqComp {R : Type*} [Semiring R] {E : ℕ → Type*} [∀ j, AddCommMonoid (E j)]
    [∀ j, Module R (E j)] (f : ∀ j, E j →ₗ[R] E (j + 1)) : ∀ j, E 0 →ₗ[R] E j
  | 0 => LinearMap.id
  | j + 1 => f j ∘ₗ seqComp f j

section SeqComp

variable {R : Type*} [Semiring R] {E : ℕ → Type*} [∀ j, AddCommMonoid (E j)]
  [∀ j, Module R (E j)]

@[simp]
theorem seqComp_zero (f : ∀ j, E j →ₗ[R] E (j + 1)) : seqComp f 0 = LinearMap.id :=
  rfl

theorem seqComp_succ (f : ∀ j, E j →ₗ[R] E (j + 1)) (j : ℕ) :
    seqComp f (j + 1) = f j ∘ₗ seqComp f j :=
  rfl

/-- **The composite of maps which preserve a property preserves it**: if each `f i`, `i < j`, maps
the vectors with the property `p i` to vectors with the property `p (i + 1)`, then `seqComp f j`
maps a vector with the property `p 0` to one with the property `p j`.  For the averages of the
levels: the steps `Q(M^i(U))` preserve the `𝔤`-valued forms, hence so do their composites. -/
theorem seqComp_apply_mem {f : ∀ j, E j →ₗ[R] E (j + 1)} {p : ∀ j, E j → Prop} :
    ∀ {j}, (∀ i < j, ∀ x, p i x → p (i + 1) (f i x)) → ∀ {x}, p 0 x → p j (seqComp f j x)
  | 0, _, _, hx => hx
  | j + 1, hf, _, hx =>
    hf j j.lt_succ_self _ (seqComp_apply_mem (fun i hi ↦ hf i (hi.trans j.lt_succ_self)) hx)

/-- **The composite of the multiples of maps** by a scalar `a` is `a ^ j` times their composite. -/
theorem seqComp_smul {R : Type*} [CommSemiring R] {E : ℕ → Type*} [∀ j, AddCommMonoid (E j)]
    [∀ j, Module R (E j)] (a : R) (f : ∀ j, E j →ₗ[R] E (j + 1)) :
    ∀ j, seqComp (fun i ↦ a • f i) j = a ^ j • seqComp f j
  | 0 => by rw [seqComp_zero, seqComp_zero, pow_zero, one_smul]
  | j + 1 => by
    rw [seqComp_succ, seqComp_succ, seqComp_smul a f j, LinearMap.smul_comp, LinearMap.comp_smul,
      smul_smul, pow_succ']

/-- **The composite of the maps read over a subring of scalars** is their composite read over it. -/
theorem seqComp_restrictScalars {S : Type*} [Semiring S] [∀ j, Module S (E j)]
    [∀ j, LinearMap.CompatibleSMul (E j) (E (j + 1)) R S]
    [∀ j, LinearMap.CompatibleSMul (E 0) (E j) R S] (f : ∀ j, E j →ₗ[S] E (j + 1)) :
    ∀ j, seqComp (fun i ↦ (f i).restrictScalars R) j = (seqComp f j).restrictScalars R
  | 0 => rfl
  | j + 1 => by rw [seqComp_succ, seqComp_restrictScalars f j]; rfl

/-- **The composites of two sequences intertwined by a family of maps** are intertwined: if
`f i ∘ g i = g (i + 1) ∘ p i` for `i < j`, then `seqComp f j ∘ g 0 = g j ∘ seqComp p j`.  For the
averages and the gauge actions of the levels (Supplement `S-eq:linear-setting`, the paragraph after
it): the identities `Q̃_i D̄_i = D̄_{i+1} P̃_i` of the steps give `Q_j D = D̄_j P_j`
(`S-eq:covariance-of-average`). -/
theorem seqComp_comp_of_comp_eq {F : ℕ → Type*} [∀ j, AddCommMonoid (F j)] [∀ j, Module R (F j)]
    {f : ∀ j, E j →ₗ[R] E (j + 1)} {p : ∀ j, F j →ₗ[R] F (j + 1)} {g : ∀ j, F j →ₗ[R] E j} :
    ∀ {j}, (∀ i < j, f i ∘ₗ g i = g (i + 1) ∘ₗ p i) → seqComp f j ∘ₗ g 0 = g j ∘ₗ seqComp p j
  | 0, _ => rfl
  | j + 1, hfg => by
    rw [seqComp_succ, seqComp_succ, LinearMap.comp_assoc,
      seqComp_comp_of_comp_eq fun i hi ↦ hfg i (hi.trans j.lt_succ_self), ← LinearMap.comp_assoc,
      hfg j j.lt_succ_self, LinearMap.comp_assoc]

/-- **The composite of compressions is the compression of the composite**, where the maps preserve
the subspaces: if `ι i : F i → E i` has a left inverse `π i`, and each `f i`, `i < j`, maps the
image of `ι i` into that of `ι (i + 1)` (`f i ∘ ι i = ι (i + 1) ∘ π (i + 1) ∘ f i ∘ ι i`), then
the composite of the compressions `π (i + 1) ∘ f i ∘ ι i` is `π j ∘ seqComp f j ∘ ι 0`.  For the
`𝔤`-valued forms inside the matrix-valued ones (`LieSpace.seqComp_compressL2`). -/
theorem seqComp_compress {F : ℕ → Type*} [∀ j, AddCommMonoid (F j)] [∀ j, Module R (F j)]
    {f : ∀ j, E j →ₗ[R] E (j + 1)} {ι : ∀ j, F j →ₗ[R] E j} {π : ∀ j, E j →ₗ[R] F j}
    (hπι : ∀ j, π j ∘ₗ ι j = LinearMap.id) {j : ℕ}
    (hf : ∀ i < j, ι (i + 1) ∘ₗ π (i + 1) ∘ₗ f i ∘ₗ ι i = f i ∘ₗ ι i) :
    seqComp (fun i ↦ π (i + 1) ∘ₗ f i ∘ₗ ι i) j = π j ∘ₗ seqComp f j ∘ₗ ι 0 := by
  rw [seqComp_comp_of_comp_eq fun i hi ↦ (hf i hi).symm, ← LinearMap.comp_assoc, hπι,
    LinearMap.id_comp]

end SeqComp

/-- **The composite of coisometries is a coisometry**: if `p i (p i)ᵀ = 1` for `i < j`, then
`P_j P_jᵀ = 1` for `P_j = seqComp p j`.  For the restrictions of the levels (Supplement
`S-eq:linear-setting`, `S-cor:one-step`): `P̃_i P̃_iᵀ = 1` for the steps gives `P_j P_jᵀ = 1`. -/
theorem seqComp_comp_adjoint {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)]
    [∀ j, InnerProductSpace ℝ (E j)] [∀ j, FiniteDimensional ℝ (E j)]
    {p : ∀ j, E j →ₗ[ℝ] E (j + 1)} :
    ∀ {j}, (∀ i < j, p i ∘ₗ (p i).adjoint = LinearMap.id) →
      seqComp p j ∘ₗ (seqComp p j).adjoint = LinearMap.id
  | 0, _ => by rw [seqComp_zero, LinearMap.adjoint_id, LinearMap.id_comp]
  | j + 1, hp => by
    rw [seqComp_succ, LinearMap.adjoint_comp]
    change p j ∘ₗ (seqComp p j ∘ₗ (seqComp p j).adjoint) ∘ₗ (p j).adjoint = _
    rw [seqComp_comp_adjoint fun i hi ↦ hp i (hi.trans j.lt_succ_self), LinearMap.id_comp,
      hp j j.lt_succ_self]

end CoreLean.WilsonLoop
