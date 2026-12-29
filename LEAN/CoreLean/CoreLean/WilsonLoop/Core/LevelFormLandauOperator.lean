module

public import CoreLean.WilsonLoop.Core.LandauOperatorPositive
public import CoreLean.WilsonLoop.Core.LevelFunctionalClosedForm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SchurComplementMinimum

/-!
# The form of a level as a constrained minimum of the Landau operator

Supplement `S-lem:top-representation`: for the maps of a linear setting of the gauge fixing,

`D : Y → X`, `h : X → X`, `Q : X → Z`, `P : Y → Ȳ`, `D̄ : Ȳ → Z`,

with `h D = 0`, `Q D = D̄ P` and `P` onto (`P` is the average `Q'` of the `0`-forms), the form `Δ`
of the level, `⟪z, Δ z⟫ = min {⟪A, h A⟫ | Q A ∈ z + ran D̄}` (`levelForm`, `S-eq:level-form`), is

`⟪z, Δ z⟫ = min {⟪A, (h + D R Dᵀ + b QᵀQ) A⟫ | Q A = z} - b ‖z‖²`,

with `R` the projection of the Landau gauge (`landauProjection`) and `h + D R Dᵀ + b QᵀQ` the
operator `landauOperator`.  On the left the gauge directions `ran D̄` are free; on the right the
average is fixed, and the gauge is fixed by the weight `‖R Dᵀ A‖²`.

The proof is that of the source.  A field with `Q A ∈ z + ran D̄` is moved into `{Q A = z}` by a
gauge transformation, as `P` is onto (`image_re_inner_eq_of_sub_mem_range`).  There the form of the
Landau operator is `⟪A, h A⟫ + ‖R Dᵀ A‖² + b ‖z‖²`, and the map `𝒫 A = A - D λ_A`,
`λ_A = G' R Dᵀ A`, of Core `def:landau-operators` preserves `Q A` and `⟪A, h A⟫` and makes
`R Dᵀ 𝒫 A = 0`.

Where the Landau operator `T` is invertible, the minimiser is `H z = T⁻¹ Qᵀ (Q T⁻¹ Qᵀ)⁻¹ z`
(`LinearMap.constrainedMinimiser`), it is in the Landau gauge, `R Dᵀ H = 0`, it attains the minimum
of `S-eq:level-form` too, and `Δ = (Q T⁻¹ Qᵀ)⁻¹ - b`.

## Main definitions

* `CoreLean.WilsonLoop.landauGaugeMap D P a`: `𝒫 A = A - D λ_A`, with the gauge function `λ_A` of
  `Core/LandauOperatorPositive.lean` (`landauGaugeParameter`).

## Main statements

* `CoreLean.WilsonLoop.landauProjection_adjoint_landauGaugeMap`: `R Dᵀ 𝒫 A = 0` (Core, the remark
  after `def:landau-operators`).
* `CoreLean.WilsonLoop.isLeast_re_inner_landauOperator_iff`: the two minimum problems have the same
  minimum up to `b ‖z‖²`, over `ℝ` and `ℂ`, with no positivity of `h`.
* `CoreLean.WilsonLoop.isLeast_inner_landauOperator`: **`S-lem:top-representation`**.
* `CoreLean.WilsonLoop.landauProjection_adjoint_eq_zero_of_mem_range_adjoint`: a field with
  `T A ∈ ran Qᵀ`, a stationary point of `T` on `{Q A = z}`, is in the Landau gauge.
* `CoreLean.WilsonLoop.landauProjection_adjoint_constrainedMinimiser`,
  `CoreLean.WilsonLoop.inner_constrainedMinimiser_landauOperator`: **the minimiser** `H z` is in
  the Landau gauge and `⟪H z, h (H z)⟫ = ⟪z, Δ z⟫`.
* `CoreLean.WilsonLoop.levelForm_eq_blockFormInverse_sub`: `Δ = (Q T⁻¹ Qᵀ)⁻¹ - b`.
* `CoreLean.WilsonLoop.levelForm_id_eq_schurComplement`: the form of the level `0` of a positive
  `M` with the gauge directions `ran D̄` is the Schur complement of `M|_{ran D̄}`.
* `CoreLean.WilsonLoop.IsLinearGaugeSetting.levelForm_eq_blockFormInverse_sub`,
  `IsLinearGaugeSetting.schurComplement_ringInverse_feynmanAverageCovariance`: the two closed forms
  in the setting `S-eq:linear-setting`.

## Implementation notes

* The hypotheses are those which the proof uses, not the whole of `S-eq:linear-setting`: `P` is
  only onto, `P Pᵀ = 1` is not asked, and neither is the injectivity of `D` and `D̄`.  "`G'` exists"
  is `IsUnit (constraintLaplacian D P a)`, which with `P` onto gives `R`.  The existence of the
  minimum does not use that `Δ_𝖺` is invertible.
* The numbers `a` in `G'` and `b` in the Landau operator are independent; the source has
  `a = b = 1` in the units of the top level.
* `R Dᵀ H = 0` asks `h D ω = 0` only for `P ω = 0`, so that it covers the form `𝐇 - Δ'_π` of
  `G_π⁻¹` (Core `def:landau-operators`(ii)).
* The comparison of the two minimum problems is over `RCLike 𝕜`, with the real parts of the values;
  `levelForm` and `LinearMap.constrainedMinimiser` are over `ℝ`.  The source's fields of a coset
  are the real fields with quasi-momenta in `𝒪 ∪ -𝒪`, a real space.
* `LinearMap.blockFormInverse_sub` expands `(Q T⁻¹ Qᵀ)⁻¹` for `T = G⁻¹ - K'`, which with
  `levelForm_eq_blockFormInverse_sub` is the expansion `S-eq:top-expansion` of `Δ`.

## References

* Supplement `S-lem:top-representation` (`S-eq:top-representation`), `S-eq:level-form`,
  `S-eq:schur-level`, `S-sec:symbols` ("The operators").
* Core `def:operators`, `def:landau-operators` and the remark after it, `thm:landau-operators`(iv),
  the remark after `def:unit-form`.
-/

@[expose] public section

open Function LinearMap RCLike
open scoped InnerProductSpace Ring

noncomputable section

namespace CoreLean.WilsonLoop

section RCLike

variable {𝕜 X Y Ybar Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
  [NormedAddCommGroup Ybar] [InnerProductSpace 𝕜 Ybar] [FiniteDimensional 𝕜 Ybar]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [FiniteDimensional 𝕜 Z]

/-! ### The map to the Landau gauge -/

/-- **The map to the Landau gauge** `𝒫 A = A - D λ_A` (Core `def:landau-operators`), `λ_A` the
gauge function `landauGaugeParameter`; upstream's `PairConcrete.Pcal`. -/
def landauGaugeMap (D : Y →ₗ[𝕜] X) (P : Y →ₗ[𝕜] Ybar) (a : ℝ) : Module.End 𝕜 X :=
  LinearMap.id - D ∘ₗ landauGaugeParameter D P a

variable {h : Module.End 𝕜 X} {D : Y →ₗ[𝕜] X} {Q : X →ₗ[𝕜] Z} {P : Y →ₗ[𝕜] Ybar}
  {Dbar : Ybar →ₗ[𝕜] Z} {a b : ℝ}

theorem landauGaugeMap_apply (A : X) :
    landauGaugeMap D P a A = A - D (landauGaugeParameter D P a A) :=
  rfl

/-- **`𝒫 A` is in the Landau gauge**, `R Dᵀ 𝒫 A = 0` (Core, the remark after
`def:landau-operators`): `Dᵀ D λ_A = Δ'_𝖺 λ_A = R Dᵀ A`, as `P λ_A = 0`, and `R² = R`. -/
theorem landauProjection_adjoint_landauGaugeMap (hΔ : IsUnit (constraintLaplacian D P a))
    (hP : Surjective P) (A : X) :
    landauProjection D P a (D.adjoint (landauGaugeMap D P a A)) = 0 := by
  have hR := (isSymmetricProjection_landauProjection hΔ hP).isIdempotentElem
  rw [landauGaugeMap_apply, map_sub,
    ← constraintLaplacian_apply_of_apply_eq_zero (a := a) (apply_landauGaugeParameter hΔ hP A),
    constraintLaplacian_landauGaugeParameter hΔ, map_sub, ← mul_apply_eq_comp, hR.eq, sub_self]

omit [FiniteDimensional 𝕜 Z] in
/-- **`𝒫` does not change the average**, `Q 𝒫 A = Q A`, as `Q D = D̄ P` and `P λ_A = 0`. -/
theorem apply_landauGaugeMap (hQD : Q ∘ₗ D = Dbar ∘ₗ P) (hΔ : IsUnit (constraintLaplacian D P a))
    (hP : Surjective P) (A : X) : Q (landauGaugeMap D P a A) = Q A := by
  rw [landauGaugeMap_apply, map_sub, ← LinearMap.comp_apply Q D, hQD, LinearMap.comp_apply,
    apply_landauGaugeParameter hΔ hP, map_zero, sub_zero]

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] in
/-- **A gauge transformation does not change the form of `h`**, `⟪A - D λ, h (A - D λ)⟫ = ⟪A, h A⟫`,
as `h D = 0`. -/
theorem inner_sub_apply_sub_of_comp_eq_zero (hh : h.IsSymmetric) (hD : h ∘ₗ D = 0) (A : X) (l : Y) :
    ⟪A - D l, h (A - D l)⟫_𝕜 = ⟪A, h A⟫_𝕜 := by
  rw [sub_eq_add_neg, ← map_neg]
  exact hh.inner_add_apply_add_of_apply_eq_zero (LinearMap.congr_fun hD (-l)) A

/-! ### The two minimum problems -/

omit [FiniteDimensional 𝕜 X] [FiniteDimensional 𝕜 Y] [FiniteDimensional 𝕜 Ybar]
  [FiniteDimensional 𝕜 Z] in
/-- **The coset `{Q A ∈ z + ran D̄}` may be replaced by the fibre `{Q A = z}`** (Supplement, the
proof of `S-lem:top-representation`): the form of `h` takes the same values on the two sets.  If
`Q A = z + D̄ ω̄` and `P λ = ω̄`, then `Q (A - D λ) = z`. -/
theorem image_re_inner_eq_of_sub_mem_range (hh : h.IsSymmetric) (hD : h ∘ₗ D = 0)
    (hQD : Q ∘ₗ D = Dbar ∘ₗ P) (hP : Surjective P) (z : Z) :
    (fun A ↦ re ⟪A, h A⟫_𝕜) '' {A | Q A - z ∈ range Dbar} =
      (fun A ↦ re ⟪A, h A⟫_𝕜) '' {A | Q A = z} := by
  refine Set.Subset.antisymm ?_ (Set.image_mono fun A hA ↦ ⟨0, by simp [show Q A = z from hA]⟩)
  rintro _ ⟨A, ⟨w, hw⟩, rfl⟩
  obtain ⟨l, rfl⟩ := hP w
  refine ⟨A - D l, ?_, congrArg re (inner_sub_apply_sub_of_comp_eq_zero hh hD A l)⟩
  change Q (A - D l) = z
  rw [map_sub, ← LinearMap.comp_apply Q D, hQD, LinearMap.comp_apply, hw, sub_sub_cancel]

/-- **The two minimum problems of `S-lem:top-representation` have the same minimum up to
`b ‖z‖²`**: `m + b ‖z‖²` is the minimum of the form of the Landau operator `h + D R Dᵀ + b QᵀQ` on
`{Q A = z}` if and only if `m` is the minimum of the form of `h` on `{Q A ∈ z + ran D̄}`.  No
positivity of `h`, `a` or `b` is used. -/
theorem isLeast_re_inner_landauOperator_iff (hh : h.IsSymmetric) (hD : h ∘ₗ D = 0)
    (hQD : Q ∘ₗ D = Dbar ∘ₗ P) (hP : Surjective P) (hΔ : IsUnit (constraintLaplacian D P a))
    {z : Z} {m : ℝ} :
    IsLeast ((fun A ↦ re ⟪A, landauOperator h D Q P a b A⟫_𝕜) '' {A | Q A = z})
        (m + b * ‖z‖ ^ 2) ↔
      IsLeast ((fun A ↦ re ⟪A, h A⟫_𝕜) '' {A | Q A - z ∈ range Dbar}) m := by
  rw [image_re_inner_eq_of_sub_mem_range hh hD hQD hP]
  have hform (A : X) (hA : Q A = z) : re ⟪A, landauOperator h D Q P a b A⟫_𝕜 =
      re ⟪A, h A⟫_𝕜 + ‖landauProjection D P a (D.adjoint A)‖ ^ 2 + b * ‖z‖ ^ 2 := by
    rw [inner_landauOperator_self (isSymmetricProjection_landauProjection hΔ hP), map_add,
      ofReal_re, hA, add_assoc]
  -- `𝒫 A` is in the fibre, with the value `⟪A, h A⟫ + b ‖z‖²`
  have hgauge (A : X) (hA : Q A = z) : ∃ A', Q A' = z ∧ re ⟪A', h A'⟫_𝕜 = re ⟪A, h A⟫_𝕜 ∧
      re ⟪A', landauOperator h D Q P a b A'⟫_𝕜 = re ⟪A, h A⟫_𝕜 + b * ‖z‖ ^ 2 := by
    have hQ := (apply_landauGaugeMap hQD hΔ hP A).trans hA
    have hv : re ⟪landauGaugeMap D P a A, h (landauGaugeMap D P a A)⟫_𝕜 = re ⟪A, h A⟫_𝕜 :=
      congrArg re (inner_sub_apply_sub_of_comp_eq_zero hh hD A _)
    refine ⟨landauGaugeMap D P a A, hQ, hv, ?_⟩
    rw [hform _ hQ, hv, landauProjection_adjoint_landauGaugeMap hΔ hP, norm_zero]
    ring
  constructor
  · rintro ⟨⟨A, hA, hAm⟩, hle⟩
    have hle' (B : X) (hB : Q B = z) : m ≤ re ⟪B, h B⟫_𝕜 := by
      obtain ⟨B', hB', -, hv⟩ := hgauge B hB
      have := hle ⟨B', hB', rfl⟩
      dsimp only at this
      linarith
    refine ⟨⟨A, hA, le_antisymm ?_ (hle' A hA)⟩, by rintro _ ⟨B, hB, rfl⟩; exact hle' B hB⟩
    dsimp only at hAm ⊢
    rw [hform A hA] at hAm
    linarith [sq_nonneg ‖landauProjection D P a (D.adjoint A)‖]
  · rintro ⟨⟨A, hA, rfl⟩, hle⟩
    obtain ⟨A', hA', -, hv⟩ := hgauge A hA
    refine ⟨⟨A', hA', hv⟩, ?_⟩
    rintro _ ⟨B, hB, rfl⟩
    have := hle ⟨B, hB, rfl⟩
    dsimp only at this ⊢
    rw [hform B hB]
    linarith [sq_nonneg ‖landauProjection D P a (D.adjoint B)‖]

/-- **A stationary point of the Landau operator under the constraint is in the Landau gauge**
(Core `thm:landau-operators`(iv), "`R D^* H = 0`"): if `T A = Qᵀ w` for
`T = h + D R Dᵀ + b QᵀQ`, then `R Dᵀ A = 0`.  Of `h` it is asked only that it is symmetric and
vanishes on the residual gauge directions, `h D ω = 0` for `P ω = 0`: this holds for the form
`h = 𝐇 - Δ'_π` of `G_π⁻¹` too, where `h D ≠ 0` in general.  For `P ω = 0`, `Q D ω = 0`, so that
`T D ω = D R Dᵀ D ω = D Δ'_𝖺 ω`, and
`⟪Δ'_𝖺 ω, Dᵀ A⟫ = ⟪T D ω, A⟫ = ⟪D ω, Qᵀ w⟫ = 0`: `Dᵀ A` is orthogonal to the range `Δ'_𝖺(ker P)`
of `R`. -/
theorem landauProjection_adjoint_eq_zero_of_mem_range_adjoint (hh : h.IsSymmetric)
    (hD : ∀ y, P y = 0 → h (D y) = 0) (hQD : Q ∘ₗ D = Dbar ∘ₗ P) (hP : Surjective P)
    (hΔ : IsUnit (constraintLaplacian D P a)) {A : X}
    (hA : landauOperator h D Q P a b A ∈ range Q.adjoint) :
    landauProjection D P a (D.adjoint A) = 0 := by
  obtain ⟨w, hw⟩ := hA
  rw [landauProjection_eq_starProjection hΔ hP]
  refine (Submodule.starProjection_apply_eq_zero_iff _).2 ?_
  rintro _ ⟨y, hy, rfl⟩
  have hy : P y = 0 := hy
  have hQy : Q (D y) = 0 := by
    rw [← LinearMap.comp_apply Q D, hQD, LinearMap.comp_apply, hy, map_zero]
  have hT : landauOperator h D Q P a b (D y) = D (constraintLaplacian D P a y) := by
    simp only [landauOperator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, hQy,
      map_zero, smul_zero, add_zero, hD y hy, zero_add]
    rw [← constraintLaplacian_apply_of_apply_eq_zero (a := a) hy,
      landauProjection_constraintLaplacian hΔ hy]
  rw [adjoint_inner_right, ← hT, isSymmetric_landauOperator hh, ← hw,
    adjoint_inner_right, hQy, inner_zero_left]

end RCLike

/-! ### The form of the level -/

section Real

open scoped RealInnerProductSpace

variable {X Y Ybar Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  {h : X →ₗ[ℝ] X} {D : Y →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z} {P : Y →ₗ[ℝ] Ybar} {Dbar : Ybar →ₗ[ℝ] Z}
  {a b : ℝ}

/-- **The form of the top level as a constrained minimum** (Supplement `S-lem:top-representation`,
`S-eq:top-representation`): for `h` nonnegative with `h D = 0`, `Q` onto, `Q D = D̄ P`, `P` onto and
`Δ'_𝖺 = DᵀD + a PᵀP` invertible,

`⟪z, Δ z⟫ + b ‖z‖² = min {⟪A, (h + D R Dᵀ + b QᵀQ) A⟫ | Q A = z}`,

the minimum being attained, with `Δ` the form of the level (`levelForm`).  The source is the case
`a = b = 1`, with `P` the average `Q'` of the `0`-forms.  Where the operator is invertible the
minimum is attained at `LinearMap.constrainedMinimiser`
(`inner_constrainedMinimiser_landauOperator`). -/
theorem isLeast_inner_landauOperator (hh : h.IsPositive) (hD : h ∘ₗ D = 0) (hQ : Surjective Q)
    (hQD : Q ∘ₗ D = Dbar ∘ₗ P) (hP : Surjective P) (hΔ : IsUnit (constraintLaplacian D P a))
    (z : Z) :
    IsLeast ((fun A ↦ ⟪A, landauOperator h D Q P a b A⟫) '' {A | Q A = z})
      (⟪z, levelForm h Q Dbar z⟫ + b * ‖z‖ ^ 2) :=
  (isLeast_re_inner_landauOperator_iff hh.isSymmetric hD hQD hP hΔ).2
    ((isLevelForm_levelForm hh hQ).isLeast z)

/-- **The form of the level is `(Q T⁻¹ Qᵀ)⁻¹ - b`**, for `T = h + D R Dᵀ + b QᵀQ` invertible and
`b ≥ 0`: the first term `(Q G₁ Q^*)⁻¹ - 𝖺` of Core `eq:unit-form` at `G₁⁻¹ = T`, and the coefficient
of `S-eq:top-expansion`. -/
theorem levelForm_eq_blockFormInverse_sub (hh : h.IsPositive) (hD : h ∘ₗ D = 0)
    (hQ : Surjective Q) (hQD : Q ∘ₗ D = Dbar ∘ₗ P) (hP : Surjective P)
    (hΔ : IsUnit (constraintLaplacian D P a)) (hb : 0 ≤ b)
    (hT : IsUnit (landauOperator h D Q P a b)) :
    levelForm h Q Dbar = (landauOperator h D Q P a b).blockFormInverse Q - b • 1 := by
  have hTp : (landauOperator h D Q P a b).IsPositive :=
    isPositive_landauOperator hh (isSymmetricProjection_landauProjection hΔ hP) hb
  have hs : (b • (1 : Z →ₗ[ℝ] Z)).IsSymmetric := fun x y ↦ by
    simp [real_inner_smul_left, real_inner_smul_right]
  refine (isLevelForm_levelForm hh hQ).levelForm_eq.symm.trans ?_
  refine IsLevelForm.levelForm_eq ⟨(hTp.blockFormInverse Q).isSymmetric.sub hs, fun z ↦ ?_⟩
  have h1 := (isLeast_inner_landauOperator hh hD hQ hQD hP hΔ z).unique
    (hTp.isLeast_inner_blockFormInverse hT hQ z)
  have h2 : ⟪z, ((landauOperator h D Q P a b).blockFormInverse Q - b • 1) z⟫ =
      ⟪z, levelForm h Q Dbar z⟫ := by
    rw [LinearMap.sub_apply, inner_sub_right, ← h1, LinearMap.smul_apply, one_apply_eq_self,
      real_inner_smul_right, real_inner_self_eq_norm_sq, add_sub_cancel_right]
  rw [h2]
  exact (isLevelForm_levelForm hh hQ).isLeast z

/-- **The minimiser of the Landau operator under the constraint is in the Landau gauge**,
`R Dᵀ H = 0` for `H = T⁻¹ Qᵀ (Q T⁻¹ Qᵀ)⁻¹` (Core `thm:landau-operators`(iv);
`landauProjection_adjoint_eq_zero_of_mem_range_adjoint`). -/
theorem landauProjection_adjoint_constrainedMinimiser (hh : h.IsSymmetric)
    (hD : ∀ y, P y = 0 → h (D y) = 0) (hQD : Q ∘ₗ D = Dbar ∘ₗ P) (hP : Surjective P)
    (hΔ : IsUnit (constraintLaplacian D P a)) (hT : IsUnit (landauOperator h D Q P a b)) (z : Z) :
    landauProjection D P a
      (D.adjoint (constrainedMinimiser (landauOperator h D Q P a b) Q z)) = 0 := by
  refine landauProjection_adjoint_eq_zero_of_mem_range_adjoint (b := b) hh hD hQD hP hΔ
    ⟨(landauOperator h D Q P a b).blockFormInverse Q z, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, self_comp_constrainedMinimiser hT]

/-- **The minimiser of the Landau operator on `{Q A = z}` attains the minimum of the form of the
level**: `⟪H z, h (H z)⟫ = ⟪z, Δ z⟫` for `H = T⁻¹ Qᵀ (Q T⁻¹ Qᵀ)⁻¹`
(`LinearMap.constrainedMinimiser`), with `Q H z = z`
(`LinearMap.IsPositive.comp_constrainedMinimiser`).  In
`⟪H z, T H z⟫ = ⟪H z, h (H z)⟫ + ‖R Dᵀ H z‖² + b ‖z‖²` the second term vanishes. -/
theorem inner_constrainedMinimiser_landauOperator (hh : h.IsPositive) (hD : h ∘ₗ D = 0)
    (hQ : Surjective Q) (hQD : Q ∘ₗ D = Dbar ∘ₗ P) (hP : Surjective P)
    (hΔ : IsUnit (constraintLaplacian D P a)) (hb : 0 ≤ b)
    (hT : IsUnit (landauOperator h D Q P a b)) (z : Z) :
    ⟪constrainedMinimiser (landauOperator h D Q P a b) Q z,
      h (constrainedMinimiser (landauOperator h D Q P a b) Q z)⟫ = ⟪z, levelForm h Q Dbar z⟫ := by
  have hR := isSymmetricProjection_landauProjection hΔ hP
  have hQH : Q (constrainedMinimiser (landauOperator h D Q P a b) Q z) = z := LinearMap.congr_fun
    ((isPositive_landauOperator hh hR hb).comp_constrainedMinimiser hT hQ) z
  have hform := inner_landauOperator_self (h := h) (Q := Q) (b := b) hR
    (constrainedMinimiser (landauOperator h D Q P a b) Q z)
  rw [landauProjection_adjoint_constrainedMinimiser hh.isSymmetric
      (fun y _ ↦ LinearMap.congr_fun hD y) hQD hP hΔ hT, hQH,
    ← LinearMap.comp_apply (landauOperator h D Q P a b), self_comp_constrainedMinimiser hT,
    LinearMap.comp_apply, adjoint_inner_right, hQH] at hform
  rw [levelForm_eq_blockFormInverse_sub hh hD hQ hQD hP hΔ hb hT, LinearMap.sub_apply,
    inner_sub_right, hform, LinearMap.smul_apply, one_apply_eq_self, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  simp

omit [FiniteDimensional ℝ Ybar] in
/-- **The form of the level `0` of `M` with the gauge directions `ran D̄` is the Schur complement of
`M|_{ran D̄}`** (Supplement `S-eq:schur-level`; `LinearMap.schurComplement`), for `M` positive with
`M|_{ran D̄}` invertible: both are the minimum of `⟪z', M z'⟫` over `z' ∈ z + ran D̄`. -/
theorem levelForm_id_eq_schurComplement {M : Z →ₗ[ℝ] Z} (hM : M.IsPositive)
    (hu : IsUnit (M.compress (range Dbar))) :
    levelForm M LinearMap.id Dbar = M.schurComplement (range Dbar) :=
  IsLevelForm.levelForm_eq
    ⟨hM.isSymmetric.schurComplement, fun z ↦ hM.isLeast_re_inner_schurComplement hu z⟩

/-! ### The setting of the exact decomposition -/

namespace IsLinearGaugeSetting

/-- **`Δ = (Q T⁻¹ Qᵀ)⁻¹ - b` in the setting `S-eq:linear-setting`** (Supplement
`S-lem:top-representation`), `T = h + D R Dᵀ + b QᵀQ` and `a, b > 0`: `G'`, `R` and `T⁻¹` exist
there.  The operators of the levels on the cosets `𝒪 ≠ ℤp` are such a setting
(`ZeroCouplingSetting.eventually_isLinearGaugeSetting_chainLandauConfig`). -/
theorem levelForm_eq_blockFormInverse_sub (hS : IsLinearGaugeSetting D h Q P Dbar) (ha : 0 < a)
    (hb : 0 < b) :
    levelForm h Q Dbar = (landauOperator h D Q P a b).blockFormInverse Q - b • 1 :=
  CoreLean.WilsonLoop.levelForm_eq_blockFormInverse_sub hS.isPositive_h hS.h_comp_D hS.surjective_Q
    hS.Q_comp_D hS.surjective_P (hS.isLandauGaugeSetting.isUnit_constraintLaplacian ha) hb.le
    (hS.isUnit_landauOperator ha hb)

/-- **The Schur complement of `S⁻¹` on `ran D̄` is the form of the level** (Supplement
`S-eq:schur-level`), `S = Q (h + D Dᵀ)⁻¹ Qᵀ`: the form of the split `S-eq:top-split` on the blocks
(`ZeroCouplingSetting.blochBlockMap_cosetLevelSplitForm`), read as the form of the level, to which
`IsLinearGaugeSetting.levelForm_eq_blockFormInverse_sub` applies. -/
theorem schurComplement_ringInverse_feynmanAverageCovariance
    (hS : IsLinearGaugeSetting D h Q P Dbar) :
    (feynmanAverageCovariance D h Q)⁻¹ʳ.schurComplement (range Dbar) = levelForm h Q Dbar := by
  have hM : (feynmanAverageCovariance D h Q)⁻¹ʳ.IsPositive :=
    (isPositive_feynmanForm hS.isPositive_h D).blockFormInverse Q
  rw [← levelForm_id_eq_schurComplement hM
      (hM.isUnit_compress hS.isUnit_feynmanAverageCovariance.ringInverse _),
    hS.levelForm_ringInverse_feynmanAverageCovariance]

end IsLinearGaugeSetting

end Real

end CoreLean.WilsonLoop
