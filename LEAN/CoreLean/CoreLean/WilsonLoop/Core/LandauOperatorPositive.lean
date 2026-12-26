module

public import CoreLean.WilsonLoop.Core.ExactDecomposition
public import CoreLean.WilsonLoop.Core.LandauKernelConditions
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.AdjointIsometry
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.AverageInverseSq
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PseudoInverse
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SchurComplementOperator

/-!
# The operators of the Landau gauge are positive definite

Core `def:operators`, `thm:propagators`(i): in a linear setting of the gauge fixing, with
finite-dimensional inner product spaces over `𝕜 = ℝ` or `ℂ`, `Y` (the `0`-forms of the fine
lattice), `X` (its `1`-forms), `Ȳ`, `Z` (the `0`- and `1`-forms of a coarse level) and linear
maps

`D : Y → X`, `h : X → X`, `Q : X → Z`, `P : Y → Ȳ`, `D̄ : Ȳ → Z`

(the gauge action, the gauge invariant Hessian, the average of the `1`-forms, the average of the
`0`-forms and the coarse gauge action), the operators of Core `def:operators` are

* `Δ'_𝖺 = DᵀD + a PᵀP` (`constraintLaplacian`), `G' = Δ'_𝖺⁻¹`;
* `R = 1 - G'Pᵀ(PG'²Pᵀ)⁻¹PG'` (`landauProjection`), the orthogonal projection onto `Δ'_𝖺(ker P)`
  (`landauProjection_eq_starProjection`; the source: "`R` is the orthogonal projection onto the
  image of the kernel of `Q'` under the covariant Laplacian");
* `Δ_𝖺 = h + D R Dᵀ + b QᵀQ` (`landauOperator`).

Upstream's `SequenceOperators.DeltaP`, `SequenceOperators.Rs` and `SequenceOperators.DeltaA` are
these operators for the maps of the sequence of averages on the tori.

They are positive definite in the setting of the Landau operators (`IsLandauGaugeSetting`), which
holds at the trivial background `U = 1`: the identities of the linear setting (`h ≥ 0`, `h D = 0`,
`P Pᵀ = 1`, `Q D = D̄ P`, `IsLinearGaugeIdentities`), a harmonic form (`h k = 0`, `Dᵀ k = 0`)
whose average is exact vanishes, the kernel of `D̄` is contained in `P(ker D)`, and `D` and `P`
have no common kernel.  A setting of the exact decomposition is one
(`IsLinearGaugeSetting.isLandauGaugeSetting`).  The proof follows the source's description of the
three terms of `⟪x, Δ_𝖺 x⟫ = ⟪x, h x⟫ + ‖R Dᵀ x‖² + b ‖Q x‖²` (`inner_landauOperator_self`): if it
vanishes, then `x` is closed, so `x = Dω + k` with `k` harmonic; `Q x = 0` and `Q D = D̄ P` make
`k = 0` and `D̄ P ω = 0`, so `ω` may be taken in `ker P`; there `Dᵀ x = Δ'_𝖺 ω` is fixed by `R`,
and `R Dᵀ x = 0` gives `x = 0`.

## Main definitions

* `CoreLean.WilsonLoop.constraintLaplacian D P a`: `Δ'_𝖺 = DᵀD + a PᵀP`.
* `CoreLean.WilsonLoop.landauProjection D P a`: `R = 1 - G'Pᵀ(PG'²Pᵀ)⁻¹PG'`.
* `CoreLean.WilsonLoop.landauGaugeParameter D P a`: the gauge function `λ_A = G' R Dᵀ A`.
* `CoreLean.WilsonLoop.landauOperator h D Q P a b`: `Δ_𝖺 = h + D R Dᵀ + b QᵀQ`.
* `CoreLean.WilsonLoop.IsLandauGaugeSetting D h Q P D̄`: the setting of the Landau operators.

## Main statements

* `CoreLean.WilsonLoop.isUnit_constraintLaplacian`: `Δ'_𝖺` is invertible where `D` and `P` have no
  common kernel.
* `CoreLean.WilsonLoop.landauProjection_eq_starProjection`: **`R` is the orthogonal projection onto
  `Δ'_𝖺(ker P)`** where `Δ'_𝖺` is invertible and `P` is onto.
* `CoreLean.WilsonLoop.isSymmetric_landauProjection`,
  `CoreLean.WilsonLoop.isSymmetric_landauOperator`: `R` is symmetric, with no hypothesis, and so is
  `Δ_𝖺` where `h` is.
* `CoreLean.WilsonLoop.apply_landauGaugeParameter`: `P λ_A = 0` (Core, the remark after
  `def:landau-operators`).
* `CoreLean.WilsonLoop.landauGaugeParameter_apply_of_apply_eq_zero`: `λ_{Dy} = y` for `P y = 0`.
* `CoreLean.WilsonLoop.inner_landauOperator_self`: `⟪x, Δ_𝖺 x⟫ = ⟪x, h x⟫ + ‖R Dᵀ x‖² + b ‖Q x‖²`.
* `CoreLean.WilsonLoop.IsLandauGaugeSetting.inner_landauOperator_pos`,
  `IsLandauGaugeSetting.isUnit_landauOperator`: **`Δ_𝖺` is positive definite**, and invertible, in
  the setting of the Landau operators; `IsLinearGaugeSetting.isUnit_landauOperator`, in a setting
  of the exact decomposition.

## Implementation notes

The statements are over `RCLike 𝕜`, with real coefficients `a`, `b`: over `ℝ` they are the
operators of the tori, over `ℂ` those of their Bloch fibres, so that the positivity argument is
written once for both.  Positive definiteness is `0 < ⟪x, A x⟫` in the order of `𝕜`
(`ComplexOrder` over `ℂ`), as for `LinearMap.isUnit_of_forall_inner_self_pos`.

## References

* Core `def:operators`, `def:landau-operators`, `thm:propagators`(i); Supplement `S-sec:symbols`
  ("The operators", "Cosets"), `S-eq:linear-setting`, `S-eq:covariance-of-average`.
-/

@[expose] public section

open LinearMap RCLike
open scoped ComplexOrder

noncomputable section

namespace CoreLean.WilsonLoop

section RCLike

variable {𝕜 X Y Ybar Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X] [FiniteDimensional 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
  [NormedAddCommGroup Ybar] [InnerProductSpace 𝕜 Ybar] [FiniteDimensional 𝕜 Ybar]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [FiniteDimensional 𝕜 Z]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

/-! ### The operators -/

/-- **The operator `Δ'_𝖺 = DᵀD + a PᵀP`** on the `0`-forms (Core `def:operators`(ii), with the
constraint form `a PᵀP` of a single coarse level; upstream's `SequenceOperators.DeltaP`). -/
def constraintLaplacian (D : Y →ₗ[𝕜] X) (P : Y →ₗ[𝕜] Ybar) (a : ℝ) : Module.End 𝕜 Y :=
  D.adjoint ∘ₗ D + (a : 𝕜) • (P.adjoint ∘ₗ P)

/-- **The projection `R = 1 - G'Pᵀ(PG'²Pᵀ)⁻¹PG'`**, `G' = Δ'_𝖺⁻¹` (Core `def:operators`(iii);
upstream's `SequenceOperators.Rs`), with the operator `PG'²Pᵀ` of `LinearMap.averageInverseSq`,
invertible where `Δ'_𝖺` is and `P` is onto (`LinearMap.IsSymmetric.isUnit_averageInverseSq`). -/
def landauProjection (D : Y →ₗ[𝕜] X) (P : Y →ₗ[𝕜] Ybar) (a : ℝ) : Module.End 𝕜 Y :=
  LinearMap.id - Ring.inverse (constraintLaplacian D P a) ∘ₗ P.adjoint ∘ₗ
    Ring.inverse (LinearMap.averageInverseSq (constraintLaplacian D P a) P) ∘ₗ
    P ∘ₗ Ring.inverse (constraintLaplacian D P a)

/-- **The gauge function `λ_A = G' R Dᵀ A`** of a `1`-form `A` (Core `def:landau-operators`), with
`G' = Δ'_𝖺⁻¹` (`constraintLaplacian`) and `R` the projection of the Landau gauge
(`landauProjection`); upstream's `PairConcrete.lamL`. -/
def landauGaugeParameter (D : Y →ₗ[𝕜] X) (P : Y →ₗ[𝕜] Ybar) (a : ℝ) : X →ₗ[𝕜] Y :=
  Ring.inverse (constraintLaplacian D P a) ∘ₗ landauProjection D P a ∘ₗ D.adjoint

/-- **The operator `Δ_𝖺 = h + D R Dᵀ + b QᵀQ`** on the `1`-forms (Core `def:operators`(iv), with
the constraint form `b QᵀQ` of a single coarse level and the Hessian `h`; upstream's
`SequenceOperators.DeltaA`). -/
def landauOperator (h : Module.End 𝕜 X) (D : Y →ₗ[𝕜] X) (Q : X →ₗ[𝕜] Z) (P : Y →ₗ[𝕜] Ybar)
    (a b : ℝ) : Module.End 𝕜 X :=
  h + D ∘ₗ landauProjection D P a ∘ₗ D.adjoint + (b : 𝕜) • (Q.adjoint ∘ₗ Q)

/-- **`Δ_𝖺` depends on the average `Q` only through `QᵀQ`**: a linear isometry after `Q` drops out
(Core `def:operators`(iv)). -/
theorem landauOperator_isometry_comp {Z' : Type*} [NormedAddCommGroup Z'] [InnerProductSpace 𝕜 Z']
    [FiniteDimensional 𝕜 Z'] (e : Z →ₗᵢ[𝕜] Z') (h : Module.End 𝕜 X) (D : Y →ₗ[𝕜] X)
    (Q : X →ₗ[𝕜] Z) (P : Y →ₗ[𝕜] Ybar) (a b : ℝ) :
    landauOperator h D (e.toLinearMap ∘ₗ Q) P a b = landauOperator h D Q P a b := by
  rw [landauOperator, e.adjoint_comp_self_comp Q, landauOperator]

/-- **The setting of the Landau operators** (Core `thm:propagators`(i) at `U = 1`; Supplement
`S-sec:symbols`, "Cosets"): the identities of the linear setting (`IsLinearGaugeIdentities`), with
the conditions on the kernels which make `Δ_𝖺` positive definite (`LandauKernelConditions`, for
`Dₐ = Dᵀ`): a harmonic form (`h k = 0`, `Dᵀ k = 0`) whose average is exact vanishes, the kernel of
`D̄` is contained in `P(ker D)`, and `D` and `P` have no common kernel.  At `U = 1` the kernel of
`D` is the constants, the harmonic forms are constant, and their averages are not exact.

The positivity of `Δ_𝖺` uses of `P` only that it is onto.  The setting bundles `P Pᵀ = 1` instead,
as `IsLinearGaugeIdentities` does: it is a closed condition, which passes from the fibres of the
operators of the tori to their symbols at every momentum, where the setting is applied
(Supplement `S-sec:symbols`, "Symbols"), while surjectivity is not. -/
structure IsLandauGaugeSetting (D : Y →ₗ[𝕜] X) (h : X →ₗ[𝕜] X) (Q : X →ₗ[𝕜] Z)
    (P : Y →ₗ[𝕜] Ybar) (Dbar : Ybar →ₗ[𝕜] Z) : Prop
    extends IsLinearGaugeIdentities D h Q P Dbar,
      LandauKernelConditions D D.adjoint h Q P Dbar

variable {h : Module.End 𝕜 X} {D : Y →ₗ[𝕜] X} {Q : X →ₗ[𝕜] Z} {P : Y →ₗ[𝕜] Ybar}
  {Dbar : Ybar →ₗ[𝕜] Z} {a b : ℝ}

/-! ### `Δ'_𝖺` -/

/-- The form of `Δ'_𝖺`: `⟪y, Δ'_𝖺 y⟫ = ‖D y‖² + a ‖P y‖²`. -/
theorem inner_constraintLaplacian (y : Y) :
    ⟪y, constraintLaplacian D P a y⟫ = ((‖D y‖ ^ 2 + a * ‖P y‖ ^ 2 : ℝ) : 𝕜) := by
  rw [constraintLaplacian, LinearMap.add_apply, inner_add_right, LinearMap.comp_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, inner_smul_right, adjoint_inner_right,
    adjoint_inner_right, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast
  ring

/-- `Δ'_𝖺` is symmetric. -/
theorem isSymmetric_constraintLaplacian : (constraintLaplacian D P a).IsSymmetric := fun u v ↦ by
  simp only [constraintLaplacian, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_ofReal,
    adjoint_inner_left, adjoint_inner_right]

/-- **`Δ'_𝖺` is positive** for `a ≥ 0`. -/
theorem isPositive_constraintLaplacian (ha : 0 ≤ a) : (constraintLaplacian D P a).IsPositive :=
  (isPositive_adjoint_comp_self D).add
    ((isPositive_adjoint_comp_self P).smul_of_nonneg (ofReal_nonneg.2 ha))

/-- **`Δ'_𝖺 = DᵀD` on the kernel of `P`.** -/
theorem constraintLaplacian_apply_of_apply_eq_zero {y : Y} (hy : P y = 0) :
    constraintLaplacian D P a y = D.adjoint (D y) := by
  simp [constraintLaplacian, hy]

/-- **`Δ'_𝖺` is invertible where `D` and `P` have no common kernel**, for `a > 0`
(`LinearMap.IsPositive.isUnit_adjoint_comp_add`). -/
theorem isUnit_constraintLaplacian (ha : 0 < a) (hDP : ∀ y, D y = 0 → P y = 0 → y = 0) :
    IsUnit (constraintLaplacian D P a) := by
  refine ((isPositive_adjoint_comp_self P).smul_of_nonneg
    (ofReal_nonneg.2 ha.le)).isUnit_adjoint_comp_add fun y hD hP ↦ hDP y hD ?_
  rw [LinearMap.smul_apply, smul_eq_zero, ofReal_eq_zero] at hP
  rw [← mem_ker, ← ker_adjoint_comp_self, mem_ker]
  exact hP.resolve_left ha.ne'

/-- **`Δ'_𝖺` is positive definite where `D` and `P` have no common kernel**, for `a > 0`. -/
theorem inner_constraintLaplacian_pos (ha : 0 < a) (hDP : ∀ y, D y = 0 → P y = 0 → y = 0)
    {y : Y} (hy : y ≠ 0) : 0 < ⟪y, constraintLaplacian D P a y⟫ :=
  (isPositive_constraintLaplacian ha.le).inner_self_pos_of_isUnit
    (isUnit_constraintLaplacian ha hDP) hy

/-! ### `R` -/

/-- **`R` fixes the image of the kernel of `P` under `Δ'_𝖺`** (Core, the remark after
`def:operators`), where `Δ'_𝖺` is invertible; no surjectivity of `P` is needed. -/
theorem landauProjection_constraintLaplacian (hΔ : IsUnit (constraintLaplacian D P a)) {y : Y}
    (hy : P y = 0) :
    landauProjection D P a (constraintLaplacian D P a y) = constraintLaplacian D P a y := by
  have hG : Ring.inverse (constraintLaplacian D P a) (constraintLaplacian D P a y) = y := by
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, Ring.inverse_mul_cancel _ hΔ,
      one_apply_eq_self]
  simp only [landauProjection, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.comp_apply, hG,
    hy, map_zero, sub_zero]

/-- **`R` is the orthogonal projection onto `Δ'_𝖺(ker P)`** where `Δ'_𝖺` is invertible and `P` is
onto (Core `def:operators`(iii)): `R = 1 - Bᵀ(BBᵀ)⁻¹B` for `B = P G'`, the orthogonal projection
onto `ker B = G'⁻¹(ker P) = Δ'_𝖺(ker P)`
(`LinearMap.id_sub_adjoint_comp_ringInverse_comp_eq_starProjection`). -/
theorem landauProjection_eq_starProjection (hΔ : IsUnit (constraintLaplacian D P a))
    (hP : Function.Surjective P) :
    landauProjection D P a =
      (((ker P).map (constraintLaplacian D P a)).starProjection : Y →ₗ[𝕜] Y) := by
  set Δ := constraintLaplacian D P a
  set G := Ring.inverse Δ
  have hGa : G.adjoint = G := isSymmetric_constraintLaplacian.ringInverse.adjoint_eq
  have hM : Δ.averageInverseSq P = (P ∘ₗ G) ∘ₗ (P ∘ₗ G).adjoint :=
    isSymmetric_constraintLaplacian.averageInverseSq_eq_comp_adjoint P
  have hB : IsUnit ((P ∘ₗ G) ∘ₗ (P ∘ₗ G).adjoint) :=
    hM ▸ isSymmetric_constraintLaplacian.isUnit_averageInverseSq hΔ hP
  have hker : ker (P ∘ₗ G) = (ker P).map Δ := by
    ext y
    simp only [mem_ker, LinearMap.comp_apply, Submodule.mem_map]
    refine ⟨fun hy ↦ ⟨G y, hy, LinearMap.congr_fun (Ring.mul_inverse_cancel _ hΔ) y⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    rwa [← LinearMap.comp_apply G, ← Module.End.mul_eq_comp, Ring.inverse_mul_cancel _ hΔ,
      one_apply_eq_self]
  have key : landauProjection D P a = ((ker (P ∘ₗ G)).starProjection : Y →ₗ[𝕜] Y) := by
    rw [← id_sub_adjoint_comp_ringInverse_comp_eq_starProjection _ hB, ← hM, landauProjection]
    simp only [adjoint_comp, hGa, LinearMap.comp_assoc, G, Δ]
  simp only [key, hker]

/-- **`R` is a symmetric projection** where `Δ'_𝖺` is invertible and `P` is onto
(`landauProjection_eq_starProjection`). -/
theorem isSymmetricProjection_landauProjection (hΔ : IsUnit (constraintLaplacian D P a))
    (hP : Function.Surjective P) : (landauProjection D P a).IsSymmetricProjection := by
  rw [landauProjection_eq_starProjection hΔ hP]
  exact Submodule.isSymmetricProjection_starProjection _

/-- **`R` is symmetric**, with no hypothesis: `R = 1 - Bᵀ M B` for `B = P G'` and
`M = (P G'² Pᵀ)⁻¹`, where `G' = Δ'_𝖺⁻¹` and `M` are symmetric as the inverses (`Ring.inverse`) of
symmetric operators (`LinearMap.IsSymmetric.ringInverse`); where `Δ'_𝖺` is invertible and `P` is
onto it is moreover a projection (`isSymmetricProjection_landauProjection`). -/
theorem isSymmetric_landauProjection : (landauProjection D P a).IsSymmetric := by
  have hΔ := isSymmetric_constraintLaplacian (D := D) (P := P) (a := a)
  have hB := (hΔ.isPositive_averageInverseSq P).isSymmetric.ringInverse.adjoint_conj
    (P ∘ₗ Ring.inverse (constraintLaplacian D P a))
  rw [adjoint_comp, hΔ.ringInverse.adjoint_eq] at hB
  exact LinearMap.IsSymmetric.id.sub (by simpa only [LinearMap.comp_assoc] using hB)

/-! ### The gauge function `λ_A` -/

/-- `Δ'_𝖺 λ_A = R Dᵀ A`. -/
theorem constraintLaplacian_landauGaugeParameter (hΔ : IsUnit (constraintLaplacian D P a)) (A : X) :
    constraintLaplacian D P a (landauGaugeParameter D P a A) =
      landauProjection D P a (D.adjoint A) :=
  LinearMap.congr_fun (Ring.mul_inverse_cancel _ hΔ) _

/-- **`P λ_A = 0`** (Core, the remark after `def:landau-operators`: "`Q'G'R = 0`"): the values of
`R` are in `Δ'_𝖺(ker P)` (`landauProjection_eq_starProjection`). -/
theorem apply_landauGaugeParameter (hΔ : IsUnit (constraintLaplacian D P a))
    (hP : Function.Surjective P) (A : X) : P (landauGaugeParameter D P a A) = 0 := by
  obtain ⟨y, hy, hyA⟩ : landauProjection D P a (D.adjoint A) ∈
      (ker P).map (constraintLaplacian D P a) := by
    rw [landauProjection_eq_starProjection hΔ hP]
    exact Submodule.starProjection_apply_mem _ _
  rw [← constraintLaplacian_landauGaugeParameter hΔ] at hyA
  rwa [← ((Module.End.isUnit_iff _).1 hΔ).1 hyA]

/-- **The gauge function of a residual gauge direction**: `λ_{Dy} = y` for `P y = 0`, since
`DᵀD y = Δ'_𝖺 y` is in the range of `R`. -/
theorem landauGaugeParameter_apply_of_apply_eq_zero (hΔ : IsUnit (constraintLaplacian D P a))
    {y : Y} (hy : P y = 0) : landauGaugeParameter D P a (D y) = y := by
  rw [landauGaugeParameter, LinearMap.comp_apply, LinearMap.comp_apply,
    ← constraintLaplacian_apply_of_apply_eq_zero (a := a) hy,
    landauProjection_constraintLaplacian hΔ hy]
  exact LinearMap.congr_fun (Ring.inverse_mul_cancel _ hΔ) y

/-! ### `Δ_𝖺` -/

/-- `Δ_𝖺` is symmetric where `h` is, as `R` is (`isSymmetric_landauProjection`). -/
theorem isSymmetric_landauOperator (hh : h.IsSymmetric) :
    (landauOperator h D Q P a b).IsSymmetric :=
  fun u v ↦ by
    simp only [landauOperator, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_ofReal,
      adjoint_inner_left, adjoint_inner_right, hh u v]
    rw [← adjoint_inner_right D, isSymmetric_landauProjection, adjoint_inner_left]

/-- **The form of `Δ_𝖺`**: `⟪x, Δ_𝖺 x⟫ = ⟪x, h x⟫ + ‖R Dᵀ x‖² + b ‖Q x‖²` where `R` is a
symmetric projection. -/
theorem inner_landauOperator_self (hR : (landauProjection D P a).IsSymmetricProjection) (x : X) :
    ⟪x, landauOperator h D Q P a b x⟫ = ⟪x, h x⟫ +
      ((‖landauProjection D P a (D.adjoint x)‖ ^ 2 + b * ‖Q x‖ ^ 2 : ℝ) : 𝕜) := by
  have hRR : ⟪D.adjoint x, landauProjection D P a (D.adjoint x)⟫ =
      ((‖landauProjection D P a (D.adjoint x)‖ ^ 2 : ℝ) : 𝕜) := by
    rw [ofReal_pow, ← inner_self_eq_norm_sq_to_K, hR.isSymmetric, ← mul_apply_eq_comp,
      hR.isIdempotentElem.eq]
  rw [landauOperator, LinearMap.add_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.comp_apply, inner_add_right,
    inner_add_right, ← adjoint_inner_left D, hRR, inner_smul_right, adjoint_inner_right,
    inner_self_eq_norm_sq_to_K, add_assoc, ofReal_add, ofReal_mul, ofReal_pow, ofReal_pow]

/-- **`Δ_𝖺` is positive** for `h` positive, `R` a symmetric projection and `b ≥ 0`. -/
theorem isPositive_landauOperator (hh : h.IsPositive)
    (hR : (landauProjection D P a).IsSymmetricProjection) (hb : 0 ≤ b) :
    (landauOperator h D Q P a b).IsPositive := by
  refine ⟨isSymmetric_landauOperator hh.isSymmetric, fun x ↦ ?_⟩
  rw [← inner_conj_symm, conj_re, inner_landauOperator_self hR, map_add, ofReal_re]
  exact add_nonneg (hh.re_inner_nonneg_right x) (by positivity)

namespace IsLandauGaugeSetting

variable (hS : IsLandauGaugeSetting D h Q P Dbar)
include hS

omit [FiniteDimensional 𝕜 Z] in
/-- `Δ'_𝖺` is invertible in the setting of the Landau operators, for `a > 0`. -/
theorem isUnit_constraintLaplacian (ha : 0 < a) : IsUnit (constraintLaplacian D P a) :=
  CoreLean.WilsonLoop.isUnit_constraintLaplacian ha hS.eq_zero_of_ker_D_ker_P

omit [FiniteDimensional 𝕜 Z] in
/-- `R` is a symmetric projection in the setting of the Landau operators, for `a > 0`. -/
theorem isSymmetricProjection_landauProjection (ha : 0 < a) :
    (landauProjection D P a).IsSymmetricProjection :=
  CoreLean.WilsonLoop.isSymmetricProjection_landauProjection (hS.isUnit_constraintLaplacian ha)
    hS.surjective_P

/-- **`Δ_𝖺` is positive** in the setting of the Landau operators, for `a > 0` and `b ≥ 0`. -/
theorem isPositive_landauOperator (ha : 0 < a) (hb : 0 ≤ b) :
    (landauOperator h D Q P a b).IsPositive :=
  CoreLean.WilsonLoop.isPositive_landauOperator hS.isPositive_h
    (hS.isSymmetricProjection_landauProjection ha) hb

/-- **The kernel of `Δ_𝖺`** (Core `thm:propagators`(i)): in the setting of the Landau operators,
for `a, b > 0`, `⟪x, Δ_𝖺 x⟫ = 0` forces `x = 0`.  Each of the three terms of
`inner_landauOperator_self` vanishes: `h x = 0`, `R Dᵀ x = 0` and `Q x = 0`.  Then
`x = Dω + k` with `k` harmonic; `Q x = 0` and `Q D = D̄ P` make `k = 0` and `D̄ P ω = 0`, so `ω`
may be taken in `ker P`; there `Dᵀ x = Δ'_𝖺 ω` is fixed by `R`, and `R Dᵀ x = 0` gives
`x = Dω = 0`. -/
theorem eq_zero_of_inner_landauOperator_eq_zero (ha : 0 < a) (hb : 0 < b) {x : X}
    (hx : ⟪x, landauOperator h D Q P a b x⟫ = 0) : x = 0 := by
  have hΔ := hS.isUnit_constraintLaplacian ha
  have hR := hS.isSymmetricProjection_landauProjection ha
  have hh := hS.isPositive_h
  rw [inner_landauOperator_self hR] at hx
  have h₂ : (0 : 𝕜) ≤ ((‖landauProjection D P a (D.adjoint x)‖ ^ 2 + b * ‖Q x‖ ^ 2 : ℝ) : 𝕜) :=
    ofReal_nonneg.2 (by positivity)
  obtain ⟨hx0, h₂⟩ := (add_eq_zero_iff_of_nonneg (hh.inner_nonneg_right x) h₂).1 hx
  rw [ofReal_eq_zero] at h₂
  have hR0 : landauProjection D P a (D.adjoint x) = 0 := by
    have := sq_nonneg ‖Q x‖
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by nlinarith))
  have hQ0 : Q x = 0 := by
    have := sq_nonneg ‖landauProjection D P a (D.adjoint x)‖
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by nlinarith))
  have hx0 : h x = 0 := hh.apply_eq_zero_of_inner_self_eq_zero hx0
  -- `x` is closed: `x = D ω + k` with `k` harmonic
  obtain ⟨_, ⟨ω, rfl⟩, k, hk, rfl⟩ := (range D).exists_add_mem_mem_orthogonal x
  rw [orthogonal_range, mem_ker] at hk
  rw [map_add, hS.h_apply_D, zero_add] at hx0
  rw [map_add, hS.Q_apply_D] at hQ0
  obtain rfl : k = 0 := hS.eq_zero_of_harmonic k hx0 hk
    ⟨-P ω, by rw [map_neg, neg_eq_iff_add_eq_zero]; exact hQ0⟩
  rw [map_zero, add_zero] at hQ0
  rw [add_zero] at hR0 ⊢
  -- `ω` may be taken in the kernel of `P`
  obtain ⟨ω₀, hω₀, hPω₀⟩ := hS.ker_Dbar_le (show P ω ∈ ker Dbar from hQ0)
  rw [SetLike.mem_coe, mem_ker] at hω₀
  have hD : D ω = D (ω - ω₀) := by rw [map_sub, hω₀, sub_zero]
  have hP0 : P (ω - ω₀) = 0 := by rw [map_sub, hPω₀, sub_self]
  -- there `Dᵀ x = Δ'_𝖺 (ω - ω₀)` is fixed by `R`
  rw [hD, ← constraintLaplacian_apply_of_apply_eq_zero (a := a) hP0,
    landauProjection_constraintLaplacian hΔ hP0, ← map_zero (constraintLaplacian D P a)] at hR0
  rw [hD, ((Module.End.isUnit_iff _).1 hΔ).1 hR0, map_zero]

/-- **`Δ_𝖺` is positive definite in the setting of the Landau operators** (Core
`thm:propagators`(i)), for `a, b > 0`: `0 < ⟪x, Δ_𝖺 x⟫` for `x ≠ 0`. -/
theorem inner_landauOperator_pos (ha : 0 < a) (hb : 0 < b) {x : X} (hx : x ≠ 0) :
    0 < ⟪x, landauOperator h D Q P a b x⟫ :=
  ((hS.isPositive_landauOperator ha hb.le).inner_nonneg_right x).lt_of_ne fun h0 ↦
    hx (hS.eq_zero_of_inner_landauOperator_eq_zero ha hb h0.symm)

/-- **`Δ_𝖺` is invertible in the setting of the Landau operators** (Core `thm:propagators`(i)),
for `a, b > 0`. -/
theorem isUnit_landauOperator (ha : 0 < a) (hb : 0 < b) : IsUnit (landauOperator h D Q P a b) :=
  isUnit_of_forall_inner_self_pos fun _ ↦ hS.inner_landauOperator_pos ha hb

end IsLandauGaugeSetting

end RCLike

/-! ### The setting of the exact decomposition -/

namespace IsLinearGaugeSetting

open scoped RealInnerProductSpace

variable {X Y Ybar Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

variable {D : Y →ₗ[ℝ] X} {h : X →ₗ[ℝ] X} {Q : X →ₗ[ℝ] Z} {P : Y →ₗ[ℝ] Ybar}
  {Dbar : Ybar →ₗ[ℝ] Z}

omit [FiniteDimensional ℝ Z] in
/-- **A setting of the exact decomposition is a setting of the Landau operators**: a harmonic
form lies in `ran D ∩ (ran D)^⊥ = 0`, `ker D̄ = 0`, and `ker D = 0`. -/
theorem isLandauGaugeSetting (hS : IsLinearGaugeSetting D h Q P Dbar) :
    IsLandauGaugeSetting D h Q P Dbar where
  toIsLinearGaugeIdentities := hS.toIsLinearGaugeIdentities
  eq_zero_of_harmonic k hk hDk _ := by
    by_contra hk0
    refine (hS.inner_pos k ?_ hk0).ne' (by rw [hk, inner_zero_right])
    rwa [orthogonal_range, mem_ker]
  ker_Dbar_le := by
    rw [ker_eq_bot.2 hS.injective_Dbar]
    exact bot_le
  eq_zero_of_ker_D_ker_P y hy _ := hS.injective_D (by rw [hy, map_zero])

/-- **`Δ_𝖺` is invertible in a setting of the exact decomposition**, for `a, b > 0`. -/
theorem isUnit_landauOperator (hS : IsLinearGaugeSetting D h Q P Dbar) {a b : ℝ} (ha : 0 < a)
    (hb : 0 < b) : IsUnit (landauOperator h D Q P a b) :=
  hS.isLandauGaugeSetting.isUnit_landauOperator ha hb

end IsLinearGaugeSetting

end CoreLean.WilsonLoop
