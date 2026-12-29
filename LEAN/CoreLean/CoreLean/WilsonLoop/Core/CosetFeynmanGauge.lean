module

public import CoreLean.WilsonLoop.Core.CosetLevelFunctional
public import CoreLean.WilsonLoop.Lattice.TrivialGradient
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.SchurComplementOperator

/-!
# The Feynman gauge operator of the cosets and the factor on the `0`-forms

Supplement `S-prop:bare-polarisation`, Step 1, `S-eq:one-determinant`: on a coset `𝒪 ≠ ℤp` of the
momentum `p`, near `U = 1`, the functional of the level `0` is

`-F_{0,𝒪} = -½ log det(𝐇 + D Dᵀ)_𝒪 + log det(Dᵀ D)_𝒪 + ½ log det(1 + S_D 𝒲)_𝒪`,

with the Hessian `𝐇` itself in place of its gauge invariant part `h = (1 - Π_D) 𝐇 (1 - Π_D)`,
`S_D = (Dᵀ D)⁻²` and `𝒲 = Dᵀ 𝐇_S D`, `𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇`.  As for the Feynman operator of
the cosets (`Core/CosetOperators.lean`), this file defines operators analytic near `U = 1` with
these blocks off `ℤp`:

* the Feynman gauge operator of the cosets `𝐇 + D Dᵀ + Q₀` (`cosetFeynmanGaugeOperator`);
* the Schur Hessian of the cosets `𝐇 - 𝐇 (1 - Π̃) Δ̃⁻¹ (1 - Π̃)ᵀ 𝐇` (`cosetSchurHessian`), with the
  Feynman operator `Δ̃` of the cosets: on a block `𝒪 ≠ ℤp`, `(1 - Π̃) Δ̃⁻¹ (1 - Π̃)ᵀ` is
  `Π h_⊥⁻¹ Π` (`LinearMap.starProjection_comp_ringInverse_projCompress_add_comp_adjoint_comp`);
* the factor `1 + Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D` on the `0`-forms (`cosetFeynmanGaugeFactor`), with the ghost
  operator `Γ̃` of the cosets.

## Main definitions

* `cosetFeynmanGaugeOperator hG φ ψ₀ U`, `cosetSchurHessian hG φ ψ₀ U`,
  `cosetFeynmanGaugeFactor hG φ ψ₀ U`.

## Main statements

* `isUnit_cosetFeynmanGaugeOperator_one`: the Feynman gauge operator is invertible at `U = 1`.
* `levelHessian_one_comp_covariantDerivative_one`: `𝐇(1) D(1) = 0`, so that
  `cosetFeynmanGaugeFactor_one`: the factor on the `0`-forms is `1` at `U = 1`, and
  `cosetFeynmanOperator_one`: the Feynman operator of the cosets is the Feynman gauge operator at
  `U = 1` (`cosetFeynmanOperator_eq_of_comp_eq_zero`: wherever `𝐇 D = 0`).
* `isCosetOperator_cosetFeynmanGaugeOperator`, `isCosetOperator_cosetFeynmanGaugeFactor`: both
  are operators of the cosets (`IsCosetOperator`).
* `analyticAt_cosetFeynmanGaugeOperator_apply`, `analyticAt_cosetSchurHessian_apply`,
  `analyticAt_cosetFeynmanGaugeFactor_apply`: they are analytic along analytic families of
  configurations through `1`.
* `isKerIntertwining_cosetFeynmanGaugeOperator`, `isKerIntertwining_cosetSchurHessian`,
  `isKerIntertwining_cosetFeynmanGaugeFactor`: they commute with the translations `T_p` which fix
  `U`.
* `blochBlockMap_cosetFeynmanGaugeOperator`, `blochBlockMap_cosetSchurHessian`,
  `blochBlockMap_cosetFeynmanGaugeFactor`: on the blocks `𝒪 ≠ ℤp` they are `𝐇_𝒪 + D_𝒪 D_𝒪ᵀ`, the
  Schur complement `𝐇_S` of `𝐇_𝒪|_{(ran D_𝒪)^⊥}`, and `1 + S_{D_𝒪} 𝒲_𝒪`.
* `blochBlockMap_cosetSchurHessian_one`, `cosetSchurHessian_one_comp_realBlochProj`: at `U = 1`
  the Schur Hessian vanishes on the blocks `𝒪 ≠ ℤp`, so it factors through `Q₀`.
* `blochLevelFunctional_zero_eq_log_det_feynmanGauge`: **`S-eq:one-determinant`**,
  `F_{0,𝒪} = ½ log det(𝐇 + D Dᵀ + Q₀)_𝒪 - ½ log det(1 + S_D 𝒲)_𝒪 - log det Γ̃_𝒪`.

## References

* Supplement `S-prop:bare-polarisation` (Step 1), `S-eq:one-determinant`,
  `S-eq:feynman-determinant`, `S-sec:symbols` ("Cosets").
-/

@[expose] public section

open Function LinearMap Representation Submodule
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]
  {H : Type*} [AddCommGroup H] [Fintype H] (φ : H →+ Site n) (ψ₀ : AddChar H ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The operators -/

/-- **The Feynman gauge operator of the cosets** `𝐇 + D Dᵀ + Q₀` on the `𝔤`-valued `1`-forms, `𝐇`
the Hessian of the action and `Q₀` the real Bloch projection onto the coset `ℤp`: on the blocks
`𝒪 ≠ ℤp` it is `𝐇_𝒪 + D_𝒪 D_𝒪ᵀ` (`blochBlockMap_cosetFeynmanGaugeOperator`), the operator of the
Feynman gauge determinant `det(𝐇 + D Dᵀ)` of Supplement `S-prop:bare-polarisation`, Step 1. -/
def cosetFeynmanGaugeOperator (U : Config N n) : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site n)) :=
  levelHessian hG U + covariantDerivative hG 1 U ∘ₗ (covariantDerivative hG 1 U).adjoint +
    (bondTranslationRep φ hG).realBlochProj ψ₀ (ψ₀.blochPair 0)

/-- **The Schur Hessian of the cosets** `𝐇 - 𝐇 (1 - Π̃) Δ̃⁻¹ (1 - Π̃)ᵀ 𝐇` on the `𝔤`-valued
`1`-forms, `Π̃` the projection and `Δ̃` the Feynman operator of the cosets: on the blocks `𝒪 ≠ ℤp`
it is the form `𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇` of Supplement `S-prop:bare-polarisation`, Step 1, the
Schur complement of the compression of `𝐇_𝒪` to `(ran D_𝒪)^⊥` (`blochBlockMap_cosetSchurHessian`).
-/
def cosetSchurHessian (U : Config N n) : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site n)) :=
  levelHessian hG U - levelHessian hG U ∘ₗ (1 - cosetRangeProj hG φ ψ₀ U) ∘ₗ
    Ring.inverse (cosetFeynmanOperator hG φ ψ₀ U) ∘ₗ (1 - cosetRangeProj hG φ ψ₀ U).adjoint ∘ₗ
      levelHessian hG U

/-- **The factor of the Feynman gauge determinant on the `0`-forms** `1 + Γ̃⁻¹ Γ̃⁻¹ Dᵀ 𝐇̃_S D`,
`Γ̃` the ghost operator and `𝐇̃_S` the Schur Hessian of the cosets: on the blocks `𝒪 ≠ ℤp` it is
`1 + S_D 𝒲` of Supplement `S-eq:one-determinant`, `S_D = (Dᵀ D)⁻²` and `𝒲 = Dᵀ 𝐇_S D`
(`blochBlockMap_cosetFeynmanGaugeFactor`). -/
def cosetFeynmanGaugeFactor (U : Config N n) : Module.End ℝ (LieSpace.L2 hG (Site n)) :=
  1 + Ring.inverse (cosetGhostOperator hG φ ψ₀ U) ∘ₗ Ring.inverse (cosetGhostOperator hG φ ψ₀ U) ∘ₗ
    (covariantDerivative hG 1 U).adjoint ∘ₗ cosetSchurHessian hG φ ψ₀ U ∘ₗ
      covariantDerivative hG 1 U

/-! ### Invertibility at `U = 1` -/

/-- **The Feynman gauge operator of the cosets is invertible at `U = 1`**:
`⟪A, (𝐇 + D Dᵀ + Q₀) A⟫ = ⟪A, 𝐇 A⟫ + ‖Dᵀ A‖² + ‖Q₀ A‖²` with `𝐇 = Δ(1)` positive
(`isPositive_levelHessian_one`), and a `1`-form in the kernels of `𝐇`, `Dᵀ` and `Q₀` vanishes
(`eq_zero_of_levelHessian_one_apply_eq_zero`). -/
theorem isUnit_cosetFeynmanGaugeOperator_one :
    IsUnit (cosetFeynmanGaugeOperator hG φ ψ₀ (1 : Config N n)) := by
  set D := covariantDerivative hG 1 (1 : Config N n)
  set Q := (bondTranslationRep φ hG).realBlochProj ψ₀ (ψ₀.blochPair 0)
  have hΔ := isPositive_levelHessian_one (N := N) (n := n) hG
  refine isUnit_of_forall_inner_self_pos fun f hf ↦ ?_
  have h : ⟪f, cosetFeynmanGaugeOperator hG φ ψ₀ 1 f⟫ =
      ⟪f, levelHessian hG 1 f⟫ + ‖D.adjoint f‖ ^ 2 + ‖Q f‖ ^ 2 := by
    simp only [cosetFeynmanGaugeOperator, LinearMap.add_apply, LinearMap.comp_apply,
      inner_add_right]
    rw [← adjoint_inner_left D, real_inner_self_eq_norm_sq,
      isUnitary_bondTranslationRep.inner_realBlochProj_self]
  rw [h]
  have hH₀ := hΔ.inner_nonneg_right f
  have hD₀ := sq_nonneg ‖D.adjoint f‖
  have hQ₀ := sq_nonneg ‖Q f‖
  refine (add_nonneg (add_nonneg hH₀ hD₀) hQ₀).lt_of_ne fun h0 ↦ hf ?_
  exact eq_zero_of_levelHessian_one_apply_eq_zero hG φ ψ₀
    (hΔ.apply_eq_zero_of_inner_self_eq_zero (by linarith))
    (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith)))
    (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith)))

/-- **The Hessian at the trivial configuration annihilates the gradients**: `𝐇(1) D(1) = 0` on
the `𝔤`-valued `0`-forms, at every real spacing of the differences.  At `U = 1` the Hessian is
`D^* D` (`RetainedUnit.hessLin_oneC`) and the curvature of a gradient vanishes (Core
`lem:covariance`(iii) with trivial plaquettes, `D1_one_D0_one`). -/
theorem levelHessian_one_comp_covariantDerivative_one (a : ℝ) :
    levelHessian hG (1 : Config N n) ∘ₗ covariantDerivative hG (a : ℂ) 1 = 0 := by
  ext f : 1
  set l := LieSpace.valL2 hG (Site n) f
  have hmem : ∀ μ x, D0 (a : ℂ) (1 : Config N n) l μ x ∈ G.lie := fun μ x ↦ by
    rw [D0, Dfw_one, ← Complex.ofReal_inv]
    exact G.smul_mem_lie (hG.sub_mem (LieSpace.valL2_apply_mem f _)
      (LieSpace.valL2_apply_mem f x)) _
  change LieSpace.projForm1L2 hG n (hessLin 1 hG one_ne_zero RelativeAverage.oneC
    (LieSpace.valForm1L2 hG n (LieSpace.projForm1L2 hG n (D0 (a : ℂ) 1 l)))) = 0
  rw [LieSpace.valForm1L2_projForm1L2_of_mem hmem, RetainedUnit.hessLin_oneC hG one_ne_zero]
  change LieSpace.projForm1L2 hG n (Ds2 1 1 (D1 1 1 (D0 (a : ℂ) 1 l))) = 0
  have h0 : Ds2 1 (1 : Config N n) 0 = 0 := by
    funext μ x
    simp [Ds2, Dbw]
  rw [D1_one_D0_one, h0, map_zero]

/-- **The factor of the Feynman gauge determinant is `1` at `U = 1`**: the Schur Hessian of the
cosets vanishes on the range of `D(1)`, since `𝐇(1) D(1) = 0`
(`levelHessian_one_comp_covariantDerivative_one`). -/
theorem cosetFeynmanGaugeFactor_one :
    cosetFeynmanGaugeFactor hG φ ψ₀ (1 : Config N n) = 1 := by
  have h := levelHessian_one_comp_covariantDerivative_one (N := N) (n := n) hG 1
  rw [Complex.ofReal_one] at h
  have hS : cosetSchurHessian hG φ ψ₀ 1 ∘ₗ covariantDerivative hG 1 (1 : Config N n) = 0 := by
    simp only [cosetSchurHessian, LinearMap.sub_comp, LinearMap.comp_assoc, h,
      LinearMap.comp_zero, sub_zero]
  simp only [cosetFeynmanGaugeFactor, hS, LinearMap.comp_zero, add_zero]

/-- The factor of the Feynman gauge determinant is invertible at `U = 1`. -/
theorem isUnit_cosetFeynmanGaugeFactor_one :
    IsUnit (cosetFeynmanGaugeFactor hG φ ψ₀ (1 : Config N n)) := by
  rw [cosetFeynmanGaugeFactor_one]
  exact isUnit_one

/-- **The Feynman operator of the cosets is the Feynman gauge operator where `𝐇 D = 0`**:
`(1 - Π̃)ᵀ 𝐇 (1 - Π̃) = 𝐇`, since `𝐇 Π̃ = 0` and, `𝐇` being symmetric (`isSymmetric_levelHessian`),
`Π̃ 𝐇 = 0`: `Π̃ = D Γ̃⁻¹ Dᵀ` is symmetric (`isSymmetric_one_sub_cosetRangeProj`) and
`Dᵀ 𝐇 = (𝐇 D)ᵀ = 0`. -/
theorem cosetFeynmanOperator_eq_of_comp_eq_zero {U : Config N n}
    (h : levelHessian hG U ∘ₗ covariantDerivative hG 1 U = 0) :
    cosetFeynmanOperator hG φ ψ₀ U = cosetFeynmanGaugeOperator hG φ ψ₀ U := by
  set H := levelHessian hG U
  set D := covariantDerivative hG 1 U
  have hDH : D.adjoint ∘ₗ H = 0 := by
    rw [← adjoint_adjoint (D.adjoint ∘ₗ H), adjoint_comp, adjoint_adjoint,
      (isSymmetric_levelHessian hG U).adjoint_eq, h, map_zero]
  have hH₁ : H ∘ₗ (1 - cosetRangeProj hG φ ψ₀ U) = H := by
    rw [LinearMap.comp_sub, cosetRangeProj, ← LinearMap.comp_assoc, h, LinearMap.zero_comp,
      sub_zero, Module.End.one_eq_id, LinearMap.comp_id]
  have hH : (1 - cosetRangeProj hG φ ψ₀ U).adjoint ∘ₗ H ∘ₗ (1 - cosetRangeProj hG φ ψ₀ U) = H := by
    rw [(isSymmetric_one_sub_cosetRangeProj hG φ ψ₀ U).adjoint_eq, hH₁, LinearMap.sub_comp,
      cosetRangeProj, LinearMap.comp_assoc, LinearMap.comp_assoc, hDH, LinearMap.comp_zero,
      LinearMap.comp_zero, sub_zero, Module.End.one_eq_id, LinearMap.id_comp]
  rw [cosetFeynmanOperator, cosetFeynmanGaugeOperator, hH]

/-- **At `U = 1` the Feynman operator of the cosets is the Feynman gauge operator**
(`cosetFeynmanOperator_eq_of_comp_eq_zero`, `levelHessian_one_comp_covariantDerivative_one`), whose
inverse has the symbol `s(p')⁻¹` off the coset `ℤp` (Supplement `S-eq:feynman-functional`;
`S-prop:bare-polarisation`, Step 2: `h_⊥ = s` on the coclosed `1`-forms). -/
theorem cosetFeynmanOperator_one :
    cosetFeynmanOperator hG φ ψ₀ (1 : Config N n) = cosetFeynmanGaugeOperator hG φ ψ₀ 1 :=
  cosetFeynmanOperator_eq_of_comp_eq_zero hG φ ψ₀ <| by
    simpa only [Complex.ofReal_one] using
      levelHessian_one_comp_covariantDerivative_one (N := N) (n := n) hG 1

/-! ### Analyticity -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → Config N n} {p₀ : E}

/-- **The Feynman gauge operator of the cosets is analytic** along analytic families of
configurations. -/
theorem analyticAt_cosetFeynmanGaugeOperator_apply
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    AnalyticAt ℝ (fun p ↦ cosetFeynmanGaugeOperator hG φ ψ₀ (U p) f) p₀ := by
  have hD := analyticAt_covariantDerivative_apply hG 1 hU
  simp only [cosetFeynmanGaugeOperator, LinearMap.add_apply]
  exact ((analyticAt_levelHessian_apply hG hU f).add
    (AnalyticAt.linearMap_comp hD (AnalyticAt.linearMap_adjoint hD) f)).add analyticAt_const

/-- **The Schur Hessian of the cosets is analytic** along analytic families of configurations
through `1`: `1 - Π̃` is, and the Feynman operator of the cosets is invertible at `U = 1`. -/
theorem analyticAt_cosetSchurHessian_apply
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    AnalyticAt ℝ (fun p ↦ cosetSchurHessian hG φ ψ₀ (U p) f) p₀ := by
  have hH := analyticAt_levelHessian_apply hG hU
  have hT := analyticAt_one_sub_cosetRangeProj_apply hG φ ψ₀ hU h1
  have hinv := AnalyticAt.linearMap_ringInverse
    (analyticAt_cosetFeynmanOperator_apply hG φ ψ₀ hU h1)
    (by rw [h1]; exact isUnit_cosetFeynmanOperator_one hG φ ψ₀)
  simp only [cosetSchurHessian, LinearMap.sub_apply]
  exact (hH f).sub (AnalyticAt.linearMap_comp hH (AnalyticAt.linearMap_comp hT
    (AnalyticAt.linearMap_comp hinv (AnalyticAt.linearMap_comp
      (AnalyticAt.linearMap_adjoint hT) hH))) f)

/-- **The factor of the Feynman gauge determinant on the `0`-forms is analytic** along analytic
families of configurations through `1`. -/
theorem analyticAt_cosetFeynmanGaugeFactor_apply
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (f : LieSpace.L2 hG (Site n)) :
    AnalyticAt ℝ (fun p ↦ cosetFeynmanGaugeFactor hG φ ψ₀ (U p) f) p₀ := by
  have hD := analyticAt_covariantDerivative_apply hG 1 hU
  have hinv := AnalyticAt.linearMap_ringInverse (analyticAt_cosetGhostOperator_apply hG φ ψ₀ hU)
    (by rw [h1]; exact isUnit_cosetGhostOperator_one hG φ ψ₀)
  simp only [cosetFeynmanGaugeFactor, LinearMap.add_apply, one_apply_eq_self]
  exact analyticAt_const.add (AnalyticAt.linearMap_comp hinv (AnalyticAt.linearMap_comp hinv
    (AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hD) (AnalyticAt.linearMap_comp
      (analyticAt_cosetSchurHessian_apply hG φ ψ₀ hU h1) hD))) f)

/-! ### The translations and the blocks -/

variable {φ ψ₀} {V : Config N n}

/-- The block `D_𝒪` of the covariant derivative at `V` on `𝒪`. -/
local notation "𝐃[" V ", " O "]" => blochBlockMap (siteTranslationRep φ hG)
  (bondTranslationRep φ hG) ψ₀ (covariantDerivative hG 1 V) O
/-- The block `𝐇_𝒪` of the Hessian at `V` on `𝒪`. -/
local notation "𝐇[" V ", " O "]" => blochBlockMap (bondTranslationRep φ hG)
  (bondTranslationRep φ hG) ψ₀ (levelHessian hG V) O

/-- The Feynman gauge operator of the cosets commutes with the translations `T_p` which fix `V`. -/
theorem isKerIntertwining_cosetFeynmanGaugeOperator
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V) :
    (bondTranslationRep φ hG).IsKerIntertwining (bondTranslationRep φ hG) ψ₀
      (cosetFeynmanGaugeOperator hG φ ψ₀ V) := by
  have hD := isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV
  exact IsIntertwiningMap.add (IsIntertwiningMap.add (isKerIntertwining_levelHessian hV)
    (IsIntertwiningMap.comp hD (IsKerIntertwining.adjoint hD isUnitary_siteTranslationRep
      isUnitary_bondTranslationRep))) ((isIntertwiningMap_realBlochProj _ ψ₀ _).comp_monoidHom _)

/-- The Schur Hessian of the cosets commutes with the translations `T_p` which fix `V`. -/
theorem isKerIntertwining_cosetSchurHessian
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V) :
    (bondTranslationRep φ hG).IsKerIntertwining (bondTranslationRep φ hG) ψ₀
      (cosetSchurHessian hG φ ψ₀ V) := by
  have hH := isKerIntertwining_levelHessian (hG := hG) hV
  have hT := isKerIntertwining_one_sub_cosetRangeProj hG hV
  exact IsIntertwiningMap.sub hH (IsIntertwiningMap.comp hH (IsIntertwiningMap.comp hT
    (IsIntertwiningMap.comp (IsIntertwiningMap.ringInverse
      (isKerIntertwining_cosetFeynmanOperator hG hV)) (IsIntertwiningMap.comp
        (IsKerIntertwining.adjoint hT isUnitary_bondTranslationRep isUnitary_bondTranslationRep)
        hH))))

/-- The factor of the Feynman gauge determinant commutes with the translations `T_p` which fix
`V`. -/
theorem isKerIntertwining_cosetFeynmanGaugeFactor
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V) :
    (siteTranslationRep φ hG).IsKerIntertwining (siteTranslationRep φ hG) ψ₀
      (cosetFeynmanGaugeFactor hG φ ψ₀ V) := by
  have hD := isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV
  have hinv := IsIntertwiningMap.ringInverse (isKerIntertwining_cosetGhostOperator hG hV)
  exact IsIntertwiningMap.add (isIntertwiningMap_id _) (IsIntertwiningMap.comp hinv
    (IsIntertwiningMap.comp hinv (IsIntertwiningMap.comp (IsKerIntertwining.adjoint hD
      isUnitary_siteTranslationRep isUnitary_bondTranslationRep) (IsIntertwiningMap.comp
        (isKerIntertwining_cosetSchurHessian hG hV) hD))))

/-- **On a block `𝒪 ≠ ℤp` the Feynman gauge operator of the cosets is `𝐇_𝒪 + D_𝒪 D_𝒪ᵀ`**, for
`V` fixed by `T_p`. -/
theorem blochBlockMap_cosetFeynmanGaugeOperator
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
        (cosetFeynmanGaugeOperator hG φ ψ₀ V) O =
      𝐇[V, O] + 𝐃[V, O] ∘ₗ 𝐃[V, O].adjoint := by
  have hDa := IsKerIntertwining.adjoint (isKerIntertwining_covariantDerivative (hG := hG) (a := 1)
    hV) isUnitary_siteTranslationRep isUnitary_bondTranslationRep
  rw [cosetFeynmanGaugeOperator, blochBlockMap_add, blochBlockMap_add,
    blochBlockMap_realBlochProj_of_ne hO, add_zero, hDa.blochBlockMap_comp, adjoint_blochBlockMap]

/-- **On a block `𝒪 ≠ ℤp` the compression of `𝐇_𝒪` to `(ran D_𝒪)^⊥` is invertible**, for `V` fixed
by `T_p` and the ghost and Feynman operators of the cosets invertible: the block
`h_𝒪 + D_𝒪 D_𝒪ᵀ` of the Feynman operator is invertible
(`LinearMap.IsSymmetric.isUnit_projCompress_add_comp_adjoint_iff`). -/
theorem isUnit_compress_blochBlockMap_levelHessian
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (hu : IsUnit (cosetGhostOperator hG φ ψ₀ V)) (hΔu : IsUnit (cosetFeynmanOperator hG φ ψ₀ V))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    IsUnit (𝐇[V, O].compress (range 𝐃[V, O])ᗮ) := by
  have h := (isKerIntertwining_cosetFeynmanOperator hG hV).isUnit_blochBlockMap hΔu O
  rw [blochBlockMap_cosetFeynmanOperator hG hV hu hO, feynmanForm,
    blochBlockMap_gaugeInvariantHessian hG hV O] at h
  exact (((isSymmetric_levelHessian hG V).blochBlockMap O).isUnit_projCompress_add_comp_adjoint_iff
    (injective_blochBlockMap_covariantDerivative hG hV hu hO)).1 h

/-- **On a block `𝒪 ≠ ℤp` the Schur Hessian of the cosets is the Schur complement `𝐇_S` of the
compression of `𝐇_𝒪` to `(ran D_𝒪)^⊥`** (Supplement `S-prop:bare-polarisation`, Step 1:
`𝐇_S = 𝐇 - 𝐇 Π h_⊥⁻¹ Π 𝐇`), for `V` fixed by `T_p` and the ghost and Feynman operators of the
cosets invertible: on the block `1 - Π̃` is the projection `Π` onto `(ran D_𝒪)^⊥` and
`Π Δ̃_𝒪⁻¹ Π = ι h_⊥⁻¹ ιᵀ` (`LinearMap.schurComplement_eq_sub_comp_ringInverse_projCompress_add`). -/
theorem blochBlockMap_cosetSchurHessian
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (hu : IsUnit (cosetGhostOperator hG φ ψ₀ V)) (hΔu : IsUnit (cosetFeynmanOperator hG φ ψ₀ V))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
        (cosetSchurHessian hG φ ψ₀ V) O =
      𝐇[V, O].schurComplement (range 𝐃[V, O])ᗮ := by
  have hH := isKerIntertwining_levelHessian (hG := hG) hV
  have hT := isKerIntertwining_one_sub_cosetRangeProj hG hV
  have hTa := IsKerIntertwining.adjoint hT isUnitary_bondTranslationRep isUnitary_bondTranslationRep
  have hΔ := isKerIntertwining_cosetFeynmanOperator hG hV
  have hR : (bondTranslationRep φ hG).IsKerIntertwining (bondTranslationRep φ hG) ψ₀
      (Ring.inverse (cosetFeynmanOperator hG φ ψ₀ V)) := IsIntertwiningMap.ringInverse hΔ
  rw [schurComplement_eq_sub_comp_ringInverse_projCompress_add
      (injective_blochBlockMap_covariantDerivative hG hV hu hO)
      (isUnit_compress_blochBlockMap_levelHessian hG hV hu hΔu hO),
    cosetSchurHessian, blochBlockMap_sub]
  simp only [← LinearMap.comp_assoc]
  rw [hH.blochBlockMap_comp, hTa.blochBlockMap_comp, hR.blochBlockMap_comp, hT.blochBlockMap_comp,
    ← adjoint_blochBlockMap (1 - cosetRangeProj hG φ ψ₀ V),
    blochBlockMap_one_sub_cosetRangeProj hG hV hu hO]
  -- `rw` would time out on its closing `rfl` here: `simp only` closes the goal syntactically
  simp only [hΔ.blochBlockMap_ringInverse hΔu O,
    blochBlockMap_cosetFeynmanOperator hG hV hu hO, feynmanForm,
    blochBlockMap_gaugeInvariantHessian hG hV O, (starProjection_isSymmetric _).adjoint_eq]

/-- **At `U = 1` the Schur Hessian of the cosets vanishes on the blocks `𝒪 ≠ ℤp`** (Supplement
`S-prop:bare-polarisation`: `𝐇_S = 0` at `U = 1`): it is the Schur complement of the compression
of `𝐇_𝒪` to `(ran D_𝒪)^⊥` (`blochBlockMap_cosetSchurHessian`), and `𝐇_𝒪` vanishes on `ran D_𝒪`
since `𝐇(1) D(1) = 0` (`levelHessian_one_comp_covariantDerivative_one`,
`LinearMap.schurComplement_eq_zero`). -/
theorem blochBlockMap_cosetSchurHessian_one {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
      (cosetSchurHessian hG φ ψ₀ (1 : Config N n)) O = 0 := by
  have hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate (1 : Config N n) (φ y) = 1 :=
    fun _ _ ↦ rfl
  have hu := isUnit_cosetGhostOperator_one hG φ ψ₀ (N := N) (n := n)
  have hΔu := isUnit_cosetFeynmanOperator_one hG φ ψ₀ (N := N) (n := n)
  rw [blochBlockMap_cosetSchurHessian hG hV hu hΔu hO]
  refine schurComplement_eq_zero (isUnit_compress_blochBlockMap_levelHessian hG hV hu hΔu hO)
    fun y hy ↦ ?_
  obtain ⟨x, rfl⟩ := (orthogonal_orthogonal (range 𝐃[1, O])).le hy
  rw [← LinearMap.comp_apply, ← (isKerIntertwining_covariantDerivative hV).blochBlockMap_comp,
    show covariantDerivative hG 1 (1 : Config N n) = covariantDerivative hG ((1 : ℝ) : ℂ) 1 by
      rw [Complex.ofReal_one],
    levelHessian_one_comp_covariantDerivative_one, blochBlockMap_zero, LinearMap.zero_apply]

/-- **At `U = 1` the Schur Hessian of the cosets factors through the real Bloch projection onto
the coset `ℤp`**: `𝐇̃_S(1) = 𝐇̃_S(1) Q₀`, its blocks `𝒪 ≠ ℤp` vanishing
(`blochBlockMap_cosetSchurHessian_one`). -/
theorem cosetSchurHessian_one_comp_realBlochProj :
    cosetSchurHessian hG φ ψ₀ (1 : Config N n) ∘ₗ
        (bondTranslationRep φ hG).realBlochProj ψ₀ (ψ₀.blochPair 0) =
      cosetSchurHessian hG φ ψ₀ 1 :=
  (isKerIntertwining_cosetSchurHessian hG fun _ _ ↦ rfl).comp_realBlochProj_of_blochBlockMap_eq_zero
    fun _ ↦ blochBlockMap_cosetSchurHessian_one hG

/-- **On a block `𝒪 ≠ ℤp` the factor of the Feynman gauge determinant is `1 + S_D 𝒲`**
(Supplement `S-eq:one-determinant`), `S_D = (D_𝒪ᵀ D_𝒪)⁻²` and `𝒲 = D_𝒪ᵀ 𝐇_S D_𝒪`, `𝐇_S` the Schur
complement of the compression of `𝐇_𝒪` to `(ran D_𝒪)^⊥`, for `V` fixed by `T_p` and the ghost
and Feynman operators of the cosets invertible. -/
theorem blochBlockMap_cosetFeynmanGaugeFactor
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (hu : IsUnit (cosetGhostOperator hG φ ψ₀ V)) (hΔu : IsUnit (cosetFeynmanOperator hG φ ψ₀ V))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (siteTranslationRep φ hG) (siteTranslationRep φ hG) ψ₀
        (cosetFeynmanGaugeFactor hG φ ψ₀ V) O =
      1 + Ring.inverse (𝐃[V, O].adjoint ∘ₗ 𝐃[V, O]) ∘ₗ Ring.inverse (𝐃[V, O].adjoint ∘ₗ 𝐃[V, O]) ∘ₗ
        𝐃[V, O].adjoint ∘ₗ 𝐇[V, O].schurComplement (range 𝐃[V, O])ᗮ ∘ₗ 𝐃[V, O] := by
  have hD := isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV
  have hDa := IsKerIntertwining.adjoint hD isUnitary_siteTranslationRep
    isUnitary_bondTranslationRep
  have hΓ := isKerIntertwining_cosetGhostOperator hG hV
  have hR : (siteTranslationRep φ hG).IsKerIntertwining (siteTranslationRep φ hG) ψ₀
      (Ring.inverse (cosetGhostOperator hG φ ψ₀ V)) := IsIntertwiningMap.ringInverse hΓ
  have hS := isKerIntertwining_cosetSchurHessian hG hV
  rw [cosetFeynmanGaugeFactor, blochBlockMap_add, Module.End.one_eq_id, blochBlockMap_id]
  simp only [← LinearMap.comp_assoc]
  simp only [hD.blochBlockMap_comp, hS.blochBlockMap_comp, hDa.blochBlockMap_comp,
    hR.blochBlockMap_comp, ← adjoint_blochBlockMap (covariantDerivative hG 1 V),
    hΓ.blochBlockMap_ringInverse hu, blochBlockMap_cosetGhostOperator hG hV hO,
    blochBlockMap_cosetSchurHessian hG hV hu hΔu hO]
  simp only [LinearMap.comp_assoc, Module.End.one_eq_id]

/-- **The functional of the level `0` on a coset `𝒪 ≠ ℤp` through the Feynman gauge determinant**
(Supplement `S-prop:bare-polarisation`, Step 1, `S-eq:one-determinant`):
`F_{0,𝒪} = ½ log det(𝐇 + D Dᵀ + Q₀)_𝒪 - ½ log det(1 + S_D 𝒲)_𝒪 - log det Γ̃_𝒪`, for `V` fixed by
`T_p`, the ghost and Feynman operators of the cosets invertible, and the block of the Feynman
gauge operator of the cosets on `𝒪` invertible.  It is `blochLevelFunctional_zero_eq_log_det`
with `det(𝐇 + D Dᵀ)_𝒪 = det(h + D Dᵀ)_𝒪 det(1 + S_D 𝒲)_𝒪`
(`LinearMap.IsSymmetric.det_add_comp_adjoint_eq_det_projCompress_add_mul`). -/
theorem blochLevelFunctional_zero_eq_log_det_feynmanGauge
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (hu : IsUnit (cosetGhostOperator hG φ ψ₀ V)) (hΔu : IsUnit (cosetFeynmanOperator hG φ ψ₀ V))
    (Qs : ∀ _ : ℕ, LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0)
    (hF : LinearMap.det (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
      (cosetFeynmanGaugeOperator hG φ ψ₀ V) O) ≠ 0) :
    blochLevelFunctional (fun _ ↦ bondTranslationRep φ hG) (fun _ ↦ siteTranslationRep φ hG) ψ₀
        (gaugeInvariantHessian hG V) (fun _ ↦ covariantDerivative hG 1 V) Qs 0 O =
      Real.log (LinearMap.det (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG)
          ψ₀ (cosetFeynmanGaugeOperator hG φ ψ₀ V) O)) / 2 -
        Real.log (LinearMap.det (blochBlockMap (siteTranslationRep φ hG)
          (siteTranslationRep φ hG) ψ₀ (cosetFeynmanGaugeFactor hG φ ψ₀ V) O)) / 2 -
        Real.log (LinearMap.det (blochBlockMap (siteTranslationRep φ hG)
          (siteTranslationRep φ hG) ψ₀ (cosetGhostOperator hG φ ψ₀ V) O)) := by
  have hinj := injective_blochBlockMap_covariantDerivative hG hV hu hO
  have hΔ := ((LinearMap.isUnit_iff_isUnit_det _).1
    ((isKerIntertwining_cosetFeynmanOperator hG hV).isUnit_blochBlockMap hΔu O)).ne_zero
  have e : LinearMap.det (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
        (cosetFeynmanGaugeOperator hG φ ψ₀ V) O) =
      LinearMap.det (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
        (cosetFeynmanOperator hG φ ψ₀ V) O) *
      LinearMap.det (blochBlockMap (siteTranslationRep φ hG) (siteTranslationRep φ hG) ψ₀
        (cosetFeynmanGaugeFactor hG φ ψ₀ V) O) := by
    rw [blochBlockMap_cosetFeynmanGaugeOperator hG hV hO,
      blochBlockMap_cosetFeynmanOperator hG hV hu hO, feynmanForm,
      blochBlockMap_gaugeInvariantHessian hG hV O,
      blochBlockMap_cosetFeynmanGaugeFactor hG hV hu hΔu hO]
    have hH : 𝐇[V, O].IsSymmetric := (isSymmetric_levelHessian hG V).blochBlockMap O
    exact hH.det_add_comp_adjoint_eq_det_projCompress_add_mul hinj
      (isUnit_compress_blochBlockMap_levelHessian hG hV hu hΔu hO)
  rw [blochLevelFunctional_zero_eq_log_det hG hV hu Qs hO hΔ, e,
    Real.log_mul hΔ (right_ne_zero_of_mul (e ▸ hF))]
  ring

/-! ### Operators of the cosets -/

variable (φ ψ₀)

/-- The Feynman gauge operator is an operator of the cosets. -/
theorem isCosetOperator_cosetFeynmanGaugeOperator :
    IsCosetOperator φ ψ₀ (bondTranslationRep φ hG) (cosetFeynmanGaugeOperator hG φ ψ₀) :=
  ⟨fun hU _ ↦ analyticAt_cosetFeynmanGaugeOperator_apply hG φ ψ₀ hU,
    isUnit_cosetFeynmanGaugeOperator_one hG φ ψ₀, isKerIntertwining_cosetFeynmanGaugeOperator hG⟩

/-- The factor of the Feynman gauge determinant is an operator of the cosets. -/
theorem isCosetOperator_cosetFeynmanGaugeFactor :
    IsCosetOperator φ ψ₀ (siteTranslationRep φ hG) (cosetFeynmanGaugeFactor hG φ ψ₀) :=
  ⟨analyticAt_cosetFeynmanGaugeFactor_apply hG φ ψ₀, isUnit_cosetFeynmanGaugeFactor_one hG φ ψ₀,
    isKerIntertwining_cosetFeynmanGaugeFactor hG⟩

end CoreLean.WilsonLoop
