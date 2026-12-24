module

public import CoreLean.WilsonLoop.Core.BlochLevelZero
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlockInverse

@[expose] public section

/-!
# The Feynman and ghost operators of the cosets

Supplement `S-sec:symbols`, "Cosets", and `S-eq:two-brackets`: on a coset `𝒪 ≠ ℤp` of the momentum
`p`, near `U = 1`, the functional of the level `0` is
`F_{0,𝒪} = ½ log det(h + D Dᵀ)_𝒪 - log det(Dᵀ D)_𝒪` (`levelFunctional_id_eq_of_det_ne_zero`), a
combination of `log det` of the blocks of two operators: the Feynman form `Δ_F = h + D Dᵀ` on the
`1`-forms and the ghost operator `Dᵀ D` on the `0`-forms.  As operators on all the fields neither
is analytic at `U = 1`: the covariant derivative `D_1` has the constants as kernel, and the
projection `Π_D` onto the range of `D_U`, by which `h = (1 - Π_D) 𝐇 (1 - Π_D)` is formed, jumps
there.  The constants have momentum `0`, in the coset `ℤp`, and on the other cosets nothing
jumps.  This file defines operators analytic near `U = 1` with the same blocks off `ℤp`:

* the ghost operator of the cosets `Dᵀ D + P₀`, `P₀` the real Bloch projection onto the `0`-forms
  of the coset `ℤp` (`cosetGhostOperator`);
* the projection of the cosets `Π̃ = D (Dᵀ D + P₀)⁻¹ Dᵀ` (`cosetRangeProj`), which is `Π_D` on
  the blocks `𝒪 ≠ ℤp`;
* the Feynman operator of the cosets `(1 - Π̃)ᵀ 𝐇 (1 - Π̃) + D Dᵀ + Q₀`, `Q₀` the real Bloch
  projection onto the `1`-forms of the coset `ℤp` (`cosetFeynmanOperator`).

At `U = 1` both operators are positive definite: the `0`-forms in the kernel of `D` and the
`1`-forms in the kernels of `𝐇` and `Dᵀ` are translation invariant, so they lie in the coset `ℤp`.

## Main definitions

* `cosetGhostOperator hG φ ψ₀ U`, `cosetRangeProj hG φ ψ₀ U`, `cosetFeynmanOperator hG φ ψ₀ U`.
* `IsCosetOperator φ ψ₀ ρ A`: `A` is analytic along the analytic families of configurations
  through `1`, invertible at `U = 1`, and commutes with `T_p` at the configurations fixed by `T_p`.

## Main statements

* `isUnit_cosetGhostOperator_one`, `isUnit_cosetFeynmanOperator_one`: both are invertible at
  `U = 1`.
* `analyticAt_cosetGhostOperator_apply`, `analyticAt_cosetFeynmanOperator_apply`: they are
  analytic along analytic families of configurations through `1`.
* `isKerIntertwining_cosetGhostOperator`, `isKerIntertwining_cosetFeynmanOperator`: they commute
  with the translations `T_p` which fix `U`.
* `blochBlockMap_cosetGhostOperator`, `blochBlockMap_cosetFeynmanOperator`: on the blocks
  `𝒪 ≠ ℤp` they are `D_𝒪ᵀ D_𝒪` and the Feynman form `h_𝒪 + D_𝒪 D_𝒪ᵀ`;
  `blochBlockMap_one_sub_cosetRangeProj`, `blochBlockMap_gaugeInvariantHessian`: there `1 - Π̃`
  is the projection onto `(ran D_𝒪)^⊥` and `h_𝒪` is the compression of `𝐇_𝒪` by it.
* `injective_blochBlockMap_covariantDerivative`: on the blocks `𝒪 ≠ ℤp`, `D_𝒪` is injective
  where `Γ̃` is invertible.
* `eq_zero_of_levelHessian_one_apply_eq_zero`: a `1`-form in the kernels of `𝐇(1)`, `D_1ᵀ` and
  `Q₀` vanishes.
* `isCosetOperator_cosetGhostOperator`, `isCosetOperator_cosetFeynmanOperator`: both are
  operators of the cosets.
* `blochLevelFunctional_zero_eq_log_det`: **`F_{0,𝒪} = ½ log det Δ̃_𝒪 - log det Γ̃_𝒪`** for the
  Feynman and ghost operators `Δ̃`, `Γ̃` of the cosets, where their blocks are invertible.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:two-brackets`, `S-def:level-functionals`,
  `S-prop:bare-polarisation`.
-/

open Function LinearMap Representation Submodule
open scoped RealInnerProductSpace Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]
  {H : Type*} [AddCommGroup H] [Fintype H] (φ : H →+ Site n) (ψ₀ : AddChar H ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The operators -/

/-- **The ghost operator of the cosets** `Dᵀ D + P₀` on the `𝔤`-valued `0`-forms: `P₀` is the real
Bloch projection onto the coset `ℤp` of the momentum `0` (`Representation.realBlochProj`).  On the
blocks `𝒪 ≠ ℤp` it is `D_𝒪ᵀ D_𝒪` (`blochBlockMap_cosetGhostOperator`), and it is invertible at
`U = 1` (`isUnit_cosetGhostOperator_one`). -/
def cosetGhostOperator (U : Config N n) : Module.End ℝ (LieSpace.L2 hG (Site n)) :=
  (covariantDerivative hG 1 U).adjoint ∘ₗ covariantDerivative hG 1 U +
    (siteTranslationRep φ hG).realBlochProj ψ₀ (ψ₀.blochPair 0)

/-- **The projection of the cosets** `Π̃ = D (Dᵀ D + P₀)⁻¹ Dᵀ` on the `𝔤`-valued `1`-forms: on the
blocks `𝒪 ≠ ℤp` it is the orthogonal projection onto the range of `D_𝒪`, and it is analytic near
`U = 1`, where the orthogonal projection onto the range of `D_U` is not. -/
def cosetRangeProj (U : Config N n) : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site n)) :=
  covariantDerivative hG 1 U ∘ₗ Ring.inverse (cosetGhostOperator hG φ ψ₀ U) ∘ₗ
    (covariantDerivative hG 1 U).adjoint

/-- **The Feynman operator of the cosets** `(1 - Π̃)ᵀ 𝐇 (1 - Π̃) + D Dᵀ + Q₀` on the `𝔤`-valued
`1`-forms, `Π̃` the projection of the cosets and `Q₀` the real Bloch projection onto the coset
`ℤp`: on the blocks `𝒪 ≠ ℤp` it is the Feynman form `Δ_F = h + D Dᵀ` of `S-eq:two-brackets`
(`blochBlockMap_cosetFeynmanOperator`), and it is invertible at `U = 1`
(`isUnit_cosetFeynmanOperator_one`). -/
def cosetFeynmanOperator (U : Config N n) : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site n)) :=
  (1 - cosetRangeProj hG φ ψ₀ U).adjoint ∘ₗ levelHessian hG U ∘ₗ (1 - cosetRangeProj hG φ ψ₀ U) +
    covariantDerivative hG 1 U ∘ₗ (covariantDerivative hG 1 U).adjoint +
    (bondTranslationRep φ hG).realBlochProj ψ₀ (ψ₀.blochPair 0)

/-! ### Invertibility at `U = 1` -/

omit [NeZero N] in
/-- **The ghost operator of the cosets is invertible at `U = 1`**: `⟪λ, (Dᵀ D + P₀) λ⟫ =
‖D λ‖² + ‖P₀ λ‖²`, and a `0`-form in the kernel of `D_1` is translation invariant
(`ker_compressForm01L2_D0L_one_le_invariants`), so fixed by `P₀`. -/
theorem isUnit_cosetGhostOperator_one : IsUnit (cosetGhostOperator hG φ ψ₀ (1 : Config N n)) := by
  set D := covariantDerivative hG 1 (1 : Config N n)
  set P := (siteTranslationRep φ hG).realBlochProj ψ₀ (ψ₀.blochPair 0)
  refine isUnit_of_forall_inner_self_pos fun f hf ↦ ?_
  have h : ⟪f, cosetGhostOperator hG φ ψ₀ 1 f⟫ = ‖D f‖ ^ 2 + ‖P f‖ ^ 2 := by
    rw [cosetGhostOperator, LinearMap.add_apply, inner_add_right, LinearMap.comp_apply,
      adjoint_inner_right, real_inner_self_eq_norm_sq,
      isUnitary_siteTranslationRep.inner_realBlochProj_self]
  rw [h]
  have hD₀ := sq_nonneg ‖D f‖
  have hP₀ := sq_nonneg ‖P f‖
  refine (add_nonneg hD₀ hP₀).lt_of_ne fun h0 ↦ hf ?_
  have hD : D f = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith))
  have hP : P f = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith))
  have hinv := ker_compressForm01L2_D0L_one_le_invariants hG (a := 1) one_ne_zero φ
  rw [Complex.ofReal_one] at hinv
  replace hinv := hinv (mem_ker.2 hD)
  rwa [realBlochProj_apply_of_mem_invariants hinv, ite_eq_left rfl] at hP

/-- **A `1`-form killed by `𝐇(1)`, `D(1)ᵀ` and `Q₀` vanishes**: it is translation invariant
(`ker_levelHessian_one_inf_ker_adjoint_le_invariants`), so fixed by the real Bloch projection
`Q₀` onto the coset `ℤp`. -/
theorem eq_zero_of_levelHessian_one_apply_eq_zero {f : LieSpace.L2 hG (Fin 4 × Site n)}
    (hH : levelHessian hG (1 : Config N n) f = 0)
    (hD : (covariantDerivative hG 1 (1 : Config N n)).adjoint f = 0)
    (hQ : (bondTranslationRep φ hG).realBlochProj ψ₀ (ψ₀.blochPair 0) f = 0) : f = 0 := by
  have hinv := ker_levelHessian_one_inf_ker_adjoint_le_invariants hG φ ⟨hH, hD⟩
  rwa [realBlochProj_apply_of_mem_invariants hinv, ite_eq_left rfl] at hQ

/-- **The Feynman operator of the cosets is invertible at `U = 1`**: `⟪A, Δ̃ A⟫ =
⟪(1 - Π̃) A, 𝐇 (1 - Π̃) A⟫ + ‖Dᵀ A‖² + ‖Q₀ A‖²` with `𝐇 = Δ(1)` positive
(`isPositive_levelHessian_one`); if it vanishes, `Dᵀ A = 0`, so `Π̃ A = 0` and `𝐇 A = 0`, and the
`1`-forms in the kernels of `𝐇` and `Dᵀ` are translation invariant
(`ker_levelHessian_one_inf_ker_adjoint_le_invariants`), so fixed by `Q₀`. -/
theorem isUnit_cosetFeynmanOperator_one :
    IsUnit (cosetFeynmanOperator hG φ ψ₀ (1 : Config N n)) := by
  set D := covariantDerivative hG 1 (1 : Config N n)
  set Δ := levelHessian hG (1 : Config N n)
  set T := 1 - cosetRangeProj hG φ ψ₀ (1 : Config N n)
  set Q := (bondTranslationRep φ hG).realBlochProj ψ₀ (ψ₀.blochPair 0)
  have hΔ := isPositive_levelHessian_one (N := N) (n := n) hG
  refine isUnit_of_forall_inner_self_pos fun f hf ↦ ?_
  have h : ⟪f, cosetFeynmanOperator hG φ ψ₀ 1 f⟫ =
      ⟪T f, Δ (T f)⟫ + ‖D.adjoint f‖ ^ 2 + ‖Q f‖ ^ 2 := by
    simp only [cosetFeynmanOperator, LinearMap.add_apply, LinearMap.comp_apply, inner_add_right]
    rw [adjoint_inner_right T, ← adjoint_inner_left D, real_inner_self_eq_norm_sq,
      isUnitary_bondTranslationRep.inner_realBlochProj_self]
  rw [h]
  have hT₀ := hΔ.inner_nonneg_right (T f)
  have hD₀ := sq_nonneg ‖D.adjoint f‖
  have hQ₀ := sq_nonneg ‖Q f‖
  refine (add_nonneg (add_nonneg hT₀ hD₀) hQ₀).lt_of_ne fun h0 ↦ hf ?_
  have hD : D.adjoint f = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith))
  have hQ : Q f = 0 := norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (by linarith))
  have hTf : T f = f := by
    have hD' : (covariantDerivative hG 1 (1 : Config N n)).adjoint f = 0 := hD
    simp [T, cosetRangeProj, hD']
  exact eq_zero_of_levelHessian_one_apply_eq_zero hG φ ψ₀
    (hΔ.apply_eq_zero_of_inner_self_eq_zero (by rw [← hTf]; linarith)) hD hQ

/-! ### Analyticity -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → Config N n} {p₀ : E}

omit [NeZero N] in
/-- **The ghost operator of the cosets is analytic** along analytic families of configurations. -/
theorem analyticAt_cosetGhostOperator_apply
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (f : LieSpace.L2 hG (Site n)) :
    AnalyticAt ℝ (fun p ↦ cosetGhostOperator hG φ ψ₀ (U p) f) p₀ := by
  have hD := analyticAt_covariantDerivative_apply hG 1 hU
  simp only [cosetGhostOperator, LinearMap.add_apply]
  exact (AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hD) hD f).add analyticAt_const

omit [NeZero N] in
/-- **`1 - Π̃` is analytic** along analytic families of configurations through `1`, the ghost
operator of the cosets being invertible at `U = 1`. -/
theorem analyticAt_one_sub_cosetRangeProj_apply
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    AnalyticAt ℝ (fun p ↦ (1 - cosetRangeProj hG φ ψ₀ (U p)) f) p₀ := by
  have hD := analyticAt_covariantDerivative_apply hG 1 hU
  have hinv := AnalyticAt.linearMap_ringInverse (analyticAt_cosetGhostOperator_apply hG φ ψ₀ hU)
    (by rw [h1]; exact isUnit_cosetGhostOperator_one hG φ ψ₀)
  simp only [LinearMap.sub_apply, one_apply_eq_self]
  exact analyticAt_const.sub (AnalyticAt.linearMap_comp hD
    (AnalyticAt.linearMap_comp hinv (AnalyticAt.linearMap_adjoint hD)) f)

/-- **The Feynman operator of the cosets is analytic** along analytic families of configurations
through `1`: `Π̃` is, the ghost operator of the cosets being invertible at `U = 1`. -/
theorem analyticAt_cosetFeynmanOperator_apply
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1)
    (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    AnalyticAt ℝ (fun p ↦ cosetFeynmanOperator hG φ ψ₀ (U p) f) p₀ := by
  have hD := analyticAt_covariantDerivative_apply hG 1 hU
  have hT := analyticAt_one_sub_cosetRangeProj_apply hG φ ψ₀ hU h1
  simp only [cosetFeynmanOperator, LinearMap.add_apply]
  exact ((AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hT)
    (AnalyticAt.linearMap_comp (analyticAt_levelHessian_apply hG hU) hT) f).add
    (AnalyticAt.linearMap_comp hD (AnalyticAt.linearMap_adjoint hD) f)).add analyticAt_const

/-! ### The translations and the blocks -/

variable {φ ψ₀} {V : Config N n}

omit [NeZero N] in
/-- The ghost operator of the cosets commutes with the translations `T_p` which fix `V`. -/
theorem isKerIntertwining_cosetGhostOperator
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V) :
    (siteTranslationRep φ hG).IsKerIntertwining (siteTranslationRep φ hG) ψ₀
      (cosetGhostOperator hG φ ψ₀ V) :=
  IsIntertwiningMap.add (IsIntertwiningMap.comp (IsKerIntertwining.adjoint
    (isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV) isUnitary_siteTranslationRep
    isUnitary_bondTranslationRep) (isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV))
    ((isIntertwiningMap_realBlochProj _ ψ₀ _).comp_monoidHom _)

omit [NeZero N] in
/-- The projection of the cosets commutes with the translations `T_p` which fix `V`. -/
theorem isKerIntertwining_cosetRangeProj
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V) :
    (bondTranslationRep φ hG).IsKerIntertwining (bondTranslationRep φ hG) ψ₀
      (cosetRangeProj hG φ ψ₀ V) :=
  have hD := isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV
  IsIntertwiningMap.comp hD (IsIntertwiningMap.comp (IsIntertwiningMap.ringInverse
    (isKerIntertwining_cosetGhostOperator hG hV))
    (IsKerIntertwining.adjoint hD isUnitary_siteTranslationRep isUnitary_bondTranslationRep))

omit [NeZero N] in
/-- `1 - Π̃` commutes with the translations `T_p` which fix `V`. -/
theorem isKerIntertwining_one_sub_cosetRangeProj
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V) :
    (bondTranslationRep φ hG).IsKerIntertwining (bondTranslationRep φ hG) ψ₀
      (1 - cosetRangeProj hG φ ψ₀ V) :=
  IsIntertwiningMap.sub (isIntertwiningMap_id _) (isKerIntertwining_cosetRangeProj hG hV)

/-- The Feynman operator of the cosets commutes with the translations `T_p` which fix `V`. -/
theorem isKerIntertwining_cosetFeynmanOperator
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V) :
    (bondTranslationRep φ hG).IsKerIntertwining (bondTranslationRep φ hG) ψ₀
      (cosetFeynmanOperator hG φ ψ₀ V) := by
  have hD := isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV
  have hT := isKerIntertwining_one_sub_cosetRangeProj hG hV
  exact IsIntertwiningMap.add (IsIntertwiningMap.add (IsIntertwiningMap.comp
    (IsKerIntertwining.adjoint hT isUnitary_bondTranslationRep isUnitary_bondTranslationRep)
    (IsIntertwiningMap.comp (isKerIntertwining_levelHessian (hG := hG) hV) hT))
    (IsIntertwiningMap.comp hD (IsKerIntertwining.adjoint hD isUnitary_siteTranslationRep
      isUnitary_bondTranslationRep))) ((isIntertwiningMap_realBlochProj _ ψ₀ _).comp_monoidHom _)

omit [NeZero N] in
/-- **On a block `𝒪 ≠ ℤp` the ghost operator of the cosets is `D_𝒪ᵀ D_𝒪`**, for `V` fixed by
`T_p`. -/
theorem blochBlockMap_cosetGhostOperator
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (siteTranslationRep φ hG) (siteTranslationRep φ hG) ψ₀
        (cosetGhostOperator hG φ ψ₀ V) O =
      (blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
        (covariantDerivative hG 1 V) O).adjoint ∘ₗ
        blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
          (covariantDerivative hG 1 V) O := by
  rw [cosetGhostOperator, blochBlockMap_add,
    (isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV).blochBlockMap_comp,
    blochBlockMap_realBlochProj_of_ne hO, add_zero, adjoint_blochBlockMap]

omit [NeZero N] in
/-- **On a block `𝒪 ≠ ℤp` the covariant derivative is injective**, for `V` fixed by `T_p` and the
ghost operator of the cosets invertible: its block `D_𝒪ᵀ D_𝒪` is invertible
(`Representation.IsKerIntertwining.isUnit_blochBlockMap`). -/
theorem injective_blochBlockMap_covariantDerivative
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (hu : IsUnit (cosetGhostOperator hG φ ψ₀ V))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    Injective (blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
      (covariantDerivative hG 1 V) O) := by
  have h := (isKerIntertwining_cosetGhostOperator hG hV).isUnit_blochBlockMap hu O
  rw [blochBlockMap_cosetGhostOperator hG hV hO] at h
  exact isUnit_adjoint_comp_self_iff.1 h

/-- **The block of the gauge invariant part of the Hessian is the compression of the block of
`𝐇` by the projection onto `(ran D_𝒪)^⊥`**, for `V` fixed by `T_p`
(`Representation.IsKerIntertwining.blochBlockMap_projCompress_orthogonal_range`). -/
theorem blochBlockMap_gaugeInvariantHessian
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
        (gaugeInvariantHessian hG V) O =
      (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀ (levelHessian hG V)
        O).projCompress (range (blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG)
          ψ₀ (covariantDerivative hG 1 V) O))ᗮ :=
  (isKerIntertwining_levelHessian (hG := hG) hV).blochBlockMap_projCompress_orthogonal_range
    (isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV) isUnitary_bondTranslationRep O

omit [NeZero N] in
/-- **On a block `𝒪 ≠ ℤp`, `1 - Π̃` is the orthogonal projection onto `(ran D_𝒪)^⊥`**, for `V`
fixed by `T_p` and the ghost operator of the cosets invertible, so that `D_𝒪` is injective
(`Representation.IsKerIntertwining.blochBlockMap_comp_ringInverse_comp_adjoint`). -/
theorem blochBlockMap_one_sub_cosetRangeProj
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (hu : IsUnit (cosetGhostOperator hG φ ψ₀ V))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
        (1 - cosetRangeProj hG φ ψ₀ V) O =
      ((range (blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
        (covariantDerivative hG 1 V) O))ᗮ.starProjection : _ →ₗ[ℝ] _) := by
  rw [blochBlockMap_sub, Module.End.one_eq_id, blochBlockMap_id, cosetRangeProj,
    cosetGhostOperator, IsKerIntertwining.blochBlockMap_comp_ringInverse_comp_adjoint
      isUnitary_bondTranslationRep isUnitary_siteTranslationRep
      (isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV)
      ((isIntertwiningMap_realBlochProj _ ψ₀ _).comp_monoidHom _) hu
      (blochBlockMap_realBlochProj_of_ne hO)
      (injective_blochBlockMap_covariantDerivative hG hV hu hO)]
  refine LinearMap.ext fun x ↦ ?_
  rw [ContinuousLinearMap.coe_coe, starProjection_orthogonal_val]
  rfl

/-- **On a block `𝒪 ≠ ℤp` the Feynman operator of the cosets is the Feynman form
`h_𝒪 + D_𝒪 D_𝒪ᵀ`** (Supplement `S-eq:two-brackets`), for `V` fixed by `T_p` and the ghost
operator of the cosets invertible: there `Π̃` is the projection onto the range of `D_𝒪`
(`blochBlockMap_one_sub_cosetRangeProj`). -/
theorem blochBlockMap_cosetFeynmanOperator
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (hu : IsUnit (cosetGhostOperator hG φ ψ₀ V))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
        (cosetFeynmanOperator hG φ ψ₀ V) O =
      feynmanForm (blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
          (covariantDerivative hG 1 V) O)
        (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
          (gaugeInvariantHessian hG V) O) := by
  set Dj := blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
    (covariantDerivative hG 1 V) O
  have hD := isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV
  have hDa : (bondTranslationRep φ hG).IsKerIntertwining (siteTranslationRep φ hG) ψ₀
      (covariantDerivative hG 1 V).adjoint :=
    IsKerIntertwining.adjoint hD isUnitary_siteTranslationRep isUnitary_bondTranslationRep
  have hΔ := isKerIntertwining_levelHessian (hG := hG) hV
  have hT := isKerIntertwining_one_sub_cosetRangeProj hG hV
  have hTO : blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
      (1 - cosetRangeProj hG φ ψ₀ V) O = ((range Dj)ᗮ.starProjection : _ →ₗ[ℝ] _) :=
    blochBlockMap_one_sub_cosetRangeProj hG hV hu hO
  rw [cosetFeynmanOperator, blochBlockMap_add, blochBlockMap_add,
    blochBlockMap_realBlochProj_of_ne hO, add_zero,
    IsKerIntertwining.blochBlockMap_comp (IsIntertwiningMap.comp hΔ hT), hT.blochBlockMap_comp,
    hDa.blochBlockMap_comp, ← adjoint_blochBlockMap, ← adjoint_blochBlockMap, hTO,
    (starProjection_isSymmetric _).adjoint_eq, blochBlockMap_gaugeInvariantHessian hG hV O]
  rfl

/-- **The functional of the level `0` on a coset `𝒪 ≠ ℤp` is `½ log det Δ̃_𝒪 - log det Γ̃_𝒪`**
(Supplement `S-eq:two-brackets`, the first bracket, `levelFunctional_id_eq_of_det_ne_zero`), for
the Feynman and ghost operators `Δ̃`, `Γ̃` of the cosets at `V` fixed by `T_p`, `Γ̃` invertible and
the block of `Δ̃` on `𝒪` invertible.  The averages `Qs` do not enter at the level `0`. -/
theorem blochLevelFunctional_zero_eq_log_det
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (hu : IsUnit (cosetGhostOperator hG φ ψ₀ V))
    (Qs : ∀ _ : ℕ, LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0)
    (hΔ : LinearMap.det (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
      (cosetFeynmanOperator hG φ ψ₀ V) O) ≠ 0) :
    blochLevelFunctional (fun _ ↦ bondTranslationRep φ hG) (fun _ ↦ siteTranslationRep φ hG) ψ₀
        (gaugeInvariantHessian hG V) (fun _ ↦ covariantDerivative hG 1 V) Qs 0 O =
      Real.log (LinearMap.det (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG)
          ψ₀ (cosetFeynmanOperator hG φ ψ₀ V) O)) / 2 -
        Real.log (LinearMap.det (blochBlockMap (siteTranslationRep φ hG)
          (siteTranslationRep φ hG) ψ₀ (cosetGhostOperator hG φ ψ₀ V) O)) := by
  have hinj := injective_blochBlockMap_covariantDerivative hG hV hu hO
  rw [blochBlockMap_cosetGhostOperator hG hV hO]
  simp only [blochLevelFunctional, seqComp_zero, blochBlockMap_id]
  rw [blochBlockMap_cosetFeynmanOperator hG hV hu hO] at hΔ ⊢
  refine levelFunctional_id_eq_of_det_ne_zero ?_ ?_ hinj hΔ
  · exact (isSymmetric_gaugeInvariantHessian hG V).blochBlockMap _
  · rw [blochBlockMap_gaugeInvariantHessian hG hV O]
    exact projCompress_comp_eq_zero _ _ (le_orthogonal_orthogonal _)

/-! ### Operators of the cosets -/

section IsCosetOperator

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable (φ ψ₀) in
/-- **An operator of the cosets of `ψ₀`** (Supplement `S-sec:symbols`, "Cosets"): a family
`A(U)` of operators on a representation `ρ` of the translations, indexed by the configurations,
which is analytic along the analytic families of configurations through `1`, invertible at
`U = 1`, and commutes with the translations `T_p` (`ψ₀.ker`) at the configurations fixed by
them.  These are the three properties used to read a coset sum of `log det A(U)_𝒪` near
`U = 1` (`IsCosetOperator.hasPlaneWaveFibreSum_bareFamily`); the ghost, Feynman, Feynman gauge
and factor operators of the cosets have them (`isCosetOperator_cosetGhostOperator`, …). -/
structure IsCosetOperator (ρ : Representation ℝ (Multiplicative H) W)
    (A : Config N n → Module.End ℝ W) : Prop where
  /-- `A` is analytic along the analytic families of configurations through `1`. -/
  analyticAt_apply : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : E → Config N n}
    {p₀ : E}, (∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) → U p₀ = 1 →
      ∀ f, AnalyticAt ℝ (fun p ↦ A (U p) f) p₀
  /-- `A` is invertible at `U = 1`. -/
  isUnit_one : IsUnit (A 1)
  /-- `A` commutes with `T_p` at the configurations fixed by `T_p`. -/
  isKerIntertwining : ∀ {U : Config N n}, (∀ y ∈ ψ₀.ker, StraightExtension.translate U (φ y) = U) →
    ρ.IsKerIntertwining ρ ψ₀ (A U)

variable (φ ψ₀)

omit [NeZero N] in
/-- The ghost operator is an operator of the cosets. -/
theorem isCosetOperator_cosetGhostOperator :
    IsCosetOperator φ ψ₀ (siteTranslationRep φ hG) (cosetGhostOperator hG φ ψ₀) :=
  ⟨fun hU _ ↦ analyticAt_cosetGhostOperator_apply hG φ ψ₀ hU,
    isUnit_cosetGhostOperator_one hG φ ψ₀, isKerIntertwining_cosetGhostOperator hG⟩

/-- The Feynman operator is an operator of the cosets. -/
theorem isCosetOperator_cosetFeynmanOperator :
    IsCosetOperator φ ψ₀ (bondTranslationRep φ hG) (cosetFeynmanOperator hG φ ψ₀) :=
  ⟨analyticAt_cosetFeynmanOperator_apply hG φ ψ₀, isUnit_cosetFeynmanOperator_one hG φ ψ₀,
    isKerIntertwining_cosetFeynmanOperator hG⟩

end IsCosetOperator

end CoreLean.WilsonLoop
