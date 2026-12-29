module

public import CoreLean.WilsonLoop.Core.CosetOperators

/-!
# The functional of the level `0` on a coset through the operators of the cosets

Supplement `S-eq:two-brackets`, the first bracket: on a block `𝒪` where `(h + D Dᵀ)_𝒪` and
`(Dᵀ D)_𝒪` are invertible, the functional of the level `0` is
`F_{0,𝒪} = ½ log det (h + D Dᵀ)_𝒪 - log det (Dᵀ D)_𝒪`
(`blochLevelFunctional_zero_eq_log_det_feynmanForm`, from `levelFunctional_id_eq_of_det_ne_zero`).
This holds for the blocks of any group of translations which fixes the configuration.  On a coset
`𝒪 ≠ ℤp` the two blocks are those of the Feynman and ghost operators of the cosets
(`blochBlockMap_cosetFeynmanOperator`, `blochBlockMap_cosetGhostOperator`), whence
`F_{0,𝒪} = ½ log det Δ̃_𝒪 - log det Γ̃_𝒪` (`blochLevelFunctional_zero_eq_log_det`), and near
`U = 1` the determinants do not vanish (`det_blochBlockMap_ne_zero_of_isUnit`).

## Main statements

* `isKerIntertwining_gaugeInvariantHessian`: `h(V)` commutes with the translations which fix `V`.
* `blochBlockMap_gaugeInvariantHessian_add`, `blochBlockMap_adjoint_comp_covariantDerivative`:
  the blocks of `h + D Dᵀ` and `Dᵀ D`.
* `blochLevelFunctional_zero_eq_log_det_feynmanForm`:
  `F_{0,𝒪} = ½ log det (h + D Dᵀ)_𝒪 - log det (Dᵀ D)_𝒪`, without the regularisations of the
  cosets.
* `det_blochBlockMap_adjoint_comp_covariantDerivative_ne_zero`,
  `det_blochBlockMap_ne_zero_of_isUnit`: the determinants do not vanish where the operators of the
  cosets are invertible.
* `blochLevelFunctional_zero_eq_log_det`: **`F_{0,𝒪} = ½ log det Δ̃_𝒪 - log det Γ̃_𝒪`** for the
  Feynman and ghost operators `Δ̃`, `Γ̃` of the cosets, where their blocks are invertible.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:two-brackets`, `S-def:level-functionals`.
-/

@[expose] public section

open Function LinearMap Representation Submodule
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]
  {H : Type*} [AddCommGroup H] [Fintype H] {φ : H →+ Site n} {ψ₀ : AddChar H ℂ} {V : Config N n}

omit [Fintype H] in
/-- **The gauge invariant part `h(V)` of the Hessian commutes with the translations `T_p = ker ψ₀`
which fix `V`** (`isIntertwiningMap_gaugeInvariantHessian`). -/
theorem isKerIntertwining_gaugeInvariantHessian
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V) :
    (bondTranslationRep φ hG).IsKerIntertwining (bondTranslationRep φ hG) ψ₀
      (gaugeInvariantHessian hG V) :=
  isIntertwiningMap_gaugeInvariantHessian _ fun k' ↦ hV _ (Multiplicative.toAdd k').2

/-- **The block of `h + D Dᵀ` is the Feynman form of the blocks** `h_𝒪 + D_𝒪 D_𝒪ᵀ`, for `V` fixed
by `T_p`. -/
theorem blochBlockMap_gaugeInvariantHessian_add
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
        (gaugeInvariantHessian hG V + covariantDerivative hG 1 V ∘ₗ
          (covariantDerivative hG 1 V).adjoint) O =
      feynmanForm (blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
          (covariantDerivative hG 1 V) O)
        (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
          (gaugeInvariantHessian hG V) O) := by
  have hD := isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV
  rw [blochBlockMap_add, (IsKerIntertwining.adjoint hD isUnitary_siteTranslationRep
    isUnitary_bondTranslationRep).blochBlockMap_comp, ← adjoint_blochBlockMap, feynmanForm]

omit [NeZero N] in
/-- **The block of `Dᵀ D` is `D_𝒪ᵀ D_𝒪`**, for `V` fixed by `T_p`. -/
theorem blochBlockMap_adjoint_comp_covariantDerivative
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochBlockMap (siteTranslationRep φ hG) (siteTranslationRep φ hG) ψ₀
        ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) O =
      (blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
          (covariantDerivative hG 1 V) O).adjoint ∘ₗ
        blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
          (covariantDerivative hG 1 V) O := by
  rw [(isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hV).blochBlockMap_comp,
    adjoint_blochBlockMap]

/-- **The functional of the level `0` on a block** (Supplement `S-eq:two-brackets`, the first
bracket, `levelFunctional_id_eq_of_det_ne_zero`): for `V` fixed by `T_p`, on every block where
`(h + D Dᵀ)_𝒪` and `(Dᵀ D)_𝒪` are invertible,
`F_{0,𝒪} = ½ log det (h + D Dᵀ)_𝒪 - log det (Dᵀ D)_𝒪`.  Unlike
`blochLevelFunctional_zero_eq_log_det` it is read on the operators `h + D Dᵀ` and `Dᵀ D`
themselves, without the regularisations of the cosets, so that it holds for the blocks of any group
of translations which fixes `V`. -/
theorem blochLevelFunctional_zero_eq_log_det_feynmanForm
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (Qs : ∀ _ : ℕ, LieSpace.L2 hG (Fin 4 × Site n) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hΓ : LinearMap.det (blochBlockMap (siteTranslationRep φ hG) (siteTranslationRep φ hG) ψ₀
      ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) O) ≠ 0)
    (hΔ : LinearMap.det (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
      (gaugeInvariantHessian hG V + covariantDerivative hG 1 V ∘ₗ
        (covariantDerivative hG 1 V).adjoint) O) ≠ 0) :
    blochLevelFunctional (fun _ ↦ bondTranslationRep φ hG) (fun _ ↦ siteTranslationRep φ hG) ψ₀
        (gaugeInvariantHessian hG V) (fun _ ↦ covariantDerivative hG 1 V) Qs 0 O =
      Real.log (LinearMap.det (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG)
          ψ₀ (gaugeInvariantHessian hG V + covariantDerivative hG 1 V ∘ₗ
            (covariantDerivative hG 1 V).adjoint) O)) / 2 -
        Real.log (LinearMap.det (blochBlockMap (siteTranslationRep φ hG)
          (siteTranslationRep φ hG) ψ₀
          ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) O)) := by
  rw [blochBlockMap_adjoint_comp_covariantDerivative hG hV] at hΓ ⊢
  rw [blochBlockMap_gaugeInvariantHessian_add hG hV] at hΔ ⊢
  simp only [blochLevelFunctional, seqComp_zero, blochBlockMap_id]
  have hinj : Injective (blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
      (covariantDerivative hG 1 V) O) :=
    Injective.of_comp (f := (blochBlockMap (siteTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
      (covariantDerivative hG 1 V) O).adjoint)
      ((Module.End.isUnit_iff _).1
        ((LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hΓ))).injective
  refine levelFunctional_id_eq_of_det_ne_zero ?_ ?_ hinj hΔ
  · exact (isSymmetric_gaugeInvariantHessian hG V).blochBlockMap _
  · rw [blochBlockMap_gaugeInvariantHessian hG hV O]
    exact projCompress_comp_eq_zero _ _ (Submodule.le_orthogonal_orthogonal _)

omit [NeZero N] in
/-- **Where the ghost operator of the cosets is invertible, the blocks `𝒪 ≠ ℤp` of `Dᵀ D` are
invertible**: for `V` fixed by `T_p` they are those of the ghost operator
(`blochBlockMap_cosetGhostOperator`). -/
theorem det_blochBlockMap_adjoint_comp_covariantDerivative_ne_zero
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (hu : IsUnit (cosetGhostOperator hG φ ψ₀ V))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    LinearMap.det (blochBlockMap (siteTranslationRep φ hG) (siteTranslationRep φ hG) ψ₀
        ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) O) ≠ 0 := by
  rw [blochBlockMap_adjoint_comp_covariantDerivative hG hV,
    ← blochBlockMap_cosetGhostOperator hG hV hO]
  exact ((LinearMap.isUnit_iff_isUnit_det _).1
    ((isKerIntertwining_cosetGhostOperator hG hV).isUnit_blochBlockMap hu O)).ne_zero

/-- **Near `U = 1` the determinants of the blocks `𝒪 ≠ ℤp` do not vanish**: for `V` fixed by `T_p`
with the ghost and Feynman operators of the cosets invertible, the blocks of `Dᵀ D` and of
`h + D Dᵀ` on a pair `𝒪 ≠ ℤp` are those of these operators (`blochBlockMap_cosetGhostOperator`,
`blochBlockMap_cosetFeynmanOperator`), hence invertible. -/
theorem det_blochBlockMap_ne_zero_of_isUnit
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (φ y) = V)
    (hu : IsUnit (cosetGhostOperator hG φ ψ₀ V)) (hF : IsUnit (cosetFeynmanOperator hG φ ψ₀ V))
    {O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hO : O ≠ ψ₀.blochPair 0) :
    LinearMap.det (blochBlockMap (siteTranslationRep φ hG) (siteTranslationRep φ hG) ψ₀
        ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) O) ≠ 0 ∧
      LinearMap.det (blochBlockMap (bondTranslationRep φ hG) (bondTranslationRep φ hG) ψ₀
        (gaugeInvariantHessian hG V + covariantDerivative hG 1 V ∘ₗ
          (covariantDerivative hG 1 V).adjoint) O) ≠ 0 := by
  refine ⟨det_blochBlockMap_adjoint_comp_covariantDerivative_ne_zero hG hV hu hO, ?_⟩
  rw [blochBlockMap_gaugeInvariantHessian_add hG hV,
    ← blochBlockMap_cosetFeynmanOperator hG hV hu hO]
  exact ((LinearMap.isUnit_iff_isUnit_det _).1
    ((isKerIntertwining_cosetFeynmanOperator hG hV).isUnit_blochBlockMap hF O)).ne_zero

/-- **The functional of the level `0` on a coset `𝒪 ≠ ℤp` is `½ log det Δ̃_𝒪 - log det Γ̃_𝒪`**
(Supplement `S-eq:two-brackets`, the first bracket,
`blochLevelFunctional_zero_eq_log_det_feynmanForm` through `blochBlockMap_cosetFeynmanOperator` and
`blochBlockMap_cosetGhostOperator`), for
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
  rw [blochBlockMap_cosetFeynmanOperator hG hV hu hO,
    ← blochBlockMap_gaugeInvariantHessian_add hG hV] at hΔ ⊢
  rw [blochBlockMap_cosetGhostOperator hG hV hO,
    ← blochBlockMap_adjoint_comp_covariantDerivative hG hV]
  exact blochLevelFunctional_zero_eq_log_det_feynmanForm hG hV Qs
    (det_blochBlockMap_adjoint_comp_covariantDerivative_ne_zero hG hV hu hO) hΔ

end CoreLean.WilsonLoop
