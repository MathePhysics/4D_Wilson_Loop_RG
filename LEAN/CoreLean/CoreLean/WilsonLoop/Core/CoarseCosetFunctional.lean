module

public import CoreLean.WilsonLoop.Core.CosetLevelFunctional
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochRestrict
public import CoreLean.WilsonLoop.Lattice.ConfigCastGroup

/-!
# The functional of the level `0` on coarse cosets, as a sum over the fine cosets

Supplement `S-prop:one-loop-window`, Step 2: "the fields of a level decompose under the translations
of `T^{(k)}` … each coset of `T^{(k)}` is a union of fibres of that level".  Let `φ : H →+ (ℤ/n)^4`
read the translations of a coarse lattice `T^{(k)}` on the torus `(ℤ/n)^4`, and `ψ₀` a character of
the torus (the plane wave of a momentum `θ`), whose restriction `ψ₀ ∘ φ` is the plane wave of the
coarse momentum `p` of which `θ` is an alias.  At a configuration `V` fixed by the translations
`T_θ = ker ψ₀`, the gauge invariant Hessian `h` and the covariant derivative `D` commute with `T_θ`,
so their blocks on a coarse pair `{𝒪, -𝒪}` of cosets of `ℤ(ψ₀ ∘ φ)` are the direct sums of their
blocks on the fine pairs of cosets of `ℤψ₀` above it.

The functional of the level `0` on a block is
`F_{0,𝒪} = ½ log det (h + D Dᵀ)_𝒪 - log det (Dᵀ D)_𝒪` wherever these determinants do not vanish
(`blochLevelFunctional_zero_eq_log_det_feynmanForm` in `Core/CosetLevelFunctional.lean`, the first
bracket of `S-eq:two-brackets` without the regularisations of the cosets), and the determinants of
the coarse blocks are the products of those of the fine blocks above them
(`Representation.IsKerIntertwining.det_blochBlockMap_comp`).  So the coarse functional is the sum of
the fine ones above it (`blochLevelFunctional_zero_comp_eq_sum`), and the coarse coset sum over the
pairs `𝒪 ≠ ℤp` is the fine coset sum over the fine pairs above them
(`sum_blochLevelFunctional_zero_comp_eq_sum`), all of which are pairs `𝒪' ≠ ℤψ₀`.  Near `U = 1` the
determinants do not vanish: there the blocks of `h + D Dᵀ` and `Dᵀ D` on the pairs `𝒪' ≠ ℤψ₀` are
those of the Feynman and ghost operators of the cosets (`det_blochBlockMap_ne_zero_of_isUnit`).

## Main statements

* `blochLevelFunctional_zero_comp_eq_sum`: **the coarse functional of a pair is the sum of the fine
  functionals of the pairs above it.**
* `sum_blochLevelFunctional_zero_comp_eq_sum`: the same for the coset sums over the pairs
  `𝒪 ≠ ℤp`.
* `blochLevelFunctional_zero_cast`: the functional of the level `0` is invariant under the
  transport of the lattice along an equality of sides.

## References

* Supplement `S-sec:symbols` ("Cosets"), `S-eq:two-brackets`, `S-prop:one-loop-window` (Step 2).
-/

@[expose] public section

open Finset Function LinearMap Representation

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n]

/-! ### Transport along an equality of sides -/

/-- **The functional of the level `0` is invariant under the transport of the lattice along an
equality of sides** `n₁ = n₂`: the configuration `U.cast h` with the translations `φ` read through
`Site.castAddEquiv h` has the functionals of `U` with the translations `φ`.  This identifies the
fine lattice of a chain of scales with the lattice `T^{(0)}` of upstream's tower. -/
theorem blochLevelFunctional_zero_cast {n₁ n₂ : ℕ} [NeZero n₁] [NeZero n₂] (h : n₁ = n₂)
    {H : Type*} [AddCommGroup H] [Fintype H] (φ : H →+ Site n₁) (ψ₀ : AddChar H ℂ)
    (U : Config N n₁)
    (Qs : ∀ _ : ℕ, LieSpace.L2 hG (Fin 4 × Site n₂) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n₂))
    (Qs' : ∀ _ : ℕ, LieSpace.L2 hG (Fin 4 × Site n₁) →ₗ[ℝ] LieSpace.L2 hG (Fin 4 × Site n₁))
    (O : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    blochLevelFunctional
        (fun _ ↦ bondTranslationRep ((Site.castAddEquiv h).toAddMonoidHom.comp φ) hG)
        (fun _ ↦ siteTranslationRep ((Site.castAddEquiv h).toAddMonoidHom.comp φ) hG) ψ₀
        (gaugeInvariantHessian hG (U.cast h)) (fun _ ↦ covariantDerivative hG 1 (U.cast h)) Qs 0 O =
      blochLevelFunctional (fun _ ↦ bondTranslationRep φ hG) (fun _ ↦ siteTranslationRep φ hG) ψ₀
        (gaugeInvariantHessian hG U) (fun _ ↦ covariantDerivative hG 1 U) Qs' 0 O := by
  subst h
  simp only [blochLevelFunctional, seqComp_zero]
  rfl

/-! ### The coarse functional as a sum of fine functionals -/

section Comp

variable {H : Type*} [AddCommGroup H] [Fintype H] (φ : H →+ Site n) {ψ₀ : AddChar (Site n) ℂ}
  {V : Config N n}

local notation "L2B" => LieSpace.L2 hG (Fin 4 × Site n)

omit [NeZero N] [NeZero n] [Fintype H] in
/-- The translations of `ker (ψ₀ ∘ φ)` read through `φ` fix a configuration fixed by `ker ψ₀`. -/
theorem translate_comp_eq_of_mem_ker (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V y = V)
    {y : H} (hy : y ∈ (ψ₀.compAddMonoidHom φ).ker) : StraightExtension.translate V (φ y) = V :=
  hV _ (AddChar.mem_ker.2 (AddChar.mem_ker.1 hy))

/-- **The coarse functional of the level `0` on a pair is the sum of the fine functionals of the
pairs above it** (Supplement `S-prop:one-loop-window`, Step 2: "each coset of `T^{(k)}` is a union
of fibres of that level"): for `V` fixed by the translations `ker ψ₀` of the torus, a pair `j` of
cosets of `ℤ(ψ₀ ∘ φ)`, and the blocks of `Dᵀ D` and `h + D Dᵀ` invertible on the pairs of cosets of
`ℤψ₀` above `j`, `F_{0,j} = Σ_{j'} F_{0,j'}` over these pairs: `F_0` is a difference of the
logarithms of the determinants of the blocks (`blochLevelFunctional_zero_eq_log_det_feynmanForm`),
and those on `j` are the sums of those on the `j'`
(`Representation.IsKerIntertwining.log_det_blochBlockMap_comp`).
The averages `Qs`, `Qs'` do not enter at the level `0`. -/
theorem blochLevelFunctional_zero_comp_eq_sum
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V y = V) (Qs Qs' : ∀ _ : ℕ, L2B →ₗ[ℝ] L2B)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ)))
    (hdet : ∀ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j},
      LinearMap.det (blochBlockMap (siteTranslationRep (AddMonoidHom.id (Site n)) hG)
          (siteTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀
          ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) j') ≠ 0 ∧
        LinearMap.det (blochBlockMap (bondTranslationRep (AddMonoidHom.id (Site n)) hG)
          (bondTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀
          (gaugeInvariantHessian hG V + covariantDerivative hG 1 V ∘ₗ
            (covariantDerivative hG 1 V).adjoint) j') ≠ 0) :
    blochLevelFunctional (fun _ ↦ bondTranslationRep φ hG) (fun _ ↦ siteTranslationRep φ hG)
        (ψ₀.compAddMonoidHom φ) (gaugeInvariantHessian hG V)
        (fun _ ↦ covariantDerivative hG 1 V) Qs 0 j =
      ∑ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j},
        blochLevelFunctional (fun _ ↦ bondTranslationRep (AddMonoidHom.id (Site n)) hG)
          (fun _ ↦ siteTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀ (gaugeInvariantHessian hG V)
          (fun _ ↦ covariantDerivative hG 1 V) Qs' 0 j' := by
  have hVf : ∀ y ∈ ψ₀.ker, StraightExtension.translate V (AddMonoidHom.id (Site n) y) = V := hV
  have hD := isKerIntertwining_covariantDerivative (hG := hG) (a := 1) hVf
  have hDa := IsKerIntertwining.adjoint hD isUnitary_siteTranslationRep
    isUnitary_bondTranslationRep
  have hX := IsIntertwiningMap.add (isKerIntertwining_gaugeInvariantHessian hG hVf) (hD.comp hDa)
  have hY := IsIntertwiningMap.comp hDa hD
  have eX : Real.log (LinearMap.det (blochBlockMap (bondTranslationRep φ hG)
      (bondTranslationRep φ hG) (ψ₀.compAddMonoidHom φ) (gaugeInvariantHessian hG V +
        covariantDerivative hG 1 V ∘ₗ (covariantDerivative hG 1 V).adjoint) j)) =
      ∑ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j},
        Real.log (LinearMap.det (blochBlockMap (bondTranslationRep (AddMonoidHom.id (Site n)) hG)
          (bondTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀ (gaugeInvariantHessian hG V +
            covariantDerivative hG 1 V ∘ₗ (covariantDerivative hG 1 V).adjoint) j')) :=
    IsKerIntertwining.log_det_blochBlockMap_comp hX j fun j' hj' ↦ (hdet j' hj').2
  have eY : Real.log (LinearMap.det (blochBlockMap (siteTranslationRep φ hG)
      (siteTranslationRep φ hG) (ψ₀.compAddMonoidHom φ) ((covariantDerivative hG 1 V).adjoint ∘ₗ
        covariantDerivative hG 1 V) j)) = ∑ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j},
      Real.log (LinearMap.det (blochBlockMap (siteTranslationRep (AddMonoidHom.id (Site n)) hG)
        (siteTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀
        ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) j')) :=
    IsKerIntertwining.log_det_blochBlockMap_comp hY j fun j' hj' ↦ (hdet j' hj').1
  rw [blochLevelFunctional_zero_eq_log_det_feynmanForm hG
      (fun _ ↦ translate_comp_eq_of_mem_ker φ hV) Qs
      (IsKerIntertwining.det_blochBlockMap_comp_ne_zero hY j fun j' hj' ↦ (hdet j' hj').1)
      (IsKerIntertwining.det_blochBlockMap_comp_ne_zero hX j fun j' hj' ↦ (hdet j' hj').2), eX, eY,
    sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun j' hj' ↦ (blochLevelFunctional_zero_eq_log_det_feynmanForm hG hVf Qs'
    (hdet j' hj').1 (hdet j' hj').2).symm

/-- **The coarse coset sum of the functional of the level `0` is the fine coset sum over the pairs
above the coarse pairs `𝒪 ≠ ℤp`** (Supplement `S-prop:one-loop-window`, Step 2: "the sum over the
cosets of `T^{(k)}` is the sum over `l` of the sums of the level … over the quasi-momenta of the
level which lie above the quasi-momenta of `T^{(k)}` outside `ℤp₀`"): for `V` fixed by `ker ψ₀`,
with the blocks of `Dᵀ D` and `h + D Dᵀ` invertible on the fine pairs above the pairs `𝒪 ≠ ℤp`,
`Σ_{𝒪 ≠ ℤp} F_{0,𝒪} = Σ_{𝒪'} F_{0,𝒪'}` over these fine pairs
(`blochLevelFunctional_zero_comp_eq_sum` pair by pair), which are pairs `𝒪' ≠ ℤψ₀`
(`AddChar.blochPairsAbove_nonzeroBlochPairs_subset`). -/
theorem sum_blochLevelFunctional_zero_comp_eq_sum
    (hV : ∀ y ∈ ψ₀.ker, StraightExtension.translate V y = V) (Qs Qs' : ∀ _ : ℕ, L2B →ₗ[ℝ] L2B)
    (hdet : ∀ j' ∈ AddChar.blochPairsAbove φ ψ₀ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs,
      LinearMap.det (blochBlockMap (siteTranslationRep (AddMonoidHom.id (Site n)) hG)
          (siteTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀
          ((covariantDerivative hG 1 V).adjoint ∘ₗ covariantDerivative hG 1 V) j') ≠ 0 ∧
        LinearMap.det (blochBlockMap (bondTranslationRep (AddMonoidHom.id (Site n)) hG)
          (bondTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀
          (gaugeInvariantHessian hG V + covariantDerivative hG 1 V ∘ₗ
            (covariantDerivative hG 1 V).adjoint) j') ≠ 0) :
    ∑ j ∈ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs,
        blochLevelFunctional (fun _ ↦ bondTranslationRep φ hG) (fun _ ↦ siteTranslationRep φ hG)
          (ψ₀.compAddMonoidHom φ) (gaugeInvariantHessian hG V)
          (fun _ ↦ covariantDerivative hG 1 V) Qs 0 j =
      ∑ j' ∈ AddChar.blochPairsAbove φ ψ₀ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs,
        blochLevelFunctional (fun _ ↦ bondTranslationRep (AddMonoidHom.id (Site n)) hG)
          (fun _ ↦ siteTranslationRep (AddMonoidHom.id (Site n)) hG) ψ₀ (gaugeInvariantHessian hG V)
          (fun _ ↦ covariantDerivative hG 1 V) Qs' 0 j' := by
  rw [AddChar.sum_blochPairsAbove]
  exact sum_congr rfl fun j hj ↦ blochLevelFunctional_zero_comp_eq_sum hG φ hV Qs Qs' j
    fun j' hj' ↦ hdet j' (AddChar.blochPairsAbove_mono (singleton_subset_iff.2 hj) hj')

end Comp

end CoreLean.WilsonLoop
