module

public import CoreLean.PairDirichletMinimiser
public import CoreLean.WilsonLoop.Core.CompressedInverseStar

/-!
# The layer inverse under a conjugation

The operator `H₀ = GQ^*(QGQ^*)⁻¹` of Core `def:operators` contains the inverse of `QGQ^*` on the
retained layer bonds, which is formed in the Hilbert space of the data with values in `𝔤^c`
(`retainedLayerInverseL`).  This file proves that this inverse commutes with the pointwise adjoint
if `Q`, `Q^*` and `G` do (Core `prop:parameter-field`, proof of (i), "Conjugation").

## Main definitions

* `lieStar`: the adjoint of `𝔤^c`, as a conjugate linear equivalence of the space `lieCE hG`.
* `layerStar`: the pointwise adjoint of the functions with values in `𝔤^c`.

## Main statements

* `kerLin_retainedLayerGreenKernel_star_of`: the scaled operator `QFQ^*` commutes with the adjoint.
* `retainedLayerInverseL_star_of`: so does its inverse, extended by zero.

## Implementation notes

As in `Core/CompressedInverseStar.lean`, the relation is a hypothesis `T' (star x) = star (T x)` on
two linear maps, and no invertibility is assumed: the conjugation by a semilinear equivalence is an
isomorphism of the rings of endomorphisms, which preserves `Ring.inverse`.

## References

* Core `def:operators`, `lem:real-walk-families`, `prop:parameter-field`(i).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex SequenceOperators SFBounds BlockFormDirichlet
  WalkLocal

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "EN" => EuclideanSpace ℂ (Fin N × Fin N)

/-! ### The adjoint in the Hilbert spaces -/

/-- Two elements of `𝔤^c` with the same matrix are equal. -/
theorem lieCE_ext (hG : G.LieInput) {Z W : lieCE hG} (h : flat.symm (Z : EN) = flat.symm (W : EN)) :
    Z = W :=
  Subtype.ext (flat.symm.injective h)

/-- **The adjoint `Z ↦ Z^*` of `𝔤^c`**, conjugate linear. -/
def lieStar (hG : G.LieInput) : lieCE hG ≃ₗ⋆[ℂ] lieCE hG :=
  LinearEquiv.ofInvolutive
    { toFun := fun Z ↦ ⟨flat (flat.symm (Z : EN))ᴴ,
        (mem_lieCE hG).2 (GaugeGroup.conjTranspose_mem_lieC ((mem_lieCE' hG).1 Z.2))⟩
      map_add' := fun Z W ↦ lieCE_ext hG (by simp)
      map_smul' := fun c Z ↦ lieCE_ext hG (by simp) }
    fun Z ↦ lieCE_ext hG (by simp)

/-- The matrix of `Z^*`. -/
@[simp] theorem flat_symm_lieStar (hG : G.LieInput) (Z : lieCE hG) :
    flat.symm (lieStar hG Z : EN) = (flat.symm (Z : EN))ᴴ :=
  LinearEquiv.symm_apply_apply _ _

/-- **The pointwise adjoint of the functions with values in `𝔤^c`**, conjugate linear. -/
def layerStar (ι : Type*) [Fintype ι] (hG : G.LieInput) : L2 ι (lieCE hG) ≃ₗ⋆[ℂ] L2 ι (lieCE hG) :=
  LinearEquiv.ofInvolutive
    { toFun := fun u ↦ WithLp.toLp 2 fun c ↦ lieStar hG (u.ofLp c)
      map_add' := fun u v ↦ by ext c : 1; simp
      map_smul' := fun t u ↦ by ext c : 1; exact map_smulₛₗ (lieStar hG) t (u.ofLp c) }
    fun u ↦ by ext c : 1; exact (lieStar hG).left_inv (u.ofLp c)

@[simp] theorem layerStar_ofLp {ι : Type*} [Fintype ι] (hG : G.LieInput) (u : L2 ι (lieCE hG))
    (c : ι) : (layerStar ι hG u).ofLp c = lieStar hG (u.ofLp c) := rfl

variable [NeZero N] (hG : G.LieInput)

/-- The projection onto `𝔤^c` commutes with the adjoint. -/
theorem projectFlatL_star (X : Mat) : projectFlatL hG (star X) = lieStar hG (projectFlatL hG X) :=
  lieCE_ext hG <| by
    rw [flat_symm_lieStar]
    change flat.symm (flat (piProj hG Xᴴ)) = (flat.symm (flat (piProj hG X)))ᴴ
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, proj_conjTranspose]

/-! ### The layer equation -/

variable {S : SeqDom} {ΩD : Set (Tor (ellT S.L S.mT))}

/-- The scaled data of the adjoint. -/
theorem retainedLayerScale_star (ν : retainedLayerBonds S ΩD → Mat) :
    retainedLayerScale hG (star ν) = layerStar _ hG (retainedLayerScale hG ν) := by
  ext c : 1
  change projectFlatL hG ((c.val.ac : ℂ) • star (ν c)) =
    lieStar hG (projectFlatL hG ((c.val.ac : ℂ) • ν c))
  rw [← projectFlatL_star, star_smul, Complex.star_def, Complex.conj_ofReal]

omit [NeZero N] in
/-- The data of the adjoint, without the scaling. -/
theorem retainedLayerUnscale_layerStar (u : L2 (retainedLayerBonds S ΩD) (lieCE hG)) :
    retainedLayerUnscale hG (layerStar _ hG u) = star (retainedLayerUnscale hG u) := by
  funext c
  rw [Pi.star_apply, retainedLayerUnscale, retainedLayerUnscale, layerStar_ofLp, flat_symm_lieStar,
    star_smul, Complex.star_def, Complex.conj_ofReal, Matrix.star_eq_conjTranspose]

omit [NeZero N] in
/-- The extension by zero commutes with the adjoint. -/
theorem extendLayerData_star (ν : retainedLayerBonds S ΩD → Mat) :
    extendLayerData S (star ν) = star (extendLayerData S ν) := by
  funext c
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · simp only [extendLayerData, dite_eq_left hc, Pi.star_apply]
  · rw [Pi.star_apply, extendLayerData_zero _ _ hc, extendLayerData_zero _ _ hc, star_zero]

variable {U U' : Config N (SequenceAverages.N0 S)}
  {F F' : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
  (hQ : ∀ A, Qseq S (fun _ ↦ True) (fun W ↦ LogM W.val) U' (star A) =
    star (Qseq S (fun _ ↦ True) (fun W ↦ LogM W.val) U A))
  (hQs : ∀ ν, QseqStar S (fun _ ↦ True) (fun W ↦ LogM W.val) U' (star ν) =
    star (QseqStar S (fun _ ↦ True) (fun W ↦ LogM W.val) U ν))
  (hF : ∀ A, F' (star A) = star (F A))
include hQ hQs hF

/-- **The scaled operator `QFQ^*` on the retained layer bonds commutes with the adjoint.** -/
theorem kerLin_retainedLayerGreenKernel_star_of (u : L2 (retainedLayerBonds S ΩD) (lieCE hG)) :
    kerLin (retainedLayerGreenKernel hG U' F') (layerStar _ hG u) =
      layerStar _ hG (kerLin (retainedLayerGreenKernel hG U F) u) := by
  ext c : 1
  refine (retainedLayerGreenKernel_apply hG U' F' _ c).trans ?_
  refine .trans ?_ (congrArg (lieStar hG) (retainedLayerGreenKernel_apply hG U F u c)).symm
  rw [retainedLayerUnscale_layerStar, extendLayerData_star, hQs, hF, hQ, ← projectFlatL_star,
    star_smul, Complex.star_def, Complex.conj_ofReal, Pi.star_apply]

/-- **The layer inverse `(QFQ^*)⁻¹` commutes with the adjoint**, also where `QFQ^*` is not
invertible. -/
theorem retainedLayerInverseL_star_of (ν : LBond S → Mat) :
    retainedLayerInverseL hG ΩD U' F' (star ν) = star (retainedLayerInverseL hG ΩD U F ν) := by
  have hK : kerLin (retainedLayerGreenKernel hG U' F' (ΩD := ΩD)) =
      (layerStar _ hG).conjRingEquiv (kerLin (retainedLayerGreenKernel hG U F)) :=
    LinearMap.ext fun u ↦ by
      obtain ⟨v, rfl⟩ := (layerStar _ hG).surjective u
      rw [kerLin_retainedLayerGreenKernel_star_of hG hQ hQs hF,
        LinearEquiv.conjRingEquiv_apply_apply, LinearEquiv.symm_apply_apply]
  have hr : (fun p : retainedLayerBonds S ΩD ↦ star ν p.val) = star fun p ↦ ν p.val := rfl
  funext c
  rw [Pi.star_apply, retainedLayerInverseL_apply, retainedLayerInverseL_apply,
    retainedLayerGreenSolve_apply, retainedLayerGreenSolve_apply, hK, ← map_ringInverse, hr,
    retainedLayerScale_star, LinearEquiv.conjRingEquiv_apply_apply, LinearEquiv.symm_apply_apply,
    retainedLayerUnscale_layerStar, extendLayerData_star, Pi.star_apply]

end CoreLean

end
