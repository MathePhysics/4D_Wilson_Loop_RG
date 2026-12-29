module

public import Mathlib.Analysis.InnerProductSpace.Trace
public import CoreLean.WilsonLoop.GaugeGroup.InvariantForms

/-!
# Schur's lemma for the adjoint representation of a simple group

For a simple group, a real linear map `T` of `𝔤` which commutes with the adjoint action `Ad_w`,
`w ∈ G`, is a real multiple of the identity, its normalised trace: the bilinear form `⟨T X, Y⟩` is
`Ad(G)`-invariant, `Ad_w` being an isometry, hence a multiple of the scalar product ([WL]
`lem:invariant-forms`, `IsSimple.eq_inner_smul_of_adInvariant`).  Over `ℝ` the commutant of an
irreducible representation is a division algebra; it is `ℝ` here because the invariant bilinear
forms are the multiples of the scalar product.

The linear maps of `𝔤` into a vector space which are invariant under the adjoint action vanish:
they vanish on the brackets, and a simple Lie algebra is perfect.  For the linear forms `tr(Y ·)`
this is the triviality of the centre of `𝔤`, in the form in which the Supplement uses it (the
proof of `S-prop:gaussian-total`: an invariant linear form `Σ_b tr(Y_b B'(b))` vanishes).

## Main statements

* `CoreLean.GaugeGroup.IsSimple.nontrivial_lieSpace`: the Lie algebra of a simple group is not
  `0`.
* `CoreLean.GaugeGroup.IsSimple.eq_smul_of_commute_adHom`: `T X = ((dim 𝔤)⁻¹ tr T) X`.
* `CoreLean.GaugeGroup.LieSpace.map_lie_eq_zero_of_adInvariant`: an `Ad(G)`-invariant linear map
  of `𝔤` vanishes on the brackets, for any gauge group.
* `CoreLean.GaugeGroup.IsSimple.eq_zero_of_adInvariant`: an `Ad(G)`-invariant linear map of `𝔤`
  into a real vector space vanishes.

## References

* [WL] `lem:invariant-forms`.
* Supplement, the proof of `S-prop:gaussian-total` ("The reduction").
-/

@[expose] public section

open Module

namespace CoreLean.GaugeGroup

/-- **The Lie algebra of a simple group is not `0`**: it is a simple Lie algebra
(`IsSimple.lieAlgebra_isSimple`), and simple Lie algebras are nontrivial. -/
theorem IsSimple.nontrivial_lieSpace {N : ℕ} {G : GaugeGroup N} (hsimple : G.IsSimple)
    (hG : G.LieInput) : Nontrivial (LieSpace hG) :=
  (hsimple.lieAlgebra_isSimple hG).nontrivial

/-- **Schur's lemma for the adjoint representation of a simple group**: a real linear map `T` of
`𝔤` which commutes with `Ad_w` for every `w ∈ G` is the multiple `(dim 𝔤)⁻¹ tr T` of the
identity.  The bilinear form `⟨T X, Y⟩` is `Ad(G)`-invariant, `Ad_w` being an isometry, hence a
multiple of the scalar product ([WL] `lem:invariant-forms`,
`IsSimple.eq_inner_smul_of_adInvariant`). -/
theorem IsSimple.eq_smul_of_commute_adHom {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}
    (hsimple : G.IsSimple) (T : LieSpace hG →ₗ[ℝ] LieSpace hG)
    (hT : ∀ (w : G.carrier) (X : LieSpace hG),
      T (LieSpace.adHom hG w X) = LieSpace.adHom hG w (T X))
    (X : LieSpace hG) :
    T X = ((finrank ℝ (LieSpace hG) : ℝ)⁻¹ * LinearMap.trace ℝ (LieSpace hG) T) • X := by
  have h := hsimple.eq_inner_smul_of_adInvariant (W := ℝ) ((innerₗ (LieSpace hG)).comp T)
    (fun w X Y ↦ by
      simp only [LinearMap.comp_apply, innerₗ_apply_apply, hT, LinearIsometryEquiv.inner_map_map])
    X
  refine ext_inner_right ℝ fun Y ↦ ?_
  simp only [LinearMap.comp_apply, innerₗ_apply_apply] at h
  rw [h, real_inner_smul_left, LinearMap.trace_eq_sum_inner T (stdOrthonormalBasis ℝ _),
    smul_eq_mul, smul_eq_mul]
  simp only [real_inner_comm (T _)]
  ring

/-- **An invariant linear map of the Lie algebra vanishes on the brackets**: for any gauge group,
a real linear map `ℓ` of `𝔤` into a real vector space with `ℓ(Ad_w X) = ℓ(X)` for every `w ∈ G`
has `ℓ⁅Z, X⁆ = 0`, the derivative at `0` of the constant `t ↦ ℓ(Ad_{e^{itZ}} X)`
(`LieSpace.hasDerivAt_adHom_expChart`), read through every linear form of the target. -/
theorem LieSpace.map_lie_eq_zero_of_adInvariant {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}
    {W : Type*} [AddCommGroup W] [Module ℝ W] (ℓ : LieSpace hG →ₗ[ℝ] W)
    (hℓ : ∀ (w : G.carrier) (X : LieSpace hG), ℓ (LieSpace.adHom hG w X) = ℓ X)
    (Z X : LieSpace hG) : ℓ ⁅Z, X⁆ = 0 := by
  refine (Module.forall_dual_apply_eq_zero_iff ℝ _).1 fun φ ↦ ?_
  have hd := (LinearMap.toContinuousLinearMap (φ ∘ₗ ℓ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (LieSpace.hasDerivAt_adHom_expChart Z X)
  have hconst : (LinearMap.toContinuousLinearMap (φ ∘ₗ ℓ)) ∘
      (fun t : ℝ ↦ LieSpace.adHom hG (LieSpace.expChart (t • Z)) X) = fun _ ↦ φ (ℓ X) := by
    funext t
    exact congrArg φ (hℓ (LieSpace.expChart (t • Z)) X)
  rw [hconst] at hd
  simpa using hd.unique (hasDerivAt_const (0 : ℝ) (φ (ℓ X)))

/-- **An invariant linear map of the Lie algebra of a simple group vanishes** (Supplement, the
proof of `S-prop:gaussian-total`: "elements `Y_b` of `𝔤` which commute with `𝔤` ... vanish, the
centre of the simple Lie algebra being trivial"): a real linear map `ℓ` of `𝔤` into a real vector
space with `ℓ(Ad_w X) = ℓ(X)` for every `w ∈ G` is `0`.  It vanishes on the brackets
(`LieSpace.map_lie_eq_zero_of_adInvariant`), and `𝔤` is perfect
(`LieAlgebra.IsSimple.derivedSeries_one_eq_top`,
`LinearMap.eq_zero_of_map_lie_of_derivedSeries`). -/
theorem IsSimple.eq_zero_of_adInvariant {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}
    (hsimple : G.IsSimple) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (ℓ : LieSpace hG →ₗ[ℝ] W)
    (hℓ : ∀ (w : G.carrier) (X : LieSpace hG), ℓ (LieSpace.adHom hG w X) = ℓ X) : ℓ = 0 := by
  have := hsimple.lieAlgebra_isSimple hG
  exact LinearMap.eq_zero_of_map_lie_of_derivedSeries
    (LieAlgebra.IsSimple.derivedSeries_one_eq_top ℝ (LieSpace hG)) ℓ
    (LieSpace.map_lie_eq_zero_of_adInvariant ℓ hℓ)

end CoreLean.GaugeGroup
