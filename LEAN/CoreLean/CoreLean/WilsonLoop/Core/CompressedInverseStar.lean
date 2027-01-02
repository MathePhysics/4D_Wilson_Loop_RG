module

public import CoreLean.PairConcrete
public import Mathlib.Algebra.Star.Module

/-!
# The compressed inverses and the transposes under a conjugation

The operators of Core `def:operators` and `def:landau-operators` at a configuration `U` and at its
conjugate `Ū = (U^*)⁻¹` are related by `T̄ A^* = (T A)^*` (Core `lem:real-walk-families`).  This
file proves that the operations from which they are built keep this relation: the compressed inverse
`cinv Π T`, the operators `P`, `R`, `H`, `G̃` formed with it, the transpose with respect to two real
pairings, and the symmetric operator of a bilinear form.

## Main statements

* `CompressedInverse.cinv_star_of`, `Mop_star_of`, `Xop_star_of`, `Rop_star_of`, `Hop_star_of`,
  `Gtop_star_of`.
* `ConcretePairing.transpose_star_of`, `PairConcrete.symOp_star_of`.

## Implementation notes

The relation is a hypothesis `∀ x, T' (star x) = star (T x)` on two complex linear maps.  The star
is conjugate linear only, so that the conjugation of `Core/CompressedInverseConj.lean` by complex
linear equivalences does not apply.  The conjugation by a semilinear equivalence is an isomorphism
of the rings of endomorphisms (`LinearEquiv.conjRingEquiv`), which preserves `Ring.inverse`.  So no
invertibility is assumed.  `ConcretePairing.transpose_star` is the case `T' = T` of
`transpose_star_of`.

## References

* Core `def:operators`, `def:dirichlet-domain`, `def:landau-operators`, `lem:real-walk-families`.
-/

@[expose] public section

open LinearMap (BilinForm)

noncomputable section

namespace CoreLean

namespace CompressedInverse

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [StarAddMonoid V] [StarModule ℂ V]
  [AddCommGroup W] [Module ℂ W] [StarAddMonoid W] [StarModule ℂ W]

omit [Module ℂ W] [StarModule ℂ W] in
/-- A linear map related to `T` by the star is the conjugate of `T`. -/
private theorem eq_conjRingEquiv {T T' : Module.End ℂ V} (h : ∀ x, T' (star x) = star (T x)) :
    T' = (starLinearEquiv ℂ : V ≃ₗ⋆[ℂ] V).conjRingEquiv T :=
  LinearMap.ext fun x ↦ by simpa using h (star x)

/-- **The compressed inverse commutes with the star**, also where the compression is not
invertible. -/
theorem cinv_star_of {P T T' : Module.End ℂ V} (hP : ∀ x, P (star x) = star (P x))
    (hT : ∀ x, T' (star x) = star (T x)) (x : V) : cinv P T' (star x) = star (cinv P T x) := by
  obtain ⟨e, he⟩ : ∃ e, e = (starLinearEquiv ℂ : V ≃ₗ⋆[ℂ] V).conjRingEquiv := ⟨_, rfl⟩
  have hP' : P = e P := he ▸ eq_conjRingEquiv hP
  have hT' : T' = e T := he ▸ eq_conjRingEquiv hT
  have h : cinv P T' = e (cinv P T) := by
    conv_lhs => rw [hP', hT']
    simp only [cinv, ckern, map_mul, map_add, map_sub, map_one, map_ringInverse]
  rw [h, he]
  simp

variable {PB : Module.End ℂ W} {P₀ G G' : Module.End ℂ V} {Q Q' : V →ₗ[ℂ] W} {Qs Qs' : W →ₗ[ℂ] V}

omit [StarModule ℂ V] [StarModule ℂ W] in
/-- `QG²Q^*` commutes with the star. -/
theorem Mop_star_of (hG : ∀ x, G' (star x) = star (G x)) (hQ : ∀ x, Q' (star x) = star (Q x))
    (hQs : ∀ y, Qs' (star y) = star (Qs y)) (y : W) :
    Mop G' Q' Qs' (star y) = star (Mop G Q Qs y) := by
  simp only [Mop, LinearMap.comp_apply, hQs, hG, hQ]

omit [StarModule ℂ V] in
/-- **`P = GQ^*(QG²Q^*)⁻¹QG` commutes with the star.** -/
theorem Xop_star_of (hPB : ∀ y, PB (star y) = star (PB y)) (hG : ∀ x, G' (star x) = star (G x))
    (hQ : ∀ x, Q' (star x) = star (Q x)) (hQs : ∀ y, Qs' (star y) = star (Qs y)) (x : V) :
    Xop PB G' Q' Qs' (star x) = star (Xop PB G Q Qs x) := by
  simp only [Xop_apply, hG, hQ, cinv_star_of hPB (Mop_star_of hG hQ hQs), hQs]

omit [StarModule ℂ V] in
/-- **`R = Π₀ - P` commutes with the star.** -/
theorem Rop_star_of (hP₀ : ∀ x, P₀ (star x) = star (P₀ x))
    (hPB : ∀ y, PB (star y) = star (PB y)) (hG : ∀ x, G' (star x) = star (G x))
    (hQ : ∀ x, Q' (star x) = star (Q x)) (hQs : ∀ y, Qs' (star y) = star (Qs y)) (x : V) :
    Rop P₀ PB G' Q' Qs' (star x) = star (Rop P₀ PB G Q Qs x) := by
  simp only [Rop, LinearMap.sub_apply, hP₀, Xop_star_of hPB hG hQ hQs, star_sub]

omit [StarModule ℂ V] in
/-- **`H = GQ^*(QGQ^*)⁻¹` commutes with the star.** -/
theorem Hop_star_of (hPB : ∀ y, PB (star y) = star (PB y)) (hG : ∀ x, G' (star x) = star (G x))
    (hQ : ∀ x, Q' (star x) = star (Q x)) (hQs : ∀ y, Qs' (star y) = star (Qs y)) (y : W) :
    Hop PB G' Q' Qs' (star y) = star (Hop PB G Q Qs y) := by
  have h (y : W) : (Q' ∘ₗ G' ∘ₗ Qs') (star y) = star ((Q ∘ₗ G ∘ₗ Qs) y) := by
    simp only [LinearMap.comp_apply, hQs, hG, hQ]
  simp only [Hop, LinearMap.comp_apply, cinv_star_of hPB h, hQs, hG]

omit [StarModule ℂ V] in
/-- **`G̃ = G - GQ^*(QGQ^*)⁻¹QG` commutes with the star.** -/
theorem Gtop_star_of (hPB : ∀ y, PB (star y) = star (PB y)) (hG : ∀ x, G' (star x) = star (G x))
    (hQ : ∀ x, Q' (star x) = star (Q x)) (hQs : ∀ y, Qs' (star y) = star (Qs y)) (x : V) :
    Gtop PB G' Q' Qs' (star x) = star (Gtop PB G Q Qs x) := by
  simp only [Gtop, LinearMap.sub_apply, LinearMap.comp_apply, hG, hQ, Hop_star_of hPB hG hQ hQs,
    star_sub]

end CompressedInverse

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E] [InvolutiveStar E]
  {BE : BilinForm ℂ E}

/-- **The transposes of two maps related by the star are related by the star**, for forms which are
real (`B(x^*, y^*) = \overline{B(x, y)}`). -/
theorem ConcretePairing.transpose_star_of [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    [InvolutiveStar F] {BF : BilinForm ℂ F} (hE : BE.Nondegenerate)
    (hBE : ∀ x y, BE (star x) (star y) = star (BE x y))
    (hBF : ∀ x y, BF (star x) (star y) = star (BF x y)) {T T' : E →ₗ[ℂ] F}
    (hT : ∀ x, T' (star x) = star (T x)) (μ : F) :
    transpose BE BF hE T' (star μ) = star (transpose BE BF hE T μ) := by
  rw [← sub_eq_zero]
  refine hE.1 _ fun y ↦ ?_
  rw [map_sub, LinearMap.sub_apply, transpose_spec, ← star_star y, hBE, transpose_spec, hT, ← hBF,
    sub_self]

/-- **The symmetric operators of two bilinear forms related by the star are related by the
star**. -/
theorem PairConcrete.symOp_star_of (hE : BE.Nondegenerate)
    (hBE : ∀ x y, BE (star x) (star y) = star (BE x y)) {β β' : BilinForm ℂ E}
    (hβ : ∀ x y, β' (star x) (star y) = star (β x y)) (x : E) :
    symOp BE hE β' (star x) = star (symOp BE hE β x) := by
  rw [← sub_eq_zero]
  refine hE.1 _ fun y ↦ ?_
  rw [map_sub, LinearMap.sub_apply, symOp_spec, ← star_star y, hBE, symOp_spec, hβ, hβ, star_mul',
    star_add, star_inv₀, star_ofNat, sub_self]

end CoreLean

end
