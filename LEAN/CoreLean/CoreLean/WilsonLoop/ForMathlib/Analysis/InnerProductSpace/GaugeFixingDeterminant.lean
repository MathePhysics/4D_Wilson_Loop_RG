module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Determinant

@[expose] public section

/-!
# The Faddeev–Popov determinant of a gauge fixing

Let `Δ` be a symmetric operator of a finite-dimensional inner product space `E` which vanishes on
the range of a map `D : Y → E`, the *gauge directions*.  A *gauge fixing* is a map
`A : E → V` for which `A D : Y → V` is bijective: the slice `ker A` is transverse to the gauge
directions, and every gauge direction is detected by `A`.  The gauge-fixed form `Δ + Aᵀ A` is then
invertible where `Δ` is on `(ran D)^⊥`, and

`det (Δ + Aᵀ A) · det (Dᵀ D) = det ((A D)ᵀ (A D)) · det (Δ|_{(ran D)^⊥})`

(`LinearMap.IsSymmetric.det_add_adjoint_comp_mul_det`).  In Gaussian terms, with `x = w + D y`,
`w ⊥ ran D`, and the volume factor `det(Dᵀ D)^{1/2}` of this change of variables: the integral of
`e^{-⟨x, (Δ + Aᵀ A) x⟩/2}` is that of `e^{-⟨w, Δ w⟩/2}` over the slice `(ran D)^⊥`, times the
integral of `e^{-|A D y|²/2}` over the gauge parameters, times `det(Dᵀ D)^{1/2}`; the ratio
`det((A D)ᵀ (A D)) / det(Dᵀ D)` is the Faddeev–Popov determinant of the gauge fixing, which is `1`
when `A D` and `D` are isometries.  For `A = Dᵀ` (the Feynman gauge) the identity is
`LinearMap.IsSymmetric.det_add_comp_adjoint`; for `A` reading the coordinates of an axial slice it
is the axial gauge of the Balaban Supplement (`S-prop:current-terms`(b): "the axial slice has the
Faddeev–Popov determinant one").

## Main statements

* `LinearMap.IsSymmetric.det_add_adjoint_comp_mul_det`:
  `det (Δ + Aᵀ A) det (Dᵀ D) = det ((A D)ᵀ (A D)) det (Δ|_{(ran D)^⊥})`.
* `LinearMap.IsSymmetric.det_compress_add_adjoint_comp_mul_det`: the same on a subspace `K`
  containing the gauge directions, with `Δ|_{K ⊖ ran D}`.

## Implementation notes

The proof moves the slice `ker A` to `(ran D)^⊥` by the change of variables `Ψ = 1 + D K`,
`K = (A D)⁻¹ ((A D) Dᵀ - A)`, under which `Δ` is invariant (`Δ D = 0`) and `A Ψ = (A D) Dᵀ`, so
that `Ψᵀ (Δ + Aᵀ A) Ψ = Δ + B Bᵀ` with `B = D (A D)ᵀ`, a Feynman gauge
(`LinearMap.IsSymmetric.det_add_comp_adjoint`); and `det Ψ = det (1 + K D) = det (Dᵀ D)` by
Sylvester's identity (`LinearMap.det_one_add_comp_comm`).

## References

* Supplement `S-prop:current-terms`, step (b) of its proof (`BALABAN_SUPPLEMENT.tex`).
-/

open Function Module Submodule
open scoped InnerProductSpace ComplexConjugate

namespace LinearMap

variable {𝕜 E Y V : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [FiniteDimensional 𝕜 Y]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]

/-- **The Faddeev–Popov determinant of a gauge fixing**: if a symmetric `Δ` vanishes on the range
of `D : Y → E` (the gauge directions) and `A : E → V` is a gauge fixing, `A D` bijective (so that
`D` is injective), then `det (Δ + Aᵀ A) det (Dᵀ D) = det ((A D)ᵀ (A D)) det (Δ|_{(ran D)^⊥})`.  For
`A = Dᵀ` it is `det_add_comp_adjoint` multiplied by `det (Dᵀ D)`. -/
theorem IsSymmetric.det_add_adjoint_comp_mul_det {Δ : E →ₗ[𝕜] E} (hΔ : Δ.IsSymmetric)
    {D : Y →ₗ[𝕜] E} (hΔD : Δ ∘ₗ D = 0) {A : E →ₗ[𝕜] V} (hAD : Bijective (A ∘ₗ D)) :
    LinearMap.det (Δ + A.adjoint ∘ₗ A) * LinearMap.det (D.adjoint ∘ₗ D) =
      LinearMap.det ((A ∘ₗ D).adjoint ∘ₗ (A ∘ₗ D)) * LinearMap.det (Δ.compress (range D)ᗮ) := by
  have hD : Injective D := Injective.of_comp (f := A) hAD.1
  set S := LinearEquiv.ofBijective (A ∘ₗ D) hAD
  have hAS (v : V) : A (D (S.symm v)) = v := S.apply_symm_apply v
  have hSA (y : Y) : S.symm (A (D y)) = y := S.symm_apply_apply y
  have hΔD' (y : Y) : Δ (D y) = 0 := LinearMap.congr_fun hΔD y
  -- the change of variables `Ψ = 1 + D K`, which moves the slice `ker A` to `(ran D)^⊥`
  set K : E →ₗ[𝕜] Y := (S.symm : V →ₗ[𝕜] Y) ∘ₗ ((A ∘ₗ D) ∘ₗ D.adjoint - A)
  set Ψ : E →ₗ[𝕜] E := 1 + D ∘ₗ K
  have hAΨ : A ∘ₗ Ψ = (A ∘ₗ D) ∘ₗ D.adjoint := by
    ext x
    simp [Ψ, K, hAS]
  have hΔΨ : Δ ∘ₗ Ψ = Δ := by
    ext x
    simp [Ψ, hΔD']
  have hΨΔ : Ψ.adjoint ∘ₗ Δ = Δ := by
    rw [← hΔ.adjoint_eq, ← adjoint_comp, hΔΨ]
  -- the gauge fixing becomes the Feynman gauge of `B = D (A D)ᵀ`
  set B := D ∘ₗ (A ∘ₗ D).adjoint
  have hadj := bijective_adjoint_iff.2 hAD
  have hB : Injective B := hD.comp hadj.1
  have hrange : range B = range D := range_comp_of_range_eq_top _ (range_eq_top.2 hadj.2)
  have hΔB : Δ ∘ₗ B = 0 := by rw [← comp_assoc, hΔD, zero_comp]
  have hBa : B.adjoint = (A ∘ₗ D) ∘ₗ D.adjoint := by rw [adjoint_comp, adjoint_adjoint]
  have hcong : Ψ.adjoint ∘ₗ (Δ + A.adjoint ∘ₗ A) ∘ₗ Ψ = Δ + B ∘ₗ B.adjoint := by
    have h : Ψ.adjoint ∘ₗ (A.adjoint ∘ₗ A) ∘ₗ Ψ = (A ∘ₗ Ψ).adjoint ∘ₗ (A ∘ₗ Ψ) := by
      rw [adjoint_comp]
      rfl
    rw [add_comp, comp_add, ← comp_assoc, hΨΔ, hΔΨ, h, hAΨ, ← hBa, adjoint_adjoint]
  -- `det Ψ = det (1 + K D) = det (Dᵀ D)`
  have hKD : K ∘ₗ D = D.adjoint ∘ₗ D - 1 := by
    ext y
    simp [K, hSA]
  have hdetΨ : LinearMap.det Ψ = LinearMap.det (D.adjoint ∘ₗ D) := by
    rw [det_one_add_comp_comm, hKD, add_sub_cancel]
  have hdetΨa : LinearMap.det Ψ.adjoint = LinearMap.det (D.adjoint ∘ₗ D) := by
    rw [det_adjoint, hdetΨ, ← det_adjoint, adjoint_comp, adjoint_adjoint]
  -- `Bᵀ B = (A D) (Dᵀ D (A D)ᵀ (A D)) (A D)⁻¹`
  have hBB : B.adjoint ∘ₗ B = (S : Y →ₗ[𝕜] V) ∘ₗ
      ((D.adjoint ∘ₗ D) ∘ₗ ((A ∘ₗ D).adjoint ∘ₗ (A ∘ₗ D))) ∘ₗ (S.symm : V →ₗ[𝕜] Y) := by
    ext v
    simp [B, adjoint_comp, hAS]
    rfl
  have hDD : LinearMap.det (D.adjoint ∘ₗ D) ≠ 0 :=
    (LinearMap.isUnit_iff_isUnit_det _).1 (isUnit_adjoint_comp_self hD) |>.ne_zero
  have key := congrArg LinearMap.det hcong
  rw [det_comp, det_comp, hdetΨa, hdetΨ, hΔ.det_add_comp_adjoint hB hΔB, hBB, det_conj,
    det_comp, hrange] at key
  exact mul_left_cancel₀ hDD (by linear_combination key)

/-- **The Faddeev–Popov determinant of a gauge fixing on a subspace**: if a symmetric `Δ` vanishes
on the range of `D : Y → E` with values in a subspace `K`, and `A : E → V` is a gauge
fixing, `A D` bijective, then
`det ((Δ + Aᵀ A)|_K) det (Dᵀ D) = det ((A D)ᵀ (A D)) det (Δ|_{K ⊖ ran D})`.  It is
`det_add_adjoint_comp_mul_det` on `K`, for the compressions of `Δ` and `A` and the corestriction of
`D`. -/
theorem IsSymmetric.det_compress_add_adjoint_comp_mul_det {Δ : E →ₗ[𝕜] E} (hΔ : Δ.IsSymmetric)
    {D : Y →ₗ[𝕜] E} (hΔD : Δ ∘ₗ D = 0) {K : Submodule 𝕜 E}
    (hDK : ∀ y, D y ∈ K) {A : E →ₗ[𝕜] V} (hAD : Bijective (A ∘ₗ D)) :
    LinearMap.det ((Δ + A.adjoint ∘ₗ A).compress K) * LinearMap.det (D.adjoint ∘ₗ D) =
      LinearMap.det ((A ∘ₗ D).adjoint ∘ₗ (A ∘ₗ D)) *
        LinearMap.det (Δ.compress (K ⊓ (range D)ᗮ)) := by
  set D' := D.codRestrict K hDK
  have hAD' : (A ∘ₗ K.subtype) ∘ₗ D' = A ∘ₗ D := rfl
  have hsplit : (Δ + A.adjoint ∘ₗ A).compress K =
      Δ.compress K + (A ∘ₗ K.subtype).adjoint ∘ₗ (A ∘ₗ K.subtype) := by
    refine LinearMap.ext fun x ↦ ext_inner_left 𝕜 fun y ↦ ?_
    rw [inner_compress, LinearMap.add_apply, LinearMap.add_apply, inner_add_right,
      inner_add_right, inner_compress, comp_apply, adjoint_inner_right, comp_apply,
      adjoint_inner_right]
    rfl
  have hΔD' : Δ.compress K ∘ₗ D' = 0 := by
    ext y
    simp [D', compress_apply, show Δ (D y) = 0 from LinearMap.congr_fun hΔD y]
  have := (hΔ.compress K).det_add_adjoint_comp_mul_det hΔD' (A := A ∘ₗ K.subtype) (by rwa [hAD'])
  rwa [← hsplit, hAD', adjoint_comp_codRestrict, det_compress_orthogonal_range_codRestrict] at this

end LinearMap
