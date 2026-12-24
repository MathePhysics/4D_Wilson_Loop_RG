module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

@[expose] public section

/-!
# Diffeomorphisms between open sets of normed spaces

`IsDiffeomorphOn 𝕜 n f s t` says that `f` is a `C^n` diffeomorphism of the open set `s` onto `t`:
`f` is `C^n` on `s`, injective there, maps `s` onto `t`, and its derivative is invertible at every
point of `s`.  Over `ℝ` or `ℂ`, for `n ≠ 0` and a complete source space, the inverse function
theorem makes `t` open (`IsDiffeomorphOn.isOpen_target`), `f` an open partial homeomorphism of `s`
onto `t` (`IsDiffeomorphOn.toOpenPartialHomeomorph`), and its inverse a `C^n` diffeomorphism of `t`
onto `s` (`IsDiffeomorphOn.symm`).

This is the elementary notion on open sets of a normed space, in the form in which the change of
variables `MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul` (or
`MeasureTheory.integral_target_eq_integral_abs_det_fderiv_smul` for an open partial
homeomorphism) uses it (`IsDiffeomorphOn.integral_image`,
`ForMathlib/MeasureTheory/Function/Jacobian.lean`).  It is not Mathlib's `PartialDiffeomorph 𝓘 𝓘`,
which is data (a partial equivalence with its inverse) rather than a property of a map, nor
`IsLocalDiffeomorphOn`, which does not ask for injectivity on `s` nor name the image.
A Mathlib candidate.

## Main definitions

* `IsDiffeomorphOn 𝕜 n f s t`: `f` is a `C^n` diffeomorphism of the open set `s` onto `t`.
* `IsDiffeomorphOn.toOpenPartialHomeomorph`: `f` as an open partial homeomorphism of `s` onto `t`.

## Main statements

* `IsDiffeomorphOn.hasFDerivAt`, `IsDiffeomorphOn.hasFDerivWithinAt`: for `n ≠ 0`, `f` has the
  derivative `fderiv 𝕜 f x` at every point of `s`.
* `IsDiffeomorphOn.mapsTo`, `IsDiffeomorphOn.surjOn`, `IsDiffeomorphOn.bijOn`.
* `IsDiffeomorphOn.isOpen_image`, `IsDiffeomorphOn.isOpen_target`: `f` maps open subsets of `s` to
  open sets.
* `IsDiffeomorphOn.contDiffOn_symm`, `IsDiffeomorphOn.symm`: the inverse is a `C^n`
  diffeomorphism of `t` onto `s`.
-/

open Set Filter Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **`f` is a `C^n` diffeomorphism of the open set `s` onto `t`**: `f` is `C^n` on `s`, injective
on `s`, `f '' s = t`, and the derivative of `f` is invertible at every point of `s`.  Over `ℝ` or
`ℂ`, for `n ≠ 0` and `E` complete, `t` is then open and the inverse is `C^n`
(`IsDiffeomorphOn.isOpen_target`, `IsDiffeomorphOn.symm`). -/
structure IsDiffeomorphOn (𝕜 : Type*) [NontriviallyNormedField 𝕜] {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    (n : WithTop ℕ∞) (f : E → F) (s : Set E) (t : Set F) : Prop where
  /-- The source is open. -/
  isOpen : IsOpen s
  /-- `f` is `C^n` on the source. -/
  contDiffOn : ContDiffOn 𝕜 n f s
  /-- `f` is injective on the source. -/
  injOn : InjOn f s
  /-- `f` maps the source onto the target. -/
  image_eq : f '' s = t
  /-- The derivative of `f` is invertible at every point of the source. -/
  isInvertible_fderiv : ∀ x ∈ s, (fderiv 𝕜 f x).IsInvertible

namespace IsDiffeomorphOn

variable {n : WithTop ℕ∞} {f : E → F} {s : Set E} {t : Set F}

theorem mapsTo (h : IsDiffeomorphOn 𝕜 n f s t) : MapsTo f s t := by
  rw [← h.image_eq]
  exact mapsTo_image f s

theorem surjOn (h : IsDiffeomorphOn 𝕜 n f s t) : SurjOn f s t := by
  rw [← h.image_eq]
  exact surjOn_image f s

theorem bijOn (h : IsDiffeomorphOn 𝕜 n f s t) : BijOn f s t :=
  ⟨h.mapsTo, h.injOn, h.surjOn⟩

/-- For `n ≠ 0`, `f` has the derivative `fderiv 𝕜 f x` at every point of the source. -/
theorem hasFDerivAt (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) {x : E} (hx : x ∈ s) :
    HasFDerivAt f (fderiv 𝕜 f x) x :=
  ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).differentiableAt hn).hasFDerivAt

/-- For `n ≠ 0`, `f` has the derivative `fderiv 𝕜 f x` within the source at each of its points. -/
theorem hasFDerivWithinAt (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt f (fderiv 𝕜 f x) s x :=
  (h.hasFDerivAt hn hx).hasFDerivWithinAt

/-- A diffeomorphism of a smaller order. -/
theorem of_le {m : WithTop ℕ∞} (h : IsDiffeomorphOn 𝕜 n f s t) (hm : m ≤ n) :
    IsDiffeomorphOn 𝕜 m f s t :=
  { h with contDiffOn := h.contDiffOn.of_le hm }

/-! ### The inverse function theorem -/

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- For `n ≠ 0`, `f` has the strict derivative `fderiv 𝕜 f x` at every point of the source. -/
theorem hasStrictFDerivAt (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) {x : E} (hx : x ∈ s) :
    HasStrictFDerivAt f (fderiv 𝕜 f x) x :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).hasStrictFDerivAt (h.hasFDerivAt hn hx) hn

variable [CompleteSpace E]

/-- For `n ≠ 0`, `f` maps the neighbourhoods of a point of the source onto those of its image. -/
theorem map_nhds_eq (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) {x : E} (hx : x ∈ s) :
    map f (𝓝 x) = 𝓝 (f x) := by
  obtain ⟨e, he⟩ := h.isInvertible_fderiv x hx
  have hf := h.hasStrictFDerivAt hn hx
  rw [← he] at hf
  exact hf.map_nhds_eq_of_equiv

/-- For `n ≠ 0`, `f` maps the open subsets of the source to open sets. -/
theorem isOpen_image (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) {u : Set E} (hu : IsOpen u)
    (hus : u ⊆ s) : IsOpen (f '' u) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [← h.map_nhds_eq hn (hus hx)]
  exact image_mem_map (hu.mem_nhds hx)

/-- For `n ≠ 0`, the target is open. -/
theorem isOpen_target (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) : IsOpen t :=
  h.image_eq ▸ h.isOpen_image hn h.isOpen subset_rfl

/-- **`f` as an open partial homeomorphism of `s` onto `t`**, for `n ≠ 0`; its inverse is
`Function.invFunOn f s`. -/
noncomputable def toOpenPartialHomeomorph (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) :
    OpenPartialHomeomorph E F :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (h.bijOn.toPartialEquiv f s t)
    h.contDiffOn.continuousOn
    (fun _ hU ↦ by
      obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
      rw [image_domRestrict]
      exact h.isOpen_image hn (hV.inter h.isOpen) inter_subset_right)
    h.isOpen

@[simp]
theorem coe_toOpenPartialHomeomorph (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) :
    ⇑(h.toOpenPartialHomeomorph hn) = f :=
  rfl

@[simp]
theorem toOpenPartialHomeomorph_source (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) :
    (h.toOpenPartialHomeomorph hn).source = s :=
  rfl

@[simp]
theorem toOpenPartialHomeomorph_target (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) :
    (h.toOpenPartialHomeomorph hn).target = t :=
  rfl

/-- For `n ≠ 0`, the inverse has the inverse derivative at every point of the target. -/
theorem hasFDerivAt_symm (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) {y : F} (hy : y ∈ t)
    {e : E ≃L[𝕜] F} (he : (e : E →L[𝕜] F) = fderiv 𝕜 f ((h.toOpenPartialHomeomorph hn).symm y)) :
    HasFDerivAt (h.toOpenPartialHomeomorph hn).symm (e.symm : F →L[𝕜] E) y :=
  (h.toOpenPartialHomeomorph hn).hasFDerivAt_symm hy
    (he ▸ h.hasFDerivAt hn ((h.toOpenPartialHomeomorph hn).map_target hy))

/-- For `n ≠ 0`, the inverse is `C^n` on the target. -/
theorem contDiffOn_symm (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) :
    ContDiffOn 𝕜 n (h.toOpenPartialHomeomorph hn).symm t := by
  intro y hy
  have hx : (h.toOpenPartialHomeomorph hn).symm y ∈ s :=
    (h.toOpenPartialHomeomorph hn).map_target hy
  obtain ⟨e, he⟩ := h.isInvertible_fderiv _ hx
  exact ((h.toOpenPartialHomeomorph hn).contDiffAt_symm hy (he ▸ h.hasFDerivAt hn hx)
    (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx))).contDiffWithinAt

/-- **The inverse of a `C^n` diffeomorphism of `s` onto `t` is a `C^n` diffeomorphism of `t` onto
`s`**, for `n ≠ 0` (the inverse function theorem). -/
theorem symm (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) :
    IsDiffeomorphOn 𝕜 n (h.toOpenPartialHomeomorph hn).symm t s where
  isOpen := h.isOpen_target hn
  contDiffOn := h.contDiffOn_symm hn
  injOn := (h.toOpenPartialHomeomorph hn).symm.injOn
  image_eq := (h.toOpenPartialHomeomorph hn).symm_image_target_eq_source
  isInvertible_fderiv y hy := by
    obtain ⟨e, he⟩ := h.isInvertible_fderiv _ ((h.toOpenPartialHomeomorph hn).map_target hy)
    exact ⟨e.symm, ((h.hasFDerivAt_symm hn hy he).fderiv).symm⟩

end RCLike

end IsDiffeomorphOn
