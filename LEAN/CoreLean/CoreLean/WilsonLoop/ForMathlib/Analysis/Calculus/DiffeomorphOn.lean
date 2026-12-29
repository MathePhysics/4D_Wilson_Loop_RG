module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.PiMap
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.Invertible
public import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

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

* `IsDiffeomorphOn.differentiableAt`: `f` is differentiable on `s` (its derivative is invertible).
* `IsDiffeomorphOn.hasFDerivAt`, `IsDiffeomorphOn.hasFDerivWithinAt`: `f` has the derivative
  `fderiv 𝕜 f x` at every point of `s`.
* `IsDiffeomorphOn.id`, `ContinuousLinearEquiv.isDiffeomorphOn`, `IsDiffeomorphOn.comp`,
  `IsDiffeomorphOn.inter_preimage`, `IsDiffeomorphOn.continuousLinearEquiv_comp_comp`: the
  identity, a continuous linear equivalence, the composition, the restriction to the preimage of
  an open set, and the composition with continuous linear equivalences on both sides.
* `IsDiffeomorphOn.of_norm_fderiv_sub_id_le`: a `C^n` map on an open convex set of a Banach space
  whose derivative is within `c < 1` of the identity is a diffeomorphism onto its image;
  `IsDiffeomorphOn.of_norm_fderiv_sub_id_le_of_subset`: onto any open subset of its image.
* `IsDiffeomorphOn.mapsTo`, `IsDiffeomorphOn.surjOn`, `IsDiffeomorphOn.bijOn`.
* `IsDiffeomorphOn.isOpen_image`, `IsDiffeomorphOn.isOpen_target`: `f` maps open subsets of `s` to
  open sets.
* `IsDiffeomorphOn.contDiffOn_symm`, `IsDiffeomorphOn.symm`: the inverse is a `C^n`
  diffeomorphism of `t` onto `s`.
* `IsDiffeomorphOn.piMap`: a finite family of diffeomorphisms `f i` of `s i` onto `t i` gives the
  diffeomorphism `Pi.map f` of the box `Set.univ.pi s` onto `Set.univ.pi t`.
-/

@[expose] public section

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

/-- **`f` is differentiable on the source**, for any `n`: its derivative is invertible
(`differentiableAt_of_isInvertible_fderiv`). -/
theorem differentiableAt (h : IsDiffeomorphOn 𝕜 n f s t) {x : E} (hx : x ∈ s) :
    DifferentiableAt 𝕜 f x :=
  differentiableAt_of_isInvertible_fderiv (h.isInvertible_fderiv x hx)

/-- `f` has the derivative `fderiv 𝕜 f x` at every point of the source. -/
theorem hasFDerivAt (h : IsDiffeomorphOn 𝕜 n f s t) {x : E} (hx : x ∈ s) :
    HasFDerivAt f (fderiv 𝕜 f x) x :=
  (h.differentiableAt hx).hasFDerivAt

/-- `f` has the derivative `fderiv 𝕜 f x` within the source at each of its points. -/
theorem hasFDerivWithinAt (h : IsDiffeomorphOn 𝕜 n f s t) {x : E} (hx : x ∈ s) :
    HasFDerivWithinAt f (fderiv 𝕜 f x) s x :=
  (h.hasFDerivAt hx).hasFDerivWithinAt

/-- A diffeomorphism of a smaller order. -/
theorem of_le {m : WithTop ℕ∞} (h : IsDiffeomorphOn 𝕜 n f s t) (hm : m ≤ n) :
    IsDiffeomorphOn 𝕜 m f s t :=
  { h with contDiffOn := h.contDiffOn.of_le hm }

/-- **The identity** is a `C^n` diffeomorphism of an open set onto itself. -/
protected theorem id {s : Set E} (hs : IsOpen s) : IsDiffeomorphOn 𝕜 n id s s where
  isOpen := hs
  contDiffOn := contDiffOn_id
  injOn := injOn_id s
  image_eq := image_id s
  isInvertible_fderiv _ _ := by
    rw [fderiv_id]
    exact ⟨ContinuousLinearEquiv.refl 𝕜 E, rfl⟩

/-- **The composition** of a `C^n` diffeomorphism of `s` onto `t` with one of `t` onto `u` is a
`C^n` diffeomorphism of `s` onto `u`. -/
theorem comp {H : Type*} [NormedAddCommGroup H] [NormedSpace 𝕜 H] {g : F → H} {u : Set H}
    (hg : IsDiffeomorphOn 𝕜 n g t u) (hf : IsDiffeomorphOn 𝕜 n f s t) :
    IsDiffeomorphOn 𝕜 n (g ∘ f) s u where
  isOpen := hf.isOpen
  contDiffOn := hg.contDiffOn.comp hf.contDiffOn hf.mapsTo
  injOn := hg.injOn.comp hf.injOn hf.mapsTo
  image_eq := by rw [image_comp, hf.image_eq, hg.image_eq]
  isInvertible_fderiv x hx := by
    rw [fderiv_comp x (hg.differentiableAt (hf.mapsTo hx)) (hf.differentiableAt hx)]
    exact (hg.isInvertible_fderiv _ (hf.mapsTo hx)).comp (hf.isInvertible_fderiv x hx)

/-- **The restriction to the preimage of an open set**: a diffeomorphism of `s` onto `t` is one of
`s ∩ f ⁻¹' u` onto `t ∩ u`, for `u` open. -/
theorem inter_preimage (h : IsDiffeomorphOn 𝕜 n f s t) {u : Set F} (hu : IsOpen u) :
    IsDiffeomorphOn 𝕜 n f (s ∩ f ⁻¹' u) (t ∩ u) where
  isOpen := h.contDiffOn.continuousOn.isOpen_inter_preimage h.isOpen hu
  contDiffOn := h.contDiffOn.mono inter_subset_left
  injOn := h.injOn.mono inter_subset_left
  image_eq := by rw [image_inter_preimage, h.image_eq]
  isInvertible_fderiv x hx := h.isInvertible_fderiv x hx.1

/-- **A continuous linear equivalence is a `C^n` diffeomorphism** of every open set onto its
image. -/
theorem _root_.ContinuousLinearEquiv.isDiffeomorphOn (e : E ≃L[𝕜] F) (hs : IsOpen s) :
    IsDiffeomorphOn 𝕜 n e s (e '' s) where
  isOpen := hs
  contDiffOn := e.contDiff.contDiffOn
  injOn := e.injective.injOn
  image_eq := rfl
  isInvertible_fderiv _ _ := by
    rw [e.fderiv]
    exact ⟨e, rfl⟩

section ContinuousLinearEquiv

variable {E' F' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup F']
  [NormedSpace 𝕜 F']

/-- **Composition on the left with a continuous linear equivalence**: if `f` is a `C^n`
diffeomorphism of `s` onto `t`, then `e ∘ f` is one of `s` onto `e '' t`.  Unlike `comp`, this
asks nothing of `t`. -/
theorem continuousLinearEquiv_comp (h : IsDiffeomorphOn 𝕜 n f s t) (e : F ≃L[𝕜] F') :
    IsDiffeomorphOn 𝕜 n (e ∘ f) s (e '' t) where
  isOpen := h.isOpen
  contDiffOn := e.contDiff.comp_contDiffOn h.contDiffOn
  injOn := e.injective.comp_injOn h.injOn
  image_eq := by rw [image_comp, h.image_eq]
  isInvertible_fderiv x hx := by
    rw [e.comp_fderiv]
    obtain ⟨u, hu⟩ := h.isInvertible_fderiv x hx
    exact ⟨u.trans e, by rw [← hu]; rfl⟩

/-- **Composition with continuous linear equivalences**: if `f` is a `C^n` diffeomorphism of `s`
onto `t`, then `e' ∘ f ∘ e` is one of `e ⁻¹' s` onto `e' '' t`, for continuous linear equivalences
`e` and `e'`.  With `e' = e⁻¹` this reads `f` in other coordinates, for instance in another norm. -/
theorem continuousLinearEquiv_comp_comp (h : IsDiffeomorphOn 𝕜 n f s t) (e : E' ≃L[𝕜] E)
    (e' : F ≃L[𝕜] F') : IsDiffeomorphOn 𝕜 n (e' ∘ f ∘ e) (e ⁻¹' s) (e' '' t) := by
  have he := e.isDiffeomorphOn (n := n) (h.isOpen.preimage e.continuous)
  rw [image_preimage_eq s e.surjective] at he
  exact (h.comp he).continuousLinearEquiv_comp e'

end ContinuousLinearEquiv

/-! ### The inverse function theorem -/

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]

/-- For `n ≠ 0`, `f` has the strict derivative `fderiv 𝕜 f x` at every point of the source. -/
theorem hasStrictFDerivAt (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) {x : E} (hx : x ∈ s) :
    HasStrictFDerivAt f (fderiv 𝕜 f x) x :=
  (h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hx)).hasStrictFDerivAt (h.hasFDerivAt hx) hn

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
    (he ▸ h.hasFDerivAt ((h.toOpenPartialHomeomorph hn).map_target hy))

/-- For `n ≠ 0`, the inverse is `C^n` on the target. -/
theorem contDiffOn_symm (h : IsDiffeomorphOn 𝕜 n f s t) (hn : n ≠ 0) :
    ContDiffOn 𝕜 n (h.toOpenPartialHomeomorph hn).symm t := by
  intro y hy
  have hx : (h.toOpenPartialHomeomorph hn).symm y ∈ s :=
    (h.toOpenPartialHomeomorph hn).map_target hy
  obtain ⟨e, he⟩ := h.isInvertible_fderiv _ hx
  exact ((h.toOpenPartialHomeomorph hn).contDiffAt_symm hy (he ▸ h.hasFDerivAt hx)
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

section NearIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : E → E}
  {s t : Set E}

/-- **A map near the identity is a diffeomorphism**: if `f` is `C^n` on an open convex set `s` of a
Banach space, with `‖Df(x) - 1‖ ≤ c < 1` there, then `f` is a `C^n` diffeomorphism of `s` onto
`f '' s`: it approximates the identity (`Convex.approximatesLinearOn_of_norm_fderiv_sub_le`),
hence is injective (`ApproximatesLinearOn.injOn_id`), and its derivative is invertible
(`ContinuousLinearMap.isInvertible_id_sub_of_norm_lt_one`), so that `f` is differentiable on `s`
for every `n`, `n = 0` included. -/
theorem of_norm_fderiv_sub_id_le {n : WithTop ℕ∞} {c : ℝ} (hs : IsOpen s) (hsc : Convex ℝ s)
    (hf : ContDiffOn ℝ n f s) (hc : c < 1) (hder : ∀ x ∈ s, ‖fderiv ℝ f x - .id ℝ E‖ ≤ c) :
    IsDiffeomorphOn ℝ n f s (f '' s) := by
  have hinv : ∀ x ∈ s, (fderiv ℝ f x).IsInvertible := fun x hx ↦ by
    simpa using ContinuousLinearMap.isInvertible_id_sub_of_norm_lt_one
      ((norm_sub_rev _ _).trans_lt ((hder x hx).trans_lt hc))
  have happrox : ApproximatesLinearOn f (.id ℝ E) s c.toNNReal :=
    hsc.approximatesLinearOn_of_norm_fderiv_sub_le
      (fun x hx ↦ differentiableAt_of_isInvertible_fderiv (hinv x hx)) fun x hx ↦
      (hder x hx).trans (Real.le_coe_toNNReal c)
  exact ⟨hs, hf, happrox.injOn_id (by rwa [Real.toNNReal_lt_one]), rfl, hinv⟩

/-- **A map near the identity is a diffeomorphism onto every open subset of its image**: under the
hypotheses of `of_norm_fderiv_sub_id_le`, `f` is a `C^n` diffeomorphism of `s ∩ f ⁻¹' t` onto any
open set `t ⊆ f '' s`. -/
theorem of_norm_fderiv_sub_id_le_of_subset {n : WithTop ℕ∞} {c : ℝ} (hs : IsOpen s)
    (hsc : Convex ℝ s) (hf : ContDiffOn ℝ n f s) (hc : c < 1)
    (hder : ∀ x ∈ s, ‖fderiv ℝ f x - .id ℝ E‖ ≤ c) (ht : IsOpen t) (hts : t ⊆ f '' s) :
    IsDiffeomorphOn ℝ n f (s ∩ f ⁻¹' t) t := by
  simpa [inter_eq_right.2 hts] using
    (of_norm_fderiv_sub_id_le hs hsc hf hc hder).inter_preimage ht

end NearIdentity

section Pi

variable {ι : Type*} [Fintype ι] {E F : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace 𝕜 (E i)] [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace 𝕜 (F i)]
  {f : ∀ i, E i → F i} {s : ∀ i, Set (E i)} {t : ∀ i, Set (F i)}

/-- **A box of diffeomorphisms**: if every `f i` is a `C^n` diffeomorphism of `s i` onto `t i`, for
finitely many `i`, then the coordinatewise map `Pi.map f` is a `C^n` diffeomorphism of
the box `Set.univ.pi s` onto `Set.univ.pi t`; its derivative is the block diagonal map of the
derivatives (`fderiv_piMap`). -/
theorem piMap (h : ∀ i, IsDiffeomorphOn 𝕜 n (f i) (s i) (t i)) :
    IsDiffeomorphOn 𝕜 n (Pi.map f) (univ.pi s) (univ.pi t) where
  isOpen := isOpen_set_pi finite_univ fun i _ ↦ (h i).isOpen
  contDiffOn := contDiffOn_pi.2 fun i ↦ (h i).contDiffOn.comp (contDiff_apply 𝕜 E i).contDiffOn
    fun _ hx ↦ hx i (mem_univ i)
  injOn x hx y hy hxy := funext fun i ↦
    (h i).injOn (hx i (mem_univ i)) (hy i (mem_univ i)) (congr_fun hxy i)
  image_eq := by
    rw [piMap_image_univ_pi]
    exact pi_congr rfl fun i _ ↦ (h i).image_eq
  isInvertible_fderiv x hx := by
    choose e he using fun i ↦ (h i).isInvertible_fderiv (x i) (hx i (mem_univ i))
    refine ⟨ContinuousLinearEquiv.piCongrRight e, ?_⟩
    rw [fderiv_piMap fun i ↦ (h i).differentiableAt (hx i (mem_univ i))]
    ext y i
    simp [← he]

end Pi

end IsDiffeomorphOn
