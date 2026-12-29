module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Constructions
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Units
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.NormDet
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ProjCompress
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PseudoInverse
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Analytic families of linear maps in finite dimension

A family `f : E → V →ₗ[𝕜] W` of linear maps on a finite-dimensional space `V` is analytic at `t₀`,
as a family of continuous linear maps (`LinearMap.toContinuousLinearMap`), exactly when every
`t ↦ f t v` is (`analyticAt_toContinuousLinearMap_iff`).  We state analyticity of such families in
this pointwise form, the form of `AnalyticAt.linearMap_det`, and show that it is preserved by the
operations of linear algebra: composites (`AnalyticAt.linearMap_comp`), inverses where the value
at `t₀` is invertible (`AnalyticAt.linearMap_ringInverse`), and, over `ℝ`, adjoints
(`AnalyticAt.linearMap_adjoint`), the orthogonal projections onto the ranges where the value at
`t₀` is injective (`AnalyticAt.starProjection_range`), and the compressions by the projections onto
the orthogonal complements of the ranges (`AnalyticAt.projCompress_orthogonal_range`), and the
orthogonal projections onto the kernels where the value at `t₀` is onto
(`AnalyticAt.starProjection_ker`).  Over `ℝ` a
family of symmetric operators is analytic as soon as its quadratic forms are
(`analyticAt_iff_inner_of_isSymmetric`), the form in which the forms of the levels
are known to be analytic.  These are the operations by which the operators of the levels of the
renormalisation group, and their determinants, are formed from the configuration.

## Main statements

* `analyticAt_toContinuousLinearMap_iff`: analyticity as continuous linear maps is analyticity of
  the values.
* `AnalyticAt.linearMap_comp`, `AnalyticAt.linearMap_ringInverse`, `AnalyticAt.linearMap_adjoint`:
  composites, inverses and adjoints of analytic families are analytic.
* `ContDiffAt.linearMap_ringInverse` gives the corresponding smoothness of the inverse.
* `AnalyticAt.eventually_isUnit_linearMap`: an analytic family invertible at `t₀` is invertible
  near `t₀`.
* `analyticAt_iff_forall_inner`, `analyticAt_toContinuousLinearMap_iff_inner`: in a
  finite-dimensional inner product space, analyticity is analyticity of the coordinates, and for
  families of linear maps of the matrix elements.
* `analyticAt_iff_inner_of_isSymmetric`: a family of symmetric operators is analytic exactly when
  its quadratic forms are.
* `LinearMap.starProjection_range_of_injective`: the orthogonal projection onto the range of an
  injective map `f` is `f (f^* f)⁻¹ f^*`.
* `AnalyticAt.starProjection_range`, `AnalyticAt.projCompress_orthogonal_range`: the projections
  onto the ranges of an analytic family, injective at `t₀`, and the compressions `(1 - Π) A (1 - Π)`
  by them, are analytic.
* `AnalyticAt.starProjection_ker`: the projections onto the kernels of an analytic family, onto at
  `t₀`, are analytic.

## Implementation notes

A Mathlib candidate, next to `Mathlib/Analysis/Analytic/Constructions.lean`.  Upstream proves the
complex case of `analyticAt_toContinuousLinearMap_iff` and of the inverse as
`CoreLean.SFAnalytic.eclm_analyticAt` and inside `CoreLean.SFAnalytic.cinv_analyticAt`; these
statements generalise them to any complete field.
-/

@[expose] public section

open LinearMap
open scoped InnerProductSpace Ring

variable {𝕜 E V W U : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
  [NormedAddCommGroup U] [NormedSpace 𝕜 U] {t₀ : E}

/-- **A family of linear maps on a finite-dimensional space is analytic as a family of continuous
linear maps exactly when its values are analytic**: `f t = Σ_i (b_i^* ⊗ f t b_i)` in a basis
`b`. -/
theorem analyticAt_toContinuousLinearMap_iff [FiniteDimensional 𝕜 V] {f : E → V →ₗ[𝕜] W} :
    AnalyticAt 𝕜 (fun t ↦ LinearMap.toContinuousLinearMap (f t)) t₀ ↔
      ∀ v, AnalyticAt 𝕜 (fun t ↦ f t v) t₀ := by
  refine ⟨fun h v ↦ h.clm_apply analyticAt_const, fun h ↦ ?_⟩
  set b := Module.finBasis 𝕜 V
  have e : ∀ t, LinearMap.toContinuousLinearMap (f t) = ∑ i, ContinuousLinearMap.smulRightL 𝕜 V W
      (LinearMap.toContinuousLinearMap (b.coord i)) (f t (b i)) := fun t ↦ by
    ext w
    rw [FunLike.coe_sum, Finset.sum_apply, LinearMap.coe_toContinuousLinearMap']
    conv_lhs => rw [← b.sum_repr w]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul]
    rfl
  simp only [e]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ ((ContinuousLinearMap.smulRightL 𝕜 V W
    (LinearMap.toContinuousLinearMap (b.coord i))).analyticAt _).comp (h (b i))

/-- **The composite of analytic families of linear maps is analytic.** -/
theorem AnalyticAt.linearMap_comp [FiniteDimensional 𝕜 W] {f : E → W →ₗ[𝕜] U}
    {g : E → V →ₗ[𝕜] W} (hf : ∀ w, AnalyticAt 𝕜 (fun t ↦ f t w) t₀)
    (hg : ∀ v, AnalyticAt 𝕜 (fun t ↦ g t v) t₀) (v : V) :
    AnalyticAt 𝕜 (fun t ↦ (f t ∘ₗ g t) v) t₀ :=
  (analyticAt_toContinuousLinearMap_iff.2 hf).clm_apply (hg v)

/-- **The inverse of an analytic family of linear maps is analytic where the family is
invertible**: `Ring.inverse` is analytic at the units of the complete normed algebra of the
continuous linear maps (`AnalyticAt.ringInverse`). -/
theorem AnalyticAt.linearMap_ringInverse [FiniteDimensional 𝕜 V] {f : E → Module.End 𝕜 V}
    (hf : ∀ v, AnalyticAt 𝕜 (fun t ↦ f t v) t₀) (hu : IsUnit (f t₀)) (v : V) :
    AnalyticAt 𝕜 (fun t ↦ (f t)⁻¹ʳ v) t₀ := by
  have := FiniteDimensional.completeSpace 𝕜 V
  have h : AnalyticAt 𝕜 (fun t ↦ (LinearMap.toContinuousLinearMap (f t))⁻¹ʳ) t₀ :=
    (analyticAt_toContinuousLinearMap_iff.2 hf).ringInverse
      (hu.map (Module.End.toContinuousLinearMap V))
  simp only [← LinearMap.toContinuousLinearMap_ringInverse] at h
  exact h.clm_apply analyticAt_const

/-- The inverse of a smooth family of endomorphisms is smooth wherever the family is
invertible. This is the `ContDiffAt` counterpart of `AnalyticAt.linearMap_ringInverse`,
with the family viewed as continuous linear maps. -/
theorem ContDiffAt.linearMap_ringInverse [FiniteDimensional 𝕜 V] {n : WithTop ℕ∞}
    {T : E → Module.End 𝕜 V}
    (hT : ContDiffAt 𝕜 n (fun t ↦ LinearMap.toContinuousLinearMap (T t)) t₀)
    (hu : IsUnit (T t₀)) :
    ContDiffAt 𝕜 n (fun t ↦ LinearMap.toContinuousLinearMap ((T t)⁻¹ʳ)) t₀ := by
  have := FiniteDimensional.completeSpace 𝕜 V
  have h := hu.map (Module.End.toContinuousLinearMap V)
  simp only [LinearMap.toContinuousLinearMap_ringInverse]
  exact (contDiffAt_ringInverse 𝕜 h.unit).comp t₀ hT

/-- **An analytic family of operators invertible at a point is invertible near it**: the family is
continuous as a family of continuous linear maps (`analyticAt_toContinuousLinearMap_iff`), and the
units of the complete normed algebra of the operators of a finite-dimensional space are open. -/
theorem AnalyticAt.eventually_isUnit_linearMap [FiniteDimensional 𝕜 V] {f : E → Module.End 𝕜 V}
    (hf : ∀ v, AnalyticAt 𝕜 (fun t ↦ f t v) t₀) (hu : IsUnit (f t₀)) :
    ∀ᶠ t in nhds t₀, IsUnit (f t) := by
  have := FiniteDimensional.completeSpace 𝕜 V
  let e := Module.End.toContinuousLinearMap (𝕜 := 𝕜) V
  filter_upwards [(analyticAt_toContinuousLinearMap_iff.2 hf).continuousAt.eventually
    (Units.isOpen.mem_nhds (hu.map e))] with t ht
  exact (isUnit_map_iff e _).1 ht

section Inner

variable {𝕜 E V W : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  [FiniteDimensional 𝕜 W] {t₀ : E}

/-- **A family of vectors of a finite-dimensional inner product space is analytic exactly when its
coordinates are**: `g t = Σ_i ⟪b_i, g t⟫ b_i` in an orthonormal basis `b`.  Compare
`AnalyticAt.of_inner_of_eventually_mem`, for families with values near `t₀` in a
finite-dimensional subspace of any inner product space, and `analyticAt_inner_apply_of_basis`,
for the matrix elements of a family of operators in a basis. -/
theorem analyticAt_iff_forall_inner {g : E → W} :
    AnalyticAt 𝕜 g t₀ ↔ ∀ w, AnalyticAt 𝕜 (fun t ↦ ⟪w, g t⟫_𝕜) t₀ := by
  refine ⟨fun h w ↦ ((innerSL 𝕜 w).analyticAt _).comp h, fun h ↦ ?_⟩
  set b := stdOrthonormalBasis 𝕜 W
  rw [show g = fun t ↦ ∑ i, ⟪b i, g t⟫_𝕜 • b i from funext fun t ↦ (b.sum_repr' (g t)).symm]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ (h (b i)).smul analyticAt_const

/-- **A family of linear maps into a finite-dimensional inner product space is analytic exactly
when its matrix elements are** (`analyticAt_toContinuousLinearMap_iff`,
`analyticAt_iff_forall_inner`). -/
theorem analyticAt_toContinuousLinearMap_iff_inner [FiniteDimensional 𝕜 V] {f : E → V →ₗ[𝕜] W} :
    AnalyticAt 𝕜 (fun t ↦ LinearMap.toContinuousLinearMap (f t)) t₀ ↔
      ∀ v w, AnalyticAt 𝕜 (fun t ↦ ⟪w, f t v⟫_𝕜) t₀ :=
  analyticAt_toContinuousLinearMap_iff.trans (forall_congr' fun _ ↦ analyticAt_iff_forall_inner)

end Inner

section Real

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {t₀ : E}

/-- **The adjoints of an analytic family of linear maps of real inner product spaces are
analytic**: `f(t)^* w = Σ_i ⟪f(t) b_i, w⟫ b_i` in an orthonormal basis `b`. -/
theorem AnalyticAt.linearMap_adjoint {f : E → V →ₗ[ℝ] W}
    (hf : ∀ v, AnalyticAt ℝ (fun t ↦ f t v) t₀) (w : W) :
    AnalyticAt ℝ (fun t ↦ (f t).adjoint w) t₀ := by
  set b := stdOrthonormalBasis ℝ V
  have e : ∀ t, (f t).adjoint w = ∑ i, ⟪w, f t (b i)⟫_ℝ • b i := fun t ↦ by
    conv_lhs => rw [← b.sum_repr' ((f t).adjoint w)]
    simp only [adjoint_inner_right, real_inner_comm w]
  simp only [e]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦
    (((innerSL ℝ w).analyticAt _).comp (hf (b i))).smul analyticAt_const

/-- **A family of symmetric operators is analytic exactly when its quadratic forms are**: by the
polarisation identity `4 ⟪v, A w⟫ = ⟪v + w, A (v + w)⟫ - ⟪v - w, A (v - w)⟫` the matrix elements
of `A(t)` are analytic (`analyticAt_toContinuousLinearMap_iff_inner`).  The operators need only be
symmetric near `t₀`. -/
theorem analyticAt_iff_inner_of_isSymmetric {A : E → V →L[ℝ] V}
    (hA : ∀ᶠ t in nhds t₀, (A t : V →ₗ[ℝ] V).IsSymmetric) :
    AnalyticAt ℝ A t₀ ↔ ∀ v, AnalyticAt ℝ (fun t ↦ ⟪v, A t v⟫_ℝ) t₀ := by
  refine ⟨fun h v ↦ ((innerSL ℝ v).analyticAt _).comp (h.clm_apply analyticAt_const),
    fun h ↦ ?_⟩
  have e : A = fun t ↦ LinearMap.toContinuousLinearMap (A t : V →ₗ[ℝ] V) :=
    funext fun t ↦ (LinearMap.toContinuousLinearMap.apply_symm_apply (A t)).symm
  rw [e]
  -- the matrix elements, by polarisation
  refine analyticAt_toContinuousLinearMap_iff_inner.2 fun w v ↦ ?_
  refine (((h (v + w)).sub (h (v - w))).div_const (c := 4)).congr (hA.mono fun t ht ↦ ?_)
  have ht' : ⟪A t v, w⟫_ℝ = ⟪v, A t w⟫_ℝ := ht v w
  simp only [Pi.sub_apply, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_comm (A t v) w, ht', ContinuousLinearMap.coe_coe]
  ring

/-- **The orthogonal projection onto the range of an injective map `f` is `f (f^* f)⁻¹ f^*`.** -/
theorem LinearMap.starProjection_range_of_injective {f : V →ₗ[ℝ] W}
    (hf : Function.Injective f) :
    ((range f).starProjection : W →ₗ[ℝ] W) = f ∘ₗ (f.adjoint ∘ₗ f)⁻¹ʳ ∘ₗ f.adjoint := by
  ext x
  change (range f).starProjection x = f ((f.adjoint ∘ₗ f)⁻¹ʳ (f.adjoint x))
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (mem_range_self f _) ?_
  rintro _ ⟨y, rfl⟩
  have h : f.adjoint (f ((f.adjoint ∘ₗ f)⁻¹ʳ (f.adjoint x))) = f.adjoint x := by
    rw [← comp_apply f.adjoint f, ← mul_apply_eq_comp, Ring.mul_inverse_cancel _
      (isUnit_adjoint_comp_self hf), one_apply_eq_self]
  rw [real_inner_comm, inner_sub_right, ← adjoint_inner_right, ← adjoint_inner_right, h,
    sub_self]

/-- **The orthogonal projections onto the ranges of an analytic family of linear maps are analytic
where the family is injective**: near `t₀` the maps are injective, `f^* f` being invertible there,
and the projection is `f (f^* f)⁻¹ f^*` (`LinearMap.starProjection_range_of_injective`). -/
theorem AnalyticAt.starProjection_range {f : E → V →ₗ[ℝ] W}
    (hf : ∀ v, AnalyticAt ℝ (fun t ↦ f t v) t₀) (hinj : Function.Injective (f t₀)) (w : W) :
    AnalyticAt ℝ (fun t ↦ (range (f t)).starProjection w) t₀ := by
  have hff : ∀ v, AnalyticAt ℝ (fun t ↦ ((f t).adjoint ∘ₗ f t) v) t₀ :=
    AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hf) hf
  have hunit : ∀ᶠ t in nhds t₀, IsUnit ((f t).adjoint ∘ₗ f t) :=
    AnalyticAt.eventually_isUnit_linearMap hff (isUnit_adjoint_comp_self hinj)
  have hev : (fun t ↦ (f t ∘ₗ ((f t).adjoint ∘ₗ f t)⁻¹ʳ ∘ₗ (f t).adjoint) w) =ᶠ[nhds t₀]
      fun t ↦ (range (f t)).starProjection w := by
    filter_upwards [hunit] with t ht
    have h2 : Function.Injective ((f t).adjoint ∘ₗ f t) := ((Module.End.isUnit_iff _).1 ht).1
    rw [← starProjection_range_of_injective fun x y hxy ↦ h2 (by simp [hxy])]
    rfl
  refine AnalyticAt.congr ?_ hev
  exact AnalyticAt.linearMap_comp hf (AnalyticAt.linearMap_comp
    (AnalyticAt.linearMap_ringInverse hff (isUnit_adjoint_comp_self hinj))
    (AnalyticAt.linearMap_adjoint hf)) w

/-- **The orthogonal projections onto the kernels of an analytic family of linear maps are
analytic where the family is onto**: the kernel of `f` is the orthogonal complement of the range
of `f^*` (`LinearMap.orthogonal_range`), and `f^*` is injective where `f` is onto
(`AnalyticAt.starProjection_range`). -/
theorem AnalyticAt.starProjection_ker {f : E → V →ₗ[ℝ] W}
    (hf : ∀ v, AnalyticAt ℝ (fun t ↦ f t v) t₀) (hsurj : Function.Surjective (f t₀)) (v : V) :
    AnalyticAt ℝ (fun t ↦ (ker (f t)).starProjection v) t₀ := by
  have h (t : E) : ker (f t) = (range (f t).adjoint)ᗮ := by
    rw [orthogonal_range, adjoint_adjoint]
  simp only [h, Submodule.starProjection_orthogonal_val]
  exact analyticAt_const.sub (AnalyticAt.starProjection_range (AnalyticAt.linearMap_adjoint hf)
    (LinearMap.injective_adjoint_iff.2 hsurj) v)

/-- **The compressions `(1 - Π) A (1 - Π)` of an analytic family of operators by the projections
`1 - Π` onto the orthogonal complements of the ranges of an analytic family of linear maps are
analytic where the second family is injective** (`AnalyticAt.starProjection_range`). -/
theorem AnalyticAt.projCompress_orthogonal_range {A : E → W →ₗ[ℝ] W} {f : E → V →ₗ[ℝ] W}
    (hA : ∀ w, AnalyticAt ℝ (fun t ↦ A t w) t₀) (hf : ∀ v, AnalyticAt ℝ (fun t ↦ f t v) t₀)
    (hinj : Function.Injective (f t₀)) (w : W) :
    AnalyticAt ℝ (fun t ↦ (A t).projCompress (range (f t))ᗮ w) t₀ := by
  have hP : ∀ w, AnalyticAt ℝ (fun t ↦ (range (f t))ᗮ.starProjection w) t₀ := fun w ↦ by
    simp only [Submodule.starProjection_orthogonal_val]
    exact analyticAt_const.sub (AnalyticAt.starProjection_range hf hinj w)
  exact AnalyticAt.linearMap_comp (f := fun t ↦ ((range (f t))ᗮ.starProjection : W →ₗ[ℝ] W)) hP
    (AnalyticAt.linearMap_comp hA hP) w

end Real
