module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.FiniteDimensionalTendsto

/-!
# Open conditions on families of linear maps in finite dimension

On a finite-dimensional space the operator-norm topology of the continuous linear maps is the
topology of pointwise convergence (`tendsto_clm_apply`, the filter form of Mathlib's
`continuous_clm_apply`).  Injectivity (Mathlib's `ContinuousLinearMap.isOpen_injective`) and
surjectivity onto a finite-dimensional space (`ContinuousLinearMap.isOpen_surjective`) are open
conditions; so for a family of linear maps `T i` converging pointwise to `T₀`, injectivity on a
subspace and surjectivity pass from `T₀` to `T i` for `i` near the limit
(`LinearMap.eventually_injOn_of_tendsto`, `LinearMap.eventually_surjective_of_tendsto`).  In an
inner product space a map is injective on the orthogonal complement of its kernel, so the family
is eventually injective on `(ker T₀)ᗮ` (`LinearMap.eventually_injOn_orthogonal_ker_of_tendsto`):
one neighbourhood serves every subspace orthogonal to `ker T₀`.  Pointwise convergence itself, on
finite-dimensional topological vector spaces, is in
`ForMathlib/Topology/Algebra/Module/FiniteDimensionalTendsto.lean`.

## Main statements

* `tendsto_clm_apply`: convergence of continuous linear maps on a finite-dimensional space is
  pointwise convergence.
* `ContinuousLinearMap.isOpen_surjective`: the surjections onto a finite-dimensional space form
  an open set; `ContinuousAt.eventually_surjective`: so a family continuous at a point and onto
  there is onto near it.
* `LinearMap.eventually_injOn_of_tendsto`, `LinearMap.eventually_surjective_of_tendsto`,
  `LinearMap.eventually_injOn_orthogonal_ker_of_tendsto`: the open conditions along a pointwise
  converging family.
-/

@[expose] public section

open Filter Topology Module

section Normed

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E F G : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **A family of continuous linear maps on a finite-dimensional space converges iff all its
applications do** (the filter form of `continuous_clm_apply`). -/
theorem tendsto_clm_apply [FiniteDimensional 𝕜 E] {ι : Type*} {l : Filter ι}
    {f : ι → E →L[𝕜] F} {g : E →L[𝕜] F} :
    Tendsto f l (𝓝 g) ↔ ∀ y, Tendsto (fun i ↦ f i y) l (𝓝 (g y)) := by
  refine ⟨fun h y ↦ ((ContinuousLinearMap.apply 𝕜 F y).continuous.tendsto g).comp h,
    fun h ↦ ?_⟩
  let e : (E →L[𝕜] F) ≃L[𝕜] Fin (finrank 𝕜 E) → F :=
    ((ContinuousLinearEquiv.ofFinrankEq (finrank_fin_fun 𝕜).symm).arrowCongr
      (1 : F ≃L[𝕜] F)).trans (ContinuousLinearEquiv.piRing _)
  rw [e.toHomeomorph.isInducing.tendsto_nhds_iff]
  exact tendsto_pi_nhds.mpr fun i ↦ h _

/-- **The surjections onto a finite-dimensional space form an open set**: they are the maps of
rank at least `dim F` (`isOpen_setOf_nat_le_rank`). -/
theorem ContinuousLinearMap.isOpen_surjective [FiniteDimensional 𝕜 F] :
    IsOpen {L : E →L[𝕜] F | Function.Surjective L} := by
  convert isOpen_setOfPred_nat_le_rank (𝕜 := 𝕜) (E := E) (F := F) (finrank 𝕜 F) using 2
  funext L
  refine propext ?_
  change Function.Surjective (L : E →ₗ[𝕜] F) ↔ _
  rw [← LinearMap.range_eq_top (f := (L : E →ₗ[𝕜] F)), LinearMap.rank, ← finrank_eq_rank,
    Nat.cast_le]
  exact ⟨fun h ↦ by rw [h, finrank_top], fun h ↦ Submodule.eq_top_of_finrank_eq
    (le_antisymm (Submodule.finrank_le _) h)⟩

/-- **Surjectivity is an open condition along a family continuous at a point**: a family of
continuous linear maps onto a finite-dimensional space, continuous at `t₀` and onto there, is onto
near `t₀` (`ContinuousLinearMap.isOpen_surjective`). -/
theorem ContinuousAt.eventually_surjective [FiniteDimensional 𝕜 F] {X : Type*}
    [TopologicalSpace X] {f : X → E →L[𝕜] F} {t₀ : X} (hf : ContinuousAt f t₀)
    (hsurj : Function.Surjective (f t₀)) : ∀ᶠ t in 𝓝 t₀, Function.Surjective (f t) :=
  hf.eventually_mem (ContinuousLinearMap.isOpen_surjective.mem_nhds hsurj)

namespace LinearMap

variable {ι : Type*} {l : Filter ι} {T : ι → E →ₗ[𝕜] F} {T₀ : E →ₗ[𝕜] F}

/-- **Pointwise convergence of linear maps of finite-dimensional domain is convergence in the
operator norm.** -/
theorem tendsto_toContinuousLinearMap [FiniteDimensional 𝕜 E]
    (hT : ∀ e, Tendsto (fun i ↦ T i e) l (𝓝 (T₀ e))) :
    Tendsto (fun i ↦ toContinuousLinearMap (T i)) l (𝓝 (toContinuousLinearMap T₀)) :=
  tendsto_clm_apply.2 hT

/-- **Injectivity on a subspace is an open condition**: if `T i → T₀` pointwise and `T₀` is
injective on `S`, then so is `T i` for `i` near the limit. -/
theorem eventually_injOn_of_tendsto [FiniteDimensional 𝕜 E]
    (hT : ∀ e, Tendsto (fun i ↦ T i e) l (𝓝 (T₀ e))) {S : Submodule 𝕜 E}
    (h : Set.InjOn T₀ S) : ∀ᶠ i in l, Set.InjOn (T i) S := by
  have h₀ : Function.Injective (toContinuousLinearMap (T₀ ∘ₗ S.subtype)) :=
    fun a b hab ↦ Subtype.ext (h a.2 b.2 hab)
  filter_upwards [(tendsto_toContinuousLinearMap (T := fun i ↦ T i ∘ₗ S.subtype)
    (T₀ := T₀ ∘ₗ S.subtype) fun e ↦ hT e).eventually
      (ContinuousLinearMap.isOpen_injective.mem_nhds h₀)]
    with i hi a ha b hb hab
  exact congrArg Subtype.val (hi (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) hab)

/-- **Surjectivity onto a finite-dimensional space is an open condition**: if `T i → T₀`
pointwise and `T₀` is onto, then so is `T i` for `i` near the limit. -/
theorem eventually_surjective_of_tendsto [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]
    (hT : ∀ e, Tendsto (fun i ↦ T i e) l (𝓝 (T₀ e))) (h : Function.Surjective T₀) :
    ∀ᶠ i in l, Function.Surjective (T i) :=
  (tendsto_toContinuousLinearMap hT).eventually
    ((ContinuousLinearMap.isOpen_surjective (E := E) (F := F)).mem_nhds h)

end LinearMap

end Normed

section Inner

variable {𝕜 : Type*} [RCLike 𝕜] {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace LinearMap

/-- **A linear map is injective on the orthogonal complement of its kernel.** -/
theorem injOn_orthogonal_ker (T : E →ₗ[𝕜] F) : Set.InjOn T (ker T)ᗮ :=
  disjoint_ker_iff_injOn.mp (Submodule.orthogonal_disjoint _).symm

/-- **A pointwise converging family is eventually injective on the orthogonal complement of the
kernel of the limit**: one neighbourhood serves every subspace orthogonal to `ker T₀`. -/
theorem eventually_injOn_orthogonal_ker_of_tendsto [FiniteDimensional 𝕜 E] {ι : Type*}
    {l : Filter ι} {T : ι → E →ₗ[𝕜] F} {T₀ : E →ₗ[𝕜] F}
    (hT : ∀ e, Tendsto (fun i ↦ T i e) l (𝓝 (T₀ e))) :
    ∀ᶠ i in l, Set.InjOn (T i) (ker T₀)ᗮ :=
  eventually_injOn_of_tendsto hT (injOn_orthogonal_ker T₀)

end LinearMap

end Inner
