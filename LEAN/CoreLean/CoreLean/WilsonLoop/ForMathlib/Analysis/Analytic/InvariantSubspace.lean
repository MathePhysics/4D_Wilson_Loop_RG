module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.DrazinInverse

/-!
# Analytic families of linear maps on invariant subspaces

A family `f : E → V →ₗ[𝕜'] W` of linear maps need not be analytic on the whole of `V` for its
restriction to a subspace `p` to be: the operators of a Bloch decomposition are typically
analytic on some blocks and singular on others (Supplement `S-sec:symbols`, "Cosets": at `U = 1`
the gauge parameter `φ = (DᵀD)ᴰ Dᵀ` jumps on the block of the coset `ℤp` and is analytic on the
others).  This file sets up the calculus of such families.

`AnalyticAtMapsTo 𝕜 f p q t₀` says that `t ↦ f t v` is `𝕜`-analytic at `t₀` for every `v ∈ p`, and
that `f t` maps `p` into `q` for `t` near `t₀`.  This is preserved by sums, scalar multiples and
composites (`AnalyticAtMapsTo.comp`), applied to analytic families of vectors which lie in `p`
(`AnalyticAtMapsTo.analyticAt_apply`), and, for endomorphisms, by the Drazin inverse where the
value at `t₀` is injective on `p` (`AnalyticAtMapsTo.drazinInverse`): on an invariant subspace on
which `f t` is injective the Drazin inverse is the inverse of the restriction
(`Module.End.apply_drazinInverse_apply_of_mem`), and the inverse of an analytic family of
endomorphisms of `p` invertible at `t₀` is analytic (`AnalyticAt.linearMap_ringInverse`).

The maps are linear over a field `𝕜'` which is an algebra over the field `𝕜` of analyticity, so
that complex operators may be analytic in a real parameter.

## Main definitions

* `AnalyticAtMapsTo 𝕜 f p q t₀`: `f` is analytic at `t₀` on `p` and maps `p` into `q` near `t₀`.

## Main statements

* `AnalyticAt.linearMap_apply_of_eventually_mem`: a family analytic on a subspace, applied to an
  analytic family of vectors with values in the subspace near `t₀`, is analytic.
* `AnalyticAtMapsTo.comp`, `AnalyticAtMapsTo.add`, `AnalyticAtMapsTo.sub`,
  `AnalyticAtMapsTo.smul`, `AnalyticAtMapsTo.const`, `AnalyticAtMapsTo.of_analyticAt`: the
  calculus.
* `AnalyticAtMapsTo.eventually_disjoint_ker`: injectivity on `p` persists near `t₀`.
* `AnalyticAtMapsTo.drazinInverse`: **the Drazin inverses of an analytic family of endomorphisms
  are analytic on every invariant subspace on which the value at `t₀` is injective.**
* `AnalyticAt.of_inner_of_eventually_mem`: a family with values in a finite-dimensional subspace
  of a real inner product space is analytic where its inner products with the subspace are.

## Implementation notes

A Mathlib candidate, next to `ForMathlib/Analysis/Analytic/LinearMap.lean`.  The space `V` is
finite-dimensional over `𝕜`, so that the subspaces have continuous projections
(`Submodule.projectionOnto`).
-/

@[expose] public section

open Filter LinearMap
open scoped Topology Ring

noncomputable section

variable (𝕜 : Type*) {𝕜' E V W U : Type*} [NontriviallyNormedField 𝕜] [Field 𝕜']
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]

section Def

variable [AddCommGroup V] [Module 𝕜' V] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [Module 𝕜' W]

/-- **A family of linear maps analytic on a subspace, mapping it into another near a point**:
`t ↦ f t v` is `𝕜`-analytic at `t₀` for every `v ∈ p`, and `f t` maps `p` into `q` for `t` near
`t₀`.  For the operators of a Bloch decomposition `p` and `q` are blocks of the same coset. -/
structure AnalyticAtMapsTo (f : E → V →ₗ[𝕜'] W) (p : Submodule 𝕜' V) (q : Submodule 𝕜' W)
    (t₀ : E) : Prop where
  /-- The values on `p` are analytic at `t₀`. -/
  analyticAt : ∀ v ∈ p, AnalyticAt 𝕜 (fun t ↦ f t v) t₀
  /-- The maps send `p` into `q` near `t₀`. -/
  eventually_mapsTo : ∀ᶠ t in 𝓝 t₀, p ≤ q.comap (f t)

end Def

variable {𝕜} {t₀ : E}

section FiniteDimensional

variable [Algebra 𝕜 𝕜'] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Module 𝕜' V]
  [IsScalarTower 𝕜 𝕜' V] [FiniteDimensional 𝕜 V]

/-- **A `𝕜'`-subspace of a space finite-dimensional over `𝕜` is finite-dimensional over `𝕜`**, for
`𝕜'` an algebra over `𝕜`: it is the `𝕜`-subspace `p.restrictScalars 𝕜`. -/
theorem Submodule.finiteDimensional_of_isScalarTower (p : Submodule 𝕜' V) :
    FiniteDimensional 𝕜 p :=
  inferInstanceAs (FiniteDimensional 𝕜 (p.restrictScalars 𝕜))

end FiniteDimensional

attribute [local instance] Submodule.finiteDimensional_of_isScalarTower

section Apply

variable [CompleteSpace 𝕜] [Algebra 𝕜 𝕜'] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Module 𝕜' V]
  [IsScalarTower 𝕜 𝕜' V] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [Module 𝕜' W]
  [IsScalarTower 𝕜 𝕜' W]

/-- **A family analytic on a subspace, applied to an analytic family of vectors in it, is
analytic**: if `t ↦ f t v` is analytic at `t₀` for every `v ∈ p`, `g` is analytic at `t₀` and
`g t ∈ p` near `t₀`, then `t ↦ f t (g t)` is analytic at `t₀`.  Near `t₀` it is `F t (π (g t))`,
with `F t` the restriction of `f t` to `p`, analytic as a family of continuous linear maps
(`analyticAt_toContinuousLinearMap_iff`), and `π` a projection onto `p`. -/
theorem AnalyticAt.linearMap_apply_of_eventually_mem [FiniteDimensional 𝕜 V]
    {p : Submodule 𝕜' V} {f : E → V →ₗ[𝕜'] W} (hf : ∀ v ∈ p, AnalyticAt 𝕜 (fun t ↦ f t v) t₀)
    {g : E → V} (hg : AnalyticAt 𝕜 g t₀) (hgp : ∀ᶠ t in 𝓝 t₀, g t ∈ p) :
    AnalyticAt 𝕜 (fun t ↦ f t (g t)) t₀ := by
  obtain ⟨q, hpq⟩ := p.exists_isCompl
  set π := ((p.projectionOnto q hpq).restrictScalars 𝕜).toContinuousLinearMap
  have hF : AnalyticAt 𝕜 (fun t ↦ LinearMap.toContinuousLinearMap
      ((f t ∘ₗ p.subtype).restrictScalars 𝕜)) t₀ :=
    analyticAt_toContinuousLinearMap_iff.2 fun v ↦ hf v v.2
  refine (hF.clm_apply ((π.analyticAt _).comp hg)).congr ?_
  filter_upwards [hgp] with t ht
  have hπ : π (g t) = ⟨g t, ht⟩ := Submodule.projectionOnto_apply_left hpq ⟨g t, ht⟩
  simp only [Function.comp_apply, LinearMap.coe_toContinuousLinearMap', hπ,
    LinearMap.restrictScalars_apply, LinearMap.comp_apply, Submodule.subtype_apply]

end Apply

namespace AnalyticAtMapsTo

section Basic

variable [AddCommGroup V] [Module 𝕜' V] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [Module 𝕜' W]
  {f g : E → V →ₗ[𝕜'] W} {p p' : Submodule 𝕜' V} {q q' : Submodule 𝕜' W}

theorem mono (h : AnalyticAtMapsTo 𝕜 f p q t₀) (hp : p' ≤ p) (hq : q ≤ q') :
    AnalyticAtMapsTo 𝕜 f p' q' t₀ where
  analyticAt v hv := h.analyticAt v (hp hv)
  eventually_mapsTo := h.eventually_mapsTo.mono fun _ ht ↦ hp.trans (ht.trans (q.comap_mono hq))

/-- A family analytic on the whole space which maps `p` into `q` near `t₀`. -/
theorem of_analyticAt (hf : ∀ v, AnalyticAt 𝕜 (fun t ↦ f t v) t₀)
    (h : ∀ᶠ t in 𝓝 t₀, p ≤ q.comap (f t)) : AnalyticAtMapsTo 𝕜 f p q t₀ :=
  ⟨fun v _ ↦ hf v, h⟩

/-- A constant map which sends `p` into `q`. -/
theorem const {f : V →ₗ[𝕜'] W} (h : p ≤ q.comap f) : AnalyticAtMapsTo 𝕜 (fun _ ↦ f) p q t₀ :=
  of_analyticAt (fun _ ↦ analyticAt_const) (.of_forall fun _ ↦ h)

theorem zero : AnalyticAtMapsTo 𝕜 (fun _ ↦ (0 : V →ₗ[𝕜'] W)) p q t₀ :=
  const fun _ _ ↦ q.zero_mem

theorem add (hf : AnalyticAtMapsTo 𝕜 f p q t₀) (hg : AnalyticAtMapsTo 𝕜 g p q t₀) :
    AnalyticAtMapsTo 𝕜 (fun t ↦ f t + g t) p q t₀ where
  analyticAt v hv := (hf.analyticAt v hv).add (hg.analyticAt v hv)
  eventually_mapsTo := (hf.eventually_mapsTo.and hg.eventually_mapsTo).mono
    fun _ ht _ hv ↦ q.add_mem (ht.1 hv) (ht.2 hv)

theorem neg (hf : AnalyticAtMapsTo 𝕜 f p q t₀) : AnalyticAtMapsTo 𝕜 (fun t ↦ -f t) p q t₀ where
  analyticAt v hv := (hf.analyticAt v hv).neg
  eventually_mapsTo := hf.eventually_mapsTo.mono fun _ ht _ hv ↦ q.neg_mem (ht hv)

theorem sub (hf : AnalyticAtMapsTo 𝕜 f p q t₀) (hg : AnalyticAtMapsTo 𝕜 g p q t₀) :
    AnalyticAtMapsTo 𝕜 (fun t ↦ f t - g t) p q t₀ := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem smul [Algebra 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' W] (hf : AnalyticAtMapsTo 𝕜 f p q t₀) (c : 𝕜) :
    AnalyticAtMapsTo 𝕜 (fun t ↦ c • f t) p q t₀ where
  analyticAt v hv := (hf.analyticAt v hv).const_smul
  eventually_mapsTo := hf.eventually_mapsTo.mono fun _ ht v hv ↦ by
    rw [Submodule.mem_comap, LinearMap.smul_apply, ← algebraMap_smul 𝕜' c]
    exact q.smul_mem _ (ht hv)

theorem sum {ι : Type*} (s : Finset ι) {f : ι → E → V →ₗ[𝕜'] W}
    (hf : ∀ i ∈ s, AnalyticAtMapsTo 𝕜 (f i) p q t₀) :
    AnalyticAtMapsTo 𝕜 (fun t ↦ ∑ i ∈ s, f i t) p q t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

end Basic

section Id

variable [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Module 𝕜' V] {p : Submodule 𝕜' V}

/-- The identity family. -/
theorem id : AnalyticAtMapsTo 𝕜 (fun _ ↦ (LinearMap.id : V →ₗ[𝕜'] V)) p p t₀ :=
  const fun _ hv ↦ hv

/-- The constant family `1`. -/
theorem one : AnalyticAtMapsTo 𝕜 (fun _ ↦ (1 : Module.End 𝕜' V)) p p t₀ :=
  id

end Id

section Comp

variable [CompleteSpace 𝕜] [Algebra 𝕜 𝕜'] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Module 𝕜' V]
  [IsScalarTower 𝕜 𝕜' V] [NormedAddCommGroup W] [NormedSpace 𝕜 W] [Module 𝕜' W]
  [IsScalarTower 𝕜 𝕜' W] [NormedAddCommGroup U] [NormedSpace 𝕜 U] [Module 𝕜' U]
  [IsScalarTower 𝕜 𝕜' U]
  {f : E → V →ₗ[𝕜'] W} {p : Submodule 𝕜' V} {q : Submodule 𝕜' W} {r : Submodule 𝕜' U}

/-- **A family analytic on `p` and mapping it into `q`, applied to an analytic family of vectors
of `p`, is analytic** (`AnalyticAt.linearMap_apply_of_eventually_mem`). -/
theorem analyticAt_apply [FiniteDimensional 𝕜 V] (hf : AnalyticAtMapsTo 𝕜 f p q t₀)
    {v : E → V} (hv : AnalyticAt 𝕜 v t₀) (hvp : ∀ᶠ t in 𝓝 t₀, v t ∈ p) :
    AnalyticAt 𝕜 (fun t ↦ f t (v t)) t₀ :=
  AnalyticAt.linearMap_apply_of_eventually_mem hf.analyticAt hv hvp

omit [NormedSpace 𝕜 V] [IsScalarTower 𝕜 𝕜' V] in
/-- **The composite of families analytic on subspaces is analytic on the first.** -/
theorem comp [FiniteDimensional 𝕜 W] {g : E → W →ₗ[𝕜'] U} (hg : AnalyticAtMapsTo 𝕜 g q r t₀)
    (hf : AnalyticAtMapsTo 𝕜 f p q t₀) : AnalyticAtMapsTo 𝕜 (fun t ↦ g t ∘ₗ f t) p r t₀ where
  analyticAt v hv := hg.analyticAt_apply (hf.analyticAt v hv)
    (hf.eventually_mapsTo.mono fun _ ht ↦ ht hv)
  eventually_mapsTo := (hg.eventually_mapsTo.and hf.eventually_mapsTo).mono
    fun _ ht _ hv ↦ ht.1 (ht.2 hv)

/-- The product of families of endomorphisms analytic on an invariant subspace. -/
theorem mul [FiniteDimensional 𝕜 V] {f g : E → Module.End 𝕜' V}
    (hf : AnalyticAtMapsTo 𝕜 f p p t₀) (hg : AnalyticAtMapsTo 𝕜 g p p t₀) :
    AnalyticAtMapsTo 𝕜 (fun t ↦ f t * g t) p p t₀ :=
  hf.comp hg

end Comp

/-! ### Drazin inverses -/

section Drazin

variable [CompleteSpace 𝕜] [Algebra 𝕜 𝕜'] [NormedAddCommGroup V] [NormedSpace 𝕜 V] [Module 𝕜' V]
  [IsScalarTower 𝕜 𝕜' V] [FiniteDimensional 𝕜 V] [FiniteDimensional 𝕜' V] {p : Submodule 𝕜' V}
  {f : E → Module.End 𝕜' V}

/-- The compression `π f(t) ι` of a family of endomorphisms to a subspace `p` along a complement,
as a family of `𝕜`-linear endomorphisms of `p`; it is the restriction where `f t` preserves `p`. -/
private def compressAlong {c : Submodule 𝕜' V} (hpq : IsCompl p c) (f : E → Module.End 𝕜' V)
    (t : E) :
    Module.End 𝕜 p :=
  ((p.projectionOnto c hpq) ∘ₗ f t ∘ₗ p.subtype).restrictScalars 𝕜

omit [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 V]
  [FiniteDimensional 𝕜' V] in
private theorem coe_compressAlong_apply {c : Submodule 𝕜' V} (hpq : IsCompl p c) {t : E}
    (ht : p ≤ p.comap (f t)) (v : p) : (compressAlong (𝕜 := 𝕜) hpq f t v : V) = f t v := by
  change ((p.projectionOnto c hpq) (f t v) : V) = f t v
  rw [Submodule.projectionOnto_apply_left hpq ⟨_, ht v.2⟩]

omit [FiniteDimensional 𝕜' V] in
private theorem analyticAt_compressAlong_apply (hf : AnalyticAtMapsTo 𝕜 f p p t₀)
    {c : Submodule 𝕜' V} (hpq : IsCompl p c) (v : p) :
    AnalyticAt 𝕜 (fun t ↦ compressAlong (𝕜 := 𝕜) hpq f t v) t₀ := by
  exact (((p.projectionOnto c hpq).restrictScalars 𝕜).toContinuousLinearMap.analyticAt _).comp
    (hf.analyticAt v v.2)

omit [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜' V] in
private theorem isUnit_compressAlong {c : Submodule 𝕜' V} (hpq : IsCompl p c) {t : E}
    (ht : p ≤ p.comap (f t)) (hinj : Disjoint p (ker (f t))) :
    IsUnit (compressAlong (𝕜 := 𝕜) hpq f t) := by
  refine (LinearMap.isUnit_iff_ker_eq_bot (compressAlong (𝕜 := 𝕜) hpq f t)).2
    (LinearMap.ker_eq_bot'.2 fun v hv ↦ ?_)
  have h0 : f t v = 0 := by rw [← coe_compressAlong_apply (𝕜 := 𝕜) hpq ht, hv]; rfl
  exact Subtype.ext (hinj.le_bot ⟨v.2, h0⟩)

omit [FiniteDimensional 𝕜' V] in
/-- **Injectivity on an invariant subspace persists**: if `f t₀` is injective on `p`, so is `f t`
for `t` near `t₀`, the restrictions to `p` being invertible near `t₀`
(`AnalyticAt.eventually_isUnit_linearMap`). -/
theorem eventually_disjoint_ker (hf : AnalyticAtMapsTo 𝕜 f p p t₀)
    (hinj : Disjoint p (ker (f t₀))) : ∀ᶠ t in 𝓝 t₀, Disjoint p (ker (f t)) := by
  obtain ⟨q, hpq⟩ := p.exists_isCompl
  have hu := AnalyticAt.eventually_isUnit_linearMap (analyticAt_compressAlong_apply hf hpq)
    (isUnit_compressAlong hpq hf.eventually_mapsTo.self_of_nhds hinj)
  filter_upwards [hu, hf.eventually_mapsTo] with t hut ht
  refine Submodule.disjoint_def.2 fun v hv hk ↦ ?_
  have hinj' := ((Module.End.isUnit_iff _).1 hut).1
  have h0 : compressAlong (𝕜 := 𝕜) hpq f t ⟨v, hv⟩ = 0 :=
    Subtype.ext (by rw [coe_compressAlong_apply (𝕜 := 𝕜) hpq ht]; exact hk)
  exact congrArg Subtype.val (hinj' (h0.trans (map_zero _).symm))

/-- **The Drazin inverses of an analytic family of endomorphisms are analytic on an invariant
subspace on which the value at `t₀` is injective**, and they preserve it.  Near `t₀` the maps are
injective on `p` (`eventually_disjoint_ker`), so that their Drazin inverses there are the inverses
of the restrictions to `p` (`Module.End.apply_drazinInverse_apply_of_mem`), which are analytic, the
restriction being invertible at `t₀` (`AnalyticAt.linearMap_ringInverse`). -/
theorem drazinInverse (hf : AnalyticAtMapsTo 𝕜 f p p t₀) (hinj : Disjoint p (ker (f t₀))) :
    AnalyticAtMapsTo 𝕜 (fun t ↦ (f t).drazinInverse) p p t₀ := by
  have hev := hf.eventually_mapsTo.and (hf.eventually_disjoint_ker hinj)
  refine ⟨fun v hv ↦ ?_,
    hev.mono fun t ht v hv ↦ Module.End.drazinInverse_apply_mem_of_mem ht.1 ht.2 hv⟩
  obtain ⟨q, hpq⟩ := p.exists_isCompl
  set R := compressAlong (𝕜 := 𝕜) hpq f
  have hR := analyticAt_compressAlong_apply hf hpq
  have hR₀ := isUnit_compressAlong (𝕜 := 𝕜) hpq hf.eventually_mapsTo.self_of_nhds hinj
  refine ((p.subtype.restrictScalars 𝕜).toContinuousLinearMap.analyticAt _ |>.comp
    (AnalyticAt.linearMap_ringInverse hR hR₀ ⟨v, hv⟩)).congr ?_
  filter_upwards [AnalyticAt.eventually_isUnit_linearMap hR hR₀, hev] with t hu ht
  -- `y = ι R(t)⁻¹ v` lies in `p` and `f t y = v`, as does the Drazin inverse
  set y : p := (R t)⁻¹ʳ ⟨v, hv⟩
  have hy : f t y = v := by
    rw [← coe_compressAlong_apply (𝕜 := 𝕜) hpq ht.1, ← mul_apply_eq_comp,
      Ring.mul_inverse_cancel _ hu]
    rfl
  have hD := Module.End.apply_drazinInverse_apply_of_mem ht.1 ht.2 hv
  have hmem := Module.End.drazinInverse_apply_mem_of_mem ht.1 ht.2 hv
  have hsub : (f t).drazinInverse v - y ∈ p ⊓ ker (f t) :=
    Submodule.mem_inf.2 ⟨p.sub_mem hmem y.2,
      LinearMap.mem_ker.2 (by rw [map_sub, hD, hy, sub_self])⟩
  rw [ht.2.eq_bot, Submodule.mem_bot, sub_eq_zero] at hsub
  exact hsub.symm

end Drazin

end AnalyticAtMapsTo

/-! ### Families with values in a finite-dimensional subspace of an inner product space -/

section Inner

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] {t₀ : E}

/-- **A family with values in a finite-dimensional subspace is analytic where its inner products
with the subspace are**: if `g t ∈ p` for `t` near `t₀` and every `t ↦ ⟪w, g t⟫`, `w ∈ p`, is
analytic at `t₀`, then so is `g`.  Near `t₀`, `g t = Σ_i ⟪b_i, g t⟫ b_i` in an orthonormal basis
`b` of `p`.  For `p` a block of an operator family which preserves it, this reduces the
analyticity of `t ↦ A t v` to that of the matrix elements of `A t` on the block.  For `p` the whole
of a finite-dimensional space it is `analyticAt_iff_forall_inner`. -/
theorem AnalyticAt.of_inner_of_eventually_mem {p : Submodule ℝ V} [FiniteDimensional ℝ p]
    {g : E → V} (hgp : ∀ᶠ t in 𝓝 t₀, g t ∈ p)
    (hg : ∀ w ∈ p, AnalyticAt ℝ (fun t ↦ inner ℝ w (g t)) t₀) : AnalyticAt ℝ g t₀ := by
  set b := stdOrthonormalBasis ℝ p
  refine (Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
    (hg _ (b i).2).smul (analyticAt_const (v := ((b i : p) : V)))).congr ?_
  filter_upwards [hgp] with t ht
  have e := congrArg Subtype.val (b.sum_repr' ⟨g t, ht⟩)
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_inner, Pi.smul_apply'] using e

end Inner

end
