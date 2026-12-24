module

public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import CoreLean.WilsonLoop.Lattice.ResampleComm

@[expose] public section

/-!
# The resampling of a gauge field on a family of disjoint sets of bonds

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`)
resamples the field in every treated component `X`, on the bonds with an end in its box `Λ_X`, with
a law which reads the field in `X` only, so that "the operations of different components commute".
`lem:r-term` reads the result as **one** resampling of all the boxes, with every law read at the
field before the operation.  This file builds that resampling for an arbitrary finite family of
sets of bonds `B i` and kernels `κ i`, `i ∈ I`, which are *disjoint*: the sets are pairwise
disjoint and no kernel reads the field on another's set.

## Main definitions

* `GField.DisjointResamplings I B κ`: the sets `B i`, `i ∈ I`, are pairwise disjoint and the
  kernel `κ i` does not read the field on `B j`, `j ≠ i`.
* `GField.resampleKernelProd h`: the product of the resampling kernels `resampleKernel (B i) (κ i)`,
  `i ∈ I`, in the monoid `Kernel (GField G m) (GField G m)` (composition), which does not depend on
  the order since its factors commute (`GField.resampleKernel_comp_comm`).

## Main statements

* `GField.resampleKernelProd_insert`, `GField.resampleKernelProd_insert'`: the product over
  `insert i I` is the resampling on `B i` after, or before, the product over `I`.
* `GField.resampleKernelProd_apply_eq_const`: **every kernel is read at the field before the
  resampling**: at a field `V` the product is that of the resamplings with the constant laws
  `κ i V`.
* `GField.isSFiniteKernel_resampleKernelProd`, `GField.isFiniteKernel_resampleKernelProd`,
  `GField.isMarkovKernel_resampleKernelProd`: the product of s-finite (finite, Markov) resamplings
  is s-finite (finite, Markov).
* `GField.stronglyMeasurable_integral_glue`, `GField.norm_integral_glue_le`: the average
  `V ↦ ∫ f(glue v V) dκ(V)(v)` of a bounded strongly measurable function is bounded and strongly
  measurable.
* `GField.integral_comp_resampleKernel`: the Bochner integral against a resampling kernel after a
  kernel `K`, as an iterated integral.

## Implementation notes

The product is `Finset.noncommProd` in Mathlib's `Monoid (Kernel α α)`, whose multiplication is the
composition `η * κ = η ∘ₖ κ` (`κ` first).  There is no `Kernel.pi` in this Mathlib; the product of
the resampling kernels avoids both a glue of a family of values and `Measure.pi` over a finite set
of indices with dependent value types.

## References

* Core, `def:r-operation`(iv) and the remark after it, `lem:r-term`, `eq:r-term`.
-/

open MeasureTheory ProbabilityTheory Finset

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

namespace GField

variable {N m : ℕ} {G : GaugeGroup N} {ι : Type*}

/-! ### Disjoint resamplings -/

section Disjoint

/-- **The resamplings on the sets of bonds `B i` with the kernels `κ i`, `i ∈ I`, are disjoint**:
the sets are pairwise disjoint, and the kernel `κ i` does not read the field on the set `B j` of
another member.  Then the resamplings commute (`resampleKernel_comp_comm`), and their product is
order-free (`resampleKernelProd`).  For the Core's operation `𝐑` these are the boxes `Λ_X` of the
small and old components `X ∈ 𝒳` with the laws `ν̄_X` and `ν_X` (`Label.boxResampleKernelProd`). -/
structure DisjointResamplings (I : Finset ι) (B : ι → Finset (Fin 4 × Site m))
    (κ : (i : ι) → Kernel (GField G m) (B i → G.carrier)) : Prop where
  /-- The sets of bonds are pairwise disjoint. -/
  pairwiseDisjoint : (I : Set ι).PairwiseDisjoint B
  /-- The kernel of a member does not read the field on the set of another member. -/
  glue_eq : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ v V, κ i (glue (B j) v V) = κ i V

variable {I J : Finset ι} {B : ι → Finset (Fin 4 × Site m)}
  {κ : (i : ι) → Kernel (GField G m) (B i → G.carrier)}

/-- A subfamily of disjoint resamplings is disjoint. -/
theorem DisjointResamplings.mono (h : DisjointResamplings I B κ) (hJ : J ⊆ I) :
    DisjointResamplings J B κ :=
  ⟨h.pairwiseDisjoint.subset (coe_subset.2 hJ), fun i hi j hj ↦ h.glue_eq i (hJ hi) j (hJ hj)⟩

/-- **Disjoint sets of bonds with laws which read no field are disjoint resamplings.** -/
theorem disjointResamplings_const (hB : (I : Set ι).PairwiseDisjoint B)
    (μ : (i : ι) → Measure (B i → G.carrier)) :
    DisjointResamplings I B fun i ↦ Kernel.const (GField G m) (μ i) :=
  ⟨hB, fun _ _ _ _ _ _ _ ↦ rfl⟩

/-- **The laws of disjoint resamplings frozen at a field `V`**, the constant kernels `κ i V`, are
disjoint resamplings. -/
theorem DisjointResamplings.const (h : DisjointResamplings I B κ) (V : GField G m) :
    DisjointResamplings I B fun i ↦ Kernel.const (GField G m) (κ i V) :=
  disjointResamplings_const h.pairwiseDisjoint _

variable [∀ i, IsSFiniteKernel (κ i)]

/-- **Disjoint resamplings commute** (`resampleKernel_comp_comm`). -/
theorem DisjointResamplings.commute (h : DisjointResamplings I B κ) :
    (I : Set ι).Pairwise fun i j ↦
      Commute (resampleKernel (B i) (κ i)) (resampleKernel (B j) (κ j)) :=
  fun i hi j hj hij ↦ resampleKernel_comp_comm (κ i) (κ j) (h.pairwiseDisjoint hi hj hij)
    (h.glue_eq i hi j hj hij) (h.glue_eq j hj i hi hij.symm)

end Disjoint

/-! ### The product of disjoint resamplings -/

section Prod

variable {I : Finset ι} {B : ι → Finset (Fin 4 × Site m)}
  {κ : (i : ι) → Kernel (GField G m) (B i → G.carrier)} [∀ i, IsSFiniteKernel (κ i)]

/-- **The product of disjoint resamplings** (Core, `def:r-operation`(iv), `eq:r-term`): the
resamplings on the sets `B i` with the kernels `κ i`, `i ∈ I`, applied in turn, in any order
(`DisjointResamplings.commute`).  Every kernel is read at the field before the product
(`resampleKernelProd_apply_eq_const`). -/
noncomputable def resampleKernelProd (h : DisjointResamplings I B κ) :
    Kernel (GField G m) (GField G m) :=
  I.noncommProd (fun i ↦ resampleKernel (B i) (κ i)) h.commute

/-- The product over no set of bonds is the identity kernel. -/
@[simp]
theorem resampleKernelProd_empty (h : DisjointResamplings (∅ : Finset ι) B κ) :
    resampleKernelProd h = Kernel.id :=
  noncommProd_empty _ _

variable {i : ι}

/-- **The product over `insert i I`** is the resampling on `B i` after the product over `I`, for
`i ∉ I`. -/
theorem resampleKernelProd_insert [DecidableEq ι] (hi : i ∉ I)
    (h : DisjointResamplings (insert i I) B κ) :
    resampleKernelProd h =
      resampleKernel (B i) (κ i) ∘ₖ resampleKernelProd (h.mono (subset_insert i I)) :=
  noncommProd_insert_of_notMem _ _ _ _ hi

/-- **The product over `insert i I`** is the product over `I` after the resampling on `B i`, for
`i ∉ I`. -/
theorem resampleKernelProd_insert' [DecidableEq ι] (hi : i ∉ I)
    (h : DisjointResamplings (insert i I) B κ) :
    resampleKernelProd h =
      resampleKernelProd (h.mono (subset_insert i I)) ∘ₖ resampleKernel (B i) (κ i) :=
  noncommProd_insert_of_notMem' _ _ _ _ hi

/-- The product over one set of bonds is its resampling. -/
@[simp]
theorem resampleKernelProd_singleton (h : DisjointResamplings {i} B κ) :
    resampleKernelProd h = resampleKernel (B i) (κ i) :=
  noncommProd_singleton _ _

/-- **The product depends on the kernels of the members only.** -/
theorem resampleKernelProd_congr {κ' : (i : ι) → Kernel (GField G m) (B i → G.carrier)}
    [∀ i, IsSFiniteKernel (κ' i)] (h : DisjointResamplings I B κ)
    (h' : DisjointResamplings I B κ') (hκ : ∀ i ∈ I, κ i = κ' i) :
    resampleKernelProd h = resampleKernelProd h' :=
  noncommProd_congr rfl (fun i hi ↦ by rw [hκ i hi]) _

/-- **The product of s-finite resamplings is an s-finite kernel.** -/
instance isSFiniteKernel_resampleKernelProd (h : DisjointResamplings I B κ) :
    IsSFiniteKernel (resampleKernelProd h) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [resampleKernelProd_empty]; infer_instance
  | insert i I hi ih =>
    have := ih (h.mono (subset_insert i I))
    rw [resampleKernelProd_insert hi]
    infer_instance

/-- **The product of finite resamplings is a finite kernel.** -/
instance isFiniteKernel_resampleKernelProd [∀ i, IsFiniteKernel (κ i)]
    (h : DisjointResamplings I B κ) : IsFiniteKernel (resampleKernelProd h) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [resampleKernelProd_empty]; infer_instance
  | insert i I hi ih =>
    have := ih (h.mono (subset_insert i I))
    rw [resampleKernelProd_insert hi]
    infer_instance

/-- **The product of Markov resamplings is a Markov kernel.** -/
instance isMarkovKernel_resampleKernelProd [∀ i, IsMarkovKernel (κ i)]
    (h : DisjointResamplings I B κ) : IsMarkovKernel (resampleKernelProd h) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [resampleKernelProd_empty]; infer_instance
  | insert i I hi ih =>
    have := ih (h.mono (subset_insert i I))
    rw [resampleKernelProd_insert hi]
    infer_instance

/-- **Every kernel of a product of disjoint resamplings is read at the field before the
product** (Core, `eq:r-term`: the laws `ν̄_X(·; p^out(s))` and `ν_Y(·; p^out(s))` are all read at
the old field; that they read only the field off their own box is `Label.boxMeanKernel_congr`,
`Label.boxMeanGaugeKernel_congr`): at a field `V`, the product is that of the resamplings with the
constant laws `κ i V`.  The resamplings of the other members change the field on their own sets
only, which `κ i` does not read. -/
theorem resampleKernelProd_apply_eq_const (h : DisjointResamplings I B κ) (V : GField G m) :
    resampleKernelProd h V = resampleKernelProd (h.const V) V := by
  classical
  induction I using Finset.induction_on generalizing V with
  | empty => simp
  | insert i I hi ih =>
    have hI := h.mono (subset_insert i I)
    have hIc := (h.const V).mono (subset_insert i I)
    -- the resampling on `B i` does not change the laws of the members of `I`
    have key (v : B i → G.carrier) : resampleKernelProd hI (glue (B i) v V) =
        resampleKernelProd hIc (glue (B i) v V) := by
      rw [ih hI, resampleKernelProd_congr (hI.const _) hIc fun j hj ↦ by
        rw [h.glue_eq j (mem_insert_of_mem hj) i (mem_insert_self i I)
          (ne_of_mem_of_not_mem hj hi)]]
    rw [resampleKernelProd_insert' hi, resampleKernelProd_insert' hi]
    refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
    rw [Kernel.lintegral_comp _ _ _ hg, Kernel.lintegral_comp _ _ _ hg, resampleKernel_apply,
      resampleKernel_apply, Kernel.const_apply, lintegral_map hg.lintegral_kernel
        (measurable_glue_left V), lintegral_map hg.lintegral_kernel (measurable_glue_left V)]
    simp only [key]

end Prod

/-! ### Integrals against a resampling -/

section Integral

variable {B : Finset (Fin 4 × Site m)} (κ : Kernel (GField G m) (B → G.carrier))
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : GField G m → E}

/-- **The average of a strongly measurable function over the resampled values is strongly
measurable** in the field: `V ↦ ∫ f(glue v V) dκ(V)(v)`, for an s-finite kernel. -/
theorem stronglyMeasurable_integral_glue [IsSFiniteKernel κ] (hf : StronglyMeasurable f) :
    StronglyMeasurable fun V ↦ ∫ v, f (glue B v V) ∂κ V :=
  StronglyMeasurable.integral_kernel_prod_right (f := fun V v ↦ f (glue B v V))
    (hf.comp_measurable measurable_glue_swap)

/-- **The average of a bounded function over the resampled values is bounded**, for a finite
kernel: by the bound of the function times the bound of the masses of the kernel. -/
theorem norm_integral_glue_le [IsFiniteKernel κ] {c : ℝ} (hfc : ∀ W, ‖f W‖ ≤ c)
    (V : GField G m) : ‖∫ v, f (glue B v V) ∂κ V‖ ≤ max c 0 * κ.bound.toReal := by
  refine (norm_integral_le_of_norm_le_const
    (.of_forall fun v ↦ (hfc _).trans (le_max_left c 0))).trans ?_
  exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono κ.bound_ne_top
    (Kernel.measure_le_bound κ V Set.univ)) (le_max_right c 0)

/-- **The Bochner integral against a resampling kernel after a kernel `K`**: resampling `W` drawn
from `K a` on `B` with `κ` integrates a strongly measurable `f`, integrable for the composite, to
`∫ ∫ f(glue v W) dκ(W)(v) dK(a)(W)`, for s-finite kernels. -/
theorem integral_comp_resampleKernel [IsSFiniteKernel κ] {α : Type*} [MeasurableSpace α]
    (K : Kernel α (GField G m)) [IsSFiniteKernel K] (a : α) (hf : StronglyMeasurable f)
    (hi : Integrable f ((resampleKernel B κ ∘ₖ K) a)) :
    ∫ W', f W' ∂(resampleKernel B κ ∘ₖ K) a = ∫ W, ∫ v, f (glue B v W) ∂κ W ∂K a := by
  rw [Kernel.integral_comp hi]
  refine integral_congr_ae (.of_forall fun W ↦ ?_)
  dsimp only
  rw [resampleKernel_apply, integral_map (measurable_glue_left W).aemeasurable
    hf.aestronglyMeasurable]

end Integral

end GField

end WilsonLoop

end CoreLean
