module

public import Mathlib.RingTheory.Idempotents
public import CoreLean.WilsonLoop.ForMathlib.Algebra.DirectSum.LinearMap

@[expose] public section

/-!
# Complete orthogonal idempotents: sums over fibres, and the decomposition of a module

Facts about complete families of orthogonal idempotents (`CompleteOrthogonalIdempotents`):

* summing the members of such a family over the fibres of a map `π : I → J` gives again such a
  family, indexed by `J` (`CompleteOrthogonalIdempotents.sum_fiberwise`);
* a complete family of orthogonal idempotent endomorphisms `e i` of a module `M` splits `M` into
  the internal direct sum of their ranges (`CompleteOrthogonalIdempotents.isInternal_range`); an
  endomorphism which commutes with every `e i` maps each range into itself, and its determinant is
  the product of the determinants of its restrictions
  (`CompleteOrthogonalIdempotents.det_eq_prod_det_restrict`).  The range of the sum of the `e i`
  over a finite set is the supremum of their ranges (`OrthogonalIdempotents.range_sum`).

## Main statements

* `OrthogonalIdempotents.sum_fiberwise`, `CompleteOrthogonalIdempotents.sum_fiberwise`.
* `OrthogonalIdempotents.range_sum`, `CompleteOrthogonalIdempotents.isInternal_range`.
* `Commute.mapsTo_range`, `LinearMap.det_restrict_eq_one_of_eq_zero`,
  `CompleteOrthogonalIdempotents.det_eq_prod_det_restrict`.

## Implementation notes

Mathlib candidates for `Mathlib/RingTheory/Idempotents.lean`.  That a vector lies in the range of
an idempotent `p` exactly when `p` fixes it is Mathlib's `LinearMap.IsIdempotentElem.mem_range_iff`.
They carry the decomposition of the fields on a torus into Bloch cosets (Supplement
`S-sec:symbols`, "Cosets"; `ForMathlib/RepresentationTheory/Isotypic.lean`,
`ForMathlib/RepresentationTheory/Bloch.lean`).
-/

open Finset

section Fiberwise

variable {R I J : Type*} [Semiring R] {e : I → R} [Fintype I] [DecidableEq J] (π : I → J)

/-- The sums of orthogonal idempotents over the fibres of a map are orthogonal idempotents. -/
theorem OrthogonalIdempotents.sum_fiberwise (he : OrthogonalIdempotents e) :
    OrthogonalIdempotents fun j ↦ ∑ i with π i = j, e i where
  idem _ := he.isIdempotentElem_sum
  ortho j j' hjj' := by
    simp only [sum_mul_sum]
    refine sum_eq_zero fun i hi ↦ sum_eq_zero fun i' hi' ↦ he.ortho ?_
    rintro rfl
    exact hjj' ((mem_filter.1 hi).2.symm.trans (mem_filter.1 hi').2)

/-- **The sums of a complete family of orthogonal idempotents over the fibres of a map** form a
complete family of orthogonal idempotents. -/
theorem CompleteOrthogonalIdempotents.sum_fiberwise [Fintype J]
    (he : CompleteOrthogonalIdempotents e) :
    CompleteOrthogonalIdempotents fun j ↦ ∑ i with π i = j, e i where
  toOrthogonalIdempotents := he.toOrthogonalIdempotents.sum_fiberwise π
  complete := by rw [Finset.sum_fiberwise, he.complete]

end Fiberwise

/-! ### The decomposition of a module -/

section Module

namespace OrthogonalIdempotents

variable {R M I : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {e : I → Module.End R M}

/-- **The range of a sum of orthogonal idempotent endomorphisms** is the supremum of their
ranges. -/
theorem range_sum (he : OrthogonalIdempotents e) (s : Finset I) :
    LinearMap.range (∑ i ∈ s, e i) = ⨆ i ∈ s, LinearMap.range (e i) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi ↦ ?_)
  · rintro _ ⟨v, rfl⟩
    rw [LinearMap.sum_apply]
    exact Submodule.sum_mem _ fun i hi ↦ le_biSup (fun i ↦ LinearMap.range (e i)) hi ⟨v, rfl⟩
  · have : (∑ j ∈ s, e j) * e i = e i := by
      classical
      simp [Finset.sum_mul, he.mul_eq, hi]
    rw [← this, Module.End.mul_eq_comp]
    exact LinearMap.range_comp_le_range _ _

end OrthogonalIdempotents

/-- **An endomorphism which commutes with `p` maps the range of `p` into itself.** -/
theorem Commute.mapsTo_range {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]
    {f p : Module.End R M} (h : Commute f p) :
    Set.MapsTo f (LinearMap.range p) (LinearMap.range p) := by
  rintro _ ⟨w, rfl⟩
  exact ⟨f w, congr($(h.eq.symm) w)⟩

/-- The restriction of an endomorphism to the range of the zero map has determinant `1`: the
blocks of the vanishing members of a family of idempotents do not contribute to
`CompleteOrthogonalIdempotents.det_eq_prod_det_restrict`. -/
theorem LinearMap.det_restrict_eq_one_of_eq_zero {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] {f p : Module.End R M} (hp : p = 0)
    (h : Set.MapsTo f (LinearMap.range p) (LinearMap.range p)) :
    LinearMap.det (f.restrict h) = 1 := by
  have : Subsingleton (LinearMap.range p) := by
    rw [hp, LinearMap.range_zero]
    infer_instance
  exact LinearMap.det_eq_one_of_subsingleton _

namespace CompleteOrthogonalIdempotents

section Ring

variable {R M I : Type*} [Ring R] [AddCommGroup M] [Module R M] {e : I → Module.End R M}

/-- **A complete family of orthogonal idempotent endomorphisms splits the module** into the
internal direct sum of their ranges. -/
theorem isInternal_range [Fintype I] [DecidableEq I] (he : CompleteOrthogonalIdempotents e) :
    DirectSum.IsInternal fun i ↦ LinearMap.range (e i) := by
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top ?_ ?_
  · refine fun i ↦ Submodule.disjoint_def.2 fun v hv hv' ↦ ?_
    have hker : ⨆ j ≠ i, LinearMap.range (e j) ≤ LinearMap.ker (e i) :=
      iSup₂_le fun j hji ↦ LinearMap.range_le_ker_iff.2 (he.ortho hji.symm)
    rw [← (LinearMap.IsIdempotentElem.mem_range_iff (he.idem i)).1 hv]
    exact hker hv'
  · refine eq_top_iff.2 fun v _ ↦ ?_
    rw [show v = ∑ i, e i v by rw [← LinearMap.sum_apply, he.complete, one_apply_eq_self]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.mem_iSup_of_mem i ⟨v, rfl⟩

end Ring

section CommRing

variable {R M I : Type*} [CommRing R] [AddCommGroup M] [Module R M] {e : I → Module.End R M}

/-- **The determinant of an endomorphism which commutes with a complete family of orthogonal
idempotents** is the product of the determinants of its restrictions to their ranges. -/
theorem det_eq_prod_det_restrict [Fintype I] (he : CompleteOrthogonalIdempotents e)
    [∀ i, Module.Finite R (LinearMap.range (e i))] [∀ i, Module.Free R (LinearMap.range (e i))]
    {f : Module.End R M} (hf : ∀ i, Commute f (e i)) :
    LinearMap.det f = ∏ i, LinearMap.det (f.restrict (hf i).mapsTo_range) := by
  classical
  exact LinearMap.det_eq_prod_det_restrict he.isInternal_range _

end CommRing

end CompleteOrthogonalIdempotents

end Module
