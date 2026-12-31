module

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Defects of compositions of continuous linear maps

`ContinuousLinearMap.comp_sub_comp_eq_add` splits the defect of a composite into the defects
of its factors. It gives the product rule used in the Supplement, `lem:two-run-calculus`(i),
including the contribution of an outer multiplier that does not commute with the comparison.
-/

@[expose] public section

namespace ContinuousLinearMap

/-- The difference between the two paths around a pair of adjacent squares is the sum of
the differences around each square, composed with the remaining map on the appropriate side. -/
theorem comp_sub_comp_eq_add {𝕜 A B C D E F : Type*} [Ring 𝕜]
    [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] [Module 𝕜 A]
    [TopologicalSpace B] [AddCommGroup B] [Module 𝕜 B]
    [TopologicalSpace C] [AddCommGroup C] [IsTopologicalAddGroup C] [Module 𝕜 C]
    [TopologicalSpace D] [AddCommGroup D] [Module 𝕜 D]
    [TopologicalSpace E] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace F] [AddCommGroup F] [Module 𝕜 F]
    (P : B →L[𝕜] A) (Q : D →L[𝕜] C) (R : F →L[𝕜] E)
    (a : C →L[𝕜] A) (b : D →L[𝕜] B) (u : E →L[𝕜] C) (v : F →L[𝕜] D) :
    P.comp (b.comp v) - (a.comp u).comp R =
      (P.comp b - a.comp Q).comp v + a.comp (Q.comp v - u.comp R) := by
  simp only [sub_comp, comp_sub, comp_assoc, sub_add_sub_cancel]

end ContinuousLinearMap
