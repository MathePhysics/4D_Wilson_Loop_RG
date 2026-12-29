module

public import CoreLean.WilsonLoop.Lattice.GlueIntegral
public import CoreLean.WilsonLoop.Lattice.ResampleProd

/-!
# Disjoint resamplings with laws which have densities

`lem:r-term` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) resamples the field in the
boxes `Λ_X` of the treated components at once, and by `lem:box-slice` the law of a box has a density
with respect to a product measure, `w^r_X/𝒩^r_X` with respect to the Haar measure
(`eq:box-density`).  So the field after the operation is that before it with **independent** values
on the bonds of all the boxes, and the product of the densities is read at the new field.  This
file proves it for a finite family of disjoint sets of bonds `B i` and laws `κ i` with densities
`w i`.

## Main statements

* `GField.resampleKernelProd_apply_eq_withDensity`: the law of the field after the resamplings.

## References

* Core, `lem:box-slice`, `lem:r-term`, `eq:r-term`, `eq:box-density`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

open scoped ENNReal

namespace CoreLean

namespace WilsonLoop

namespace GField

variable {N m : ℕ} {G : GaugeGroup N} {ι : Type*} {I : Finset ι} {B : ι → Finset (Fin 4 × Site m)}
  {κ : (i : ι) → Kernel (GField G m) (B i → G.carrier)} [∀ i, IsSFiniteKernel (κ i)]
  {μ : Fin 4 × Site m → Measure G.carrier} [∀ b, SigmaFinite (μ b)]
  {w : ι → GField G m → ℝ≥0∞}

/-- **The law of the field after disjoint resamplings whose laws have densities** (Core,
`lem:r-term` with `lem:box-slice`): if the law `κ i V` has with respect to the product of the
measures `μ b`, `b ∈ B i`, the density `w i`, read at the field glued from the new values and `V`,
and `w i` does not read the field on the sets of the other members, then the product of the
resamplings at `V` draws independent values on all the sets, with the laws `μ b`, and has the
density `∏ w i` at the new field. -/
theorem resampleKernelProd_apply_eq_withDensity
    (h : DisjointResamplings I B κ) (hw : ∀ i ∈ I, Measurable (w i))
    (hwB : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ v V, w i (glue (B j) v V) = w i V)
    (hκ : ∀ i ∈ I, ∀ V, κ i V =
      (Measure.pi fun b : B i ↦ μ b).withDensity fun v ↦ w i (glue (B i) v V))
    (V : GField G m) :
    resampleKernelProd h V =
      ((Measure.pi fun b : I.biUnion B ↦ μ b).map fun v ↦ glue (I.biUnion B) v V).withDensity
        fun W ↦ ∏ i ∈ I, w i W := by
  classical
  refine Measure.ext_of_lintegral _ fun g hg ↦ ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ (Finset.measurable_fun_prod _ hw) hg,
    lintegral_map ((Finset.measurable_fun_prod _ hw).mul hg) (measurable_glue_left V)]
  induction I using Finset.induction_on generalizing g with
  | empty =>
    have hV (v : ↥((∅ : Finset ι).biUnion B) → G.carrier) : glue _ v V = V :=
      funext₂ fun ν x ↦ glue_of_notMem (by simp)
    have hE : IsEmpty ↥((∅ : Finset ι).biUnion B) := ⟨fun b ↦ by simpa using b.2⟩
    simp only [resampleKernelProd_empty, Kernel.id_apply, lintegral_dirac' V hg, hV,
      lintegral_const, Pi.mul_apply, prod_empty, one_mul, Measure.pi_univ, univ_eq_empty, mul_one]
  | insert i I hi ih =>
    have hI : ∀ j ∈ I, j ∈ insert i I := fun j ↦ mem_insert_of_mem
    have hi' := mem_insert_self i I
    have hd : Disjoint (I.biUnion B) (B i) := (disjoint_biUnion_left _ _ _).2 fun j hj ↦
      h.pairwiseDisjoint (hI j hj) hi' (ne_of_mem_of_not_mem hj hi)
    have hU : (insert i I).biUnion B = I.biUnion B ∪ B i := by rw [biUnion_insert, union_comm]
    rw [resampleKernelProd_insert hi, Kernel.lintegral_comp _ _ _ hg,
      ih (h.mono (subset_insert i I)) (fun j hj ↦ hw j (hI j hj))
        (fun j hj k hk ↦ hwB j (hI j hj) k (hI k hk)) (fun j hj ↦ hκ j (hI j hj)) _
          hg.lintegral_kernel, hU,
      lintegral_glue_union μ hd V ((Finset.measurable_fun_prod _ hw).mul hg)]
    refine lintegral_congr fun v ↦ ?_
    simp only [Pi.mul_apply]
    set W := glue (I.biUnion B) v V
    have hgW : Measurable fun v' ↦ g (glue (B i) v' W) := hg.comp (measurable_glue_left W)
    have hwW : Measurable fun v' ↦ w i (glue (B i) v' W) :=
      (hw i hi').comp (measurable_glue_left W)
    rw [resampleKernel_apply, lintegral_map hg (measurable_glue_left W), hκ i hi',
      lintegral_withDensity_eq_lintegral_mul _ hwW hgW,
      ← lintegral_const_mul _ (hwW.mul hgW)]
    refine lintegral_congr fun v' ↦ ?_
    simp only [Pi.mul_apply]
    rw [prod_insert hi, prod_congr rfl fun j hj ↦
      hwB j (hI j hj) i hi' (ne_of_mem_of_not_mem hj hi) v' W]
    ring

end GField

end WilsonLoop

end CoreLean
