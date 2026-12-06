import CoreLean.WilsonLoop.Proof.Haar
import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.ProductPi

/-!
# Restricting and gluing gauge fields along a set of bonds

A gauge field `V` on a lattice is an element of `G` for every positive bond `(μ, x)`.  For a set
`B` of positive bonds, `V` splits into its values on `B` and its values on the other bonds, and
two fields can be glued: the field equal to `v` on `B` and to `w` elsewhere.  The product of the
Haar measures over the bonds splits accordingly into the product over `B` and the product over
the other bonds.

The construction occurs throughout the Core: the extension of a field on the bonds of a support
by a background (`CoreLean.WilsonLoop.SupportField.extend`, which is `glue` along `bondsIn D`),
upstream's `CoreLean.supportedConfigValue` (the extension by the identity), and the operations
of the terms of a density, which act as the identity on the block field near their domain (Core,
`def:density`(iv)).

## Main definitions

* `CoreLean.WilsonLoop.GField.restrict B V`: the values of `V` on the bonds of `B`.
* `CoreLean.WilsonLoop.GField.glue B v w`: the field equal to `v` on `B` and to `w` elsewhere.
* `CoreLean.WilsonLoop.GField.splitEquiv B`: the measurable equivalence between the gauge fields
  and the pairs (field on `B`, field on the complement of `B`), Mathlib's
  `MeasurableEquiv.piEquivPiSubtypeProd` after uncurrying.

## Main results

* `GField.restrict_glue`, `GField.glue_restrict`: restriction and gluing are inverse.
* `GField.glue_eq_splitEquiv_symm`: gluing is the inverse of the splitting.
* `GField.measurable_glue`, `GField.measurable_restrict`, `GField.continuous_glue`,
  `GField.continuous_restrict`.
* `GField.measurePreserving_splitEquiv`: the product `dU` of the Haar measures is the product of
  the products over `B` and over its complement.
-/

open MeasureTheory

namespace CoreLean

namespace WilsonLoop

namespace GField

variable {N m : ℕ} {G : GaugeGroup N} (B : Finset (Fin 4 × Site m))

/-- The values of a gauge field on the positive bonds of `B`. -/
def restrict (V : GField G m) : B → G.carrier := fun b ↦ V b.1.1 b.1.2

/-- The gauge field equal to `v` on the bonds of `B` and to `w` on the other bonds. -/
def glue (v : B → G.carrier) (w : GField G m) : GField G m :=
  fun μ x ↦ if h : (μ, x) ∈ B then v ⟨(μ, x), h⟩ else w μ x

variable {B}

@[simp]
theorem restrict_apply (V : GField G m) (b : B) : restrict B V b = V b.1.1 b.1.2 := rfl

@[simp]
theorem glue_of_mem {v : B → G.carrier} {w : GField G m} {μ : Fin 4} {x : Site m}
    (h : (μ, x) ∈ B) : glue B v w μ x = v ⟨(μ, x), h⟩ := by
  simp [glue, h]

@[simp]
theorem glue_of_notMem {v : B → G.carrier} {w : GField G m} {μ : Fin 4} {x : Site m}
    (h : (μ, x) ∉ B) : glue B v w μ x = w μ x := by
  simp [glue, h]

@[simp]
theorem restrict_glue (v : B → G.carrier) (w : GField G m) : restrict B (glue B v w) = v := by
  funext b
  exact glue_of_mem b.2

@[simp]
theorem glue_restrict (V : GField G m) : glue B (restrict B V) V = V := by
  funext μ x
  by_cases h : (μ, x) ∈ B
  · rw [glue_of_mem h]; rfl
  · rw [glue_of_notMem h]

/-- Gluing reads the second field only off `B`. -/
theorem glue_congr_right (v : B → G.carrier) {w w' : GField G m}
    (h : ∀ μ x, (μ, x) ∉ B → w μ x = w' μ x) : glue B v w = glue B v w' := by
  funext μ x
  by_cases hb : (μ, x) ∈ B
  · rw [glue_of_mem hb, glue_of_mem hb]
  · rw [glue_of_notMem hb, glue_of_notMem hb, h μ x hb]

variable (B) in
/-- **The splitting of a gauge field along `B`**: its values on the bonds of `B` and on the
other bonds.  It is Mathlib's `MeasurableEquiv.piEquivPiSubtypeProd` for the uncurried field. -/
noncomputable def splitEquiv : GField G m ≃ᵐ (B → G.carrier) × ({b // b ∉ B} → G.carrier) :=
  (MeasurableEquiv.curry (Fin 4) (Site m) G.carrier).symm.trans
    (MeasurableEquiv.piEquivPiSubtypeProd (fun _ ↦ G.carrier) (· ∈ B))

theorem splitEquiv_apply (V : GField G m) :
    splitEquiv B V = (restrict B V, fun b ↦ V b.1.1 b.1.2) := rfl

/-- Gluing is the inverse of the splitting. -/
theorem glue_eq_splitEquiv_symm (v : B → G.carrier) (w : GField G m) :
    glue B v w = (splitEquiv B).symm (v, fun b ↦ w b.1.1 b.1.2) := rfl

variable (B) in
theorem measurable_restrict : Measurable (restrict B : GField G m → B → G.carrier) :=
  measurable_fst.comp (splitEquiv B).measurable

variable (B) in
/-- The gluing is measurable in the pair of fields. -/
theorem measurable_glue :
    Measurable fun p : (B → G.carrier) × GField G m ↦ glue B p.1 p.2 := by
  simp_rw [glue_eq_splitEquiv_symm]
  refine (splitEquiv B).symm.measurable.comp (measurable_fst.prodMk ?_)
  exact Measurable.of_eval fun b : {b // b ∉ B} ↦ (measurable_pi_apply b.1.2).comp
    ((measurable_pi_apply b.1.1).comp measurable_snd)

variable (B) in
/-- The restriction to `B` is continuous. -/
theorem continuous_restrict : Continuous (restrict B : GField G m → B → G.carrier) :=
  continuous_pi fun b ↦ (continuous_apply b.1.2).comp (continuous_apply b.1.1)

variable (B) in
/-- The gluing is continuous in the pair of fields. -/
theorem continuous_glue : Continuous fun p : (B → G.carrier) × GField G m ↦ glue B p.1 p.2 :=
  continuous_pi fun μ ↦ continuous_pi fun x ↦ by
    by_cases h : (μ, x) ∈ B
    · simp only [glue_of_mem h]
      fun_prop
    · simp only [glue_of_notMem h]
      fun_prop

variable (B) in
/-- The gluing is continuous in the field on `B`. -/
theorem continuous_glue_left (w : GField G m) : Continuous fun v : B → G.carrier ↦ glue B v w :=
  (continuous_glue B).comp (continuous_id.prodMk continuous_const)

variable (G) in
/-- **The splitting of the Haar measure** along a set `B` of bonds: under `splitEquiv B`, the
product `dU` of the Haar measures over the bonds is the product of the products over `B` and over
its complement. -/
theorem measurePreserving_splitEquiv [CompactSpace G.carrier] [NeZero m]
    (B : Finset (Fin 4 × Site m)) :
    MeasurePreserving (splitEquiv B) (haarField G m)
      ((Measure.pi fun _ : B ↦ haar G).prod (Measure.pi fun _ : {b // b ∉ B} ↦ haar G)) := by
  have h₁ : MeasurePreserving (MeasurableEquiv.curry (Fin 4) (Site m) G.carrier).symm
      (haarField G m) (Measure.pi fun _ : Fin 4 × Site m ↦ haar G) :=
    (measurePreserving_curry fun (_ : Fin 4) (_ : Site m) ↦ haar G).symm _
  have h₂ := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin 4 × Site m ↦ haar G) (· ∈ B)
  convert h₂.comp h₁ using 2
  · rfl
  · have key : ∀ i₁ i₂ : Fintype B,
        @Measure.pi _ (fun _ ↦ G.carrier) i₁ _ (fun _ ↦ haar G) =
          @Measure.pi _ (fun _ ↦ G.carrier) i₂ _ (fun _ ↦ haar G) := fun i₁ i₂ ↦ by
      obtain rfl : i₁ = i₂ := Subsingleton.elim _ _
      rfl
    exact key _ _

end GField

end WilsonLoop

end CoreLean
