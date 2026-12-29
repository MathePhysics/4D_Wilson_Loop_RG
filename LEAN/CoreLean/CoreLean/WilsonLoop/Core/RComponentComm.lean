module

public import CoreLean.WilsonLoop.Core.CubeTestLocality
public import CoreLean.WilsonLoop.Core.RComponent
public import CoreLean.WilsonLoop.Lattice.ResampleDensity

/-!
# The operations `𝐑_X` of different components commute

The operation `𝐑_X τ = χ_n(X^{∼-6}) 𝐑̄'_X τ + (1 - χ_n(X^{∼-6})) 𝐑'_X τ` of a small and old
component `X` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`(iii),
`eq:r-component`) resamples the field on the bonds with an end in the box `Λ_X` and weighs it by
the test function `χ_n(X^{∼-6})`.  The Core remarks after `def:r-operation` that "the operations of
different components commute, since the measure `ν_X` depends on the field in `X` only".  The
resamplings of the boxes commute (`Label.toMeasure_boxResampleTerm_comm`,
`Label.resample_boxKernelAt_comm`); this file adds that the weights do not see the other box, and
concludes.

* **The weight reads the field in `X` only.**  For a cube `□` of `𝗌_n` in `X^{∼-6}`, the set
  `□^{∼4}` lies in `X`, and the test `f_□` reads the field on `□^{∼4}` only (`lem:box-tests`,
  `cubeTest_congr`); so `χ_n(X^{∼-6})` reads the field on the bonds within `X`
  only (`Label.componentTest_congr`), and does not see the box of another component
  (`Label.componentWeight_glue_of_disjoint`).
* **On terms.**  Multiplying by a function of the block field which does not read `B` commutes with
  the resampling on `B` (`ExpansionTerm.resample_mulBlock`); so `𝐑_X 𝐑_Y` is, part by part, the
  resampling of both boxes weighted by `χ_X χ_Y` (`Label.rComponentTerm_rComponentTerm`), and the
  parts commute on the complex measures and on the measures
  (`Label.complexIntegral_rComponentTerm_comm`, `Label.toMeasure_rComponentTerm_comm`).
* **On measures.**  The resampling commutes with a density which does not read `B`
  (`GField.resample_withDensity`), and `𝐑_X` is additive (`Label.rComponent_add`); so `𝐑_X 𝐑_Y`
  is the sum over the four parts (`Label.rComponent_rComponent`), and `𝐑_X 𝐑_Y = 𝐑_Y 𝐑_X`
  (`Label.rComponent_comm`).

## Main statements

* `Label.componentTest_congr`, `Label.componentWeight_congr`,
  `Label.componentWeight_glue_of_disjoint`: `χ_n(X^{∼-6})` reads the field on the bonds within `X`
  only.
* `Label.boxNormaliser_glue_of_disjoint`: so does the normaliser `𝒩^r_X`.
* `Label.boxResampleTerm_mulBlock`, `Label.rComponentTerm_rComponentTerm`: a part of `𝐑_X 𝐑_Y` on
  a term is the term resampled on both boxes and weighted by both weights.
* `Label.complexIntegral_rComponentTerm_comm`, `Label.toMeasure_rComponentTerm_comm`: the parts of
  `𝐑_X` and `𝐑_Y` commute on terms (the remark after `def:r-operation`).
* `Label.rComponent_add`, `Label.rComponent_sum`, `Label.rComponentEnd`: `𝐑_X` is additive on
  measures, an additive endomorphism of the measures.
* `Label.rComponent_rComponent`, `Label.rComponent_comm`, `Label.commute_rComponentEnd`:
  `𝐑_X 𝐑_Y` is the sum of its four parts, and `𝐑_X` and `𝐑_Y` commute, on every measure and as
  endomorphisms (the remark after `def:r-operation`).

## Implementation notes

The parts of `𝐑_X 𝐑_Y` and of `𝐑_Y 𝐑_X` on a term are terms with different fields (the values on
`Λ_Y` and then on `Λ_X`, or the other way), so they commute through their complex measures and
measures only.  No hypothesis on the softness `κ_s` is needed, the test function `χ_n(X^{∼-6})`
being measurable for every `κ_s` (`measurable_softChi`), and none on the components beyond their
being small, old and distinct.

## References

* Core, `def:soft-test`, `def:cube-minimiser`(ii), `lem:box-tests`, `def:box-weight`,
  `def:r-operation`, `eq:r-component` and the remark after it.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

universe u

variable {N : ℕ}

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The weight of a component reads the field in it only -/

section Weight

variable (X : Finset (C.pi n ℓ.ord_le).Idx) (H : HistoryTests C G)

/-- **`χ_n(X^{∼-6})` reads the field on the bonds within `X` only** (Core, `def:r-operation`(iii),
`lem:box-tests`): for a cube `□` of `𝗌_n` in `X^{∼-6}`, `□^{∼4}` lies in `X`
(`HistoryTests.regionTest_shrinkSites_congr`). -/
theorem componentTest_congr {V V' : GField G (C.cellNum n)}
    (h : EqOnBondsIn (n := C.cellNum n)
      ((C.cells n ℓ.ord_le).pointsIn ((C.pi n ℓ.ord_le).unionSites X)) V V') :
    ℓ.componentTest X H V = ℓ.componentTest X H V' :=
  H.regionTest_shrinkSites_congr (by norm_num) h

/-- The weights `χ_n(X^{∼-6})` and `1 - χ_n(X^{∼-6})` read the field on the bonds within `X`
only. -/
theorem componentWeight_congr (b : Bool) {V V' : GField G (C.cellNum n)}
    (h : EqOnBondsIn (n := C.cellNum n)
      ((C.cells n ℓ.ord_le).pointsIn ((C.pi n ℓ.ord_le).unionSites X)) V V') :
    ℓ.componentWeight X H b V = ℓ.componentWeight X H b V' := by
  cases b <;> simp [componentTest_congr X H h]

/-- **`χ_n(X^{∼-6})` does not see the field on bonds outside `X`**: a field glued on a set of
bonds disjoint from the bonds within `X` has the same test. -/
theorem componentTest_glue_of_disjoint {B : Finset (Fin 4 × Site (C.cellNum n))}
    (hB : Disjoint B (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)))
    (v : B → G.carrier) (V : GField G (C.cellNum n)) :
    ℓ.componentTest X H (GField.glue B v V) = ℓ.componentTest X H V :=
  componentTest_congr X H fun _ hb ↦
    GField.glue_of_notMem (disjoint_right.1 hB (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb))

/-- **The weights of the parts of `𝐑_X` do not see the field on bonds outside `X`.** -/
theorem componentWeight_glue_of_disjoint {B : Finset (Fin 4 × Site (C.cellNum n))}
    (hB : Disjoint B (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))) (b : Bool)
    (v : B → G.carrier) (V : GField G (C.cellNum n)) :
    ℓ.componentWeight X H b (GField.glue B v V) = ℓ.componentWeight X H b V := by
  cases b <;> simp [componentTest_glue_of_disjoint X H hB]

end Weight

/-- **The normaliser `𝒩^r_X` does not see the field on bonds outside `X`** (Core,
`def:box-weight`(ii)): a field glued on a set of bonds disjoint from the bonds within `X` has the
same `𝒩^r_X` (`boxNormaliser_congr`). -/
theorem boxNormaliser_glue_of_disjoint {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) {B : Finset (Fin 4 × Site (C.cellNum n))}
    (hB : Disjoint B (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)))
    (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ) (v : B → G.carrier)
    (V : GField G (C.cellNum n)) :
    ℓ.boxNormaliser P X 𝔫 R s (GField.glue B v V) = ℓ.boxNormaliser P X 𝔫 R s V :=
  boxNormaliser_congr hX fun _ hc ↦
    GField.glue_of_notMem (disjoint_right.1 hB (Scales.mem_outerBonds.1 hc).1)

/-- **A weight of the block field which does not read the field on the box of `X` passes `𝐑̄'_X`
and `𝐑'_X`** on a term (`ExpansionTerm.resample_mulBlock`). -/
theorem boxResampleTerm_mulBlock (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s : ℝ) (b : Bool)
    (t : ExpansionTerm.{u} (GField G (C.cellNum n)))
    {g : GField G (C.cellNum n) → ℝ} (hg : Measurable g)
    (hgB : ∀ v V, g (GField.glue (ℓ.treatedBoxBonds P X) v V) = g V) :
    ℓ.boxResampleTerm P X 𝔫 R s b (t.mulBlock hg) = (ℓ.boxResampleTerm P X 𝔫 R s b t).mulBlock hg :=
  t.resample_mulBlock _ _ hg hgB

/-! ### The parts of `𝐑_X` and `𝐑_Y` commute on terms -/

section Term

variable {P : ROperationParams} {X Y : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G}
  {R R' : SignedPerm (Fin 4)} {s : ℝ} (hX : ℓ.IsSmallOld P.toOperationParams X)
  (hY : ℓ.IsSmallOld P.toOperationParams Y) (hXY : X ≠ Y) (b b' : Bool)
  (t : ExpansionTerm.{u} (GField G (C.cellNum n)))
include hX hY hXY

/-- **A part of `𝐑_X 𝐑_Y` on a term** (Core, `def:r-operation`(iv), `eq:r-component`): the term
resampled on the box of `Y` and then on that of `X`, weighted by the weight of `Y` and then by that
of `X`.  The weight of `Y` does not see the box of `X` (`componentWeight_glue_of_disjoint`). -/
theorem rComponentTerm_rComponentTerm :
    ℓ.rComponentTerm P X 𝔫 R s b (ℓ.rComponentTerm P Y 𝔫 R' s b' t) =
      ((ℓ.boxResampleTerm P X 𝔫 R s b (ℓ.boxResampleTerm P Y 𝔫 R' s b' t)).mulBlock
        (ℓ.measurable_componentWeight Y 𝔫.toHistoryTests b')).mulBlock
        (ℓ.measurable_componentWeight X 𝔫.toHistoryTests b) := by
  rw [rComponentTerm, rComponentTerm, boxResampleTerm_mulBlock _ _ _ _ _ _ _ _
    (componentWeight_glue_of_disjoint Y _ (hY.disjoint_treatedBoxBonds_bondsWithin hX hXY.symm) b')]

/-- **The parts of `𝐑_X` and `𝐑_Y` commute on a term** (Core, the remark after `def:r-operation`,
for complex measures), for distinct small and old components and either part of each: the
resamplings of the boxes commute (`complexIntegral_boxResampleTerm_comm`), and the weight of each
component does not see the box of the other. -/
theorem complexIntegral_rComponentTerm_comm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : GField G (C.cellNum n) → E} (hf : StronglyMeasurable f) :
    (ℓ.rComponentTerm P X 𝔫 R s b (ℓ.rComponentTerm P Y 𝔫 R' s b' t)).complexIntegral f =
      (ℓ.rComponentTerm P Y 𝔫 R' s b' (ℓ.rComponentTerm P X 𝔫 R s b t)).complexIntegral f := by
  have hw (Z : Finset (C.pi n ℓ.ord_le).Idx) (c : Bool) :=
    Complex.measurable_ofReal.comp (ℓ.measurable_componentWeight Z 𝔫.toHistoryTests c)
  rw [rComponentTerm_rComponentTerm hX hY hXY, rComponentTerm_rComponentTerm hY hX hXY.symm]
  simp only [ExpansionTerm.complexIntegral_mulBlock]
  rw [complexIntegral_boxResampleTerm_comm hX hY hXY b b' t
    (f := fun W ↦ (ℓ.componentWeight Y 𝔫.toHistoryTests b' W : ℂ) •
      (ℓ.componentWeight X 𝔫.toHistoryTests b W : ℂ) • f W)
    ((hw Y b').stronglyMeasurable.smul ((hw X b).stronglyMeasurable.smul hf))]
  congr 1 with W
  exact smul_comm _ _ _

/-- **The parts of `𝐑_X` and `𝐑_Y` commute on a term**, on its measure `𝐓[F]` (Core, the remark
after `def:r-operation`). -/
theorem toMeasure_rComponentTerm_comm :
    (ℓ.rComponentTerm P X 𝔫 R s b (ℓ.rComponentTerm P Y 𝔫 R' s b' t)).toMeasure =
      (ℓ.rComponentTerm P Y 𝔫 R' s b' (ℓ.rComponentTerm P X 𝔫 R s b t)).toMeasure := by
  have hw (Z : Finset (C.pi n ℓ.ord_le).Idx) (c : Bool) :=
    (ℓ.measurable_componentWeight Z 𝔫.toHistoryTests c).ennreal_ofReal
  rw [rComponentTerm_rComponentTerm hX hY hXY, rComponentTerm_rComponentTerm hY hX hXY.symm]
  simp only [ExpansionTerm.toMeasure_mulBlock _ _ (ℓ.componentWeight_nonneg _ _ _)]
  rw [toMeasure_boxResampleTerm_comm hX hY hXY b b' t, ← withDensity_mul _ (hw Y b') (hw X b),
    ← withDensity_mul _ (hw X b) (hw Y b'), mul_comm]

end Term

/-! ### `𝐑_X` and `𝐑_Y` commute on measures -/

section Measure

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)
  (R : SignedPerm (Fin 4)) (s : ℝ)

variable (ℓ) in
/-- **`𝐑_X` with the weights of its two parts** (Core, `eq:r-component`):
`𝐑_X τ = w_true 𝐑̄'_X τ + w_false 𝐑'_X τ` (`componentWeight`). -/
theorem rComponent_eq (τ : Measure (GField G (C.cellNum n))) :
    ℓ.rComponent P X 𝔫 R s τ =
      (ℓ.rPrimeGaugeAt P X 𝔫 R s τ).withDensity
          (fun V ↦ ENNReal.ofReal (ℓ.componentWeight X 𝔫.toHistoryTests true V)) +
        (ℓ.rPrimeAt P X 𝔫 R s τ).withDensity
          fun V ↦ ENNReal.ofReal (ℓ.componentWeight X 𝔫.toHistoryTests false V) :=
  rfl

variable (ℓ) in
/-- **`𝐑_X` as the sum of its two parts** (Core, `eq:r-component`): the resamplings with the
kernels of the box (`boxKernelAt`), with the densities `χ_n(X^{∼-6})` and `1 - χ_n(X^{∼-6})`. -/
theorem rComponent_eq_sum (τ : Measure (GField G (C.cellNum n))) :
    ℓ.rComponent P X 𝔫 R s τ = ∑ b, (GField.resample _ (ℓ.boxKernelAt P X 𝔫 R s b) τ).withDensity
      fun V ↦ ENNReal.ofReal (ℓ.componentWeight X 𝔫.toHistoryTests b V) := by
  rw [Fintype.sum_bool, rComponent_eq, rPrimeGaugeAt_eq_resample, rPrimeAt_eq_resample]

variable (ℓ) in
/-- `𝐑_X` of the zero measure is zero. -/
@[simp]
theorem rComponent_zero : ℓ.rComponent P X 𝔫 R s 0 = 0 := by
  simp [rComponent_eq_sum]

variable (ℓ) in
/-- **`𝐑_X` is additive** in the measure (Core, `eq:r-component`). -/
theorem rComponent_add (μ ν : Measure (GField G (C.cellNum n))) :
    ℓ.rComponent P X 𝔫 R s (μ + ν) = ℓ.rComponent P X 𝔫 R s μ + ℓ.rComponent P X 𝔫 R s ν := by
  simp only [rComponent_eq_sum, GField.resample_add, withDensity_add_measure, sum_add_distrib]

variable (ℓ) in
/-- **`𝐑_X` as an endomorphism** of the additive monoid of the measures on the gauge fields of
`T^{(n)}` (`AddMonoid.End`), in which the order-free product `Π_{X ∈ 𝒳} 𝐑_X`
(`Finset.noncommProd`, `Label.rComponentsProd`) is taken. -/
@[simps]
def rComponentEnd : AddMonoid.End (Measure (GField G (C.cellNum n))) where
  toFun := ℓ.rComponent P X 𝔫 R s
  map_zero' := ℓ.rComponent_zero P X 𝔫 R s
  map_add' := ℓ.rComponent_add P X 𝔫 R s

variable (ℓ) in
/-- **`𝐑_X` of a finite sum of measures** is the sum of the `𝐑_X` (Core, `eq:r-component`). -/
theorem rComponent_sum {ι : Type*} (I : Finset ι) (τ : ι → Measure (GField G (C.cellNum n))) :
    ℓ.rComponent P X 𝔫 R s (∑ i ∈ I, τ i) = ∑ i ∈ I, ℓ.rComponent P X 𝔫 R s (τ i) :=
  map_sum (ℓ.rComponentEnd P X 𝔫 R s) τ I

variable {P X 𝔫 R s} {Y : Finset (C.pi n ℓ.ord_le).Idx} {R' : SignedPerm (Fin 4)}
  (hX : ℓ.IsSmallOld P.toOperationParams X)
  (hY : ℓ.IsSmallOld P.toOperationParams Y) (hXY : X ≠ Y)
  (τ : Measure (GField G (C.cellNum n)))
include hX hY hXY

/-- **`𝐑_X 𝐑_Y` as the sum of its four parts** (Core, `def:r-operation`(iv), `eq:r-component`):
the resamplings of the box of `Y` and then of that of `X`, with the densities of the weights of
`X` and of `Y`.  The weight of `Y` does not see the box of `X`
(`componentWeight_glue_of_disjoint`, `GField.resample_withDensity`). -/
theorem rComponent_rComponent :
    ℓ.rComponent P X 𝔫 R s (ℓ.rComponent P Y 𝔫 R' s τ) = ∑ b, ∑ b',
      (GField.resample _ (ℓ.boxKernelAt P X 𝔫 R s b)
        (GField.resample _ (ℓ.boxKernelAt P Y 𝔫 R' s b') τ)).withDensity fun V ↦
          ENNReal.ofReal (ℓ.componentWeight X 𝔫.toHistoryTests b V) *
            ENNReal.ofReal (ℓ.componentWeight Y 𝔫.toHistoryTests b' V) := by
  have hw (Z : Finset (C.pi n ℓ.ord_le).Idx) (c : Bool) :=
    (ℓ.measurable_componentWeight Z 𝔫.toHistoryTests c).ennreal_ofReal
  rw [rComponent_eq_sum ℓ P Y, rComponent_sum, Finset.sum_comm]
  refine sum_congr rfl fun b' _ ↦ ?_
  rw [rComponent_eq_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [GField.resample_withDensity _ _ (hw Y b') fun v V ↦ by
      rw [componentWeight_glue_of_disjoint Y _
        (hY.disjoint_treatedBoxBonds_bondsWithin hX hXY.symm)],
    ← withDensity_mul _ (hw Y b') (hw X b), mul_comm, Pi.mul_def]

/-- **`𝐑_X` and `𝐑_Y` commute** for distinct small and old components `X` and `Y` (Core, the remark
after `def:r-operation`: "the operations of different components commute, since the measure `ν_X`
depends on the field in `X` only"), on every measure. -/
theorem rComponent_comm :
    ℓ.rComponent P X 𝔫 R s (ℓ.rComponent P Y 𝔫 R' s τ) =
      ℓ.rComponent P Y 𝔫 R' s (ℓ.rComponent P X 𝔫 R s τ) := by
  rw [rComponent_rComponent hX hY hXY, rComponent_rComponent hY hX hXY.symm, Finset.sum_comm]
  refine sum_congr rfl fun b' _ ↦ sum_congr rfl fun b _ ↦ ?_
  rw [resample_boxKernelAt_comm hX hY hXY τ b b']
  simp only [mul_comm]

omit τ in
/-- **`𝐑_X` and `𝐑_Y` commute as endomorphisms of the measures** (Core, the remark after
`def:r-operation`), for distinct small and old components `X` and `Y`: the commutation in
`AddMonoid.End`, which the order-free product `Π_{X ∈ 𝒳} 𝐑_X` (`Finset.noncommProd`) takes. -/
theorem commute_rComponentEnd :
    Commute (ℓ.rComponentEnd P X 𝔫 R s) (ℓ.rComponentEnd P Y 𝔫 R' s) :=
  AddMonoidHom.ext (rComponent_comm hX hY hXY)

end Measure

end Label

end WilsonLoop

end CoreLean
