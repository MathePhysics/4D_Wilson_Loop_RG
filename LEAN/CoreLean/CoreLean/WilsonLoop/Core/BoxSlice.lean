module

public import CoreLean.WilsonLoop.Core.TreatedBoxRegion
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableOrConstNe
public import CoreLean.WilsonLoop.Lattice.RootedForestSlice

/-!
# The slice of the box and the Haar measure

The measure `ν^r_X` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:box-weight`(ii))
lives on the fields of the box `Λ_X` which equal `1` on the gauge tree `G_r`, and `ν̄^r_X`, its
average over the gauge transformations of the points of `Λ_X`, on all the fields of the box.  This
file proves `lem:box-slice`: `(v, u) ↦ v^u` is a bijection which carries the product of the Haar
measures of the slice and of the transformations to the Haar measure of the field on the bonds
with an end in `Λ_X`, and so `ν̄^r_X` has with respect to it the density
`V ↦ w^r_X(V^{u_V})/𝒩^r_X`, `u_V` the transformation with `V^{u_V} = 1` on `G_r`.

The statements are those of `Lattice/RootedForestSlice.lean` at the forest `G_r`.  They hold as soon
as `G_r` is a forest which spans the points of `T^{(n)}` in `Λ_X` and is rooted outside them, and
take this forest as an argument; for a small and old `X` it is `IsSmallOld.boxGaugeForest`, since
the box is then shorter than the torus.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.boxGaugeForest`: `G_r` of the box of a small and old
  component, as a forest.
* `CoreLean.WilsonLoop.Label.boxGauge`: the transformation `u_V`.
* `CoreLean.WilsonLoop.Label.boxDensity`: the density `w^r_X(V^{u_V})/𝒩^r_X`.
* `CoreLean.WilsonLoop.Label.rBoxDensity`: the product of the densities of several boxes, a Borel
  function without hypotheses.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.bijOn_smul_box`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.smulAverage_boxHaar`: the first assertion of
  `lem:box-slice`, the bijection and the Haar measures.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxMeasureGaugeAt_eq_withDensity`: the second assertion,
  the density of `ν̄^r_X`; `Label.IsSmallOld.boxMeasureGaugeAt_eq_withDensity_of_measurable` for a
  weight which is Borel at the given outer field.
* `CoreLean.WilsonLoop.Label.boxMeasureAt_eq_withDensity`: `boxDensity` is on the slice the density
  of `ν^r_X`.

## Implementation notes

* **The fields.**  As in `Core/BoxWeight.lean`, the density is a function of the whole field, read
  at the field glued from the values `v` on the bonds with an end in `Λ_X` and the outer field `V`.
* **No hypothesis in the definitions.**  `boxGauge` is `1` where `G_r` is not a forest which spans
  the points of the box, and `boxDensity` is `0` where `𝒩^r_X = 0`.  The density is measurable
  under the hypotheses which make the weight measurable (`IsBoxWeightMeasurable`).
* The density is read by the operation `𝐑` on the components of the first class
  (`def:r-operation`(iv), `ROperationData.rWeight`, `Core/RIntegratedTerm.lean`).

## References

* Core, `lem:box-slice`, `def:box-weight`, `def:box-background`(ii) and the remark after it,
  `lem:r-term`, `eq:box-density`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {G : GaugeGroup N}

/-! ### The gauge tree of the box as a forest -/

/-- **The gauge tree `G_r` of the box of a small and old component as a forest** which spans the
points of `T^{(n)}` in `Λ_X` and is rooted outside them (Core, `def:box-background`(ii) and the
remark after it). -/
def IsSmallOld.boxGaugeForest {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (R : SignedPerm (Fin 4)) :
    RootedForest (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))
      (ℓ.boxGaugeTreeAt P X R : Set (Fin 4 × Site (C.cellNum n))) :=
  (hX.isFreeDataRegion.nonempty_gaugeTreeForest _).some

/-! ### The transformation `u_V` -/

section Gauge

variable (ℓ) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (R : SignedPerm (Fin 4))

/-- **The transformation `u_V` of the box** (Core, `lem:box-slice`): the gauge transformation of the
points of `T^{(n)}` in `Λ_X` with `V^{u_V} = 1` on `G_r`, if `G_r` is a forest which spans these
points and is rooted outside them, and `1` otherwise (`forestGauge`). -/
def boxGauge (V : GField G (C.cellNum n)) : GaugeTransform G.carrier (C.cellNum n) :=
  forestGauge (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))
    (ℓ.boxGaugeTreeAt P X R : Set (Fin 4 × Site (C.cellNum n))) V

variable {ℓ P X R}

/-- `u_V` is a gauge transformation of the points of `T^{(n)}` in `Λ_X`. -/
theorem boxGauge_mem_trivialOff (V : GField G (C.cellNum n)) :
    ℓ.boxGauge P X R V ∈
      GaugeTransform.trivialOff (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n))) :=
  forestGauge_mem_trivialOff V

/-- `u_V` is a Borel function of the field. -/
theorem measurable_boxGauge :
    Measurable (ℓ.boxGauge P X R : GField G (C.cellNum n) → _) :=
  measurable_forestGauge

variable (F : RootedForest (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))
  (ℓ.boxGaugeTreeAt P X R : Set (Fin 4 × Site (C.cellNum n))))

/-- **`u_V` is the transformation of the forest `G_r`** (`RootedForest.transform`). -/
theorem boxGauge_eq_transform (V : GField G (C.cellNum n)) :
    ℓ.boxGauge P X R V = F.transform V :=
  forestGauge_eq F V

include F in
/-- `u_V` reads the field `V` on `G_r` only. -/
theorem boxGauge_congr {V V' : GField G (C.cellNum n)}
    (h : ∀ b ∈ ℓ.boxGaugeTreeAt P X R, V b.1 b.2 = V' b.1 b.2) :
    ℓ.boxGauge P X R V = ℓ.boxGauge P X R V' := by
  rw [boxGauge_eq_transform F, boxGauge_eq_transform F]
  exact F.transform_congr h

include F in
/-- `V^{u_V} = 1` on `G_r`. -/
theorem boxGauge_smul_apply_eq_one (V : GField G (C.cellNum n)) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ ℓ.boxGaugeTreeAt P X R) : (ℓ.boxGauge P X R V • V) b.1 b.2 = 1 :=
  forestGauge_smul_apply_eq_one F V hb

end Gauge

/-! ### The Haar measures of the slice and of the box -/

section Measures

variable [CompactSpace G.carrier] {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ}
  (F : RootedForest (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))
    (ℓ.boxGaugeTreeAt P X R : Set (Fin 4 × Site (C.cellNum n))))

include F in
/-- **The slice of the box and the Haar measure** (Core, `lem:box-slice`, the first assertion):
`(v, u) ↦ v^u` carries the product of the Haar measure `boxHaar` of the fields equal to `1` on `G_r`
and of the Haar measure `boxGaugeHaar` of the gauge transformations of the points of `Λ_X` to the
Haar measure of the fields on the bonds with an end in `Λ_X`, if `G_r` is a forest which spans these
points and is rooted outside them. -/
theorem smulAverage_boxHaar :
    (ℓ.boxHaar P X G R).smulAverage (ℓ.boxGaugeHaar P X G) =
      Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G :=
  F.smulAverage_piDiracOn_haarOn containsBondsAt_treatedBoxBonds

variable (ℓ P X 𝔫 R s) in
/-- **The density `w^r_X(V^{u_V})/𝒩^r_X` of `ν̄^r_X`** (Core, `lem:box-slice`) with respect to the
Haar measure of the field on the bonds with an end in `Λ_X`
(`boxMeasureGaugeAt_eq_withDensity`).  It is `0` where `𝒩^r_X = 0`. -/
def boxDensity (V : GField G (C.cellNum n)) : ℝ :=
  ℓ.boxWeight P X 𝔫 R s (ℓ.boxGauge P X R V • V) / (ℓ.boxNormaliser P X 𝔫 R s V).toReal

/-- The density is nonnegative, the weight being so. -/
theorem boxDensity_nonneg [NeZero N] (V : GField G (C.cellNum n)) :
    0 ≤ ℓ.boxDensity P X 𝔫 R s V :=
  div_nonneg (boxWeight_mem_Icc _).1 ENNReal.toReal_nonneg

/-- The density is `0` where `𝒩^r_X = 0`. -/
theorem boxDensity_of_boxNormaliser_eq_zero {V : GField G (C.cellNum n)}
    (h : ℓ.boxNormaliser P X 𝔫 R s V = 0) : ℓ.boxDensity P X 𝔫 R s V = 0 := by
  simp [boxDensity, h]

/-- **`𝒩^r_X` is invariant under the gauge transformations of the points in `Λ_X`**: it reads the
field on the other bonds only. -/
theorem boxNormaliser_smul_of_mem_trivialOff {u : GaugeTransform G.carrier (C.cellNum n)}
    (hu : u ∈ GaugeTransform.trivialOff (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n))))
    (V : GField G (C.cellNum n)) :
    ℓ.boxNormaliser P X 𝔫 R s (u • V) = ℓ.boxNormaliser P X 𝔫 R s V :=
  GField.apply_smul_eq_of_glue containsBondsAt_treatedBoxBonds boxNormaliser_glue hu V

include F in
/-- **The density is invariant under the gauge transformations of the points in `Λ_X`.** -/
theorem boxDensity_smul_of_mem_trivialOff {u : GaugeTransform G.carrier (C.cellNum n)}
    (hu : u ∈ GaugeTransform.trivialOff (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n))))
    (V : GField G (C.cellNum n)) :
    ℓ.boxDensity P X 𝔫 R s (u • V) = ℓ.boxDensity P X 𝔫 R s V := by
  rw [boxDensity, boxDensity, boxNormaliser_smul_of_mem_trivialOff hu, boxGauge_eq_transform F,
    boxGauge_eq_transform F, F.transform_smul_smul hu]

include F in
/-- **On the slice the density is the density `w^r_X/𝒩^r_X` of `ν^r_X`** (Core,
`def:box-weight`(ii)). -/
theorem boxDensity_of_eq_one {V : GField G (C.cellNum n)}
    (hV : ∀ b ∈ ℓ.boxGaugeTreeAt P X R, V b.1 b.2 = 1) :
    ℓ.boxDensity P X 𝔫 R s V =
      ℓ.boxWeight P X 𝔫 R s V / (ℓ.boxNormaliser P X 𝔫 R s V).toReal := by
  rw [boxDensity, boxGauge_eq_transform F, F.transform_eq_one hV, one_smul]

/-- **The density is a Borel function of the field**, under `IsBoxWeightMeasurable`. -/
theorem measurable_boxDensity [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s) :
    Measurable (ℓ.boxDensity P X 𝔫 R s) :=
  ((measurable_boxWeight H).comp (measurable_boxGauge.smul measurable_id)).div
    (measurable_boxNormaliser H).ennreal_toReal

variable (ℓ P X R) in
/-- **Almost every field of `boxHaar` is in the slice**: it equals `1` on `G_r` (Core,
`def:box-weight`(ii)). -/
theorem ae_boxHaar_mem_slice :
    ∀ᵐ v ∂ℓ.boxHaar P X G R, v ∈ GField.slice (ℓ.treatedBoxBonds P X) (ℓ.boxGaugeTreeAt P X R) :=
  GField.ae_mem_slice (haar G)

/-- **The density of `ν^r_X`** (Core, `def:box-weight`(ii)): `ν^r_X` has the density `w^r_X/𝒩^r_X`
with respect to the Haar measure `boxHaar` of the slice, as a real function.  Where `𝒩^r_X = 0` both
sides are `0`. -/
theorem boxMeasureAt_eq_withDensity_div [NeZero N] (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureAt P X 𝔫 R s V = (ℓ.boxHaar P X G R).withDensity fun v ↦
      ENNReal.ofReal (ℓ.boxWeight P X 𝔫 R s (GField.glue _ v V) /
        (ℓ.boxNormaliser P X 𝔫 R s V).toReal) := by
  by_cases hN : ℓ.boxNormaliser P X 𝔫 R s V = 0
  · have h0 : ℓ.boxWeightedHaar P X 𝔫 R s V = 0 := Measure.measure_univ_eq_zero.1 hN
    simp [boxMeasureAt, h0, hN]
  · have hN' := boxNormaliser_ne_top (ℓ := ℓ) (P := P) (X := X) (𝔫 := 𝔫) (R := R) (s := s) V
    rw [boxMeasureAt, boxWeightedHaar, ← withDensity_smul' _ _ (ENNReal.inv_ne_top.2 hN)]
    congr 1
    funext v
    rw [ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos hN hN'), ENNReal.ofReal_toReal hN',
      Pi.smul_apply, smul_eq_mul, mul_comm, div_eq_mul_inv]

include F in
/-- **On the slice, `ν^r_X` has the density `boxDensity`** with respect to the Haar measure
`boxHaar` of the slice (Core, `def:box-weight`(ii), `lem:r-term`): `boxDensity` is the density of
`ν^r_X` and that of its average `ν̄^r_X` (`boxMeasureGaugeAt_eq_withDensity`). -/
theorem boxMeasureAt_eq_withDensity [NeZero N] (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureAt P X 𝔫 R s V = (ℓ.boxHaar P X G R).withDensity
      fun v ↦ ENNReal.ofReal (ℓ.boxDensity P X 𝔫 R s (GField.glue _ v V)) := by
  rw [boxMeasureAt_eq_withDensity_div]
  refine withDensity_congr_ae ?_
  filter_upwards [ℓ.ae_boxHaar_mem_slice P X R] with v hv
  have h1 := (GField.restrict_mem_slice_iff (V := GField.glue _ v V)
    (F.subset_of_containsBondsAt containsBondsAt_treatedBoxBonds)).1 (by rwa [GField.restrict_glue])
  rw [boxDensity_of_eq_one F h1, boxNormaliser_glue]

section Average

variable [NeZero N] {V : GField G (C.cellNum n)}
  (hw : Measurable fun v : ℓ.treatedBoxBonds P X → G.carrier ↦
    ℓ.boxWeight P X 𝔫 R s (GField.glue _ v V))
include hw

omit [NeZero N] in
include F in
/-- **The average of `w^r_X · boxHaar`** over the gauge transformations of the points in `Λ_X` has
the density `V' ↦ w^r_X(V'^{u_{V'}})` with respect to the Haar measure of the field on the bonds
with an end in `Λ_X` (Core, `lem:box-slice`, before the normalisation), at an outer field `V` at
which the weight is a Borel function of the field on these bonds. -/
theorem smulAverage_boxWeightedHaar_of_measurable :
    (ℓ.boxWeightedHaar P X 𝔫 R s V).smulAverage (ℓ.boxGaugeHaar P X G) =
      (Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G).withDensity fun v ↦
        ENNReal.ofReal (ℓ.boxWeight P X 𝔫 R s
          (ℓ.boxGauge P X R (GField.glue _ v V) • GField.glue _ v V)) := by
  have h := F.smulAverage_withDensity_piDiracOn_haarOn containsBondsAt_treatedBoxBonds V
    hw.ennreal_ofReal
  simp_rw [GField.glue_smul (F.transform_mem_trivialOff _) containsBondsAt_treatedBoxBonds,
    ← boxGauge_eq_transform F] at h
  exact h

include F in
/-- **The density of `ν̄^r_X`** (Core, `lem:box-slice`, the second assertion): `ν̄^r_X` has at the
outer field `V` the density `v ↦ w^r_X(V'^{u_{V'}})/𝒩^r_X`, `V'` the field glued from `v` and `V`,
with respect to the Haar measure of the field on the bonds with an end in `Λ_X`, if `G_r` is a
forest which spans the points of `T^{(n)}` in `Λ_X` and is rooted outside them, and the weight is
at `V` a Borel function of the field on these bonds.  Where `𝒩^r_X = 0` both sides are `0`. -/
theorem boxMeasureGaugeAt_eq_withDensity_of_measurable :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s V =
      (Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G).withDensity
        fun v ↦ ENNReal.ofReal (ℓ.boxDensity P X 𝔫 R s (GField.glue _ v V)) := by
  have h := F.smulAverage_withDensity_piDiracOn_haarOn containsBondsAt_treatedBoxBonds V
    (hw.div_const (ℓ.boxNormaliser P X 𝔫 R s V).toReal).ennreal_ofReal
  simp_rw [GField.glue_smul (F.transform_mem_trivialOff _) containsBondsAt_treatedBoxBonds,
    ← boxGauge_eq_transform F] at h
  rw [boxMeasureGaugeAt, boxMeasureAt_eq_withDensity_div]
  simp_rw [boxDensity, boxNormaliser_glue]
  exact h

include F in
/-- **The density has the integral `1`** where `𝒩^r_X ≠ 0`, `ν̄^r_X` being a probability measure
(Core, `lem:r-normalisation`(i)). -/
theorem lintegral_boxDensity_glue_of_measurable (hN : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ∫⁻ v, ENNReal.ofReal (ℓ.boxDensity P X 𝔫 R s (GField.glue (ℓ.treatedBoxBonds P X) v V))
      ∂Measure.pi (fun _ ↦ haar G) = 1 := by
  have := isProbabilityMeasure_boxMeasureGaugeAt hN
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
    ← boxMeasureGaugeAt_eq_withDensity_of_measurable F hw, measure_univ]

end Average

section BoxWeightMeasurable

variable [NeZero N] (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
include H

include F in
/-- `smulAverage_boxWeightedHaar_of_measurable` at every outer field, under
`IsBoxWeightMeasurable`. -/
theorem smulAverage_boxWeightedHaar (V : GField G (C.cellNum n)) :
    (ℓ.boxWeightedHaar P X 𝔫 R s V).smulAverage (ℓ.boxGaugeHaar P X G) =
      (Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G).withDensity fun v ↦
        ENNReal.ofReal (ℓ.boxWeight P X 𝔫 R s
          (ℓ.boxGauge P X R (GField.glue _ v V) • GField.glue _ v V)) :=
  smulAverage_boxWeightedHaar_of_measurable F (measurable_boxWeight_glue_left H V)

include F in
/-- **The density of `ν̄^r_X`** (Core, `lem:box-slice`, the second assertion) at every outer field,
under `IsBoxWeightMeasurable` (`boxMeasureGaugeAt_eq_withDensity_of_measurable`). -/
theorem boxMeasureGaugeAt_eq_withDensity (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s V =
      (Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G).withDensity
        fun v ↦ ENNReal.ofReal (ℓ.boxDensity P X 𝔫 R s (GField.glue _ v V)) :=
  boxMeasureGaugeAt_eq_withDensity_of_measurable F (measurable_boxWeight_glue_left H V)

include F in
/-- `lintegral_boxDensity_glue_of_measurable` under `IsBoxWeightMeasurable`. -/
theorem lintegral_boxDensity_glue {V : GField G (C.cellNum n)}
    (hN : ℓ.boxNormaliser P X 𝔫 R s V ≠ 0) :
    ∫⁻ v, ENNReal.ofReal (ℓ.boxDensity P X 𝔫 R s (GField.glue (ℓ.treatedBoxBonds P X) v V))
      ∂Measure.pi (fun _ ↦ haar G) = 1 :=
  lintegral_boxDensity_glue_of_measurable F (measurable_boxWeight_glue_left H V) hN

end BoxWeightMeasurable

end Measures

/-! ### The box of a small and old component -/

namespace IsSmallOld

variable {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (R : SignedPerm (Fin 4))
include hX

/-- **The bijection of `lem:box-slice`** (Core): for a small and old `X`, `(v, u) ↦ v^u` maps the
pairs of a field `v` on the bonds with an end in `Λ_X` which equals `1` on `G_r` (`GField.slice`)
and of a gauge transformation `u` of the points of `T^{(n)}` in `Λ_X` bijectively onto the fields on
these bonds. -/
theorem bijOn_smul_box :
    Set.BijOn
      (fun p : (ℓ.treatedBoxBonds P X → G.carrier) × GaugeTransform G.carrier (C.cellNum n) ↦
        p.2 • p.1)
      (GField.slice (ℓ.treatedBoxBonds P X) (ℓ.boxGaugeTreeAt P X R) ×ˢ
        ↑(GaugeTransform.trivialOff (K := G.carrier)
          (ℓ.treatedBoxPoints P X : Set (Site (C.cellNum n)))))
      Set.univ :=
  (hX.boxGaugeForest R).bijOn_smul containsBondsAt_treatedBoxBonds

variable [CompactSpace G.carrier]

/-- **`lem:box-slice`, the first assertion** (Core), for a small and old `X`: `(v, u) ↦ v^u` carries
the product of the Haar measures of the slice and of the gauge transformations of the points of
`T^{(n)}` in `Λ_X` to the Haar measure of the field on the bonds with an end in `Λ_X`. -/
theorem smulAverage_boxHaar :
    (ℓ.boxHaar P X G R).smulAverage (ℓ.boxGaugeHaar P X G) =
      Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G :=
  Label.smulAverage_boxHaar (hX.boxGaugeForest R)

variable {𝔫 : StageNumbers C G} {R} {s : ℝ} [NeZero N]

/-- **`lem:box-slice`, the second assertion** (Core), for a small and old `X`: `ν̄^r_X` has the
density `V' ↦ w^r_X(V'^{u_{V'}})/𝒩^r_X` with respect to the Haar measure of the field on the bonds
with an end in `Λ_X`, at an outer field `V` at which the weight is a Borel function of the field on
these bonds. -/
theorem boxMeasureGaugeAt_eq_withDensity_of_measurable {V : GField G (C.cellNum n)}
    (hw : Measurable fun v : ℓ.treatedBoxBonds P X → G.carrier ↦
      ℓ.boxWeight P X 𝔫 R s (GField.glue _ v V)) :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s V =
      (Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G).withDensity
        fun v ↦ ENNReal.ofReal (ℓ.boxDensity P X 𝔫 R s (GField.glue _ v V)) :=
  Label.boxMeasureGaugeAt_eq_withDensity_of_measurable (hX.boxGaugeForest R) hw

/-- **`lem:box-slice`, the second assertion** (Core), for a small and old `X`, at every outer field
`V`, under `IsBoxWeightMeasurable` (`IsSmallOld.boxMeasureGaugeAt_eq_withDensity_of_measurable`). -/
theorem boxMeasureGaugeAt_eq_withDensity (H : ℓ.IsBoxWeightMeasurable P X 𝔫 R s)
    (V : GField G (C.cellNum n)) :
    ℓ.boxMeasureGaugeAt P X 𝔫 R s V =
      (Measure.pi fun _ : ℓ.treatedBoxBonds P X ↦ haar G).withDensity
        fun v ↦ ENNReal.ofReal (ℓ.boxDensity P X 𝔫 R s (GField.glue _ v V)) :=
  hX.boxMeasureGaugeAt_eq_withDensity_of_measurable (measurable_boxWeight_glue_left H V)

end IsSmallOld

end Label

/-! ### The densities of several boxes -/

namespace Label

open Finset

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
  (ℓ : Label C n) (P : ROperationParams) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)

/-- **The product of the densities of the boxes** `∏_{X ∈ 𝒳} w^r_X(V^{u_V})/𝒩^r_X` (Core,
`lem:box-slice`, `lem:r-term`), each replaced by `0` if it is not a Borel function, so that the
product is one without hypotheses; under `IsBoxWeightMeasurable` it is the product of the densities
(`rBoxDensity_eq`). -/
def rBoxDensity (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (V : GField G (C.cellNum n)) : ℝ :=
  ∏ X ∈ 𝒳, measurableOrConst (ℓ.boxDensity P X 𝔫 (r X) s) 0 V

variable (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))

@[fun_prop]
theorem measurable_rBoxDensity : Measurable (ℓ.rBoxDensity P 𝔫 r s 𝒳) :=
  Finset.measurable_fun_prod _ fun _ _ ↦ measurable_measurableOrConst _ _

theorem rBoxDensity_nonneg [NeZero N] (V : GField G (C.cellNum n)) :
    0 ≤ ℓ.rBoxDensity P 𝔫 r s 𝒳 V :=
  prod_nonneg fun X _ ↦ measurableOrConst_mem (f := ℓ.boxDensity P X 𝔫 (r X) s) (s := Set.Ici 0)
    (fun V ↦ boxDensity_nonneg V) Set.self_mem_Ici V

variable {ℓ P 𝔫 r s 𝒳}

theorem rBoxDensity_eq [NeZero N] (H : ∀ X ∈ 𝒳, ℓ.IsBoxWeightMeasurable P X 𝔫 (r X) s)
    (V : GField G (C.cellNum n)) :
    ℓ.rBoxDensity P 𝔫 r s 𝒳 V = ∏ X ∈ 𝒳, ℓ.boxDensity P X 𝔫 (r X) s V :=
  prod_congr rfl fun X hX ↦ congrFun
    (measurableOrConst_of_measurable (measurable_boxDensity (H X hX)) 0) V

/-- A bound of the density of every box bounds their product. -/
theorem rBoxDensity_le [NeZero N] {k : ℝ} (hk : 0 ≤ k) {V : GField G (C.cellNum n)}
    (h : ∀ X ∈ 𝒳, ℓ.boxDensity P X 𝔫 (r X) s V ≤ k) : ℓ.rBoxDensity P 𝔫 r s 𝒳 V ≤ k ^ #𝒳 := by
  rw [← prod_const]
  refine prod_le_prod₀ (fun X _ ↦ ?_) fun X hX ↦ ?_
  · exact measurableOrConst_mem (f := ℓ.boxDensity P X 𝔫 (r X) s) (s := Set.Ici 0)
      (fun V ↦ boxDensity_nonneg V) Set.self_mem_Ici V
  · rcases measurableOrConst_apply_eq_or (ℓ.boxDensity P X 𝔫 (r X) s) 0 V with e | e <;> rw [e]
    exacts [h X hX, hk]

end Label

end WilsonLoop

end CoreLean
