module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Group.SmulSection
public import CoreLean.WilsonLoop.Lattice.GaugeHaar
public import CoreLean.WilsonLoop.Lattice.RootedForest
public import CoreLean.WilsonLoop.Lattice.Slice

/-!
# The slice of a rooted forest of bonds and the Haar measure

Let `T` be a forest of bonds which spans a set `A` of sites and is rooted outside `A`
(`RootedForest A T`), and `B` a finite set of bonds which contains the bonds with an end in `A`.
The fields on `B` which equal `1` on `T` (`GField.slice B T`, `Lattice/Slice.lean`) form a slice of
the action of the gauge transformations of the points of `A`: `(v, u) ↦ u • v` is a bijection of the
pairs of a field of the slice and a transformation onto the fields on `B`.  This file proves that it
carries the product of the Haar measures to the Haar measure, and that a measure with a density `f`
on the slice, averaged over the transformations, has the density `v ↦ f (u_v • v)`, where `u_v` is
the transformation which puts `v` into the slice (`RootedForest.transform`).  For the tree `G_r` of
the box of a small and old component this is `lem:box-slice` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`); `Core/BoxSlice.lean`.

## The proof

The transformation `u_v` reads `v` on the bonds of `T` only (`RootedForest.transform_congr`).  So,
with the field on `T` fixed, `v ↦ u_v • v` is a two-sided translation of the field on each bond of
`B` off `T`, and by Fubini's theorem it carries the Haar measure of the fields on `B` to the Haar
measure of the slice (`RootedForest.map_transform_smul_pi_haar`).  The Haar measure of the fields is
invariant under the gauge transformations, and the Haar measure of the transformations is
invariant under right translation, so averaging this image over the transformations returns the
Haar measure (`Measure.smulAverage_map_smul`).

The Core proves the same statement in the other direction: it computes the field on `T` from
`u`, as a composition of translations and inversions in the order of the points of the tree.  Here
the order of the points enters only through the existence, the uniqueness and the measurability of
`u_v`.

## Main statements

* `CoreLean.WilsonLoop.RootedForest.bijOn_smul`: `(v, u) ↦ u • v` is a bijection of the pairs of a
  field of the slice and a transformation onto the fields on `B`.
* `CoreLean.WilsonLoop.RootedForest.smulAverage_piDiracOn_haarOn`: it carries the product of the
  Haar measures to the Haar measure.
* `CoreLean.WilsonLoop.RootedForest.smulAverage_withDensity_piDiracOn_haarOn`: the density of the
  average of a measure with a density on the slice.

## Implementation notes

The Haar measure of the slice is `Measure.piDiracOn {b : B | ↑b ∈ T} 1 (haar G)`, a measure on
all the fields on `B`, and that of the transformations is `GaugeTransform.haarOn G A`.  The
transformation `u_v` of a field `v` on `B` is that of the field glued from `v` and an arbitrary
field `W` off `B`; it does not depend on `W` (`RootedForest.transform_glue_congr`).

## References

* Core, `lem:box-slice`, `def:box-background`(ii) and the remark after it, `def:box-weight`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace RootedForest

/-! ### The slice in the fields on a finite set of bonds -/

section Slice

variable {N m : ℕ} {G : GaugeGroup N} {A : Set (Site m)} {T : Set (Fin 4 × Site m)}
  (F : RootedForest A T) {B : Finset (Fin 4 × Site m)}

include F in
/-- The bonds of the forest lie in every set of bonds which contains the bonds at `A`. -/
theorem subset_of_containsBondsAt (hB : GField.ContainsBondsAt B A) : T ⊆ B := fun b hb ↦ by
  obtain ⟨x, hx, hxA⟩ := F.exists_mem_ends_of_mem hb
  refine GField.containsBondsAt_iff.1 hB b ?_
  rcases Sym2.mem_iff.1 hx with rfl | rfl
  exacts [.inl hxA, .inr hxA]

/-- **The transformation of the field glued from `v` on `B` and `W` reads `v` only**, and only on
the bonds of the forest. -/
theorem transform_glue_congr (hB : GField.ContainsBondsAt B A) {v v' : B → G.carrier}
    {W W' : GField G m} (h : ∀ b : B, ↑b ∈ T → v b = v' b) :
    F.transform (GField.glue B v W) = F.transform (GField.glue B v' W') :=
  F.transform_congr fun b hb ↦ by
    have hbB : b ∈ B := F.subset_of_containsBondsAt hB hb
    rw [GField.glue_of_mem hbB, GField.glue_of_mem hbB]
    exact h ⟨b, hbB⟩ hb

/-- **The gauge transform of `v` by the transformation of the forest lies in the slice.** -/
theorem transform_glue_smul_mem_slice (v : B → G.carrier) (W : GField G m) :
    F.transform (GField.glue B v W) • v ∈ GField.slice B T := fun b hb ↦ by
  rw [← GField.restrict_smul_glue _ v W, GField.restrict_apply]
  exact F.smul_transform_apply_eq_one _ hb

/-- **The transformation of the forest is the only one of the points of `A` which puts `v` into
the slice.** -/
theorem eq_transform_glue (hB : GField.ContainsBondsAt B A) {v : B → G.carrier} (W : GField G m)
    {u : GaugeTransform G.carrier m} (hu : u ∈ GaugeTransform.trivialOff A)
    (h : u • v ∈ GField.slice B T) : u = F.transform (GField.glue B v W) :=
  F.eq_transform _ hu <| (GField.restrict_mem_slice_iff (F.subset_of_containsBondsAt hB)).1 <| by
    rwa [GField.restrict_smul_glue]

include F in
/-- **The slice of the forest** (Core, `lem:box-slice`, the bijection): `(v, u) ↦ u • v` maps the
pairs of a field `v` of the slice, which equals `1` on the forest, and of a gauge transformation `u`
of the points of `A` bijectively onto the fields on `B`. -/
theorem bijOn_smul (hB : GField.ContainsBondsAt B A) :
    Set.BijOn (fun p : (B → G.carrier) × GaugeTransform G.carrier m ↦ p.2 • p.1)
      (GField.slice B T ×ˢ ↑(GaugeTransform.trivialOff (K := G.carrier) A))
      Set.univ := by
  refine ⟨fun _ _ ↦ trivial, ?_, fun v _ ↦ ?_⟩
  · have key : ∀ v (u : GaugeTransform G.carrier m), v ∈ GField.slice B T →
        u ∈ GaugeTransform.trivialOff A → u⁻¹ = F.transform (GField.glue B (u • v) 1) :=
      fun v u hv hu ↦ F.eq_transform_glue hB 1 (inv_mem hu) (by simpa only [inv_smul_smul] using hv)
    rintro ⟨v, u⟩ ⟨hv, hu⟩ ⟨v', u'⟩ ⟨hv', hu'⟩ (h : u • v = u' • v')
    obtain rfl : u = u' := inv_injective ((key v u hv hu).trans (h ▸ (key v' u' hv' hu').symm))
    rw [smul_left_cancel u h]
  · exact ⟨(F.transform (GField.glue B v 1) • v, (F.transform (GField.glue B v 1))⁻¹),
      ⟨F.transform_glue_smul_mem_slice v 1, inv_mem (F.transform_mem_trivialOff _)⟩,
      inv_smul_smul _ v⟩

/-- The transformation of the forest is a Borel function of the field on `B`. -/
theorem measurable_transform_glue (W : GField G m) :
    Measurable fun v : B → G.carrier ↦ F.transform (GField.glue B v W) :=
  F.measurable_transform.comp (GField.measurable_glue_left W)

/-! ### The Haar measure -/

variable [CompactSpace G.carrier]

/-- **The Haar measure of the slice**: putting a field on `B` into the slice of the forest carries
the Haar measure of the fields on `B` to the product of the Haar measures of the bonds off the
forest and of the Dirac masses at `1` on it. -/
theorem map_transform_smul_pi_haar (hB : GField.ContainsBondsAt B A) (W : GField G m) :
    (Measure.pi fun _ : B ↦ haar G).map (fun v ↦ F.transform (GField.glue B v W) • v) =
      Measure.piDiracOn {b : B | ↑b ∈ T} 1 (haar G) := by
  classical
  set S : Set B := {b : B | ↑b ∈ T}
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : B ↦ G.carrier) (· ∈ S)
  have he : MeasurePreserving e (Measure.pi fun _ ↦ haar G)
      ((Measure.pi fun _ : {b // b ∈ S} ↦ haar G).prod
        (Measure.pi fun _ : {b // b ∉ S} ↦ haar G)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : B ↦ haar G) (· ∈ S)
  -- the transformation, as a function of the field on the forest
  let u (t : {b // b ∈ S} → G.carrier) : GaugeTransform G.carrier m :=
    F.transform (GField.glue B (e.symm (t, 1)) W)
  have hu : Measurable u :=
    (F.measurable_transform_glue W).comp (e.symm.measurable.comp measurable_prodMk_right)
  have huv (v : B → G.carrier) : u (e v).1 = F.transform (GField.glue B v W) :=
    F.transform_glue_congr hB fun b hb ↦ by
      have hb' : b ∈ S := hb
      simp [e, MeasurableEquiv.piEquivPiSubtypeProd, hb']
  -- the field off the forest, translated on the two sides
  let c (t : {b // b ∈ S} → G.carrier) (w : {b // b ∉ S} → G.carrier) :
      {b // b ∉ S} → G.carrier :=
    fun b ↦ u t b.1.1.2 * w b * (u t (b.1.1.2 + unit m b.1.1.1))⁻¹
  have hc : MeasurePreserving (Function.uncurry c)
      ((Measure.pi fun _ : {b // b ∈ S} ↦ haar G).prod (Measure.pi fun _ ↦ haar G))
      (Measure.pi fun _ ↦ haar G) := by
    refine measurePreserving_uncurry_of_ae_map_eq ?_ (.of_forall fun t ↦ ?_)
    · refine Measurable.of_eval fun b ↦ ?_
      have hx (x : Site m) : Measurable fun p : ({b // b ∈ S} → G.carrier) ×
          ({b // b ∉ S} → G.carrier) ↦ u p.1 x :=
        (GaugeTransform.measurable_apply x).comp (hu.comp measurable_fst)
      exact ((hx _).mul ((measurable_pi_apply b).comp measurable_snd)).mul (hx _).inv
    · exact (measurePreserving_pi (fun _ ↦ haar G) (fun _ ↦ haar G) fun b : {b // b ∉ S} ↦
        (measurePreserving_mul_right (haar G) (u t (b.1.1.2 + unit m b.1.1.1))⁻¹).comp
          (measurePreserving_mul_left (haar G) (u t b.1.1.2))).map_eq
  rw [Measure.piDiracOn_eq_map S 1 (haar G) fun _ ↦ Iff.rfl, ← (hc.comp he).map_eq,
    Measure.map_map (measurable_extend_val 1) (hc.comp he).measurable]
  congr 1
  funext v b
  by_cases hb : b ∈ S
  · rw [GField.mem_slice.1 (F.transform_glue_smul_mem_slice v W) b hb, Function.comp_apply,
      Function.extend_apply' _ _ _ fun ⟨j, hj⟩ ↦ j.2 (hj ▸ hb)]
  · rw [Function.comp_apply, show b = ((⟨b, hb⟩ : {b // b ∉ S}) : B) from rfl,
      Subtype.val_injective.extend_apply, GaugeTransform.smul_bonds_apply, ← huv v]
    rfl

variable [NeZero m]

include F in
/-- **The slice of a forest and the Haar measure** (Core, `lem:box-slice`, the first assertion):
`(v, u) ↦ u • v` carries the product of the Haar measure of the fields `v` on `B` which equal `1`
on the forest and of the Haar measure of the gauge transformations `u` of the points of `A` to the
Haar measure of the fields on `B`, for a set `B` of bonds which contains the bonds at `A`. -/
theorem smulAverage_piDiracOn_haarOn (hB : GField.ContainsBondsAt B A) :
    (Measure.piDiracOn {b : B | ↑b ∈ T} 1 (haar G)).smulAverage (GaugeTransform.haarOn G A) =
      Measure.pi fun _ : B ↦ haar G := by
  rw [← F.map_transform_smul_pi_haar hB 1]
  exact Measure.smulAverage_map_smul (F.measurable_transform_glue 1)
    (.of_forall fun g ↦ (measurePreserving_smul_bonds B g).map_eq)
    (.of_forall fun v ↦ GaugeTransform.map_mul_right_haarOn (F.transform_mem_trivialOff _))

include F in
/-- `smulAverage_piDiracOn_haarOn` as a measure preserving map. -/
theorem measurePreserving_smul_piDiracOn_haarOn (hB : GField.ContainsBondsAt B A) :
    MeasurePreserving (fun p : (B → G.carrier) × GaugeTransform G.carrier m ↦ p.2 • p.1)
      ((Measure.piDiracOn {b : B | ↑b ∈ T} 1 (haar G)).prod (GaugeTransform.haarOn G A))
      (Measure.pi fun _ : B ↦ haar G) :=
  ⟨measurable_snd_smul_fst, F.smulAverage_piDiracOn_haarOn hB⟩

/-- **The density of an averaged measure of the slice** (Core, `lem:box-slice`, the second
assertion): the measure with the density `f` with respect to the Haar measure of the slice, averaged
over the gauge transformations of the points of `A`, has the density `v ↦ f (u_v • v)` with respect
to the Haar measure of the fields on `B`, `u_v` the transformation which puts `v` into the slice. -/
theorem smulAverage_withDensity_piDiracOn_haarOn (hB : GField.ContainsBondsAt B A)
    (W : GField G m) {f : (B → G.carrier) → ℝ≥0∞} (hf : Measurable f) :
    ((Measure.piDiracOn {b : B | ↑b ∈ T} 1 (haar G)).withDensity f).smulAverage
        (GaugeTransform.haarOn G A) =
      (Measure.pi fun _ : B ↦ haar G).withDensity
        fun v ↦ f (F.transform (GField.glue B v W) • v) := by
  rw [← F.map_transform_smul_pi_haar hB W]
  refine Measure.smulAverage_withDensity_map_smul (F.measurable_transform_glue W)
    (.of_forall fun g ↦ (measurePreserving_smul_bonds B g).map_eq)
    (.of_forall fun v ↦ GaugeTransform.map_mul_right_haarOn (F.transform_mem_trivialOff _)) hf ?_
  filter_upwards [GaugeTransform.ae_haarOn_mem_trivialOff G A] with g hg
  refine .of_forall fun v ↦ ?_
  rw [GField.glue_smul hg hB, F.transform_smul hg, mul_smul, inv_smul_smul]

end Slice

end RootedForest

end WilsonLoop

end CoreLean
