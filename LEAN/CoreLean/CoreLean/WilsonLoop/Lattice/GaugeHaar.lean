module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiDiracOn
public import CoreLean.WilsonLoop.Proof.Haar

/-!
# The Haar measure of the gauge transformations of a set of points

The gauge transformations of the points of a set `A` of sites, those which are `1` off `A`
(`GaugeTransform.trivialOff A`), form a compact group, the product of copies of the gauge group over
`A`.  Its Haar measure, as a measure on all the gauge transformations, is the product of the Haar
measures at the points of `A` and of the Dirac masses at `1` at the other points
(`GaugeTransform.haarOn`).  The averages over the gauge transformations of the points of a box are
taken with it (Core `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:box-weight`(iii),
`lem:box-slice`).

## Main definitions

* `CoreLean.WilsonLoop.GaugeTransform.haarOn G A`: the Haar measure of the gauge transformations
  of the points of `A`.

## Implementation notes

The average over the gauge transformations of the points of a finite set `A` is also written with
the product of the Haar measures over `A` and the extension by `1` off `A` (`Scales.extendOne` in
the gauge fixing of a step, Core `thm:step-identity`).  This is the same measure
(`GaugeTransform.map_extend_pi_haar`).
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace GaugeTransform

/-! The operations of the group are measurable.  These instances are not in
`Lattice/GaugeTransform.lean`, which almost every module of the tree imports. -/

instance {K : Type*} [Group K] [MeasurableSpace K] [MeasurableMul K] {n : ℕ} :
    MeasurableMul (GaugeTransform K n) :=
  inferInstanceAs (MeasurableMul (Site n → K))

instance {K : Type*} [Group K] [MeasurableSpace K] [MeasurableMul₂ K] {n : ℕ} :
    MeasurableMul₂ (GaugeTransform K n) :=
  inferInstanceAs (MeasurableMul₂ (Site n → K))

instance {K : Type*} [Group K] [MeasurableSpace K] [MeasurableInv K] {n : ℕ} :
    MeasurableInv (GaugeTransform K n) :=
  inferInstanceAs (MeasurableInv (Site n → K))

variable {N m : ℕ} [NeZero m] (G : GaugeGroup N) [CompactSpace G.carrier] (A : Set (Site m))

/-- **The Haar measure of the gauge transformations of the points of `A`** (Core,
`def:box-weight`(iii)): the product of the Haar measures at the points of `A` and of the Dirac
masses at `1` at the other points. -/
def haarOn : Measure (GaugeTransform G.carrier m) :=
  (Measure.piDiracOn Aᶜ 1 (haar G)).map ofFun

instance : IsProbabilityMeasure (haarOn G A) := by
  unfold haarOn
  infer_instance

/-- The Haar measure of the gauge transformations of all the points is the product of the Haar
measures. -/
theorem haarOn_univ :
    haarOn G (Set.univ : Set (Site m)) = (Measure.pi fun _ ↦ haar G).map ofFun := by
  rw [haarOn, Measure.piDiracOn_eq_pi_of (ν := fun _ ↦ haar G)] <;> simp

/-- **The Haar measure of the gauge transformations of the points of a finite set `A`** is the image
of the product of the Haar measures over `A` under the extension by `1` off `A`. -/
theorem map_extend_pi_haar (A : Finset (Site m)) :
    (Measure.pi fun _ : A ↦ haar G).map
      (fun u ↦ ofFun (Function.extend Subtype.val u 1)) = haarOn G (A : Set (Site m)) := by
  rw [haarOn, Measure.piDiracOn_eq_map _ 1 (haar G) (p := (· ∈ A)) (by simp)]
  exact (Measure.map_map measurable_ofFun (measurable_extend_val 1)).symm

/-- Almost every gauge transformation of the points of `A` is trivial off `A`. -/
theorem ae_haarOn_mem_trivialOff : ∀ᵐ u ∂haarOn G A, u ∈ trivialOff A := by
  unfold haarOn
  refine (ae_map_iff measurable_ofFun.aemeasurable (measurableSet_trivialOff _)).2 ?_
  filter_upwards [Measure.ae_piDiracOn _ 1 (haar G)] with u hu
  exact mem_trivialOff.2 fun z hz ↦ hu z hz

variable {G A}

/-- A map of the gauge transformations which acts at each site, by a map preserving the Haar measure
and, off `A`, fixing `1`, preserves `haarOn G A`. -/
theorem map_haarOn_of_apply {φ : GaugeTransform G.carrier m → GaugeTransform G.carrier m}
    {f : Site m → G.carrier → G.carrier} (hφ : ∀ u x, φ u x = f x (u x))
    (hf : ∀ x, MeasurePreserving (f x) (haar G) (haar G)) (hf1 : ∀ x ∉ A, f x 1 = 1) :
    (haarOn G A).map φ = haarOn G A := by
  have h := Measure.measurePreserving_piDiracOn Aᶜ 1 (haar G) (fun x ↦ (hf x).measurable)
    (fun x _ ↦ (hf x).map_eq) hf1
  obtain rfl : φ = fun u ↦ ofFun fun x ↦ f x (u x) := funext fun u ↦ ext (hφ u)
  have hφm := measurable_ofFun.comp (h.measurable.comp (measurable_coe (K := G.carrier) (n := m)))
  exact (Measure.map_map hφm measurable_ofFun).trans
    ((Measure.map_map measurable_ofFun h.measurable).symm.trans (congrArg _ h.map_eq))

/-- **The Haar measure of the gauge transformations of the points of `A` is right invariant** under
these transformations. -/
theorem map_mul_right_haarOn {w : GaugeTransform G.carrier m} (hw : w ∈ trivialOff A) :
    (haarOn G A).map (· * w) = haarOn G A :=
  map_haarOn_of_apply (f := fun x g ↦ g * w x) (fun _ _ ↦ rfl)
    (fun x ↦ measurePreserving_mul_right (haar G) (w x)) fun x hx ↦ by
      simp [mem_trivialOff.1 hw x hx]

/-- **The Haar measure of the gauge transformations of the points of `A` is left invariant** under
these transformations. -/
theorem map_mul_left_haarOn {w : GaugeTransform G.carrier m} (hw : w ∈ trivialOff A) :
    (haarOn G A).map (w * ·) = haarOn G A :=
  map_haarOn_of_apply (f := fun x g ↦ w x * g) (fun _ _ ↦ rfl)
    (fun x ↦ measurePreserving_mul_left (haar G) (w x)) fun x hx ↦ by
      simp [mem_trivialOff.1 hw x hx]

end GaugeTransform

end WilsonLoop

end CoreLean
