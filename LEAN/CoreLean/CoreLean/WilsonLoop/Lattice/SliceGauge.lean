module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiDiracOn
public import CoreLean.WilsonLoop.Lattice.GaugeHaar
public import CoreLean.WilsonLoop.Lattice.Glue
public import CoreLean.WilsonLoop.Lattice.RootedForest

/-!
# Gauge transformations which preserve the slice of a forest

Let `T` be a forest of bonds which spans a set `A` of sites and is rooted outside `A`.  The fields
equal to `1` on `T` form a slice of the action of the gauge transformations of the points of `A`
(`Lattice/RootedForestSlice.lean`).  An arbitrary gauge transformation `u` does not preserve this
slice, but `u` can be *corrected* at the points of `A`: a transformation `u'` which equals `u`
off `A` and takes the same value at the two ends of every bond of `T` preserves the slice
(`GaugeTransform.IsSliceCorrection`).  So the representative of `V^u` in the slice is the transform
by `u'` of the representative of `V`, and `u'` preserves the Haar measure of the slice.

For the gauge tree `G_r` of a box, which has one bond at the root, `u'` is the constant `u(o)` on
the box, `o` the outer end of that bond (`Core/BoxBackgroundCovariance.lean`).

## Main definitions

* `CoreLean.WilsonLoop.GaugeTransform.IsSliceCorrection`: `u'` is a correction of `u` at `A`.

## Main statements

* `CoreLean.WilsonLoop.RootedForest.transform_smul_smul_of_isSliceCorrection`: the representative of
  `V^u` in the slice is that of `V`, transformed by `u'`.
* `CoreLean.WilsonLoop.GaugeTransform.IsSliceCorrection.measurePreserving_smul`: `u'` preserves the
  Haar measure of the slice.
* `CoreLean.WilsonLoop.GField.smul_glue`, `GField.smul_mem_extensions_smul_iff`: gluing and
  extensions are equivariant under all gauge transformations.

## References

* Core, `def:box-background`(ii), (iii) and the remark after it, `lem:box-slice`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### Gluing and extensions under all gauge transformations -/

namespace GField

variable {N m : ℕ} {G : GaugeGroup N} {B : Finset (Fin 4 × Site m)}

/-- **The transform of a glued field is glued from the transforms**, for every gauge
transformation (`glue_smul` is the case of a transformation trivial at the ends of the bonds
off `B`). -/
theorem smul_glue (u : GaugeTransform G.carrier m) (v : B → G.carrier) (w : GField G m) :
    u • glue B v w = glue B (u • v) (u • w) := by
  funext μ x
  by_cases h : (μ, x) ∈ B
  · rw [glue_of_mem h, GaugeTransform.smul_apply, glue_of_mem h]
    rfl
  · rw [glue_of_notMem h, GaugeTransform.smul_apply, glue_of_notMem h]
    rfl

/-- **A gauge transformation carries the extensions of `V` into `B` to those of `V^u`.** -/
theorem smul_mem_extensions_smul_iff (u : GaugeTransform G.carrier m) {V W : GField G m} :
    u • W ∈ extensions B (u • V) ↔ W ∈ extensions B V :=
  forall₂_congr fun _ _ ↦ GaugeTransform.smul_apply_eq_iff ..

/-- The transforms of a field by two gauge transformations which agree at the ends of the bonds off
`B` are extensions of each other. -/
theorem smul_mem_extensions_smul_of_eqOn {A : Set (Site m)} (hB : ContainsBondsAt B A)
    {u u' : GaugeTransform G.carrier m} (h : ∀ x ∉ A, u' x = u x) (V : GField G m) :
    u' • V ∈ extensions B (u • V) := fun b hb ↦ by
  rw [GaugeTransform.smul_apply, GaugeTransform.smul_apply, h _ (hB.notMem_fst hb),
    h _ (hB.notMem_snd hb)]

end GField

/-! ### The corrections of a gauge transformation -/

namespace GaugeTransform

variable {K : Type*} {n : ℕ} {A : Set (Site n)} {T : Set (Fin 4 × Site n)}
  {u u' : GaugeTransform K n}

/-- **`u'` is a correction of the gauge transformation `u` at the points of `A` which preserves the
fields equal to `1` on `T`** (used for the slice of `def:box-background`(iii) of the Core): it
equals `u` off `A` and takes the same value at the two ends of every bond of `T`. -/
structure IsSliceCorrection (A : Set (Site n)) (T : Set (Fin 4 × Site n))
    (u u' : GaugeTransform K n) : Prop where
  /-- `u'` equals `u` off `A`. -/
  eq_off : ∀ x ∉ A, u' x = u x
  /-- `u'` takes the same value at the two ends of the bonds of `T`. -/
  eq_ends : ∀ b ∈ T, u' b.2 = u' (b.2 + unit n b.1)

namespace IsSliceCorrection

/-- A correction of `u` is a correction of itself. -/
theorem self (h : IsSliceCorrection A T u u') : IsSliceCorrection A T u' u' :=
  ⟨fun _ _ ↦ rfl, h.eq_ends⟩

variable [Group K]

/-- A correction differs from the transformation by one of the points of `A`. -/
theorem mul_inv_mem_trivialOff (h : IsSliceCorrection A T u u') : u' * u⁻¹ ∈ trivialOff A :=
  mem_trivialOff.2 fun x hx ↦ by rw [mul_apply, inv_apply, h.eq_off x hx, mul_inv_cancel]

/-- **A correction preserves the fields equal to `1` on `T`.** -/
theorem smul_apply_eq_one_iff (h : IsSliceCorrection A T u u') (V : Fin 4 → Site n → K)
    {b : Fin 4 × Site n} (hb : b ∈ T) : (u' • V) b.1 b.2 = 1 ↔ V b.1 b.2 = 1 := by
  rw [smul_apply, ← h.eq_ends b hb, conj_eq_one_iff]

end IsSliceCorrection

end GaugeTransform

namespace RootedForest

variable {K : Type*} [Group K] {n : ℕ} {A : Set (Site n)} {T : Set (Fin 4 × Site n)}
  (F : RootedForest A T) {u u' : GaugeTransform K n}

/-- **The representative of `V^u` in the slice of the forest is the transform by a correction `u'`
of the representative of `V`**: the transform by `u'` equals `1` on the forest, and differs from
`V^u` by a transformation of the points of `A`. -/
theorem transform_smul_smul_of_isSliceCorrection
    (h : GaugeTransform.IsSliceCorrection A T u u') (V : Fin 4 → Site n → K) :
    F.transform (u • V) • u • V = u' • F.transform V • V := by
  have hu : u' * F.transform V * u⁻¹ ∈ GaugeTransform.trivialOff A :=
    GaugeTransform.mem_trivialOff.2 fun x hx ↦ by
      rw [GaugeTransform.mul_apply, GaugeTransform.mul_apply, GaugeTransform.inv_apply,
        F.transform_apply_of_notMem V hx, h.eq_off x hx, mul_one, mul_inv_cancel]
  rw [← F.eq_transform (u • V) hu fun b hb ↦ ?_]
  · simp only [mul_smul, inv_smul_smul]
  · simp only [mul_smul, inv_smul_smul]
    exact (h.smul_apply_eq_one_iff _ hb).2 (F.smul_transform_apply_eq_one V hb)

end RootedForest

/-! ### The Haar measure of the slice -/

namespace GaugeTransform.IsSliceCorrection

variable {N m : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {A : Set (Site m)}
  {T : Set (Fin 4 × Site m)} {u u' : GaugeTransform G.carrier m}

/-- **A correction preserves the Haar measure of the slice**, the product of the Haar measures of
the bonds of `B` off `T` and of the Dirac masses at `1` on `T`: it acts on each bond off `T` by
translations and fixes `1` on `T`. -/
theorem measurePreserving_smul (h : IsSliceCorrection A T u u') (B : Finset (Fin 4 × Site m)) :
    MeasurePreserving (fun v : B → G.carrier ↦ u' • v)
      (Measure.piDiracOn {b : B | ↑b ∈ T} 1 (haar G))
      (Measure.piDiracOn {b : B | ↑b ∈ T} 1 (haar G)) := by
  have key := Measure.measurePreserving_piDiracOn {b : B | ↑b ∈ T} 1 (haar G)
    (f := fun b x ↦ u' b.1.2 * x * (u' (b.1.2 + unit m b.1.1))⁻¹) (fun b ↦ by fun_prop)
    (fun b _ ↦ ((measurePreserving_mul_right (haar G) _).comp
      (measurePreserving_mul_left (haar G) (u' b.1.2))).map_eq)
    fun b hb ↦ by rw [← h.eq_ends _ hb, mul_one, mul_inv_cancel]
  exact key

end GaugeTransform.IsSliceCorrection

end WilsonLoop

end CoreLean

end
