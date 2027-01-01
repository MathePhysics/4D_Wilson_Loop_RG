module

public import CoreLean.WilsonLoop.Core.StageTests
public import CoreLean.WilsonLoop.Proof.Haar

/-!
# Coupling the Haar variables of two gauge stages

The average `θ̄_j` of a stage of the operation integrates over the group `𝒢_j` of
Core `lem:stage-invariance`, that is over the values of a gauge transformation `u` at the points of
`𝖯'_j`, with the product of the Haar measures.  To compare the stages of two runs at fixed fields
(Supplement, `sec:two-run-density-operation`, the proof of `eq:excess-tests`) one integrates both
over the same variables.  Let `a(z)` and `b(y)` be the transports of the two fields from the centres
of the blocks to the points of the two sets `𝖯'_j`, and let `e` match these points.  The map

`u ↦ (y ↦ u(e⁻¹ y) a(e⁻¹ y)⁻¹ b(y))`

preserves the product Haar measures, being a reindexing followed by right translations, and the
two transformed fields have the same transports at matched points: `b (u a⁻¹ b)⁻¹ = a u⁻¹`.  So the
gauge fixing `𝗀_j` of `eq:preparatory-gauge` reads the same transports in the two runs.  The two
gauge transformations are at the distance `‖b(e z) - a(z)‖` of the two transports.

## Main definitions

* `CoreLean.WilsonLoop.gaugeCoupling`: the map above, for functions with values in a group.
* `CoreLean.WilsonLoop.Label.stageGaugeCoupling`: the map for two stages, at the transports of two
  data.

## Main statements

* `CoreLean.WilsonLoop.measurePreserving_gaugeCoupling`: it preserves the products of a right
  invariant measure.
* `CoreLean.WilsonLoop.Label.measurePreserving_stageGaugeCoupling`: it preserves the product Haar
  measures of the two stages.
* `CoreLean.WilsonLoop.Label.transport_stageGaugeCoupling`: equal transports at matched points.
* `CoreLean.WilsonLoop.Label.norm_stageGaugeCoupling_sub`: the distance of the two gauge
  transformations.
* `CoreLean.WilsonLoop.Label.stageGaugeCoupling_of_transport_eq`: for equal transports the map is
  the reindexing.
* `CoreLean.WilsonLoop.Label.stageGaugeCoupling_symm_stageGaugeCoupling`: the coupling with the
  two runs exchanged is the inverse.

## Implementation notes

The two stages may belong to different systems of cubes, labels, operations and rules of transport,
and their local indices `i`, `j` need not agree: in two runs a common physical scale has different
indices.  The matching `e` of the points is an argument; for matched terms
(Supplement, `def:matched-terms`) it is given by the common physical sites.  The first run keeps its
own variables, so its map from the common space is the identity.

## References

* Supplement, `def:matched-terms`, `sec:two-run-density-operation`, `eq:excess-tests`.
* Core, `def:preparatory-tests`, `eq:preparatory-gauge`, `lem:stage-invariance`.
-/

@[expose] public section

open MeasureTheory

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The coupling of functions with values in a group -/

section Group

variable {ι κ K : Type*} [Group K] (e : ι ≃ κ) (a : ι → K) (b : κ → K)

/-- **The coupling of two families of group variables**: `u ↦ (y ↦ u(e⁻¹ y) a(e⁻¹ y)⁻¹ b(y))`, for a
matching `e` of the indices.  With `a` and `b` the transports of two fields it matches the
gauge transformations after which the transports agree (`mul_inv_gaugeCoupling`). -/
def gaugeCoupling (u : ι → K) : κ → K :=
  fun y ↦ u (e.symm y) * (a (e.symm y))⁻¹ * b y

theorem gaugeCoupling_apply (u : ι → K) (y : κ) :
    gaugeCoupling e a b u y = u (e.symm y) * (a (e.symm y))⁻¹ * b y :=
  rfl

@[simp]
theorem gaugeCoupling_apply_apply (u : ι → K) (z : ι) :
    gaugeCoupling e a b u (e z) = u z * (a z)⁻¹ * b (e z) := by
  rw [gaugeCoupling_apply, e.symm_apply_apply]

/-- The coupled variables give the same transformed transports: `b (u a⁻¹ b)⁻¹ = a u⁻¹`. -/
theorem mul_inv_gaugeCoupling (u : ι → K) (z : ι) :
    b (e z) * (gaugeCoupling e a b u (e z))⁻¹ = a z * (u z)⁻¹ := by
  rw [gaugeCoupling_apply_apply]
  group

/-- Where the two families agree the coupling is the reindexing. -/
theorem gaugeCoupling_of_eq {e : ι ≃ κ} {a : ι → K} {b : κ → K} (h : ∀ z, b (e z) = a z)
    (u : ι → K) : gaugeCoupling e a b u = u ∘ e.symm := by
  funext y
  obtain ⟨z, rfl⟩ := e.surjective y
  simp [h z]

/-- **The coupling preserves the products of a right invariant measure**: it is a reindexing
followed by a right translation of each variable. -/
theorem measurePreserving_gaugeCoupling [Fintype ι] [Fintype κ] [MeasurableSpace K]
    [MeasurableMul K] (μ : Measure K) [SigmaFinite μ] [μ.IsMulRightInvariant] :
    MeasurePreserving (gaugeCoupling e a b) (Measure.pi fun _ ↦ μ) (Measure.pi fun _ ↦ μ) := by
  have h := (measurePreserving_pi (fun _ : κ ↦ μ) (fun _ ↦ μ) fun y ↦
    measurePreserving_mul_right μ ((a (e.symm y))⁻¹ * b y)).comp
      (measurePreserving_piCongrLeft (fun _ : ι ↦ μ) e.symm).symm
  refine (funext fun u ↦ funext fun y ↦ ?_ : gaugeCoupling e a b = _) ▸ h
  exact mul_assoc _ _ _

end Group

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The distance of coupled gauge transformations** is the distance of the two families: the left
factor `u(z) a(z)⁻¹` is unitary. -/
theorem norm_gaugeCoupling_sub {ι κ : Type*} (e : ι ≃ κ) (a : ι → G.carrier) (b : κ → G.carrier)
    (u : ι → G.carrier) (z : ι) :
    ‖(((gaugeCoupling e a b u (e z) : G.carrier) : GLN) : Mat) - ((u z : GLN) : Mat)‖ =
      ‖((b (e z) : GLN) : Mat) - ((a z : GLN) : Mat)‖ := by
  have hg := G.unitary _ (u z * (a z)⁻¹).2
  have hu : u z = u z * (a z)⁻¹ * a z := (inv_mul_cancel_right _ _).symm
  rw [← CStarRing.norm_mem_unitary_mul (((b (e z) : GLN) : Mat) - ((a z : GLN) : Mat)) hg, mul_sub,
    ← Units.val_mul, ← Units.val_mul, ← Subgroup.coe_mul, ← Subgroup.coe_mul, ← hu,
    gaugeCoupling_apply_apply]

namespace Label

/-! ### The coupling of two stages -/

variable {C C' : CubeSystem} {n n' : ℕ} {ℓ : Label C n} {ℓ' : Label C' n'}
  {P P' : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {X' : Finset (C'.pi n' ℓ'.ord_le).Idx}
  {i j : ℕ} {hi : i < n} {hj : j < n'}
  (𝔱 : TransportRule G C.toScales) (𝔱' : TransportRule G C'.toScales)
  (V : Data G C.toScales) (W : Data G C'.toScales)
  (e : ℓ.stageGaugeSites P X i hi ≃ ℓ'.stageGaugeSites P' X' j hj)

/-- **The coupling of the gauge transformations of two stages** (Supplement,
`sec:two-run-density-operation`, the proof of `eq:excess-tests`): the element of `𝒢_j` of the second
stage which goes with `u ∈ 𝒢_i` of the first, `y ↦ u(e⁻¹ y) V_i(e⁻¹ y)⁻¹ W_j(y)`, where `V_i(z)` and
`W_j(y)` are the transports from the centre of the block of a point to the point. -/
def stageGaugeCoupling (u : ℓ.stageGaugeSites P X i hi → G.carrier) :
    ℓ'.stageGaugeSites P' X' j hj → G.carrier :=
  gaugeCoupling e (fun z ↦ 𝔱.transport i (hi.trans_le ℓ.ord_le) (V i) z)
    (fun y ↦ 𝔱'.transport j (hj.trans_le ℓ'.ord_le) (W j) y) u

theorem stageGaugeCoupling_apply (u : ℓ.stageGaugeSites P X i hi → G.carrier)
    (y : ℓ'.stageGaugeSites P' X' j hj) :
    stageGaugeCoupling 𝔱 𝔱' V W e u y =
      u (e.symm y) * (𝔱.transport i (hi.trans_le ℓ.ord_le) (V i) (e.symm y))⁻¹ *
        𝔱'.transport j (hj.trans_le ℓ'.ord_le) (W j) y :=
  rfl

/-- **The coupling of two stages preserves the product Haar measures** of `𝒢_i` and `𝒢_j`
(Supplement, `sec:two-run-density-operation`, the proof of `eq:excess-tests`; Core,
`lem:stage-invariance`), at fixed data of the two runs. -/
theorem measurePreserving_stageGaugeCoupling [CompactSpace G.carrier] :
    MeasurePreserving (stageGaugeCoupling 𝔱 𝔱' V W e) (Measure.pi fun _ ↦ haar G)
      (Measure.pi fun _ ↦ haar G) :=
  measurePreserving_gaugeCoupling e (fun z ↦ 𝔱.transport i (hi.trans_le ℓ.ord_le) (V i) z)
    (fun y ↦ 𝔱'.transport j (hj.trans_le ℓ'.ord_le) (W j) y) (haar G)

/-- **Coupled gauge transformations give equal transports** at matched points (Supplement,
`sec:two-run-density-operation`, the proof of `eq:excess-tests`): the transports read by the gauge
fixings `𝗀` of the two stages (Core, `eq:preparatory-gauge`) are the same. -/
theorem transport_stageGaugeCoupling (u : ℓ.stageGaugeSites P X i hi → G.carrier)
    (z : ℓ.stageGaugeSites P X i hi) :
    𝔱'.transport j (hj.trans_le ℓ'.ord_le)
        (ℓ'.stageGaugeTransform P' X' j hj (stageGaugeCoupling 𝔱 𝔱' V W e u) W j) (e z) =
      𝔱.transport i (hi.trans_le ℓ.ord_le) (ℓ.stageGaugeTransform P X i hi u V i) z := by
  rw [stageGaugeTransform_apply_self, stageGaugeTransform_apply_self,
    TransportRule.transport_gauge_extendOne, TransportRule.transport_gauge_extendOne]
  exact mul_inv_gaugeCoupling e (fun z ↦ 𝔱.transport i (hi.trans_le ℓ.ord_le) (V i) z)
    (fun y ↦ 𝔱'.transport j (hj.trans_le ℓ'.ord_le) (W j) y) u z

/-- **The distance of coupled gauge transformations** at matched points is the distance of the
transports of the two data (Supplement, `sec:two-run-density-operation`, "Displacement of the
tests"), in the operator norm. -/
theorem norm_stageGaugeCoupling_sub (u : ℓ.stageGaugeSites P X i hi → G.carrier)
    (z : ℓ.stageGaugeSites P X i hi) :
    ‖((stageGaugeCoupling 𝔱 𝔱' V W e u (e z) : GLN) : Mat) - ((u z : GLN) : Mat)‖ =
      ‖((𝔱'.transport j (hj.trans_le ℓ'.ord_le) (W j) (e z) : GLN) : Mat) -
        ((𝔱.transport i (hi.trans_le ℓ.ord_le) (V i) z : GLN) : Mat)‖ :=
  norm_gaugeCoupling_sub e _ _ u z

variable {𝔱 𝔱' V W e} in
/-- Where the transports of the two data agree at matched points, the coupling is the reindexing of
the gauge transformations by the matching of the points. -/
theorem stageGaugeCoupling_of_transport_eq
    (h : ∀ z, 𝔱'.transport j (hj.trans_le ℓ'.ord_le) (W j) (e z) =
      𝔱.transport i (hi.trans_le ℓ.ord_le) (V i) z)
    (u : ℓ.stageGaugeSites P X i hi → G.carrier) :
    stageGaugeCoupling 𝔱 𝔱' V W e u = u ∘ e.symm :=
  gaugeCoupling_of_eq h u

/-- **The coupling with the two runs exchanged is the inverse** (Supplement,
`eq:excess-tests`, which holds with the two runs exchanged). -/
theorem stageGaugeCoupling_symm_stageGaugeCoupling
    (u : ℓ.stageGaugeSites P X i hi → G.carrier) :
    stageGaugeCoupling 𝔱' 𝔱 W V e.symm (stageGaugeCoupling 𝔱 𝔱' V W e u) = u := by
  funext z
  simp only [stageGaugeCoupling_apply, Equiv.symm_symm, Equiv.symm_apply_apply,
    mul_inv_cancel_right, inv_mul_cancel_right]

end Label

end CoreLean.WilsonLoop
