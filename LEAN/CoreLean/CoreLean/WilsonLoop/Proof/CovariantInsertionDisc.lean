module

public import CoreLean.WilsonLoop.Core.CovariantInsertion
import CoreLean.WilsonLoop.Core.CurrentLocality
import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.PairFamilies
public import CoreLean.WilsonLoop.GaugeGroup.Representation
import CoreLean.WilsonLoop.Proof.FamilySum

/-!
# The holomorphic disc of a covariant insertion

## Main statements

* `PairOn.analyticAt_toAmbient_expMul_smul` gives the analytic family of pairs
  obtained by scaling both the exponent and the current by a complex parameter.
* `IsCovariantInsertion.norm_map_gauge` shows that the projective norm of an insertion
  is unchanged under a gauge transformation whenever both pairs lie in its domain.
* `IsCovariantInsertion.exists_disc_of_expMul` constructs the bounded holomorphic
  function of [WL] `prop:new-deviation` and identifies its values at zero and in norm
  at one.

## Implementation notes

In the application, `Y` is the deviation after subtraction of the flat transport.
The covariance law applies on the step space `D`. Holomorphy and the bound are needed
only on the neighbourhood `D₀` of the trivial pair containing the disc. The original
pair may lie outside that neighbourhood.

The function takes values in the tensor product over all intervals. The projective
norm is preserved by the two unitary factors at the ends of each interval. Writing
the parameter domain as `‖z‖ * x < R` also covers the entire plane when `x = 0`.

## References

[WL] `eq:projective-norm`, `eq:covariance-law`, `lem:new-insertions` and
`prop:new-deviation` ("The gauge and the function").
-/

public section

open PiTensorProduct
open scoped Matrix.Norms.L2Operator TensorProduct

namespace CoreLean.WilsonLoop

variable {n N : ℕ} [NeZero n] {G : GaugeGroup N} {X : Finset (Site n)}

namespace PairOn

/-- The exponential perturbation of a fixed configuration together with the scaled
current is analytic in the ambient matrix coordinates on the bonds of `X`. In [WL]
`prop:new-deviation` the fixed configuration is trivial. -/
theorem analyticAt_toAmbient_expMul_smul (X : Finset (Site n)) (η : ℂ) (U : Config N n)
    (A J : Form1 N n) (z : ℂ) :
    AnalyticAt ℂ (fun t : ℂ ↦ (ofConfig X (expMul η (t • A) U) (t • J)).toAmbient) z := by
  refine AnalyticAt.prod (analyticAt_pi_iff.2 fun b ↦ ?_) (analyticAt_pi_iff.2 fun b ↦ ?_)
  · exact analyticAt_expMul (A := fun t : ℂ ↦ t • A) (U := fun _ ↦ U)
      (analyticAt_id.smul analyticAt_const) analyticAt_const
  · exact analyticAt_id.smul analyticAt_const

/-- A holomorphic function of pairs is differentiable along the exponential family
on any open parameter domain mapped into the complex pairs of its domain
([WL] `lem:new-insertions`, `prop:new-deviation`). -/
theorem HolomorphicOn.differentiableAt_expMul_smul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] {D : Set (PairOn N X)} {Y : PairOn N X → F}
    (hY : HolomorphicOn G D Y) {η : ℂ} {U : Config N n} {A J : Form1 N n}
    {O : Set ℂ} (hO : IsOpen O)
    (hφ : Set.MapsTo (fun t : ℂ ↦ ofConfig X (expMul η (t • A) U) (t • J)) O
      (D ∩ {p | p.MemComplexified G})) {z : ℂ} (hz : z ∈ O) :
    DifferentiableAt ℂ (fun t : ℂ ↦ Y (ofConfig X (expMul η (t • A) U) (t • J))) z := by
  have h := hY.differentiableOn_comp
    (fun t _ ↦
      (analyticAt_toAmbient_expMul_smul X η U A J t).differentiableAt.differentiableWithinAt) hφ
  exact h.differentiableAt (hO.mem_nhds hz)

end PairOn

variable {κ : Type*} {γ : κ → List (Bond n)} {d : κ → ℕ}

omit [NeZero n] in
/-- The endpoint operators of a gauge transformation in unitary representations
preserve the projective norm of every tensor of interval factors
([WL] `eq:projective-norm`, `eq:covariance-law`). -/
theorem norm_insertionConj_repUnits_apply (T : Finset (Σ i, CyclicArc (γ i).length))
    (π : ∀ i, UnitaryRep G (d i)) (w : GaugeTransform G.carrier n)
    (v : ⨂[ℂ] i : T, Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ) :
    ‖insertionConj ℂ γ (w.repUnits fun i ↦ (π i).toGL) T v‖ = ‖v‖ := by
  refine norm_insertionConj_apply (w := w.repUnits fun i ↦ (π i).toGL) (S := T) ?_ ?_ v
  · exact fun i x ↦ (π i).norm_apply_le_one (w x)
  intro i x
  rw [GaugeTransform.repUnits_apply, ← map_inv]
  exact (π i).norm_apply_le_one (w x)⁻¹

namespace IsCovariantInsertion

/-- Gauge-related pairs in the covariance domain give insertions of the same
projective norm ([WL] `eq:covariance-law`, `prop:new-deviation`). -/
theorem norm_map_gauge {T : Finset (Σ i, CyclicArc (γ i).length)}
    {π : ∀ i, UnitaryRep G (d i)}
    {Y : PairOn N X → ⨂[ℂ] i : T, Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ}
    {D : Set (PairOn N X)} (hY : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) T D Y)
    (w : GaugeTransform G.carrier n) {q : PairOn N X} (hq : q ∈ D)
    (hwq : GaugeTransform.map G.carrier.subtype w • q ∈ D) :
    ‖Y (GaugeTransform.map G.carrier.subtype w • q)‖ = ‖Y q‖ := by
  rw [hY.map_gauge w hq hwq]
  exact norm_insertionConj_repUnits_apply T π w (Y q)

/-- The holomorphic function of [WL] `prop:new-deviation` for an insertion vanishing
at the trivial pair. The family lies in the local holomorphy domain `D₀` and reaches
a gauge transform of `q` at one. Only the larger covariance domain `D` must contain
`q` itself. The norm identity holds for an arbitrary finite set of intervals. -/
theorem exists_disc_of_expMul (T : Finset (Σ i, CyclicArc (γ i).length))
    (π : ∀ i, UnitaryRep G (d i))
    (Y : PairOn N X → ⨂[ℂ] i : T, Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ)
    (D D₀ : Set (PairOn N X)) (A J : Form1 N n) (η : ℂ) (q : PairOn N X) (x R S : ℝ)
    (_hx : 0 ≤ x) (hxR : x < R) (hq : q ∈ D) (hD : D₀ ⊆ D)
    (hhol : PairOn.HolomorphicOn G D₀ Y)
    (hcov : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) T D Y)
    (hzero : Y PairOn.trivial = 0) (hbound : ∀ p ∈ D₀, ‖Y p‖ ≤ S)
    (hmem : ∀ z : ℂ, ‖z‖ * x < R →
      PairOn.ofConfig X (expMul η (z • A) 1) (z • J) ∈ D₀ ∩ {p | p.MemComplexified G})
    (hgauge : ∃ w : GaugeTransform G.carrier n,
      PairOn.ofConfig X (expMul η A 1) J = GaugeTransform.map G.carrier.subtype w • q) :
    ∃ f : ℂ → ⨂[ℂ] i : T, Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ,
      f 0 = 0 ∧ ‖f 1‖ = ‖Y q‖ ∧
      ∀ z : ℂ, ‖z‖ * x < R → DifferentiableAt ℂ f z ∧ ‖f z‖ ≤ S := by
  let φ (z : ℂ) := PairOn.ofConfig X (expMul η (z • A) 1) (z • J)
  refine ⟨Y ∘ φ, ?_, ?_, ?_⟩
  · simp only [Function.comp_apply, φ, zero_smul, expMul_zero_left, PairOn.ofConfig_one_zero,
      hzero]
  · obtain ⟨w, hw⟩ := hgauge
    have h1 : φ 1 = GaugeTransform.map G.carrier.subtype w • q := by
      simpa only [φ, one_smul] using hw
    have hφ1 : φ 1 ∈ D₀ := (hmem 1 (by simpa only [norm_one, one_mul] using hxR)).1
    rw [Function.comp_apply, h1]
    exact hcov.norm_map_gauge w hq (h1 ▸ hD hφ1)
  · have ho : IsOpen {z : ℂ | ‖z‖ * x < R} :=
      isOpen_lt (continuous_norm.mul continuous_const) continuous_const
    have hφ : Set.MapsTo φ {z : ℂ | ‖z‖ * x < R} (D₀ ∩ {p | p.MemComplexified G}) :=
      fun {z} hz ↦ hmem z hz
    intro z hz
    exact ⟨hhol.differentiableAt_expMul_smul ho hφ hz, hbound _ (hmem z hz).1⟩

end IsCovariantInsertion

end CoreLean.WilsonLoop
