module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Group.Conj
public import CoreLean.WilsonLoop.GaugeGroup.Trace
public import CoreLean.WilsonLoop.Proof.Expectation

/-!
# Periodic lattices with unequal sides, and the Wilson action on them

The finite-volume mass gap (upstream's `drafts/FINITE_VOLUME_MASS_GAP.tex`, referred to as [FV];
`fv:N` is its line `N`) uses periodic lattices `X = (lR, R, R, R)` whose sides differ, and the
spatial three-torus of the transfer operator.  The cubic lattice `CoreLean.Site n = (ℤ/nℤ)⁴` of
`CoreLean` and [WL] is the case of equal sides in dimension four.

This file defines the periodic lattice with sides `n : Fin d → ℕ` in lattice units, the gauge
fields with values in `G` on its positive bonds, the plaquettes, the Wilson action
`∑_p (1 - Re tr U(∂p))` counting each unoriented plaquette once, the product of the Haar measures
over the positive bonds, and the partition function `Z(X) = ∫ exp (-β ∑_p s(U(∂p))) dU`
([FV] `eq:measure`, fv:43–46).

## Main definitions

* `CoreLean.WilsonLoop.wilsonTerm`: `s(V) = 1 - Re tr V` (fv:43).
* `CoreLean.WilsonLoop.TorusSite n`: the sites `∏_μ ℤ/n_μℤ`, with unit vectors `TorusSite.unit`.
* `CoreLean.WilsonLoop.TorusField G n`: the gauge fields with values in `G`.
* `CoreLean.WilsonLoop.TorusField.plaq`, `CoreLean.WilsonLoop.TorusField.action`: the plaquettes and
  the Wilson action.
* `CoreLean.WilsonLoop.TorusField.gauge`: the gauge transform `V^u(b) = u(b₋) V(b) u(b₊)⁻¹`.
* `CoreLean.WilsonLoop.torusHaar`, `CoreLean.WilsonLoop.torusPartitionFn`: `dU` and `Z(X)`.

## Main statements

* `CoreLean.WilsonLoop.TorusSite.apply_eq_apply_zero`: a function of the sites invariant under the
  unit translations is constant.
* `CoreLean.WilsonLoop.TorusField.action_eq_re_action`: on the cube of side `m` in dimension four
  the action is the real part of `CoreLean.action`.
* `CoreLean.WilsonLoop.torusPartitionFn_const`: on that cube the partition function is
  `CoreLean.WilsonLoop.partitionFunction`, the denominator of the expectation of [WL].
* `CoreLean.WilsonLoop.TorusField.gauge_const`: on that cube the gauge transform is
  `CoreLean.WilsonLoop.GField.gauge`.
* `CoreLean.WilsonLoop.measurePreserving_gauge`: the measure `dU` is gauge invariant.
* `CoreLean.WilsonLoop.wilsonTerm_mul_mul_inv`, `CoreLean.WilsonLoop.TorusField.plaq_gauge`: the
  plaquette weight is a class function, and gauge transforms conjugate the plaquettes.

## Implementation notes

`CoreLean.Site n` is `Fin 4 → ZMod n`, a lattice with equal sides, and generalising it would
change the definitions on which all of upstream's library rests.  The lattice with sides `n` is
the dependent product `(μ : Fin d) → ZMod (n μ)`; for `d = 4` and constant sides it is
definitionally `CoreLean.Site m`, and the gauge fields are definitionally `GField G m`, so that the
bridge lemmas are statements about the action only.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Term

variable {G : GaugeGroup N}

/-- **The plaquette weight** `s(V) = 1 - Re tr V` of the Wilson action, with the normalised trace
`tr = N⁻¹ Tr` ([FV] `eq:measure`, fv:43). -/
def wilsonTerm (g : G.carrier) : ℝ :=
  1 - (ntr ((g : GLN) : Mat)).re

/-- The plaquette weight is continuous. -/
@[fun_prop]
theorem continuous_wilsonTerm : Continuous (wilsonTerm (G := G)) := by
  unfold wilsonTerm ntr
  fun_prop

/-- **The plaquette weight is a class function**: `s(g h g⁻¹) = s(h)`. -/
theorem wilsonTerm_mul_mul_inv (g h : G.carrier) : wilsonTerm (g * h * g⁻¹) = wilsonTerm h := by
  simp only [wilsonTerm, ntr, Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
  rw [Matrix.trace_mul_cycle, Units.inv_mul, one_mul]

/-- The plaquette weight is nonnegative: `Re tr V ≤ 1`. -/
theorem wilsonTerm_nonneg (g : G.carrier) : 0 ≤ wilsonTerm g :=
  sub_nonneg.2 (GaugeGroup.re_ntr_le_one g)

/-- **The plaquette weight is invariant under inversion**: `s(V⁻¹) = s(V)`, the inverse of a
unitary matrix being its adjoint (`CoreLean.inv_coe_unitary`). -/
@[simp]
theorem wilsonTerm_inv (g : G.carrier) : wilsonTerm g⁻¹ = wilsonTerm g := by
  simp only [wilsonTerm, ntr, Subgroup.coe_inv, inv_coe_unitary (G.unitary g g.2),
    Matrix.trace_conjTranspose]
  simp [Complex.mul_re]

end Term

/-! ### The periodic lattice with sides `n` -/

/-- The sites `∏_μ ℤ/n_μℤ` of the periodic lattice with sides `n μ` in lattice units. -/
abbrev TorusSite {d : ℕ} (n : Fin d → ℕ) := (μ : Fin d) → ZMod (n μ)

/-- The unit vector `e_μ` of the periodic lattice. -/
def TorusSite.unit {d : ℕ} {n : Fin d → ℕ} (μ : Fin d) : TorusSite n :=
  Pi.single μ 1

/-- The unit vectors of the cube of side `m` in dimension four are those of `CoreLean.Site m`. -/
theorem TorusSite.unit_const (m : ℕ) (μ : Fin 4) :
    (TorusSite.unit μ : TorusSite fun _ : Fin 4 ↦ m) = CoreLean.unit m μ :=
  rfl

/-- **A function on the periodic lattice which is invariant under the unit translations is
constant.** -/
theorem TorusSite.apply_eq_apply_zero {d : ℕ} {n : Fin d → ℕ} [∀ μ, NeZero (n μ)] {β : Type*}
    {f : TorusSite n → β} (hf : ∀ κ y, f (y + TorusSite.unit κ) = f y) (y : TorusSite n) :
    f y = f 0 := by
  have hk (κ : Fin d) (k : ℕ) (y : TorusSite n) : f (y + k • TorusSite.unit κ) = f y := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, ← add_assoc, hf, ih]
  have hy : y = ∑ κ, (y κ).val • TorusSite.unit κ := by
    conv_lhs => rw [← Finset.univ_sum_single y]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    rw [TorusSite.unit, ← Pi.single_smul, nsmul_one, ZMod.natCast_zmod_val]
  rw [hy]
  induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | insert κ s hκ ih => rw [Finset.sum_insert hκ, add_comm, hk, ih]

/-- A gauge field with values in `G` on the periodic lattice with sides `n`: an element of `G` for
each positive bond `(μ, x) = ⟨x, x + e_μ⟩`. -/
abbrev TorusField (G : GaugeGroup N) {d : ℕ} (n : Fin d → ℕ) := Fin d → TorusSite n → G.carrier

namespace TorusField

variable {G : GaugeGroup N} {d : ℕ} {n : Fin d → ℕ}

/-- The plaquette `U(∂p_{μν}(x)) = U_μ(x) U_ν(x + e_μ) U_μ(x + e_ν)⁻¹ U_ν(x)⁻¹`. -/
def plaq (V : TorusField G n) (μ ν : Fin d) (x : TorusSite n) : G.carrier :=
  V μ x * V ν (x + TorusSite.unit μ) * (V μ (x + TorusSite.unit ν))⁻¹ * (V ν x)⁻¹

theorem continuous_plaq (μ ν : Fin d) (x : TorusSite n) :
    Continuous fun V : TorusField G n ↦ V.plaq μ ν x := by
  unfold plaq
  fun_prop

/-- **The gauge transform** `V^u(b) = u(b₋) V(b) u(b₊)⁻¹` of a field by a gauge transformation
`u` of the sites ([WL] `eq:gauge-transformation`; on the cube, `TorusField.gauge_const`). -/
def gauge (V : TorusField G n) (u : TorusSite n → G.carrier) : TorusField G n :=
  fun μ x ↦ u x * V μ x * (u (x + TorusSite.unit μ))⁻¹

@[simp]
theorem gauge_apply (V : TorusField G n) (u : TorusSite n → G.carrier) (μ : Fin d)
    (x : TorusSite n) : V.gauge u μ x = u x * V μ x * (u (x + TorusSite.unit μ))⁻¹ :=
  rfl

@[simp]
theorem gauge_one (V : TorusField G n) : V.gauge 1 = V := by
  ext1 μ; ext1 x
  simp

/-- Gauge transforms compose: `(V^u)^v = V^{v u}`. -/
theorem gauge_gauge (V : TorusField G n) (u v : TorusSite n → G.carrier) :
    (V.gauge u).gauge v = V.gauge (v * u) := by
  ext1 μ; ext1 x
  simp [mul_assoc]

@[simp]
theorem gauge_gauge_inv (V : TorusField G n) (u : TorusSite n → G.carrier) :
    (V.gauge u).gauge u⁻¹ = V := by
  rw [gauge_gauge, inv_mul_cancel, gauge_one]

/-- **The plaquette of a gauge transform is conjugate to the plaquette**:
`V^u(∂p_{μν}(x)) = u(x) V(∂p_{μν}(x)) u(x)⁻¹`. -/
theorem plaq_gauge (V : TorusField G n) (u : TorusSite n → G.carrier) (μ ν : Fin d)
    (x : TorusSite n) : (V.gauge u).plaq μ ν x = u x * V.plaq μ ν x * (u x)⁻¹ := by
  simp only [plaq, gauge_apply, add_right_comm x (TorusSite.unit ν)]
  group

variable [∀ μ, NeZero (n μ)]

/-- **The Wilson action** `∑_p s(U(∂p))`, each unoriented plaquette counted once, as the
plaquettes `p_{μν}(x)` with `μ < ν` ([FV] `eq:measure`, fv:43–44). -/
def action (V : TorusField G n) : ℝ :=
  ∑ x : TorusSite n, ∑ μ : Fin d, ∑ ν : Fin d, if μ < ν then wilsonTerm (V.plaq μ ν x) else 0

theorem continuous_action : Continuous (action : TorusField G n → ℝ) := by
  unfold action
  refine continuous_finsetSum _ fun x _ ↦ continuous_finsetSum _ fun μ _ ↦
    continuous_finsetSum _ fun ν _ ↦ ?_
  split_ifs
  · exact continuous_wilsonTerm.comp (continuous_plaq μ ν x)
  · exact continuous_const

end TorusField

/-! ### The cube of side `m` -/

section Cube

variable {G : GaugeGroup N} {m : ℕ} [NeZero m]

/-- The plaquettes of a gauge field on the cube are those of `CoreLean.plaq`. -/
theorem TorusField.coe_plaq_const (V : GField G m) (μ ν : Fin 4) (x : Site m) :
    ((TorusField.plaq (n := fun _ : Fin 4 ↦ m) V μ ν x : G.carrier) : GLN) =
      CoreLean.plaq V.toConfig μ ν x := by
  rw [plaq_eq]
  simp [TorusField.plaq, GField.toConfig, TorusSite.unit_const]

/-- **On the cube the action is the real part of `CoreLean.action`.** -/
theorem TorusField.action_eq_re_action (V : GField G m) :
    TorusField.action (n := fun _ : Fin 4 ↦ m) V = (CoreLean.action V.toConfig).re := by
  simp only [TorusField.action, CoreLean.action, Complex.re_sum]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun μ _ ↦
    Finset.sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · rw [actionTerm, ← TorusField.coe_plaq_const,
      ntr_reW_of_unitary _ (G.unitary _ (TorusField.plaq (n := fun _ : Fin 4 ↦ m) V μ ν x).2)]
    simp [wilsonTerm]
  · simp

omit [NeZero m] in
/-- On the cube the gauge transform is `CoreLean.WilsonLoop.GField.gauge`. -/
theorem TorusField.gauge_const (V : GField G m) (u : Site m → G.carrier) :
    TorusField.gauge (n := fun _ : Fin 4 ↦ m) V u = V.gauge u :=
  rfl

end Cube

/-! ### The measure and the partition function -/

/-- The gauge group is second countable.  A shortcut: found through the subtype of matrices, the
instance exceeds `synthInstance.maxSize` inside products of spaces of fields, where it is needed
for their Borel σ-algebras (`Prod.opensMeasurableSpace`). -/
instance instSecondCountableTopologyCarrier (G : GaugeGroup N) :
    SecondCountableTopology G.carrier :=
  inferInstance

section Measure

variable (G : GaugeGroup N) [CompactSpace G.carrier] {d : ℕ} (n : Fin d → ℕ) [∀ μ, NeZero (n μ)]

/-- The measure `dU`: one normalised Haar measure per positive bond ([FV], after
`eq:measure`, fv:44). -/
def torusHaar : Measure (TorusField G n) :=
  Measure.pi fun _ ↦ Measure.pi fun _ ↦ haar G

instance : IsProbabilityMeasure (torusHaar G n) := by
  unfold torusHaar
  infer_instance

/-- The measure `dU` charges every nonempty open set of fields. -/
instance : (torusHaar G n).IsOpenPosMeasure := by
  unfold torusHaar
  infer_instance

/-- **The measure `dU` is gauge invariant**: on each positive bond `b` the gauge transform is
`g ↦ u(b₋) g u(b₊)⁻¹`, a left and a right translation of the compact group (as
`CoreLean.WilsonLoop.measurePreserving_smul` on the cube). -/
theorem measurePreserving_gauge (u : TorusSite n → G.carrier) :
    MeasurePreserving (·.gauge u) (torusHaar G n) (torusHaar G n) :=
  measurePreserving_pi _ _ fun μ ↦
    measurePreserving_pi_mul_mul (haar G) u fun x ↦ (u (x + TorusSite.unit μ))⁻¹

/-- **The partition function** `Z(X) = ∫ exp (-β ∑_p s(U(∂p))) dU` of the periodic lattice with
sides `n` at the coupling `β` ([FV] `eq:measure`, fv:43). -/
def torusPartitionFn (β : ℝ) : ℝ :=
  ∫ V, Real.exp (-β * V.action) ∂torusHaar G n

/-- **On the cube of side `m` in dimension four the partition function is that of [WL]**, the
denominator of `CoreLean.WilsonLoop.expect`. -/
theorem torusPartitionFn_const (m : ℕ) [NeZero m] (β : ℝ) :
    torusPartitionFn G (fun _ : Fin 4 ↦ m) β = partitionFunction G m β := by
  simp only [torusPartitionFn, partitionFunction, gibbsWeight, TorusField.action_eq_re_action]
  rfl

end Measure

end WilsonLoop

end CoreLean
