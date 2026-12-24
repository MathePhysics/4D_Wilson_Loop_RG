module

public import CoreLean.WilsonLoop.Lattice.GaugeTransform
public import CoreLean.WilsonLoop.Sanity.Gauge

@[expose] public section

/-!
# Gauge fields with values in `G` — values, parallel transport, gauge action, continuity

The gauge fields `CoreLean.WilsonLoop.GField G n` with values in a gauge group `G ⊆ GL(N, ℂ)` are
the space on which the measure of the lattice theory lives ([WL] `eq:lattice-measure`).  This file
gathers their basic API: the values on the bonds, the parallel transport, the action of the gauge
transformations `CoreLean.WilsonLoop.GaugeTransform G.carrier n`, and continuity.

The definitions `GField`, `GField.toConfig` and `GField.hol` are in
`CoreLean.WilsonLoop.Lattice`; `GField.gauge`, `GField.hol_append` and `GField.hol_gauge` are in
`CoreLean.WilsonLoop.Sanity.Gauge`.

## Main definitions

* `CoreLean.WilsonLoop.GField.val`: the value `U(b)` of a gauge field on a bond, as an element of
  `G`.
* The gauge action `u • V` of `GaugeTransform G.carrier n` on `GField G n`, an instance of
  `CoreLean.WilsonLoop.GaugeTransform` (the fields with values in `K = G`).

## Main statements

* `CoreLean.WilsonLoop.GField.ext`: two gauge fields with the same values on the positive bonds
  are equal; `CoreLean.WilsonLoop.GField.val_eq_of_forall_pos` is the local form: two fields
  which agree on the positive bonds with both ends in a set agree on every bond with both ends in
  it (from `CoreLean.Config.val_eq_of_forall_pos`, the same for configurations).
* `CoreLean.WilsonLoop.GField.smul_eq_gauge`, `CoreLean.WilsonLoop.GField.gauge_eq_smul`: the
  action is `GField.gauge`; hence `GField.gauge_one` and `GField.gauge_gauge`;
  `GField.gauge_apply_mul_inv_gauge_apply`: the quotient of two fields at a bond is conjugated.
* `CoreLean.WilsonLoop.GField.toConfig_smul`: the configuration of `u • V` is the gauge
  transform `CoreLean.Config.gauge` of the configuration of `V` by `u`, read in `GL(N, ℂ)`: the
  action agrees with upstream's action on configurations.
* `CoreLean.WilsonLoop.GField.val_smul`, `CoreLean.WilsonLoop.GField.hol_smul`:
  `(u • V)(b) = u(b₋) V(b) u(b₊)⁻¹`, and `(u • V)(γ) = u(x) V(γ) u(y)⁻¹` along a path from `x` to
  `y`.
* `CoreLean.WilsonLoop.Ensemble.observable_smul`: the observables of loop ensembles are gauge
  invariant.
* `CoreLean.WilsonLoop.GField.continuous_toConfig`, `CoreLean.WilsonLoop.GField.continuous_val`,
  `CoreLean.WilsonLoop.GField.continuous_hol`: continuity in the field.

## Implementation notes

`GField G n` is an abbreviation for `Fin 4 → Site n → G.carrier`, so that the topology, the
σ-algebra and the gauge action are those of the functions; the gauge action is the instance
`MulAction (GaugeTransform K n) (Fin 4 → Site n → K)` with `K = G.carrier`.  The action of a bare
function `Site n → G.carrier` on `GField G n` (`Pi.instSMul`) is the pointwise product, not the
gauge action: gauge transformations are always of type `GaugeTransform G.carrier n`.

`GField.gauge`, `hol_append`, `GField.hol_append` and `GField.hol_gauge` are core API living in
upstream's `Sanity/Gauge.lean`; they belong with this file.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Two configurations agree on a bond whose ends satisfy `P` if they agree on every positive bond
whose ends satisfy `P`. -/
theorem _root_.CoreLean.Config.val_eq_of_forall_pos {U U' : Config N n} {P : Site n → Prop}
    {b : Bond n} (hs : P b.site) (hp : P b.plus)
    (h : ∀ μ w, P w → P (w + unit n μ) → U μ w = U' μ w) : U.val b = U'.val b := by
  obtain ⟨x, μ, _ | _⟩ := b
  · simp only [Bond.plus, Bool.false_eq_true, ↓reduceIte] at hp
    simp only [Config.val, Bool.false_eq_true, ↓reduceIte]
    rw [h μ _ hp (by simpa using hs)]
  · simp only [Bond.plus, ↓reduceIte] at hp
    simp only [Config.val, ↓reduceIte]
    rw [h μ x hs hp]

namespace GField

variable {G : GaugeGroup N}

/-- Two gauge fields with the same values on the positive bonds are equal.  Not an `@[ext]`
lemma: `GField G n` is an abbreviation, and the attribute would make it a candidate for every
`ext` goal on functions `Fin 4 → _`. -/
theorem ext {V W : GField G n} (h : ∀ μ x, V μ x = W μ x) : V = W :=
  funext fun μ ↦ funext (h μ)

@[simp]
theorem toConfig_apply (V : GField G n) (μ : Fin 4) (x : Site n) :
    V.toConfig μ x = (V μ x : GLN) := rfl

/-- The configuration of the trivial gauge field is the trivial configuration. -/
@[simp]
theorem toConfig_one : (1 : GField G n).toConfig = 1 := rfl

/-- `GField.toConfig` is injective: a gauge field is determined by its configuration. -/
theorem toConfig_injective : Function.Injective (toConfig : GField G n → Config N n) :=
  fun _ _ h ↦ ext fun μ x ↦ Subtype.ext (congrFun (congrFun h μ) x)

/-! ### Values on the bonds and parallel transport -/

/-- The value `U(b)` of a gauge field with values in `G` on a bond, as an element of `G`. -/
def val (V : GField G n) (b : Bond n) : G.carrier := ⟨V.toConfig.val b, V.val_mem b⟩

@[simp]
theorem coe_val (V : GField G n) (b : Bond n) : (V.val b : GLN) = V.toConfig.val b := rfl

@[simp]
theorem val_pos (V : GField G n) (x : Site n) (μ : Fin 4) :
    V.val ⟨x, μ, true⟩ = V μ x := by
  ext1; simp [Config.val, GField.toConfig]

/-- The value of a gauge field on a negative bond. -/
theorem val_neg (V : GField G n) (x : Site n) (ν : Fin 4) :
    V.val ⟨x, ν, false⟩ = (V ν (x - unit n ν))⁻¹ := by
  ext1; simp [Config.val, GField.toConfig]

/-- Two fields agree on a bond whose ends satisfy `P` if they agree on every positive bond whose
ends satisfy `P`. -/
theorem val_eq_of_forall_pos {V V' : GField G n} {P : Site n → Prop} {b : Bond n}
    (hs : P b.site) (hp : P b.plus) (h : ∀ μ w, P w → P (w + unit n μ) → V μ w = V' μ w) :
    V.val b = V'.val b :=
  Subtype.ext <| Config.val_eq_of_forall_pos hs hp fun μ w hw hw' ↦
    congrArg Subtype.val (h μ w hw hw')

/-- `U(b⁻¹) = U(b)⁻¹`. -/
theorem val_rev [NeZero n] (V : GField G n) (b : Bond n) : V.val b.rev = (V.val b)⁻¹ := by
  ext1; simp [Config.val_rev]

@[simp]
theorem coe_hol (V : GField G n) (γ : List (Bond n)) : (V.hol γ : GLN) = V.toConfig.hol γ := rfl

/-- The parallel transport as the product of the values on the bonds. -/
theorem hol_eq_prod (V : GField G n) (γ : List (Bond n)) :
    V.hol γ = (γ.map V.val).prod := by
  ext1
  induction γ with
  | nil => rfl
  | cons b γ ih =>
    simp only [List.map_cons, List.prod_cons, Subgroup.coe_mul, ← ih]
    rfl

/-- The parallel transport along `b :: γ` is `U(b) U(γ)`. -/
@[simp]
theorem hol_cons (V : GField G n) (b : Bond n) (γ : List (Bond n)) :
    V.hol (b :: γ) = V.val b * V.hol γ := by
  simp [hol_eq_prod]

/-! ### The gauge action -/

/-- The gauge action on the gauge fields with values in `G` is `GField.gauge`. -/
theorem smul_eq_gauge (u : GaugeTransform G.carrier n) (V : GField G n) : u • V = V.gauge u :=
  rfl

/-- `GField.gauge` is the gauge action. -/
theorem gauge_eq_smul (V : GField G n) (u : Site n → G.carrier) :
    V.gauge u = GaugeTransform.ofFun u • V := rfl

@[simp]
theorem gauge_one (V : GField G n) : V.gauge 1 = V := one_smul (GaugeTransform G.carrier n) V

/-- `(V^u)^v = V^{v u}`. -/
theorem gauge_gauge (V : GField G n) (u v : Site n → G.carrier) :
    (V.gauge u).gauge v = V.gauge (v * u) :=
  (mul_smul (GaugeTransform.ofFun v) (GaugeTransform.ofFun u) V).symm

/-- The configuration of `u • V` is the gauge transform of the configuration of `V` by `u` read
in `GL(N, ℂ)`: the gauge action on gauge fields agrees with upstream's `CoreLean.Config.gauge`
through `GField.toConfig`. -/
theorem toConfig_smul (u : GaugeTransform G.carrier n) (V : GField G n) :
    (u • V).toConfig = GaugeTransform.map G.carrier.subtype u • V.toConfig := rfl

/-- `toConfig_smul` in terms of `CoreLean.Config.gauge`. -/
theorem toConfig_smul_eq_gauge (u : GaugeTransform G.carrier n) (V : GField G n) :
    (u • V).toConfig = V.toConfig.gauge fun x ↦ (u x : GLN) := by
  rw [toConfig_smul, Config.smul_eq_gauge]
  rfl

/-- `(u • V)(b) = u(b₋) V(b) u(b₊)⁻¹` on every bond. -/
theorem val_smul [NeZero n] (u : GaugeTransform G.carrier n) (V : GField G n) (b : Bond n) :
    (u • V).val b = u b.site * V.val b * (u b.plus)⁻¹ := by
  ext1
  rw [coe_val, toConfig_smul_eq_gauge, Config.val_gauge]
  rfl

/-- A gauge transformation `u` multiplies the parallel transport along a path from `x` to `y`
by `u x` on the left and by `(u y)⁻¹` on the right. -/
theorem hol_smul [NeZero n] (u : GaugeTransform G.carrier n) (V : GField G n) {x y : Site n}
    {γ : List (Bond n)} (h : IsPathFromTo x γ y) :
    (u • V).hol γ = u x * V.hol γ * (u y)⁻¹ :=
  V.hol_gauge u h

/-- Two gauge fields agree at a bond after a gauge transformation if and only if they agree
before (for `u • V`, this is `GaugeTransform.smul_apply_eq_iff`). -/
theorem gauge_apply_eq_iff (X Y : GField G n) (w : Site n → G.carrier) (μ : Fin 4)
    (y : Site n) : X.gauge w μ y = Y.gauge w μ y ↔ X μ y = Y μ y :=
  GaugeTransform.smul_apply_eq_iff (GaugeTransform.ofFun w) X Y μ y

/-- **The quotient of two gauge fields at a bond is conjugated by a gauge transformation of
both**: `V^u(b) W^u(b)⁻¹ = u(b₋) V(b) W(b)⁻¹ u(b₋)⁻¹`
(`GaugeTransform.smul_apply_mul_inv_smul_apply`). -/
theorem gauge_apply_mul_inv_gauge_apply (V W : GField G n) (u : Site n → G.carrier) (μ : Fin 4)
    (x : Site n) : V.gauge u μ x * (W.gauge u μ x)⁻¹ = u x * (V μ x * (W μ x)⁻¹) * (u x)⁻¹ :=
  GaugeTransform.smul_apply_mul_inv_smul_apply (GaugeTransform.ofFun u) V W μ x

end GField

variable {G : GaugeGroup N}

/-- For `n ≠ 0`, a gauge transformation of the finer lattice conjugates the holonomy of a loop
by its value at the image of the base point. -/
theorem Loop.hol_smul [NeZero n] (C : Loop n) (r : ℕ) (u : GaugeTransform G.carrier (r * n))
    (V : GField G (r * n)) :
    C.hol r (u • V) = u (scaleSite r C.base) * C.hol r V * (u (scaleSite r C.base))⁻¹ :=
  C.hol_gauge r u V

/-- For `n ≠ 0`, the observable of a loop ensemble is invariant under the gauge transformations
of the finer lattice. -/
@[simp]
theorem Ensemble.observable_smul [NeZero n] (E : Ensemble n G) (r : ℕ)
    (u : GaugeTransform G.carrier (r * n)) (V : GField G (r * n)) :
    E.observable r (u • V) = E.observable r V :=
  E.observable_gauge r u V

/-! ### Continuity -/

namespace GField

/-- The configuration of a gauge field with values in `G` depends continuously on it. -/
theorem continuous_toConfig :
    Continuous (GField.toConfig : GField G n → Config N n) := by
  unfold GField.toConfig
  fun_prop

/-- The value of a gauge field on a bond depends continuously on the field. -/
theorem continuous_val_toConfig (b : Bond n) :
    Continuous fun V : GField G n ↦ V.toConfig.val b := by
  unfold Config.val GField.toConfig
  split_ifs <;> fun_prop

/-- The value of a gauge field on a bond depends continuously on the field. -/
theorem continuous_val (b : Bond n) : Continuous fun V : GField G n ↦ V.val b :=
  (GField.continuous_val_toConfig b).subtype_mk _

/-- The parallel transport along a path depends continuously on the gauge field. -/
theorem continuous_hol (γ : List (Bond n)) :
    Continuous fun V : GField G n ↦ V.hol γ := by
  refine Continuous.subtype_mk ?_ _
  unfold Config.hol
  exact continuous_list_prod _ fun b _ ↦ by
    simpa using GField.continuous_val_toConfig (G := G) b

end GField

end WilsonLoop

end CoreLean
