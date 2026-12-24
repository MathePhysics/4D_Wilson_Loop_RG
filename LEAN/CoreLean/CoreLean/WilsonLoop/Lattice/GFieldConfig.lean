module

public import CoreLean.LatticeKappa
public import CoreLean.WilsonLoop.Lattice.GFieldCast

@[expose] public section

/-!
# Gauge fields as configurations with values in `G` — `GField G n ≃ {U // IsGField G U}`

Our gauge fields `CoreLean.WilsonLoop.GField G n` are functions from the positive bonds to the
subgroup `G.carrier`; upstream's configurations `CoreLean.Config N n` take values in `GL(N, ℂ)`, and
upstream records that a configuration has values in `G` by the predicate
`CoreLean.LatticeKappa.IsGField G` (`LatticeKappa.lean`), used throughout its retained layer.
This file shows that the two descriptions are the same: `GField.toConfig` is a bijection onto the
configurations satisfying `IsGField G`.

## Main definitions

* `CoreLean.WilsonLoop.GField.ofConfig`: the gauge field of a configuration with values in `G`.
* `CoreLean.WilsonLoop.GField.equivIsGField`: `GField G n ≃ {U : Config N n // IsGField G U}`.

## Main statements

* `CoreLean.WilsonLoop.GField.isGField_toConfig`: the configuration of a gauge field has values
  in `G`.
* `CoreLean.WilsonLoop.GField.range_toConfig`: the configurations of the gauge fields are exactly
  those with values in `G`.
* `CoreLean.LatticeKappa.isGField_cast`: having values in `G` is invariant under the transport
  along an equality of sizes (`CoreLean.Config.cast`).

## References

* [WL], the paragraph after `eq:lattice-spacing` (the gauge fields with values in `G`).
-/

namespace CoreLean

namespace LatticeKappa

variable {N n n' : ℕ}

/-- A transported configuration has values in `G` if and only if the configuration does. -/
@[simp]
theorem isGField_cast {G : GaugeGroup N} (h : n = n') {U : Config N n} :
    IsGField G (U.cast h) ↔ IsGField G U := by
  subst h
  rfl

end LatticeKappa

namespace WilsonLoop

namespace GField

variable {N n : ℕ} {G : GaugeGroup N}

open LatticeKappa

/-- The configuration of a gauge field with values in `G` has values in `G`. -/
theorem isGField_toConfig (V : GField G n) : IsGField G V.toConfig :=
  fun μ x ↦ (V μ x).2

/-- The gauge field of a configuration with values in `G`. -/
def ofConfig (U : Config N n) (hU : IsGField G U) : GField G n :=
  fun μ x ↦ ⟨U μ x, hU μ x⟩

@[simp]
theorem coe_ofConfig_apply (U : Config N n) (hU : IsGField G U) (μ : Fin 4)
    (x : Site n) : (ofConfig U hU μ x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = U μ x :=
  rfl

@[simp]
theorem toConfig_ofConfig (U : Config N n) (hU : IsGField G U) :
    (ofConfig U hU).toConfig = U :=
  rfl

@[simp]
theorem ofConfig_toConfig (V : GField G n) : ofConfig V.toConfig V.isGField_toConfig = V :=
  rfl

/-- **The configurations of the gauge fields are those with values in `G`** (upstream's
`CoreLean.LatticeKappa.IsGField`); with `GField.toConfig_injective`, `GField.toConfig` is a
bijection onto them. -/
theorem range_toConfig : Set.range (toConfig : GField G n → Config N n) = {U | IsGField G U} :=
  Set.ext fun U ↦ ⟨fun ⟨V, hV⟩ ↦ hV ▸ V.isGField_toConfig, fun hU ↦ ⟨ofConfig U hU, rfl⟩⟩

/-- **Gauge fields are configurations with values in `G`**: `GField.toConfig` as an equivalence
of `GField G n` with the configurations satisfying upstream's `CoreLean.LatticeKappa.IsGField`. -/
def equivIsGField (G : GaugeGroup N) (n : ℕ) : GField G n ≃ {U : Config N n // IsGField G U} where
  toFun V := ⟨V.toConfig, V.isGField_toConfig⟩
  invFun U := ofConfig U.1 U.2
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_equivIsGField_apply (V : GField G n) :
    (equivIsGField G n V : Config N n) = V.toConfig :=
  rfl

@[simp]
theorem toConfig_equivIsGField_symm_apply (U : {U : Config N n // IsGField G U}) :
    ((equivIsGField G n).symm U).toConfig = U :=
  rfl

end GField

end WilsonLoop

end CoreLean
