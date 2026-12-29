module

public import CoreLean.WilsonLoop.Lattice.ConfigCast
public import CoreLean.WilsonLoop.Lattice.GField

/-!
# Gauge fields along an equality of sizes

The lattices of `CoreLean.WilsonLoop` and of upstream's `CoreLean.MultiscaleAverages` have
sizes which are equal only propositionally (`fineSize L n j = L^j n` against
`nn h m k j = 2 L^{m + (k - j)}`, and `Scales.size` against the lattices `T^{(j)}` of a run).
This file transports gauge fields along such equalities; `CoreLean.Config.cast`
(`Lattice/ConfigCast.lean`) is the counterpart for configurations.

## Main definitions

* `CoreLean.WilsonLoop.GField.cast`: a gauge field of the lattice with `n` sites per side as a
  gauge field of the lattice with `n' = n` sites per side.

## Main statements

* `CoreLean.WilsonLoop.GField.cast_rfl`, `CoreLean.WilsonLoop.GField.cast_cast`: the transport
  along `rfl` is the identity, and transports compose.
* `CoreLean.WilsonLoop.GField.continuous_cast`: the transport is continuous.
* `CoreLean.WilsonLoop.GField.cast_apply_eq`, `GField.cast_apply`: the value of a transported
  field at a site is its value at the site transported back.
* `CoreLean.WilsonLoop.GField.cast_gauge`: transport commutes with gauge transformations.
* `CoreLean.WilsonLoop.GField.toConfig_cast`: the configuration of a transported field is the
  transported configuration.

## Implementation notes

The transport along equalities of sizes is a topic of its own, separate from the basic API of
`Lattice/GField.lean`; it pairs with `Lattice/ConfigCast.lean`.  (The binders of
`Lattice/GField.lean` also put the size `n` before the group `G`, while the transport takes them
in the order `G`, `n`, `n'`.)
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace GField

variable {G : GaugeGroup N} {n n' : ℕ}

/-- A gauge field of the lattice with `n` sites per side as a gauge field of the lattice with
`n' = n` sites per side. -/
def cast (h : n = n') (V : GField G n) : GField G n' := h ▸ V

/-- The transport along `rfl` is the identity. -/
@[simp]
theorem cast_rfl (V : GField G n) : V.cast rfl = V := rfl

theorem continuous_cast (h : n = n') : Continuous (cast (G := G) h) := by
  subst h
  exact continuous_id

/-- The transports along two equalities of sizes compose. -/
theorem cast_cast {n'' : ℕ} (h : n = n') (h' : n' = n'') (V : GField G n) :
    (V.cast h).cast h' = V.cast (h.trans h') := by
  subst h h'
  rfl

/-- The transport of the trivial gauge field is the trivial gauge field. -/
@[simp]
theorem cast_one (h : n = n') : (1 : GField G n).cast h = 1 := by
  subst h
  rfl

/-- The transported gauge field at the transported site is the gauge field at the site. -/
@[simp]
theorem cast_apply_cast (h : n = n') (V : GField G n) (μ : Fin 4) (x : Site n) :
    V.cast h μ (x.cast h) = V μ x := by
  subst h
  rfl

/-- The value of a transported field at a site is the value of the field at the site transported
back; unlike `GField.cast_apply` it needs no `NeZero`. -/
theorem cast_apply_eq (h : n = n') (V : GField G n) (μ : Fin 4) (x : Site n') :
    V.cast h μ x = V μ (x.cast h.symm) := by
  subst h
  rfl

/-- The value of a transported field at a site is the value of the field at the transported
site. -/
theorem cast_apply [NeZero n] (h : n = n') (V : GField G n) (μ : Fin 4) (x : Site n') :
    V.cast h μ x = V μ fun σ ↦ ((x σ).val : ZMod n) := by
  subst h
  simp only [cast_rfl, ZMod.natCast_zmod_val]

/-- Transport commutes with the gauge action (Core, `lem:average`(iii)).
The gauge transformation is evaluated at the site transported back, as in `Config.cast_gauge`. -/
theorem cast_gauge (h : n = n') (V : GField G n) (u : Site n → G.carrier) :
    (V.gauge u).cast h = (V.cast h).gauge fun y ↦ u (y.cast h.symm) := by
  subst h
  rfl

/-- The configuration of a transported gauge field is the transported configuration. -/
@[simp]
theorem toConfig_cast (h : n = n') (V : GField G n) : (V.cast h).toConfig = V.toConfig.cast h := by
  subst h
  rfl

end GField

end WilsonLoop

end CoreLean
