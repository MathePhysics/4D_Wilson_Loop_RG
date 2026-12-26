module

public import CoreLean.WilsonLoop.Lattice.ConfigCast
public import CoreLean.WilsonLoop.Lattice.GaugeTransform

/-!
# Gauge transformations along an equality of sizes

A gauge transformation `u` of `Site n`, read on `Site n'` along `h : n = n'`: the transformation
`y ↦ u(y)` by which the transported configurations are transformed (`Config.cast_gauge`).  It is
used wherever a configuration of our lattices is compared with one of upstream's lattice
`Site (SequenceAverages.N0 S)`.

## Main definitions

* `CoreLean.WilsonLoop.GaugeTransform.cast h`: the isomorphism of the groups of gauge
  transformations along `h : n = n'`.
* `CoreLean.Site.castGauge`: a gauge transformation with values in a subgroup `H` of `GL(N, ℂ)`
  (a gauge group `G`, or `G^c`), transported and read with values in `GL(N, ℂ)`
  (`GaugeTransform.cast` of `GaugeTransform.map H.subtype`).

## Main statements

* `CoreLean.WilsonLoop.GaugeTransform.cast_apply`, `cast_apply_cast`, `cast_symm`, `cast_rfl`:
  the values and the inverse of the transport.
* `CoreLean.Site.castGauge_cast`, `CoreLean.Site.castGauge_mem`: the values of the transported
  transformation with values in `H`.
* `CoreLean.Config.cast_gauge_castGauge`: the transport of `U^u` is the transform of the transport
  of `U` by the transported `u`.
-/

@[expose] public section

namespace CoreLean

variable {N n n' : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop.GaugeTransform

variable {K : Type*} [Group K]

/-- **The gauge transformations along an equality of sizes**: the isomorphism of the groups of
gauge transformations of `Site n` and `Site n'` along `h : n = n'`, `u ↦ (y ↦ u(y))`. -/
def cast (h : n = n') : GaugeTransform K n ≃* GaugeTransform K n' where
  toFun u := ofFun fun y ↦ u (y.cast h.symm)
  invFun u := ofFun fun x ↦ u (x.cast h)
  left_inv u := ext fun x ↦ by simp only [ofFun_apply, Site.cast_symm_cast]
  right_inv u := ext fun y ↦ by simp only [ofFun_apply, Site.cast_cast_symm]
  map_mul' _ _ := rfl

@[simp]
theorem cast_apply (h : n = n') (u : GaugeTransform K n) (y : Site n') :
    cast h u y = u (y.cast h.symm) :=
  rfl

/-- The transported transformation at the transported site is the transformation at the site. -/
@[simp]
theorem cast_apply_cast (h : n = n') (u : GaugeTransform K n) (x : Site n) :
    cast h u (x.cast h) = u x := by
  rw [cast_apply, Site.cast_symm_cast]

@[simp]
theorem cast_symm (h : n = n') : (cast h : GaugeTransform K n ≃* _).symm = cast h.symm :=
  rfl

@[simp]
theorem cast_rfl : (cast rfl : GaugeTransform K n ≃* _) = MulEquiv.refl _ :=
  rfl

end WilsonLoop.GaugeTransform

open WilsonLoop

namespace Site

/-- **A gauge transformation along an equality of sizes**: `u : Site n → H` with values in a
subgroup `H` of `GL(N, ℂ)`, read on `Site n'` along `h : n = n'`, with values in `GL(N, ℂ)`: the
transport (`GaugeTransform.cast`) of the transformation with values in `GL(N, ℂ)`
(`GaugeTransform.map H.subtype`). -/
def castGauge {H : Subgroup GLN} (h : n = n') (u : Site n → H) : Site n' → GLN :=
  ⇑(GaugeTransform.cast h (GaugeTransform.map H.subtype (GaugeTransform.ofFun u)))

theorem castGauge_apply {H : Subgroup GLN} (h : n = n') (u : Site n → H) (y : Site n') :
    castGauge h u y = u (y.cast h.symm) :=
  rfl

/-- The transported transformation at the transported site is the transformation at the site. -/
@[simp]
theorem castGauge_cast {H : Subgroup GLN} (h : n = n') (u : Site n → H) (x : Site n) :
    castGauge h u (x.cast h) = u x := by
  rw [castGauge_apply, cast_symm_cast]

/-- The transported gauge transformation has its values in `H`. -/
theorem castGauge_mem {H : Subgroup GLN} (h : n = n') (u : Site n → H) (y : Site n') :
    castGauge h u y ∈ H :=
  (u _).2

end Site

/-- **The transport of a gauge transform** (`Config.cast_gauge` for a transformation with values in
a subgroup): `(U^u)_h = (U_h)^{u_h}`.  It restates `Config.cast_gauge` with the transported
transformation named (`Site.castGauge`), so that `Config.cast_gauge`, on which about two and a half
thousand modules depend, stays as it is. -/
theorem Config.cast_gauge_castGauge {H : Subgroup GLN} (h : n = n') (U : Config N n)
    (u : Site n → H) :
    (U.gauge fun x ↦ (u x : GLN)).cast h = (U.cast h).gauge (Site.castGauge h u) :=
  Config.cast_gauge h U _

end CoreLean
