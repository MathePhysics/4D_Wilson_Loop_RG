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

* `CoreLean.WilsonLoop.GaugeTransform.cast_apply`, `cast_apply_cast`, `cast_symm`, `cast_rfl`,
  `cast_trans`: the values, the inverse and the composite of the transports.
* `CoreLean.WilsonLoop.GaugeTransform.map_cast`: the transport commutes with the change of the
  group of values.
* `CoreLean.Config.cast_smul`: the transport of `u • U` is the transport of `u` acting on the
  transport of `U` (`Config.cast_gauge` in the language of the gauge action).
* `CoreLean.Site.castGauge_cast`, `CoreLean.Site.castGauge_mem`: the values of the transported
  transformation with values in `H`.
-/

@[expose] public section

namespace CoreLean

variable {N n n' : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace WilsonLoop.GaugeTransform

variable {K : Type*} [Group K]

/-- **The gauge transformations along an equality of sizes** (Core `eq:gauge-transformation`, read
on two presentations of one lattice): the isomorphism of the groups of gauge transformations of
`Site n` and `Site n'` along `h : n = n'`, `u ↦ (y ↦ u(y))`. -/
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

/-- The transport along `h` and then along `h'` is the transport along `h.trans h'`
(`Site.castEquiv_trans`). -/
@[simp]
theorem cast_trans {n'' : ℕ} (h : n = n') (h' : n' = n'') :
    (cast h).trans (cast h') = (cast (h.trans h') : GaugeTransform K n ≃* _) := by
  subst h h'
  rfl

/-- The transport commutes with the change of the group of values. -/
theorem map_cast {K' : Type*} [Group K'] (f : K →* K') (h : n = n') (u : GaugeTransform K n) :
    map f (cast h u) = cast h (map f u) :=
  rfl

end WilsonLoop.GaugeTransform

/-- **The transport of a gauge transform** (`Config.cast_gauge` in the language of the gauge
action): `(u • U)_h = u_h • U_h`. -/
theorem Config.cast_smul (h : n = n') (u : WilsonLoop.GaugeTransform GLN n) (U : Config N n) :
    (u • U).cast h = WilsonLoop.GaugeTransform.cast h u • U.cast h := by
  subst h
  rfl

open WilsonLoop

namespace Site

/-- **A gauge transformation along an equality of sizes**: `u : Site n → H` with values in a
subgroup `H` of `GL(N, ℂ)`, read on `Site n'` along `h : n = n'`, with values in `GL(N, ℂ)`: the
transport (`GaugeTransform.cast`) of the transformation with values in `GL(N, ℂ)`
(`GaugeTransform.map H.subtype`). -/
def castGauge {H : Subgroup GLN} (h : n = n') (u : Site n → H) : Site n' → GLN :=
  ⇑(GaugeTransform.cast h (GaugeTransform.map H.subtype (GaugeTransform.ofFun u)))

/-- The values of the transported transformation.  It is not a `simp` lemma: `castGauge` stays
folded in statements, and is evaluated at the transported sites by `castGauge_cast`. -/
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

end CoreLean
