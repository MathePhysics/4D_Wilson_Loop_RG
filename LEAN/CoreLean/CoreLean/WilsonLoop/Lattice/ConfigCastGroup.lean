import CoreLean.WilsonLoop.Lattice.ConfigCast
import Mathlib.Data.ZMod.ValMinAbs

/-!
# The transport of sites is an isomorphism of groups

The transport `Site.cast h : Site n → Site n'` of the sites along an equality of sizes `n = n'`
(`Lattice/ConfigCast.lean`) is additive (`Site.cast_add`); here it is packaged as an additive
equivalence, with the lemmas on the zero, the unit vectors written as `Pi.single`, and the centred
coordinates `ZMod.valMinAbs`.

## Main definitions

* `Site.castAddEquiv h`: `Site.cast h` as an additive equivalence `Site n ≃+ Site n'`.

## Main statements

* `Site.cast_zero`, `Site.cast_neg`, `Site.cast_single`: the transport of `0`, `-x` and `e_μ`.
* `Site.valMinAbs_cast_apply`: the transport keeps the coordinates `x̃ ∈ (-n/2, n/2]^4`.
-/

namespace CoreLean

namespace Site

variable {n n' : ℕ}

/-- The transport of sites maps `0` to `0`. -/
@[simp]
theorem cast_zero (h : n = n') : (0 : Site n).cast h = 0 := by
  subst h
  rfl

/-- The transport of sites commutes with the negation. -/
@[simp]
theorem cast_neg (h : n = n') (x : Site n) : (-x).cast h = -x.cast h := by
  subst h
  rfl

/-- The transport of sites maps the unit vector `Pi.single μ 1` to the unit vector. -/
@[simp]
theorem cast_single (h : n = n') (μ : Fin 4) :
    Site.cast h (Pi.single μ 1) = Pi.single μ 1 := by
  subst h
  rfl

/-- The transport of sites keeps the centred coordinates `ZMod.valMinAbs`. -/
@[simp]
theorem valMinAbs_cast_apply (h : n = n') (x : Site n) (σ : Fin 4) :
    (x.cast h σ).valMinAbs = (x σ).valMinAbs := by
  subst h
  rfl

/-- **The transport of sites along an equality of sizes, as an additive equivalence.** -/
def castAddEquiv (h : n = n') : Site n ≃+ Site n' :=
  { castEquiv h with map_add' := cast_add h }

@[simp]
theorem castAddEquiv_apply (h : n = n') (x : Site n) : castAddEquiv h x = x.cast h :=
  rfl

@[simp]
theorem castAddEquiv_symm (h : n = n') : (castAddEquiv h).symm = castAddEquiv h.symm :=
  rfl

@[simp]
theorem toEquiv_castAddEquiv (h : n = n') : (castAddEquiv h).toEquiv = castEquiv h :=
  rfl

end Site

end CoreLean
