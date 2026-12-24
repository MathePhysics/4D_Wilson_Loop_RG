module

public import CoreLean.WilsonLoop.Lattice.ConfigCast
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section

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
* `Site.cast_nsmul`, `Site.cast_zsmul`, `Site.cast_intCast`: the transport of the multiples and of
  the sites with integer coordinates.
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

/-- The transport of sites commutes with the multiples. -/
@[simp]
theorem cast_nsmul (h : n = n') (t : ℕ) (x : Site n) : (t • x).cast h = t • x.cast h :=
  map_nsmul (castAddEquiv h) t x

/-- The transport of sites commutes with the integer multiples. -/
@[simp]
theorem cast_zsmul (h : n = n') (t : ℤ) (x : Site n) : (t • x).cast h = t • x.cast h :=
  map_zsmul (castAddEquiv h) t x

/-- A site given by integer coordinates is transported to the site with the same coordinates. -/
@[simp]
theorem cast_intCast (h : n = n') (w : Fin 4 → ℤ) :
    Site.cast h (fun σ ↦ (w σ : ZMod n)) = fun σ ↦ (w σ : ZMod n') := by
  subst h
  rfl

end Site

end CoreLean
