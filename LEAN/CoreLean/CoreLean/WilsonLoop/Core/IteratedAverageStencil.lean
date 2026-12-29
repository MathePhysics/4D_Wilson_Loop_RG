module

public import CoreLean.GridU3
public import CoreLean.WilsonLoop.Core.BondLocalMapOffsets

/-!
# The iterated averages are decimated bond-local maps

Core `def:average`, `lem:average`; Supplement `S-sec:symbols` ("Symbols": the maps are local).  The
average `M^j(U)` at a bond of the lattice of the level `j` reads the configuration `U` on a box
about the bond, and is there the same function on every torus (`GridMaps.Mpow_agree`): the sites
of the level `j` lie in the fine lattice through the map `upN`, which scales the integer offsets by
`L^j`, `L = 2h + 1` (`GridMaps.isScaling_upN`).  So, read through a map `e` of the values of the
fields and a map `g` of the averaged values, the maps

`X ↦ g(M^j(e ∘ X))`

of the fields of all the tori have one stencil, decimated by `L^j`: that of any one torus which
contains the box without overlap (`isStencilOf_iteratedAverageField`,
`BondLocalMapStencil.ofTorus`).  No smallness of the field is needed.  With `e(X) = e^{iX}` and
`g(W) = (1/i) log W` these are the logarithmic coordinates of the averages.

## Main definitions

* `iteratedAverageField h m k inN log e g j`: the map `X ↦ g(M^j(e ∘ X))`, from the fields of the
  bonds of the fine lattice to those of the level `j`.

## Main statements

* `GridMaps.isScaling_upN`, `GridMaps.upN_zero`: the map of the sites of the level `j` to the fine
  lattice scales the offsets by `L^j` and fixes the origin.
* `isStencilOf_iteratedAverageField`: one stencil for all the tori.

## References

* Core `def:average`, `lem:average`; Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices LatticePaths MultiscaleAverages WilsonLoop

namespace GridMaps

variable (h : ℕ) {m k j : ℕ}

/-- **The sites of the level `j` lie in the fine lattice at the scale `L^j`**: `upN` scales the
integer offsets by `(2h + 1)^j` (`upN_ofs`), the iterate of `MultiscaleAverages.isScaling_up`. -/
theorem isScaling_upN (hj : j ≤ k) : IsScaling (((2 * h + 1) ^ j : ℕ) : ℤ) (upN h m k j) :=
  fun z v ↦ upN_ofs h m k j hj z v

/-- `upN` sends the origin to the origin. -/
@[simp]
theorem upN_zero (hj : j ≤ k) : upN h m k j 0 = 0 := by
  rw [upN_eq_upTo]
  exact map_zero (RetainedUnit.upToHom h m k j hj)

end GridMaps

namespace WilsonLoop

variable {N : ℕ} {E W : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The iterated average read through pointwise maps** `e` of the values of the field and `g` of
the averaged values: `X ↦ g(M^j(e ∘ X))`, from the fields `X` of the bonds of the fine lattice
to the `ℓ²` fields of the bonds of the level `j` (Core `def:average`; `Mpow`). -/
def iteratedAverageField (h m k : ℕ) (inN : GLN → Prop) (log : GLN → Mat) (e : E → GLN)
    (g : GLN → W) (j : ℕ) (X : Fin 4 × Site (nn h m k 0) → E) :
    PiLp 2 fun _ : Fin 4 × Site (nn h m k j) ↦ W :=
  WithLp.toLp 2 fun b ↦ g (Mpow h m k inN log (fun μ x ↦ e (X (μ, x))) j b.1 b.2)

@[simp]
theorem ofLp_iteratedAverageField {h m k : ℕ} {inN : GLN → Prop} {log : GLN → Mat} {e : E → GLN}
    {g : GLN → W} {j : ℕ} (X : Fin 4 × Site (nn h m k 0) → E) (b : Fin 4 × Site (nn h m k j)) :
    (iteratedAverageField h m k inN log e g j X).ofLp b =
      g (Mpow h m k inN log (fun μ x ↦ e (X (μ, x))) j b.1 b.2) :=
  rfl

/-- **The iterated averages have one stencil on all the tori** (Core `lem:average`; Supplement
`S-sec:symbols`, "Symbols"): the maps `X ↦ g(M^j(e ∘ X))` of the tori `(m, k)`, `j ≤ k`, have the
stencil of one torus `(m', k')`, `j ≤ k'`, whose fine lattice contains the box of radius
`radL h j 0` read by `M^j` at a bond, decimated by `L^j` (`upN`).  The average of the field `X` at
the bond `(μ, y)` is that of the field of its values at the offsets from `upN y`, read on the
other torus at the signed representatives: the two fields agree on the box
(`GridMaps.Mpow_agree`). -/
theorem isStencilOf_iteratedAverageField {h m k m' k' j : ℕ} (hj : j ≤ k) (hj' : j ≤ k')
    (hR : 2 * GridMaps.radL h j 0 < nn h m' k' 0) (inN : GLN → Prop) (log : GLN → Mat)
    (e : E → GLN) (g : GLN → W) :
    (BondLocalMapStencil.ofTorus (iteratedAverageField h m' k' inN log e g j)).IsStencilOf
      (((2 * h + 1) ^ j : ℕ) : ℤ) (iteratedAverageField h m k inN log e g j) := by
  refine ⟨GridMaps.upN h m k j, GridMaps.isScaling_upN h hj, GridMaps.upN_zero h hj,
    fun X y d ↦ ?_⟩
  refine congrArg g ?_
  have hA := GridMaps.Mpow_agree h (m := m) (m' := m') inN log (fun μ x ↦ e (X (μ, x)))
    (fun μ x ↦ e (X (μ, GridMaps.upN h m k j y + fun i ↦ (ZMod.piValMinAbs x i : ZMod _))))
    j hj hj' y 0 0 fun v hv μ ↦ by
      have hv' : ZMod.piValMinAbs (fun i ↦ (v i : ZMod (nn h m' k' 0))) = v :=
        ZMod.piValMinAbs_intCast_of_two_mul_abs_lt fun i ↦ by have := hv i; omega
      simp only [GridMaps.upN_zero h hj', ofs, zero_add, hv']
  have h₀ := (hA 0 (by simp) d.1).symm
  rw [GridMaps.ofs_zero, GridMaps.ofs_zero] at h₀
  exact h₀

end WilsonLoop

end CoreLean
