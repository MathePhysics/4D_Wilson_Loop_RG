import CoreLean.Lattice

/-!
# Configurations along an equality of sizes

Additions to upstream's lattice: lemmas in upstream's namespace `CoreLean.Config`
(`CoreLean/Lattice.lean`) which upstream does not state and which our bridges between lattices
of propositionally equal sizes use (for instance `CoreLean.WilsonLoop.GField.toConfig_cast` and
the identification of the block average with upstream's `CoreLean.MultiscaleAverages.Mcfg` in
`Core/MultiscaleBridge.lean`).  They are kept together, with no dependency on our folder, so
that they can be offered upstream (to `Lattice.lean`) as they are.  `Lattice/GFieldCast.lean`
is the counterpart for gauge fields.

## Main definitions

* `CoreLean.Config.cast`: a configuration of the lattice with `n` sites per side as a
  configuration of the lattice with `n' = n` sites per side.

## Main statements

* `CoreLean.Config.cast_rfl`, `CoreLean.Config.cast_cast`: the transport along `rfl` is the
  identity, and transports compose.
* `CoreLean.Config.cast_apply`: the value of a transported configuration at a site is its value
  at the transported site.
-/

namespace CoreLean

variable {N : ℕ}

/-! ### Configurations along an equality of sizes -/

namespace Config

variable {n n' : ℕ}

/-- A configuration of the lattice with `n` sites per side as a configuration of the lattice
with `n' = n` sites per side. -/
def cast (h : n = n') (U : Config N n) : Config N n' := h ▸ U

/-- The transport along `rfl` is the identity. -/
@[simp]
theorem cast_rfl (U : Config N n) : U.cast rfl = U := rfl

/-- The transports along two equalities of sizes compose. -/
@[simp]
theorem cast_cast {n'' : ℕ} (h : n = n') (h' : n' = n'') (U : Config N n) :
    (U.cast h).cast h' = U.cast (h.trans h') := by
  subst h h'
  rfl

/-- The value of a transported configuration at a site is its value at the transported site. -/
theorem cast_apply [NeZero n] (h : n = n') (U : Config N n) (μ : Fin 4) (x : Site n') :
    U.cast h μ x = U μ fun σ ↦ ((x σ).val : ZMod n) := by
  subst h
  simp only [cast_rfl, ZMod.natCast_zmod_val]

end Config

end CoreLean
