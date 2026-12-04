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

* `CoreLean.Site.cast`: a site of the lattice with `n` sites per side as a site of the lattice
  with `n' = n` sites per side.
* `CoreLean.Config.cast`: a configuration of the lattice with `n` sites per side as a
  configuration of the lattice with `n' = n` sites per side.

## Main statements

* `CoreLean.Site.cast_eq_natCast_val`: the transported site is the site read modulo `n'`;
  `CoreLean.Site.val_cast_apply`: its coordinates have the same representatives.
* `CoreLean.Site.cast_add`, `CoreLean.Site.cast_unit`: the transport of sites is additive and
  maps the unit vectors to the unit vectors.
* `CoreLean.Config.cast_apply_cast`: the transported configuration at the transported site is
  the configuration at the site.
* `CoreLean.Config.cast_rfl`, `CoreLean.Config.cast_cast`: the transport along `rfl` is the
  identity, and transports compose.
* `CoreLean.Config.cast_apply`: the value of a transported configuration at a site is its value
  at the transported site.
-/

namespace CoreLean

variable {N : ℕ}

/-! ### Sites along an equality of sizes -/

namespace Site

variable {n n' : ℕ}

/-- A site of the lattice with `n` sites per side as a site of the lattice with `n' = n` sites
per side. -/
def cast (h : n = n') (x : Site n) : Site n' := h ▸ x

/-- The transport along `rfl` is the identity. -/
@[simp]
theorem cast_rfl (x : Site n) : x.cast rfl = x := rfl

/-- The transports along two equalities of sizes compose. -/
@[simp]
theorem cast_cast {n'' : ℕ} (h : n = n') (h' : n' = n'') (x : Site n) :
    (x.cast h).cast h' = x.cast (h.trans h') := by
  subst h h'
  rfl

/-- The transport of sites along an equality of sizes is injective. -/
theorem cast_injective (h : n = n') : Function.Injective (cast h) := by
  subst h
  exact fun _ _ ↦ id

/-- Two sites are equal if and only if their transports along an equality of sizes are. -/
@[simp]
theorem cast_inj (h : n = n') {x y : Site n} : x.cast h = y.cast h ↔ x = y :=
  (cast_injective h).eq_iff

/-- The transported site is the site whose coordinates are read modulo `n'`. -/
theorem cast_eq_natCast_val [NeZero n] (h : n = n') (x : Site n) :
    x.cast h = fun σ ↦ ((x σ).val : ZMod n') := by
  subst h
  funext σ
  simp only [cast_rfl, ZMod.natCast_zmod_val]

/-- The transport of sites does not change the representatives `val` of the coordinates. -/
@[simp]
theorem val_cast_apply (h : n = n') (x : Site n) (σ : Fin 4) : (x.cast h σ).val = (x σ).val := by
  subst h
  rfl

/-- The transport of sites is additive. -/
@[simp]
theorem cast_add (h : n = n') (x y : Site n) : (x + y).cast h = x.cast h + y.cast h := by
  subst h
  rfl

/-- The transport of sites maps the unit vector `e_μ` to the unit vector `e_μ`. -/
@[simp]
theorem cast_unit (h : n = n') (μ : Fin 4) : (unit n μ).cast h = unit n' μ := by
  subst h
  rfl

end Site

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

/-- The transported configuration at the transported site is the configuration at the site. -/
@[simp]
theorem cast_apply_cast (h : n = n') (U : Config N n) (μ : Fin 4) (x : Site n) :
    U.cast h μ (x.cast h) = U μ x := by
  subst h
  rfl

end Config

end CoreLean
