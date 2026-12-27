module

public import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# Bonds along an equality of sizes

The bonds of upstream's lattice (`CoreLean.Bond`, `CoreLean/Lattice.lean`) on two lattices of
propositionally equal sizes, as the sites are in `Lattice/ConfigCast.lean` (`CoreLean.Site.cast`):
a bond of the lattice with `n` sites per side is a bond of the lattice with `n' = n` sites per side,
with its initial site transported and its direction and orientation kept.  The paths of the
lattice (lists of bonds) are transported bond by bond, by `List.map (Bond.cast h)`; this replaces
the transport `h ▸ l` of a list, whose bonds cannot be read off.

The file is apart from `Lattice/ConfigCast.lean`, which much of the library imports, and has no
dependency on our folder besides it, so that it can be offered upstream together with it.

## Main definitions

* `CoreLean.Bond.cast`: a bond of the lattice with `n` sites per side as a bond of the lattice
  with `n' = n` sites per side.

## Main statements

* `CoreLean.Bond.cast_mk`, `CoreLean.Bond.site_cast`, `CoreLean.Bond.dir_cast`,
  `CoreLean.Bond.pos_cast`, `CoreLean.Bond.plus_cast`, `CoreLean.Bond.rev_cast`: the transported
  bond.
* `CoreLean.Bond.cast_rfl`, `CoreLean.Bond.cast_cast`, `CoreLean.Bond.cast_comp_cast`,
  `CoreLean.Bond.map_cast_rfl`: the transport along `rfl` is the identity, and transports
  compose.
* `CoreLean.Site.cast_intCast`: a site with integer coordinates is transported to the site with
  the same coordinates.
-/

@[expose] public section

namespace CoreLean

namespace Site

variable {n n' : ℕ}

/-- A site given by integer coordinates is transported to the site with the same coordinates. -/
@[simp]
theorem cast_intCast (h : n = n') (z : Fin 4 → ℤ) :
    Site.cast h (fun σ ↦ (z σ : ZMod n)) = fun σ ↦ (z σ : ZMod n') := by
  subst h
  rfl

end Site

namespace Bond

variable {n n' n'' : ℕ}

/-- A bond of the lattice with `n` sites per side as a bond of the lattice with `n' = n` sites per
side: the initial site is transported (`Site.cast`), the direction and the orientation are kept. -/
def cast (h : n = n') (b : Bond n) : Bond n' :=
  ⟨b.site.cast h, b.dir, b.pos⟩

@[simp]
theorem cast_mk (h : n = n') (x : Site n) (μ : Fin 4) (p : Bool) :
    (⟨x, μ, p⟩ : Bond n).cast h = ⟨x.cast h, μ, p⟩ :=
  rfl

@[simp]
theorem site_cast (h : n = n') (b : Bond n) : (b.cast h).site = b.site.cast h :=
  rfl

@[simp]
theorem dir_cast (h : n = n') (b : Bond n) : (b.cast h).dir = b.dir :=
  rfl

@[simp]
theorem pos_cast (h : n = n') (b : Bond n) : (b.cast h).pos = b.pos :=
  rfl

/-- The transport along `rfl` is the identity. -/
@[simp]
theorem cast_rfl (b : Bond n) : b.cast rfl = b :=
  rfl

/-- The transport along `rfl` is the identity, as a function. -/
@[simp]
theorem cast_refl : Bond.cast (rfl : n = n) = id :=
  rfl

/-- The transports along two equalities of sizes compose. -/
@[simp]
theorem cast_cast (h : n = n') (h' : n' = n'') (b : Bond n) :
    (b.cast h).cast h' = b.cast (h.trans h') := by
  subst h h'
  rfl

/-- The transports along two equalities of sizes compose, as functions. -/
@[simp]
theorem cast_comp_cast (h : n = n') (h' : n' = n'') :
    Bond.cast h' ∘ Bond.cast h = Bond.cast (h.trans h') := by
  subst h h'
  rfl

/-- The transport of bonds along an equality of sizes is injective. -/
theorem cast_injective (h : n = n') : Function.Injective (Bond.cast h) := by
  subst h
  exact fun _ _ ↦ id

/-- Two bonds are equal if and only if their transports along an equality of sizes are. -/
@[simp]
theorem cast_inj (h : n = n') {b b' : Bond n} : b.cast h = b'.cast h ↔ b = b' :=
  (cast_injective h).eq_iff

/-- The final site of the transported bond is the transported final site. -/
@[simp]
theorem plus_cast (h : n = n') (b : Bond n) : (b.cast h).plus = b.plus.cast h := by
  subst h
  rfl

/-- The transport commutes with the reversal of bonds. -/
@[simp]
theorem rev_cast (h : n = n') (b : Bond n) : (b.cast h).rev = b.rev.cast h := by
  subst h
  rfl

/-- A path transported bond by bond along `rfl` is the path (not `@[simp]`: `simp` proves it from
`Bond.cast_refl`). -/
theorem map_cast_rfl (l : List (Bond n)) : l.map (Bond.cast rfl) = l :=
  List.map_id l

end Bond

end CoreLean
