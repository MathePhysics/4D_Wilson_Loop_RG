module

public import CoreLean.WilsonLoop.Lattice.GFieldCast
public import CoreLean.WilsonLoop.Lattice.Glue

/-!
# Gluing gauge fields along an equality of lattice sizes

## Main statements

* `GField.cast_glue_mem_extensions` gives agreement with the original field off the selected bonds.
* `GField.cast_glue_of_mem` evaluates the transported field on a selected bond.
-/

@[expose] public section

namespace CoreLean.WilsonLoop.GField

variable {N : ℕ} {G : GaugeGroup N} {n n' : ℕ} (h : n = n')
  {B : Finset (Fin 4 × Site n)} {B' : Finset (Fin 4 × Site n')}

/-- Transporting a glued field back along an equality of lattice sizes gives an extension
of the original field on the corresponding bonds. -/
theorem cast_glue_mem_extensions (hB : ∀ b, (b.1, b.2.cast h) ∈ B' ↔ b ∈ B)
    (v : B' → G.carrier) (V : GField G n) :
    (glue B' v (V.cast h)).cast h.symm ∈ extensions B V := by
  subst h
  obtain rfl : B' = B := Finset.ext fun b ↦ hB b
  exact glue_mem_extensions _ v V

/-- At a bond transported into `B'`, the glued field transported back takes the prescribed value. -/
theorem cast_glue_of_mem {v : B' → G.carrier} {V : GField G n'} {μ : Fin 4} {x : Site n}
    (hb : (μ, x.cast h) ∈ B') :
    (glue B' v V).cast h.symm μ x = v ⟨_, hb⟩ := by
  subst h
  exact glue_of_mem hb

end CoreLean.WilsonLoop.GField
