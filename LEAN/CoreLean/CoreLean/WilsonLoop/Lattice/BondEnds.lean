module

public import CoreLean.WilsonLoop.Lattice

/-!
# The ends of a bond

A positive bond `(μ, x)` of the periodic lattice has the ends `x` and `x + e_μ`.  On a lattice with
two points per side the bonds `(μ, x)` and `(μ, x + e_μ)` have the same ends.

## Main statements

* `CoreLean.WilsonLoop.bond_eq_of_ends_eq`: on a lattice with at least three points per side, a
  positive bond is determined by the set of its ends.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- **A positive bond is determined by the set of its ends**, on a lattice with at least three
points per side: if both ends of `c'` are ends of `c`, then `c' = c`.  The proof of
`not_blockPair_unitCentralBond` (`Core/UnitAverage.lean`), which contains this argument, is to use
the lemma. -/
theorem bond_eq_of_ends_eq {m : ℕ} (hm : 3 ≤ m) {c c' : Fin 4 × Site m}
    (h₁ : c'.2 = c.2 ∨ c'.2 = c.2 + unit m c.1)
    (h₂ : c'.2 + unit m c'.1 = c.2 ∨ c'.2 + unit m c'.1 = c.2 + unit m c.1) : c' = c := by
  have : Fact (1 < m) := ⟨by omega⟩
  have hne : ∀ μ, unit m μ ≠ 0 := fun μ h ↦
    one_ne_zero ((Pi.single_eq_same (M := fun _ ↦ ZMod m) μ 1).symm.trans (congrFun h μ))
  obtain ⟨ν, y'⟩ := c'
  obtain ⟨μ, y⟩ := c
  simp only at h₁ h₂
  rcases h₁ with rfl | rfl <;> rcases h₂ with h₂ | h₂
  · exact absurd (by simpa using h₂) (hne ν)
  · -- the two bonds have the same first end
    have h := congrFun (add_left_cancel h₂) ν
    by_contra hc
    have hμ : μ ≠ ν := fun e ↦ hc (by rw [e])
    simp [unit, hμ] at h
  · -- the two bonds would be opposite, on a lattice with two points per side
    exfalso
    have h : unit m μ + unit m ν = 0 := by rwa [add_assoc, add_eq_left] at h₂
    have h := congrFun h μ
    by_cases hμ : μ = ν
    · subst hμ
      have h2 : ((2 : ℕ) : ZMod m) = 0 := by simpa [unit, one_add_one_eq_two] using h
      have := Nat.le_of_dvd two_pos ((ZMod.natCast_eq_zero_iff _ _).1 h2)
      omega
    · simp [unit, hμ] at h
  · exact absurd (by simpa using h₂) (hne ν)

end CoreLean.WilsonLoop
