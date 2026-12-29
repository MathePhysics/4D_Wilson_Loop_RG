module

public import CoreLean.Lattice

/-!
# The bonds of a plaquette

Core `def:configurations`, `def:action`.  The plaquette `p_{μν}(x)` has the four bonds `(μ, x)`,
`(ν, x + e_μ)`, `(μ, x + e_ν)`, `(ν, x)`, in the order of upstream's `pexp`: their directions
`plaqDir μ ν k` and the offsets `plaqOffset μ ν k ∈ ℤ^4` of their base points from `x` do not
depend on the torus.  A field of the bonds restricts to the plaquette (`plaqRestrict`), and the
holonomy `U(∂p) = u₀ u₁ u₂⁻¹ u₃⁻¹` is a function of the four values `u` of `U` on its bonds
(`plaqHol`, `plaq_eq_plaqHol`).  These are the local data of the Hessian
(`CoreLean.WilsonLoop.HessianBondStencil`) and of the current (`CoreLean.WilsonLoop.offsetPlaq`).

## Main definitions

* `plaqDir`, `plaqOffset`: the directions and the integer offsets of the four bonds of a plaquette.
* `plaqSite`, `plaqRestrict`: the offsets on a torus, and the restriction of a field to the bonds
  of a plaquette.
* `plaqHol u`: the holonomy of a plaquette from the values on its bonds.

## Main statements

* `plaq_eq_plaqHol`: `U(∂p_{μν}(x))` is the holonomy of the restriction of `U` to the plaquette.

## References

* Core (`BALABAN_CORE.tex`) `def:configurations`, `def:action`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The bonds of a plaquette -/

section Bonds

/-- The directions of the four bonds of the plaquette `p_{μν}(x)`, in the order of upstream's
`pexp`: `(μ, x)`, `(ν, x + e_μ)`, `(μ, x + e_ν)`, `(ν, x)`. -/
def plaqDir (μ ν : Fin 4) : Fin 4 → Fin 4 := ![μ, ν, μ, ν]

/-- The offsets of the base points of the four bonds of the plaquette `p_{μν}(x)` from `x`:
`0`, `e_μ`, `e_ν`, `0`. -/
def plaqOffset (μ ν : Fin 4) (k : Fin 4) : Fin 4 → ℤ :=
  ![0, Pi.single μ 1, Pi.single ν 1, 0] k

@[simp]
theorem plaqDir_zero (μ ν : Fin 4) : plaqDir μ ν 0 = μ :=
  rfl

@[simp]
theorem plaqDir_one (μ ν : Fin 4) : plaqDir μ ν 1 = ν :=
  rfl

@[simp]
theorem plaqDir_two (μ ν : Fin 4) : plaqDir μ ν 2 = μ :=
  rfl

@[simp]
theorem plaqDir_three (μ ν : Fin 4) : plaqDir μ ν 3 = ν :=
  rfl

@[simp]
theorem plaqOffset_zero (μ ν : Fin 4) : plaqOffset μ ν 0 = 0 :=
  rfl

@[simp]
theorem plaqOffset_one (μ ν : Fin 4) : plaqOffset μ ν 1 = Pi.single μ 1 :=
  rfl

@[simp]
theorem plaqOffset_two (μ ν : Fin 4) : plaqOffset μ ν 2 = Pi.single ν 1 :=
  rfl

@[simp]
theorem plaqOffset_three (μ ν : Fin 4) : plaqOffset μ ν 3 = 0 :=
  rfl

variable {X : Type*} {n : ℕ}

variable (n) in
/-- The offset `o_k ∈ (ℤ/n)^4` of the base point of the bond `k` of the plaquette `p_{μν}(x)` from
`x` (`plaqOffset`). -/
def plaqSite (μ ν k : Fin 4) : Site n := fun i ↦ (plaqOffset μ ν k i : ZMod n)

/-- **The restriction of a field on the bonds to the plaquette** `p_{μν}(x)`: its values on the
four bonds of the plaquette, in the order of `plaqDir`. -/
def plaqRestrict (F : Fin 4 → Site n → X) (μ ν : Fin 4) (x : Site n) : Fin 4 → X :=
  fun k ↦ F (plaqDir μ ν k) (x + plaqSite n μ ν k)

private theorem intCast_single_one (μ : Fin 4) :
    (fun i ↦ ((Pi.single μ 1 : Fin 4 → ℤ) i : ZMod n)) = unit n μ := by
  funext i
  by_cases h : i = μ
  · subst h; simp [unit]
  · simp [unit, Pi.single_eq_of_ne h]

@[simp]
theorem plaqSite_zero (μ ν : Fin 4) : plaqSite n μ ν 0 = 0 := by
  funext i
  simp [plaqSite, plaqOffset]

@[simp]
theorem plaqSite_one (μ ν : Fin 4) : plaqSite n μ ν 1 = unit n μ := by
  rw [← intCast_single_one]
  rfl

@[simp]
theorem plaqSite_two (μ ν : Fin 4) : plaqSite n μ ν 2 = unit n ν := by
  rw [← intCast_single_one]
  rfl

@[simp]
theorem plaqSite_three (μ ν : Fin 4) : plaqSite n μ ν 3 = 0 := by
  funext i
  simp [plaqSite, plaqOffset]

variable (F : Fin 4 → Site n → X) (μ ν : Fin 4) (x : Site n)

@[simp]
theorem plaqRestrict_zero : plaqRestrict F μ ν x 0 = F μ x := by
  simp [plaqRestrict, plaqDir]

@[simp]
theorem plaqRestrict_one : plaqRestrict F μ ν x 1 = F ν (x + unit n μ) := by
  simp [plaqRestrict, plaqDir]

@[simp]
theorem plaqRestrict_two : plaqRestrict F μ ν x 2 = F μ (x + unit n ν) := by
  simp [plaqRestrict, plaqDir]

@[simp]
theorem plaqRestrict_three : plaqRestrict F μ ν x 3 = F ν x := by
  simp [plaqRestrict, plaqDir]
end Bonds

/-! ### The holonomy of a plaquette -/

/-- **The holonomy of a plaquette** `U(∂p) = u₀ u₁ u₂⁻¹ u₃⁻¹` from the values on its bonds. -/
def plaqHol (u : Fin 4 → GLN) : GLN := u 0 * u 1 * (u 2)⁻¹ * (u 3)⁻¹

theorem plaq_eq_plaqHol {n : ℕ} [NeZero n] (U : Config N n) (μ ν : Fin 4) (x : Site n) :
    plaq U μ ν x = plaqHol (plaqRestrict U μ ν x) := by
  simp [plaq_eq, plaqHol]

end CoreLean.WilsonLoop
