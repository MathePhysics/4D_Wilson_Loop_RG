module

public import CoreLean.WilsonLoop.Core.CellIdentityTail

/-!
# The affine Hessian of one integer domain in a cell

Supplement `lem:cell-identity`. The domains of the covers are indexed by finite sets of integer
cube indices; the image of such a set on a torus contributes its mixed affine Hessian, summed
over the base points of one cell.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- The boxes of cube indices about `b` increase with the radius. -/
theorem piFinset_Icc_subset_of_le (b : Fin 4 → ℤ) {r R : ℕ} (h : r ≤ R) :
    (Fintype.piFinset fun μ ↦ Finset.Icc (b μ - r) (b μ + r)) ⊆
      Fintype.piFinset fun μ ↦ Finset.Icc (b μ - R) (b μ + R) :=
  Fintype.piFinset_subset _ _ fun _ ↦ Finset.Icc_subset_Icc (by omega) (by omega)

/-- Every finite set of cube indices lies in a box about `b`. -/
theorem exists_subset_piFinset_Icc (b : Fin 4 → ℤ) (X : Finset (Fin 4 → ℤ)) :
    ∃ R : ℕ, X ⊆ Fintype.piFinset fun μ ↦ Finset.Icc (b μ - R) (b μ + R) := by
  refine ⟨X.sup fun x ↦ Finset.univ.sup fun μ ↦ (x μ - b μ).natAbs, fun x hx ↦ ?_⟩
  refine Fintype.mem_piFinset.2 fun μ ↦ Finset.mem_Icc.2 ?_
  have := Finset.le_sup_of_le (f := fun x ↦ Finset.univ.sup fun μ ↦ (x μ - b μ).natAbs) hx
    (Finset.le_sup (f := fun ν ↦ (x ν - b ν).natAbs) (Finset.mem_univ μ))
  omega

variable {N : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- One domain's contribution on a cover (Supplement `lem:cell-identity`).
The integer indices are reduced modulo the number of cubes. Only domains
through the chosen cell contribute. -/
def RegularFamily.affineCellTerm {n : ℕ} [NeZero n] {π c : CubeGrid n}
    (E : RegularFamily N π c) (hG : G.LieInput) (a : ℝ) (b o : Fin 4 → ℤ)
    (F F' : Fin 4 → Fin 4 → Mat) (X : Finset (Fin 4 → ℤ)) : ℂ :=
  let Y : Finset π.Idx := X.image fun x μ ↦ x μ
  if Y ∈ Cubes.domains π.num ∧ (fun μ ↦ ↑(b μ)) ∈ Y then
    ∑ z ∈ c.pointsIn (π.sites fun μ ↦ b μ), E.mixedAffineForm hG a (fun μ ↦ o μ) F F' Y z
  else 0

end CoreLean.WilsonLoop
