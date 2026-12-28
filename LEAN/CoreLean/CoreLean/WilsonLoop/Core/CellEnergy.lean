module

public import CoreLean.WilsonLoop.Core.BasePointPartition
public import CoreLean.WilsonLoop.Core.LinfDist
public import CoreLean.WilsonLoop.Core.TorusMoment

/-!
# The energy of an affine field in a cell — Core `lem:cell-energy`

The sum of the regular terms of the scale `j` at the base points of a cell `□`, less the
counterterm, has at the affine field

`L^{F̂}_ν(x) = ½ ∑_κ F̂_{κν} (x − x₀)_κ`

of constant curvature `F̂` the second-order part `𝔈_□(F̂)` of Core `eq:cell-energy`
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:regular-values`).  Core `lem:cell-energy` says that
it is exponentially small in the side of the torus and in the reference length of the coefficient
`β_j`.  This file defines the objects; the statement is in `Proof/CellEnergy.lean`.

## Main definitions

* `affineForm a x₀ F`: the `1`-form `L^{F̂}` about the site `x₀`, at the spacing `a`.
* `RegularFamily.cellSum`: the sum
  `∑_{z ∈ T^{(j)} ∩ □} (∑_{X ∋ z, X ⊂ Q} 𝐄(X, (U, J(U)), z) − β A(h_z, U))`.
* `RegularFamily.cellEnergy`: **the energy `𝔈_□(F̂)`** of Core `eq:cell-energy`, the second
  derivative of the sum at `e^{i a₀ s L^{F̂}}` in `s` at `s = 0`.

## Main statements

* `affineForm_add`, `affineForm_smul`, `affineForm_zero`: `L^{F̂}` is linear in `F̂`.
* `affineForm_mem_lie`: it has its values in `𝔤` for `F̂` with values in `𝔤`.
* `RegularFamily.cellEnergy_zero`: `𝔈_□(0) = 0`.

## Implementation notes

* **The coordinates of the preimages.**  The differences `(x − x₀)_κ` are the representatives in
  `(−n/2, n/2]` of the differences in `ℤ/n`, `n` the number of sites per side.  In the cube `Q_c` of
  half the side of the torus about the centre of the cell of `x₀` they are the differences of the
  coordinates of the preimages in a cube of `ℝ⁴`, as in the Core.
* **The second derivative.**  The Core takes the second derivatives of the terms in the `1`-form `B`
  at `B = 0` and evaluates them at `(L^{F̂}, L^{F̂})`; for a function which is twice differentiable
  at `0` this is the second derivative along the line `s ↦ s L^{F̂}`.  `𝐄(X, ·, z)` reads the form
  on the bonds of `X ⊂ Q` only.
* `F̂` may have its values in any matrices: `lem:cell-smooth` uses the energy at `𝔤^c`.

## References

* Core `lem:cell-energy`, `eq:cell-energy`, `eq:base-point-partition`, `eq:regular-sum`.
-/

@[expose] public section

open Complex Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The affine field -/

/-- **The affine field `L^{F̂}_ν(x) = ½ ∑_κ F̂_{κν} (x − x₀)_κ`** about the site `x₀` (Core
`lem:cell-energy`), on the lattice of spacing `a`; the differences of the coordinates are the
representatives in `(−n/2, n/2]`. -/
def affineForm (a : ℝ) (x₀ : Site n) (F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : Form1 N n :=
  fun ν x ↦ (2 : ℂ)⁻¹ • ∑ κ, ((a * ((x κ - x₀ κ).valMinAbs : ℝ) : ℝ) : ℂ) • F κ ν

variable (a : ℝ) (x₀ : Site n) (F F' : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ)

@[simp]
theorem affineForm_zero : affineForm a x₀ (0 : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) = 0 := by
  funext ν x
  simp [affineForm]

theorem affineForm_add : affineForm a x₀ (F + F') = affineForm a x₀ F + affineForm a x₀ F' := by
  funext ν x
  simp [affineForm, sum_add_distrib]

theorem affineForm_smul (t : ℂ) : affineForm a x₀ (t • F) = t • affineForm a x₀ F := by
  funext ν x
  simp only [affineForm, Pi.smul_apply, smul_sum]
  exact sum_congr rfl fun κ _ ↦ by simp only [smul_smul]; congr 1; ring

/-- The affine field vanishes at its centre. -/
@[simp]
theorem affineForm_self (ν : Fin 4) : affineForm a x₀ F ν x₀ = 0 := by
  simp [affineForm]

variable {a x₀ F} in
/-- The affine field of a family of elements of `𝔤` has its values in `𝔤`. -/
theorem affineForm_mem_lie {G : GaugeGroup N} (hG : G.LieInput) (hF : ∀ κ ν, F κ ν ∈ G.lie)
    (ν : Fin 4) (x : Site n) : affineForm a x₀ F ν x ∈ G.lie := by
  have h := G.smul_mem_lie ((G.lieSubmodule hG).sum_mem fun κ (_ : κ ∈ univ) ↦
    G.smul_mem_lie (hF κ ν) (a * ((x κ - x₀ κ).valMinAbs : ℝ))) 2⁻¹
  simpa [affineForm] using h

/-! ### The sum of a cell -/

namespace RegularFamily

variable [NeZero n] {π c : CubeGrid n} {G : GaugeGroup N} (E : RegularFamily N π c)
  (a : ℝ) (hG : G.LieInput) (β : ℝ) (Q : Finset (Site n))

/-- **The sum of the terms at the base points in `S`, less the counterterm** (the sum of Core
`eq:cell-energy` before the second derivatives; Core `sec:regular-values`): for a family `𝐄`, a
number `β` and a configuration `U`,

`∑_{z ∈ T^{(j)} ∩ S} (∑_{X ∋ z, X ⊂ Q} 𝐄(X, (U|_X, J(U)|_X), z) − β A(h_z, U))`,

with the functions `h_z` of `eq:base-point-partition` (`CubeGrid.hat`), at the spacing `a`. -/
def cellSum (S : Finset (Site n)) (U : Config N n) : ℂ :=
  ∑ z ∈ c.pointsIn S, (E.sumIn (a : ℂ) hG Q U z - β * weightedAction (c.hat z) U)

/-- **The energy `𝔈_□(F̂)` of the affine field in a cell** (Core `lem:cell-energy`,
`eq:cell-energy`): the second derivative at `s = 0` of the sum `cellSum` of the cell `S` at the
configuration `e^{i a s L^{F̂}}`, `L^{F̂}` the affine field about `x₀`. -/
def cellEnergy (S : Finset (Site n)) (x₀ : Site n)
    (F : Fin 4 → Fin 4 → Matrix (Fin N) (Fin N) ℂ) : ℂ :=
  iteratedDeriv 2 (fun s : ℝ ↦
    E.cellSum a hG β Q S (expMul (a : ℂ) ((s : ℂ) • affineForm a x₀ F) 1)) 0

/-- The energy of the zero field is zero. -/
@[simp]
theorem cellEnergy_zero (S : Finset (Site n)) (x₀ : Site n) :
    E.cellEnergy a hG β Q S x₀ 0 = 0 := by
  simp [cellEnergy, iteratedDeriv_const]

end RegularFamily

end WilsonLoop

end CoreLean
