import CoreLean.WilsonLoop.Core.SiteSets

/-!
# The scales of a run and the grids of the steps

This file formalises the lattices of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) in
the units of the fine spacing, and the grids of cubes of `def:parameters`.

## The definitions of the Core

* `def:lattices` (l.165-180): `L ≥ 3` odd, `k ≥ 0`, `m_𝕋 ≥ 1`, `a_j = L^{j-k}`,
  `ℓ_𝕋 = 2 L^{m_𝕋}`; the fine lattice `T^{(0)}` has `ℓ_𝕋 / a₀ = 2 L^{m_𝕋 + k}` sites per side, and
  the lattice `T^{(j)}` of scale `j` consists of the fine sites whose coordinates are multiples
  of `L^j`.  The cells `Δ_j(y)`, `y ∈ T^{(j)}`, are the cubes of the grid `π^1_j`.
* `def:grids` (l.488-493): for a power `M` of `L` with `M a_j ≤ L^{m_𝕋}`, the grid `π^M_j` of
  side `M a_j`; in units of `a₀` its side is `M L^j`.  All the sides are powers of `L`, so that
  any two grids are nested (the remark after `def:grids`, l.495).
* `def:parameters` (l.12592-12599): powers `M` and `M₂` of `L` with `M_c ≤ M₂` and
  `L² M₂ ≤ M`; for each scale `j ∈ [k]₀` a power `R_j` of `L` with `R_{j+1} ≤ R_j ≤ L R_{j+1}`;
  and (i) the grids `𝗋_j = π^{M R_j}_j`, `𝗌_j = π^{L M₂ R_j}_j`, `𝗆_j = π^{M₂ R_j}_j`.
  `def:localisation`(iv) (l.623) writes `π_j = π^M_j`.  The couplings, thresholds and radii of
  `def:parameters` do not enter the combinatorics and are not part of this structure.

## The model

`CoreLean.WilsonLoop.Scales` records `L`, `k` and `m_𝕋`; its lattice has
`CoreLean.WilsonLoop.Scales.size = 2 L^{m_𝕋 + k}` sites per side, and
`CoreLean.WilsonLoop.Scales.grid e` is the grid of side `L^e` (in units of `a₀`), defined for
`e ≤ m_𝕋 + k`, that is, for sides at most `L^{m_𝕋} / a₀`.  `CoreLean.WilsonLoop.CubeSystem`
adds the exponents of `M`, `M₂` and `R_j`, and defines the grids `π_j`, `𝗋_j`, `𝗌_j`, `𝗆_j` and
the lattices `T^{(j)}` (as the grid `π^1_j` of the cells) for `j ≤ k`.

## Main definitions

* `CoreLean.WilsonLoop.Scales`, `CoreLean.WilsonLoop.Scales.grid`.
* `CoreLean.WilsonLoop.CubeSystem`: the cube part of a system of parameters.
* `CoreLean.WilsonLoop.Scales.cells`: the grid `π^1_j` of the cells of `T^{(j)}`.
* `CoreLean.WilsonLoop.CubeSystem.pi`, `.r`, `.s`, `.m`: the grids `π_j`, `𝗋_j`, `𝗌_j`,
  `𝗆_j`.

## Implementation notes

* The condition that the grids fit into the torus, `M R_j a_j ≤ L^{m_𝕋}` for `j ≤ k`
  (`CoreLean.WilsonLoop.CubeSystem.fits`), is implicit in the Core: `def:grids` defines `π^M_j`
  only for `M a_j ≤ L^{m_𝕋}`, and `def:parameters`(i) uses `π^{M R_j}_j`.
* The condition `M_c ≤ M₂` of `def:parameters` concerns the constant `M_c` of the analytic part
  (`eq:layer-condition`, l.7331) and is not recorded here.
-/

open Finset

namespace CoreLean

namespace WilsonLoop

/-- The lattices of a run of the Core (`def:lattices`, l.165): an odd `L ≥ 3`, the number `k` of
steps, and `m_𝕋 ≥ 1` with the side `ℓ_𝕋 = 2 L^{m_𝕋}` of the torus.  In units of the fine
spacing `a₀ = L^{-k}` the torus has `2 L^{m_𝕋 + k}` sites per side. -/
structure Scales where
  /-- The blocking factor. -/
  L : ℕ
  odd_L : Odd L
  three_le_L : 3 ≤ L
  /-- The number of steps: the scales are `0, …, k`. -/
  k : ℕ
  /-- The side of the torus is `ℓ_𝕋 = 2 L^{m_𝕋}`. -/
  mT : ℕ
  one_le_mT : 1 ≤ mT

namespace Scales

variable (S : Scales)

/-- The number `ℓ_𝕋 / a₀ = 2 L^{m_𝕋 + k}` of fine sites per side of the torus. -/
def size : ℕ := 2 * S.L ^ (S.mT + S.k)

theorem L_pos : 0 < S.L := S.odd_L.pos

instance : NeZero S.size := ⟨by unfold size; have := S.L_pos; positivity⟩

/-- The grid of the cubes of side `L^e` (in units of `a₀`), `e ≤ m_𝕋 + k`: the grid `π^M_j` of
`def:grids` (l.488) with `M L^j = L^e`. -/
def grid (e : ℕ) (he : e ≤ S.mT + S.k) : CubeGrid S.size where
  side := S.L ^ e
  num := 2 * S.L ^ (S.mT + S.k - e)
  odd_side := S.odd_L.pow
  side_mul_num := by
    rw [size, mul_left_comm, ← pow_add, Nat.add_sub_cancel' he]

variable {S}

@[simp]
theorem grid_side (e : ℕ) (he : e ≤ S.mT + S.k) : (S.grid e he).side = S.L ^ e := rfl

/-- The grids are nested: the side of a grid divides the sides of the coarser ones. -/
theorem grid_side_dvd {e e' : ℕ} (he : e ≤ S.mT + S.k) (he' : e' ≤ S.mT + S.k) (h : e ≤ e') :
    (S.grid e he).side ∣ (S.grid e' he').side :=
  pow_dvd_pow _ h

variable (S)

/-- The grid `π^1_j` of the cells `Δ_j(y)`, `y ∈ T^{(j)}` (Core, `def:lattices`(iii)); its cubes
are indexed by the points of `T^{(j)}`, the centre of the cube of `y` being `y`, and the sites of
the cube of `y` form the block `B^j(y)`. -/
def cells (j : ℕ) (hj : j ≤ S.k) : CubeGrid S.size := S.grid j (by omega)

end Scales

/-- The cubes of a system of parameters (Core, `def:parameters`, l.12592): the powers
`M = L^{e_M}` and `M₂ = L^{e_{M₂}}` with `L² M₂ ≤ M`, and the powers `R_j = L^{e_R(j)}`,
`j ∈ [k]₀`, with `R_{j+1} ≤ R_j ≤ L R_{j+1}`, such that the cubes of the grids `𝗋_j` fit into the
torus. -/
structure CubeSystem extends Scales where
  /-- `M = L^{eM}`, the block size. -/
  eM : ℕ
  /-- `M₂ = L^{eM₂}`. -/
  eM₂ : ℕ
  /-- `R_j = L^{eR j}`. -/
  eR : ℕ → ℕ
  /-- `L² M₂ ≤ M`. -/
  eM₂_add_two_le : eM₂ + 2 ≤ eM
  /-- `R_{j+1} ≤ R_j`. -/
  eR_succ_le : ∀ j < k, eR (j + 1) ≤ eR j
  /-- `R_j ≤ L R_{j+1}`. -/
  eR_le_succ : ∀ j < k, eR j ≤ eR (j + 1) + 1
  /-- `M R_j a_j ≤ L^{m_𝕋}`: the grid `𝗋_j` is a grid of `def:grids`. -/
  fits : ∀ j ≤ k, eM + eR j + j ≤ mT + k

namespace CubeSystem

variable (C : CubeSystem)

/-- The block size `M`. -/
def M : ℕ := C.L ^ C.eM

/-- `M₂`. -/
def M₂ : ℕ := C.L ^ C.eM₂

/-- `R_j`. -/
def R (j : ℕ) : ℕ := C.L ^ C.eR j

theorem eM_le_mT : C.eM ≤ C.mT := by
  have := C.fits C.k le_rfl
  omega

variable {C} {j : ℕ}

theorem le_of_le_k (hj : j ≤ C.k) {e : ℕ} (he : e ≤ C.eM) : e + j ≤ C.mT + C.k := by
  have := C.fits j hj
  omega

variable (C)

/-- The grid `π_j = π^M_j` of side `M a_j` (Core, `def:localisation`(iv), l.623). -/
def pi (j : ℕ) (hj : j ≤ C.k) : CubeGrid C.size := C.grid (C.eM + j) (le_of_le_k hj le_rfl)

/-- The grid `𝗋_j = π^{M R_j}_j` (Core, `def:parameters`(i)). -/
def r (j : ℕ) (hj : j ≤ C.k) : CubeGrid C.size := C.grid (C.eM + C.eR j + j) (C.fits j hj)

/-- The grid `𝗌_j = π^{L M₂ R_j}_j` (Core, `def:parameters`(i)). -/
def s (j : ℕ) (hj : j ≤ C.k) : CubeGrid C.size :=
  C.grid (1 + C.eM₂ + C.eR j + j) (by have := C.fits j hj; have := C.eM₂_add_two_le; omega)

/-- The grid `𝗆_j = π^{M₂ R_j}_j` (Core, `def:parameters`(i)). -/
def m (j : ℕ) (hj : j ≤ C.k) : CubeGrid C.size :=
  C.grid (C.eM₂ + C.eR j + j) (by have := C.fits j hj; have := C.eM₂_add_two_le; omega)

variable {C}

theorem pi_side (hj : j ≤ C.k) : (C.pi j hj).side = C.M * C.L ^ j := by
  simp [pi, M, pow_add]

theorem r_side (hj : j ≤ C.k) : (C.r j hj).side = C.M * C.R j * C.L ^ j := by
  simp [r, M, R, pow_add]

theorem s_side (hj : j ≤ C.k) : (C.s j hj).side = C.L * C.M₂ * C.R j * C.L ^ j := by
  simp [s, M₂, R, pow_add]

theorem m_side (hj : j ≤ C.k) : (C.m j hj).side = C.M₂ * C.R j * C.L ^ j := by
  simp [m, M₂, R, pow_add]

/-! ### The nesting of the grids -/

theorem cells_side_dvd_pi (hj : j ≤ C.k) : (C.cells j hj).side ∣ (C.pi j hj).side :=
  Scales.grid_side_dvd _ _ (by omega)

theorem pi_side_dvd_r (hj : j ≤ C.k) : (C.pi j hj).side ∣ (C.r j hj).side :=
  Scales.grid_side_dvd _ _ (by omega)

theorem m_side_dvd_s (hj : j ≤ C.k) : (C.m j hj).side ∣ (C.s j hj).side :=
  Scales.grid_side_dvd _ _ (by omega)

theorem s_side_dvd_r (hj : j ≤ C.k) : (C.s j hj).side ∣ (C.r j hj).side :=
  Scales.grid_side_dvd _ _ (by have := C.eM₂_add_two_le; omega)

theorem cells_side_dvd_r (hj : j ≤ C.k) : (C.cells j hj).side ∣ (C.r j hj).side :=
  (cells_side_dvd_pi hj).trans (pi_side_dvd_r hj)

/-- The cubes of `π_j` are unions of cubes of `π^1_{j}`, those of `π_{j+1}` too. -/
theorem cells_side_dvd_pi_succ (hj : j + 1 ≤ C.k) :
    (C.cells j (by omega)).side ∣ (C.pi (j + 1) hj).side :=
  Scales.grid_side_dvd _ _ (by omega)

/-- `π_j` is finer than `𝗋_{j+1}`: the side `M L^j` divides `M R_{j+1} L^{j+1}`. -/
theorem pi_side_dvd_r_succ (hj : j + 1 ≤ C.k) :
    (C.pi j (by omega)).side ∣ (C.r (j + 1) hj).side :=
  Scales.grid_side_dvd _ _ (by omega)

/-- The grid `𝗋_i` of a scale `i ≥ j` is coarser than `π_j`. -/
theorem pi_side_dvd_r_of_le {i : ℕ} (hji : j ≤ i) (hi : i ≤ C.k) :
    (C.pi j (hji.trans hi)).side ∣ (C.r i hi).side :=
  Scales.grid_side_dvd _ _ (by omega)

end CubeSystem

end WilsonLoop

end CoreLean
