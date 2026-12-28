module

public import CoreLean.WilsonLoop.Core.SiteSets

/-!
# The scales of a run and the grids of the steps

This file formalises the lattices of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) in
the units of the fine spacing, and the grids of cubes of `def:parameters`.

## The definitions of the Core

* `def:lattices`: `L ≥ 3` odd, `k ≥ 0`, `m_𝕋 ≥ 1`, `a_j = L^{j-k}`,
  `ℓ_𝕋 = 2 L^{m_𝕋}`; the fine lattice `T^{(0)}` has `ℓ_𝕋 / a₀ = 2 L^{m_𝕋 + k}` sites per side, and
  the lattice `T^{(j)}` of scale `j` consists of the fine sites whose coordinates are multiples
  of `L^j`.  The cells `Δ_j(y)`, `y ∈ T^{(j)}`, are the cubes of the grid `π^1_j`.
* `def:grids`: for a power `M` of `L` with `M a_j ≤ L^{m_𝕋}`, the grid `π^M_j` of
  side `M a_j`; in units of `a₀` its side is `M L^j`.  All the sides are powers of `L`, so that
  any two grids are nested (the remark after `def:grids`).
* `def:parameters`: powers `M` and `M₂` of `L` with `M_c ≤ M₂` and
  `L² M₂ ≤ M`; for each scale `j ∈ [k]₀` a power `R_j` of `L` with `R_{j+1} ≤ R_j ≤ L R_{j+1}`;
  and (i) the grids `𝗋_j = π^{M R_j}_j`, `𝗌_j = π^{L M₂ R_j}_j`, `𝗆_j = π^{M₂ R_j}_j`.
  `def:localisation`(iv) writes `π_j = π^M_j`.  The couplings, thresholds and radii of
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
* `CoreLean.WilsonLoop.Scales.spacing`: the spacing `a_j = L^{j - k}` (`eq:spacings`).
* `CoreLean.WilsonLoop.CubeSystem`: the cube part of a system of parameters.
* `CoreLean.WilsonLoop.Scales.cells`: the grid `π^1_j` of the cells of `T^{(j)}`.
* `CoreLean.WilsonLoop.CubeSystem.pi`, `.r`, `.s`, `.m`: the grids `π_j`, `𝗋_j`, `𝗌_j`,
  `𝗆_j`.
* `CoreLean.WilsonLoop.CubeSystem.shrinkCubes`: the cubes of `𝗌_j` in `Ω^{∼-d}`, for a union `Ω`
  of cubes of `𝗋_j`; `CubeSystem.inner_shrinkSites`: they are the cubes of `𝗌_j` in the set
  `Y^{∼-d}` of a set `Y` of sites.

## Implementation notes

* The fields of `CoreLean.WilsonLoop.Scales` are the fields `L`, `L_odd`, `three_le_L`, `k`,
  `mT`, `one_le_mT` of upstream's sequence of domains `CoreLean.Blocks.DomSeq`, whose lattice has
  `N = 2 L^{m_𝕋 + k}` sites per side (`N_eq`, here the definition of `size`).  Upstream has no
  structure for the scales alone; `CoreLean.WilsonLoop.DomainSeq.toDomSeq` maps a sequence of
  domains to upstream's, with these fields.  The centres of the cubes of the grids of side `L^e`
  are upstream's `CoreLean.Blocks.cen L e` (`CoreLean.WilsonLoop.Scales.centre_cubeOf_grid`).

* The condition that the grids fit into the torus, `M R_j a_j ≤ L^{m_𝕋}` for `j ≤ k`
  (`CoreLean.WilsonLoop.CubeSystem.fits`), is implicit in the Core: `def:grids` defines `π^M_j`
  only for `M a_j ≤ L^{m_𝕋}`, and `def:parameters`(i) uses `π^{M R_j}_j`.
* The condition `M_c ≤ M₂` of `def:parameters` concerns the constant `M_c` of the analytic part
  (`eq:layer-condition`) and is not recorded here.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

/-- The lattices of a run of the Core (`def:lattices`): an odd `L ≥ 3`, the number `k` of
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

theorem one_lt_L : 1 < S.L := by have := S.three_le_L; omega

variable {S} in
/-- `L^{-D} ρ ≤ r` stays true for a larger `D`. -/
theorem inv_pow_mul_le_of_le {ρ r : ℝ} (hρ : 0 ≤ ρ) {D D' : ℕ} (hD : D ≤ D')
    (h : ((S.L : ℝ) ^ D)⁻¹ * ρ ≤ r) : ((S.L : ℝ) ^ D')⁻¹ * ρ ≤ r := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hρ) h
  exact inv_anti₀ (pow_pos (by exact_mod_cast S.L_pos) _)
    (pow_le_pow_right₀ (by exact_mod_cast S.one_lt_L.le) hD)

variable {S} in
/-- `L^{-D} ρ ≤ r` for a positive `r` and every large `D`. -/
theorem exists_inv_pow_mul_le (ρ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ D : ℕ, ((S.L : ℝ) ^ D)⁻¹ * ρ ≤ r := by
  have hL : (1 : ℝ) < S.L := by exact_mod_cast S.one_lt_L
  have hm : 0 < max ρ 1 := lt_of_lt_of_le zero_lt_one (le_max_right ρ 1)
  obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one (div_pos hr hm) (inv_lt_one_of_one_lt₀ hL)
  refine ⟨D, ?_⟩
  rw [inv_pow, lt_div_iff₀ hm] at hD
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hD.le

instance instNeZeroNatL : NeZero S.L := ⟨S.L_pos.ne'⟩

instance : NeZero S.size := ⟨by unfold size; have := S.L_pos; positivity⟩

/-- The grid of the cubes of side `L^e` (in units of `a₀`), `e ≤ m_𝕋 + k`: the grid `π^M_j` of
`def:grids` with `M L^j = L^e`. -/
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

/-! ### The spacings -/

/-- The spacing `a_j = L^{j - k}` of the lattice `T^{(j)}` (Core, `eq:spacings`). -/
noncomputable def spacing (j : ℕ) : ℝ := (S.L : ℝ) ^ ((j : ℤ) - S.k)

theorem spacing_pos (j : ℕ) : 0 < S.spacing j :=
  zpow_pos (by exact_mod_cast S.L_pos) _

/-- `a_i / a_j = L^{i - j}`. -/
theorem spacing_div_spacing (i j : ℕ) :
    S.spacing i / S.spacing j = (S.L : ℝ) ^ ((i : ℤ) - j) := by
  rw [spacing, spacing, ← zpow_sub₀ (by exact_mod_cast S.L_pos.ne')]
  congr 1
  ring

/-- `a_{j+1} = L a_j`. -/
theorem spacing_succ (j : ℕ) : S.spacing (j + 1) = S.L * S.spacing j := by
  rw [← div_eq_iff (S.spacing_pos j).ne', S.spacing_div_spacing]
  norm_num

/-- The spacings increase with the scale. -/
theorem spacing_monotone : Monotone S.spacing :=
  fun _ _ h ↦ zpow_le_zpow_right₀ (by exact_mod_cast S.L_pos) (by omega)

/-- `4 a_j < ℓ_𝕋` for `j ≤ k`: four times the side `L^j` of a cell of scale `j` is less than the
number `2 L^{m_𝕋 + k}` of fine sites per side of the torus, since `m_𝕋 ≥ 1` and `L ≥ 3`. -/
theorem four_mul_pow_lt_size {j : ℕ} (hj : j ≤ S.k) : 4 * S.L ^ j < S.size := by
  have h1 : S.L ^ (j + 1) ≤ S.L ^ (S.mT + S.k) :=
    Nat.pow_le_pow_right S.L_pos (by have := S.one_le_mT; omega)
  have h2 : 3 * S.L ^ j ≤ S.L ^ (j + 1) := by
    rw [pow_succ, mul_comm 3]
    exact Nat.mul_le_mul_left _ S.three_le_L
  have h3 : 0 < S.L ^ j := pow_pos S.L_pos j
  unfold size
  omega

/-- `(a₀/a_n)² (L²)ⁿ = 1`: the factor `(a₀/a_n)²` of `def:regular-fields`(i) is `L^{-2n}`. -/
theorem spacing_zero_div_sq_mul_pow (n : ℕ) :
    (S.spacing 0 / S.spacing n) ^ 2 * ((S.L : ℝ) ^ 2) ^ n = 1 := by
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.L_pos.ne'
  rw [spacing_div_spacing, Nat.cast_zero, zero_sub, zpow_neg, zpow_natCast, inv_pow, ← pow_mul,
    ← pow_mul, mul_comm n 2, inv_mul_cancel₀ (pow_ne_zero _ hL)]

/-- `(a₀/a_{n+1})² L² = (a₀/a_n)²`: the factor of `def:regular-fields`(i) gains `L^{-2}` with each
scale. -/
theorem spacing_zero_div_succ_sq_mul (n : ℕ) :
    (S.spacing 0 / S.spacing (n + 1)) ^ 2 * (S.L : ℝ) ^ 2 = (S.spacing 0 / S.spacing n) ^ 2 := by
  have hp : ((S.L : ℝ) ^ 2) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (by exact_mod_cast S.L_pos.ne'))
  refine mul_right_cancel₀ hp ?_
  rw [S.spacing_zero_div_sq_mul_pow n, ← S.spacing_zero_div_sq_mul_pow (n + 1), pow_succ]
  ring

variable {S}

@[simp]
theorem cells_side (j : ℕ) (hj : j ≤ S.k) : (S.cells j hj).side = S.L ^ j := rfl

open Blocks in
/-- The centre of the cube of the grid of side `L^e` which contains a site is upstream's
`CoreLean.Blocks.cen L e` of the site. -/
theorem centre_cubeOf_grid (e : ℕ) (he : e ≤ S.mT + S.k) (x : Site S.size) :
    (S.grid e he).centre ((S.grid e he).cubeOf x) = cen S.L e x :=
  CubeGrid.centre_cubeOf_eq_cen rfl x

open Blocks in
/-- The centre of the cell of scale `j` of a site is upstream's `CoreLean.Blocks.cen L j`: the
cells `Δ_j(y)` of the two models agree. -/
theorem centre_cubeOf_cells (j : ℕ) (hj : j ≤ S.k) (x : Site S.size) :
    (S.cells j hj).centre ((S.cells j hj).cubeOf x) = cen S.L j x :=
  CubeGrid.centre_cubeOf_eq_cen rfl x

open Blocks in
/-- The centres of the cells of scale `j` are the points of `T^{(j)}` (Core, `def:lattices`(ii),
(iii)), upstream's `CoreLean.Blocks.InLat`. -/
theorem mem_range_centre_cells_iff (j : ℕ) (hj : j ≤ S.k) {x : Site S.size} :
    x ∈ Set.range (S.cells j hj).centre ↔ InLat S.L j x :=
  CubeGrid.mem_range_centre_iff

end Scales

/-- The cubes of a system of parameters (Core, `def:parameters`): the powers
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

/-- The grid `π_j = π^M_j` of side `M a_j` (Core, `def:localisation`(iv)). -/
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

/-- The grid `π_i` of a scale `i ≥ j` is coarser than `π_j`. -/
theorem pi_side_dvd_pi_of_le {i : ℕ} (hji : j ≤ i) (hi : i ≤ C.k) :
    (C.pi j (hji.trans hi)).side ∣ (C.pi i hi).side :=
  Scales.grid_side_dvd _ _ (by omega)

/-- `L^D ≥ M R_j` iff `D ≥ e_M + e_{R_j}`. -/
theorem M_mul_R_le_pow_iff {D : ℕ} : C.M * C.R j ≤ C.L ^ D ↔ C.eM + C.eR j ≤ D := by
  rw [M, R, ← pow_add]
  exact Nat.pow_le_pow_iff_right C.one_lt_L

/-- The grid `𝗋_i` of a scale `i ≥ j` is coarser than `π_j`. -/
theorem pi_side_dvd_r_of_le {i : ℕ} (hji : j ≤ i) (hi : i ≤ C.k) :
    (C.pi j (hji.trans hi)).side ∣ (C.r i hi).side :=
  Scales.grid_side_dvd _ _ (by omega)

/-- `R_j a_j ≤ R_i a_i` for `j ≤ i ≤ k`, in exponents: `R_j ≤ L R_{j+1}` gives
`e_R(j) + j ≤ e_R(j + 1) + j + 1`. -/
theorem eR_add_le_of_le {i : ℕ} (hji : j ≤ i) (hi : i ≤ C.k) : C.eR j + j ≤ C.eR i + i := by
  induction i, hji using Nat.le_induction with
  | base => exact le_rfl
  | succ i hji ih =>
    have := C.eR_le_succ i (by omega)
    have := ih (by omega)
    omega

/-- The grid `𝗋_i` of a scale `i ≥ j` is coarser than `𝗋_j`: the numbers `R_j a_j` do not
decrease (Core, the proof of `lem:relic-reach`(i)). -/
theorem r_side_dvd_r_of_le {i : ℕ} (hji : j ≤ i) (hi : i ≤ C.k) :
    (C.r j (hji.trans hi)).side ∣ (C.r i hi).side :=
  Scales.grid_side_dvd _ _ (by have := C.eR_add_le_of_le hji hi; omega)

/-- `M R_j a_j ≤ M R_i a_i` for `j ≤ i ≤ k` (in units of `a₀`): the sides of the grids `𝗋_j` do
not decrease. -/
theorem M_mul_R_mul_pow_le {i : ℕ} (hji : j ≤ i) (hi : i ≤ C.k) :
    C.M * C.R j * C.L ^ j ≤ C.M * C.R i * C.L ^ i := by
  simp only [M, R, ← pow_add]
  exact Nat.pow_le_pow_right C.L_pos (by have := C.eR_add_le_of_le hji hi; omega)

/-- `M R_j ≤ L M R_{j+1}` for `j + 1 ≤ k` (Core, `def:parameters`), in units of the lattice
spacing at order `j`. -/
theorem M_mul_R_le_L_mul_M_mul_R_succ_nat (hj : j + 1 ≤ C.k) :
    C.M * C.R j ≤ C.L * C.M * C.R (j + 1) := by
  rw [mul_assoc, mul_left_comm, R, R, ← pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos (C.eR_le_succ j hj))

variable (C) in
/-- The side `M R_i a_i` of `𝗋_i`, in units of `a₀`, is at least `1`. -/
theorem one_le_M_mul_R_mul_pow (i : ℕ) : 1 ≤ C.M * C.R i * C.L ^ i := by
  have := C.L_pos
  simp only [M, R]
  exact Nat.one_le_iff_ne_zero.2 (by positivity)

/-- The standing assumption `L ≥ 28` of `sec:r-operation` (Core) gives `27 < L R_i`,
the condition of the new label of an operation (`Label.rLabel`). -/
theorem lt_L_mul_R_of_le_L (hL : 28 ≤ C.L) (i : ℕ) : 27 < C.L * C.R i := by
  have : 1 ≤ C.R i := Nat.one_le_pow _ _ C.L_pos
  nlinarith

/-- `27 M a_j < M R_i a_i` for `j < i` when `27 < L R_i`, in units of `a₀`: the separation of
the domains of the new label of an operation (`Label.rLabel`, `def:label`(ii)). -/
theorem mul_M_mul_pow_lt_M_mul_R_mul_pow {i : ℕ} (hLR : 27 < C.L * C.R i) (hj : j < i) :
    27 * C.M * C.L ^ j < C.M * C.R i * C.L ^ i := by
  have ha : 1 ≤ C.M * C.L ^ j := by
    have := C.L_pos
    simp only [M]
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  have hp : C.L ^ (j + 1) ≤ C.L ^ i := Nat.pow_le_pow_right C.L_pos hj
  calc 27 * C.M * C.L ^ j < (C.L * C.R i) * (C.M * C.L ^ j) := by nlinarith
    _ = C.M * C.R i * C.L ^ (j + 1) := by ring
    _ ≤ C.M * C.R i * C.L ^ i := Nat.mul_le_mul_left _ hp

/-! ### The cubes of `𝗌_j` deep in a union of cubes of `𝗋_j` -/

section ShrinkCubes

open Cubes CubeGrid

variable (C j) (hj : j ≤ C.k) (d : ℕ)

/-- **The cubes of `𝗌_j` in `Ω^{∼-d}`** for a union `Ω` of cubes of `𝗋_j`, the operation `∼` being
that of `𝗋_j` (Core, `def:parameters`(ii)): the cubes of `𝗌_j` whose cube of `𝗋_j` lies in
`Ω^{∼-d}` (`Cubes.shrink`).  The cubes of `𝗌_{n+1}` in `Ω^{∼-1}_{n+1}` are those of the tests of
the fluctuation (`innerCubes`, `def:step-regions`(v)), and the cubes of `𝗌_n` in the sets `Y^{∼-6}`
of the relic regions `(Y, n)` are those which the test function `χ_n(Ω_n)` of a label omits
(`def:density`, `Label.mem_inner_densityTestRegion`). -/
def shrinkCubes (Ω : Finset (C.r j hj).Idx) : Finset (C.s j hj).Idx :=
  refine (C.s j hj) (C.r j hj) (shrink d Ω)

variable {C j hj d}

@[simp]
theorem mem_shrinkCubes {Ω : Finset (C.r j hj).Idx} {c : (C.s j hj).Idx} :
    c ∈ C.shrinkCubes j hj d Ω ↔ parent (C.s j hj) (C.r j hj) c ∈ shrink d Ω :=
  mem_refine

theorem shrinkCubes_mono {Ω Ω' : Finset (C.r j hj).Idx} (h : Ω ⊆ Ω') :
    C.shrinkCubes j hj d Ω ⊆ C.shrinkCubes j hj d Ω' :=
  refine_mono (shrink_mono h d)

/-- The cubes of `𝗌_j` in `Ω^{∼-d'}` lie in `Ω^{∼-d}` for `d ≤ d'`. -/
theorem shrinkCubes_anti_left {d' : ℕ} (h : d ≤ d') (Ω : Finset (C.r j hj).Idx) :
    C.shrinkCubes j hj d' Ω ⊆ C.shrinkCubes j hj d Ω :=
  refine_mono (shrink_anti_left h Ω)

/-- The sites of the cubes of `𝗌_j` in `Ω^{∼-d}` are the sites of `Ω^{∼-d}`. -/
@[simp]
theorem unionSites_shrinkCubes (Ω : Finset (C.r j hj).Idx) :
    (C.s j hj).unionSites (C.shrinkCubes j hj d Ω) = (C.r j hj).unionSites (shrink d Ω) :=
  unionSites_refine (C.s_side_dvd_r hj) _

/-- **The cubes of `𝗌_j` in the set `Y^{∼-d}`** of a set `Y` of sites, the operation `∼` being that
of `𝗋_j` (`CubeGrid.shrinkSites`), are the cubes of `𝗌_j` in `Ω^{∼-d}` for the cubes `Ω` of `𝗋_j`
in `Y`: the grid `𝗌_j` is nested in `𝗋_j`. -/
theorem inner_shrinkSites (Y : Finset (Site C.size)) :
    (C.s j hj).inner ((C.r j hj).shrinkSites Y d) = C.shrinkCubes j hj d ((C.r j hj).inner Y) :=
  inner_unionSites_of_dvd (C.s_side_dvd_r hj) _

end ShrinkCubes


end CubeSystem

end WilsonLoop

end CoreLean
