module

public import CoreLean.WilsonLoop.Core.LinfDist
public import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# The grids of cubes of the torus

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) phrases its labels, test functions,
densities and steps in terms of unions of cubes of grids of the torus.  This file formalises the
grids on the lattice of the fine scale, as finite combinatorial objects.

## The definitions of the Core

* `def:lattices`: `L ≥ 3` is odd, `a_j = L^{j-k}`, the torus has the side
  `ℓ_𝕋 = 2 L^{m_𝕋}`, and the lattice of scale `j` is `T^{(j)} = (a_j ℤ / ℓ_𝕋 ℤ)⁴`.  In the units of
  the fine spacing `a_0` the fine lattice is `(ℤ / n ℤ)⁴` with `n = ℓ_𝕋 / a_0 = 2 L^{m_𝕋 + k}`:
  this is `CoreLean.Site n`.
* `def:grids`: for `j ∈ [k]_0` and a power `M` of `L` with `M a_j ≤ L^{m_𝕋}`, the grid
  `π^M_j` is the family of the closed cubes `{z | |z - c|_∞ ≤ M a_j / 2}`,
  `c ∈ (M a_j ℤ / ℓ_𝕋 ℤ)⁴`.  In units of `a_0` the side is `s = M L^j`, an odd number, and
  `n = s m` with `m = ℓ_𝕋 / (M a_j)`; the cubes are indexed by `(ℤ / m ℤ)⁴`, the cube of index
  `c` having the centre `s c`.
* The remark after `def:lattices` and after `def:grids`: since `L` is odd, no
  point of a lattice `T^{(i)}` lies on the boundary of a cell of a coarser scale; and every cube
  of `π^{LM}_j` is the union of `L⁴` cubes of `π^M_j`, so every cube of `π^M_j` lies in exactly
  one cube of `π^{LM}_j`.  The grids of a step, `𝗋_j = π^{M R_j}_j`, `𝗌_j = π^{L M₂ R_j}_j`,
  `𝗆_j = π^{M₂ R_j}_j` (`def:parameters`(i)), have sides which are powers of `L`, and
  are nested (the remark after `def:parameters`).

## The model

Since the side `s` of a grid is odd, the cube of index `c` contains exactly the sites `x` with
`|x - s c|_∞ ≤ (s - 1) / 2` (the torus distance `CoreLean.Blocks.dinf`), and every site lies in
exactly one cube.  We therefore describe a cube by its set of sites,
`CoreLean.WilsonLoop.CubeGrid.sites`, a ball `CoreLean.WilsonLoop.siteBox`, and a union of cubes
by the `Finset` of the indices of its cubes.  A grid is a `CoreLean.WilsonLoop.CubeGrid n`: an
odd side `s` and a number `m` of cubes per direction with `s * m = n`.  All the grids of the Core
at all scales are grids of this kind on the same fine lattice.

## Main definitions

* `CoreLean.WilsonLoop.blockIdx s m v`: on the circle `ℤ / n ℤ` divided into `m` arcs of `s`
  points centred at the multiples of `s`, the index of the arc of `v`.
* `CoreLean.WilsonLoop.blockCtr s u`: the centre `s u` of the arc of index `u`.
* `CoreLean.WilsonLoop.CubeGrid`: a grid of cubes of odd side on the lattice with `n` sites per
  side.
* `CoreLean.WilsonLoop.CubeGrid.sites`: the sites of a cube.
* `CoreLean.WilsonLoop.CubeGrid.cubeOf`: the cube of a site.
* `CoreLean.WilsonLoop.CubeGrid.unionSites`: the sites of a union of cubes.
* `CoreLean.WilsonLoop.CubeGrid.parent`, `CoreLean.WilsonLoop.CubeGrid.children`,
  `CoreLean.WilsonLoop.CubeGrid.refine`, `CoreLean.WilsonLoop.CubeGrid.cover`: the nesting of a
  grid in a coarser one.
* `CoreLean.WilsonLoop.CubeGrid.blockConst`: the function `u ∘ cubeOf` constant on the cubes,
  the block-constant lift `ũ` of a gauge transformation of a coarse lattice (Core, the proof of
  `thm:step-identity`, `lem:stage-invariance`).

## Main results

* `CoreLean.WilsonLoop.CubeGrid.mem_sites`: `x ∈ □_c ↔ cubeOf x = c`, so that the cubes of a grid
  partition the sites (`CoreLean.WilsonLoop.CubeGrid.existsUnique_mem_sites`,
  `CoreLean.WilsonLoop.CubeGrid.pairwise_disjoint_sites`).
* `CoreLean.WilsonLoop.CubeGrid.card_sites`: every cube has `s⁴` sites.
* `CoreLean.WilsonLoop.CubeGrid.parent_cubeOf`: the cube of the coarser grid which contains the
  cube of a site is the cube of the coarser grid of that site.
* `CoreLean.WilsonLoop.CubeGrid.sites_eq_unionSites_children`,
  `CoreLean.WilsonLoop.CubeGrid.card_children`: a cube of side `t s` is the union of `t⁴` cubes
  of side `s`; `CoreLean.WilsonLoop.CubeGrid.card_refine`,
  `CoreLean.WilsonLoop.CubeGrid.card_pointsIn_unionSites`: `k` such cubes contain `t⁴ k` cubes,
  and `t⁴ k` points of the lattice, of side `s`.
* `CoreLean.WilsonLoop.CubeGrid.centre_cubeOf_eq_cen`,
  `CoreLean.WilsonLoop.CubeGrid.mem_range_centre_iff`: for a grid of side `L^j`, the centre of
  the cube of a site is upstream's `CoreLean.Blocks.cen L j` (`BlockPartition.lean`), and the
  centres are the points of `T^{(j)}` (`CoreLean.Blocks.InLat`).
* `CoreLean.WilsonLoop.cd_sub_blockCtr_le_iff`: the one-dimensional fact behind all of this,
  `|v - s w| ≤ (s - 1) / 2 + s r ↔ |blockIdx v - w| ≤ r`.
* `CoreLean.WilsonLoop.blockIdx_add_one`, `CoreLean.WilsonLoop.CubeGrid.cubeOf_add_unit`: the
  cube of the neighbour `x + e_μ` of a site is the cube of the site or the next one in the
  direction `μ`.
* `CoreLean.WilsonLoop.natCast_val_add_unit`: the transport of a site along an equality of sizes
  commutes with the steps.
* `CoreLean.WilsonLoop.CubeGrid.blockConst_centre`,
  `CoreLean.WilsonLoop.CubeGrid.blockConst_injective`,
  `CoreLean.WilsonLoop.CubeGrid.blockConst_comp_parent`: a function constant on the cubes is
  determined by its values at the centres, and on nested grids it is constant on the finer cubes.
-/

@[expose] public section

open Finset

namespace CoreLean

namespace WilsonLoop

open Blocks

/-! ### Arcs of the circle -/

section Block

variable {n m : ℕ} [NeZero m]

/-- The index `⌊(v + (s - 1) / 2) / s⌋` (modulo `m`) of the arc of `s` points centred at a
multiple of `s` which contains `v`, when the circle `ℤ / n ℤ` with `n = s m` is divided into `m`
such arcs. -/
def blockIdx (s m : ℕ) (v : ZMod n) : ZMod m :=
  (((v.val + (s - 1) / 2) / s : ℕ) : ZMod m)

/-- The centre `s u` of the arc of index `u`, a point of `ℤ / n ℤ`, `n = s m`. -/
def blockCtr (s : ℕ) (u : ZMod m) : ZMod n :=
  ((s * u.val : ℕ) : ZMod n)

/-- `blockCtr` computed from any integer representative of the index. -/
theorem blockCtr_eq_intCast {s : ℕ} (h : s * m = n) {u : ZMod m} {t : ℤ}
    (ht : (t : ZMod m) = u) : (blockCtr s u : ZMod n) = ((s * t : ℤ) : ZMod n) := by
  subst h
  have hu : ((u.val : ℤ) : ZMod m) = (t : ZMod m) := by
    rw [ht, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hu
  rw [blockCtr, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨k, by push_cast; rw [← mul_sub, hk]; ring⟩

theorem blockCtr_add {s : ℕ} (h : s * m = n) (a b : ZMod m) :
    (blockCtr s (a + b) : ZMod n) = blockCtr s a + blockCtr s b := by
  rw [blockCtr_eq_intCast h (t := a.val + b.val) (by push_cast; simp),
    blockCtr_eq_intCast h (t := a.val) (by simp), blockCtr_eq_intCast h (t := b.val) (by simp)]
  push_cast
  ring

omit [NeZero m] in
theorem blockCtr_zero {s : ℕ} : (blockCtr s (0 : ZMod m) : ZMod n) = 0 := by
  simp [blockCtr]

theorem blockCtr_neg {s : ℕ} (h : s * m = n) (a : ZMod m) :
    (blockCtr s (-a) : ZMod n) = -blockCtr s a := by
  rw [eq_neg_iff_add_eq_zero, ← blockCtr_add h, neg_add_cancel, blockCtr_zero]

theorem blockCtr_sub {s : ℕ} (h : s * m = n) (a b : ZMod m) :
    (blockCtr s (a - b) : ZMod n) = blockCtr s a - blockCtr s b := by
  rw [sub_eq_add_neg, blockCtr_add h, blockCtr_neg h, ← sub_eq_add_neg]

variable [NeZero n]

/-- Every point lies within `(s - 1) / 2` of the centre of its arc. -/
theorem cd_sub_blockCtr_blockIdx_le {s : ℕ} (h : s * m = n) (hs : Odd s) (v : ZMod n) :
    cd (v - blockCtr s (blockIdx s m v)) ≤ (s - 1) / 2 := by
  obtain ⟨a, rfl⟩ := hs
  have h3 : (2 * a + 1 - 1) / 2 = a := by omega
  have h1 := Nat.div_add_mod (v.val + a) (2 * a + 1)
  have h2 := Nat.mod_lt (v.val + a) (by omega : 0 < 2 * a + 1)
  have e : v - blockCtr (2 * a + 1) (blockIdx (2 * a + 1) m v) =
      (((v.val : ℤ) - ((2 * a + 1 : ℕ) : ℤ) * (((v.val + a) / (2 * a + 1) : ℕ) : ℤ) : ℤ) :
        ZMod n) := by
    rw [blockCtr_eq_intCast h (t := ((v.val + a) / (2 * a + 1) : ℕ))
      (by rw [Int.cast_natCast, blockIdx, h3])]
    push_cast
    simp
  rw [e, h3]
  refine (cd_intCast_le _).trans ?_
  generalize (v.val + a) / (2 * a + 1) = q at h1 ⊢
  generalize (v.val + a) % (2 * a + 1) = r at h1 h2
  zify at h1 h2
  rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
  push_cast at h1 ⊢
  constructor <;> linarith

omit [NeZero n] in
private theorem abs_le_abs_add_mul {t j : ℤ} {m : ℤ} (h1 : -m < t * 2) (h2 : t * 2 ≤ m) :
    |t| ≤ |t + m * j| := by
  have hm : 0 < m := by linarith
  rcases lt_trichotomy j 0 with hj | rfl | hj
  · have : m * j ≤ -m := by nlinarith
    cases abs_cases t <;> cases abs_cases (t + m * j) <;> linarith
  · simp
  · have : m ≤ m * j := by nlinarith
    cases abs_cases t <;> cases abs_cases (t + m * j) <;> linarith

/-- The basic one-dimensional fact: a point is within `(s - 1) / 2 + s r` of the centre of the
arc `w` if and only if its arc is within `r` arcs of `w`. -/
theorem cd_sub_blockCtr_le_iff {s : ℕ} (h : s * m = n) (hs : Odd s) (v : ZMod n) (w : ZMod m)
    (r : ℕ) : cd (v - blockCtr s w) ≤ (s - 1) / 2 + s * r ↔ cd (blockIdx s m v - w) ≤ r := by
  set k := (s - 1) / 2 with hk
  have hsk : s = 2 * k + 1 := by obtain ⟨a, rfl⟩ := hs; omega
  set e := v - blockCtr s (blockIdx s m v)
  set u := blockIdx s m v - w
  set ε := e.valMinAbs
  set t := u.valMinAbs
  have he : ε.natAbs ≤ k := cd_sub_blockCtr_blockIdx_le h hs v
  have hu : (t : ZMod m) = u := ZMod.coe_valMinAbs u
  have ht := ZMod.valMinAbs_mem_Ioc u
  have key : v - blockCtr s w = ((ε + s * t : ℤ) : ZMod n) := by
    have hw : w = blockIdx s m v - u := by simp [u]
    rw [hw, blockCtr_sub h, blockCtr_eq_intCast h hu, ← sub_add, Int.cast_add,
      ZMod.coe_valMinAbs]
  rw [key]
  have hε : |ε| ≤ k := by rw [← Int.natCast_natAbs]; exact_mod_cast he
  have hs' : (s : ℤ) = 2 * k + 1 := by rw [hsk]; push_cast; ring
  have hcd : (cd u : ℤ) = |t| := Int.natCast_natAbs t
  constructor
  · intro hle
    obtain ⟨j, hj⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ n).1
      (ZMod.coe_valMinAbs ((ε + s * t : ℤ) : ZMod n))
    have hy : ((ε + s * t : ℤ) : ZMod n).valMinAbs = ε + s * (t + m * -j) := by
      have : ((n : ℕ) : ℤ) = s * m := by rw [← h]; push_cast; ring
      rw [this] at hj
      linear_combination -hj
    have hle' : |s * (t + m * -j) + ε| ≤ k + s * r := by
      rw [add_comm]
      rw [← hy, ← Int.natCast_natAbs]; exact_mod_cast hle
    have hT := abs_le_abs_add_mul (j := -j) (by simpa using ht.1) ht.2
    rw [← Int.ofNat_le, hcd]
    by_contra hlt
    push Not at hlt
    have h1 : (r : ℤ) + 1 ≤ |t + m * -j| := by linarith
    have h2 : (s : ℤ) * (r + 1) ≤ |(s : ℤ) * (t + m * -j)| := by
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ s)]
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 := abs_sub_abs_le_abs_sub ((s : ℤ) * (t + m * -j)) (-ε)
    rw [abs_neg, sub_neg_eq_add] at h3
    nlinarith
  · intro hle
    refine (cd_intCast_le _).trans ?_
    rw [← Int.ofNat_le, Int.natCast_natAbs]
    have hle' : |t| ≤ r := by rw [← hcd]; exact_mod_cast hle
    calc |ε + s * t| ≤ |ε| + |(s : ℤ) * t| := abs_add_le _ _
      _ = |ε| + s * |t| := by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ s)]
      _ ≤ k + s * r := by gcongr
      _ = _ := by push_cast; ring

/-- A point lies in the arc `w` if and only if it is within `(s - 1) / 2` of its centre. -/
theorem cd_sub_blockCtr_le_iff_eq {s : ℕ} (h : s * m = n) (hs : Odd s) (v : ZMod n)
    (w : ZMod m) : cd (v - blockCtr s w) ≤ (s - 1) / 2 ↔ blockIdx s m v = w := by
  have := cd_sub_blockCtr_le_iff h hs v w 0
  rw [mul_zero, add_zero, Nat.le_zero] at this
  rw [this]
  exact ⟨fun h0 => sub_eq_zero.1 (cd_eq_zero h0), fun h0 => by rw [h0, sub_self, cd_zero]⟩

theorem blockIdx_blockCtr {s : ℕ} (h : s * m = n) (hs : Odd s) (w : ZMod m) :
    blockIdx s m (blockCtr s w : ZMod n) = w :=
  (cd_sub_blockCtr_le_iff_eq h hs _ w).1 (by rw [sub_self, cd_zero]; exact Nat.zero_le _)

/-- Translating a point by the centre of the arc `u` translates its arc by `u`. -/
theorem blockIdx_add_blockCtr {s : ℕ} (h : s * m = n) (hs : Odd s) (v : ZMod n) (u : ZMod m) :
    blockIdx s m (v + blockCtr s u) = blockIdx s m v + u := by
  rw [← cd_sub_blockCtr_le_iff_eq h hs, blockCtr_add h, add_sub_add_right_eq_sub]
  exact cd_sub_blockCtr_blockIdx_le h hs v

/-- A point `s u + t` with `|t| ≤ (s - 1)/2` lies in the arc of `u`. -/
theorem blockIdx_blockCtr_add_intCast {s : ℕ} (h : s * m = n) (hs : Odd s) (u : ZMod m) {t : ℤ}
    (ht : t.natAbs ≤ (s - 1) / 2) : blockIdx s m ((blockCtr s u : ZMod n) + (t : ZMod n)) = u := by
  refine (cd_sub_blockCtr_le_iff_eq h hs _ u).1 ?_
  rw [add_sub_cancel_left]
  exact (cd_intCast_le t).trans ht

theorem blockIdx_sub_blockCtr {s : ℕ} (h : s * m = n) (hs : Odd s) (v : ZMod n) (u : ZMod m) :
    blockIdx s m (v - blockCtr s u) = blockIdx s m v - u := by
  rw [sub_eq_add_neg, ← blockCtr_neg h, blockIdx_add_blockCtr h hs, ← sub_eq_add_neg]

omit [NeZero n] [NeZero m] in
/-- `(s - 1) / 2 + s (t - 1) / 2 = (s t - 1) / 2` for odd `s` and `t`. -/
theorem half_add_mul_half {s t : ℕ} (hs : Odd s) (ht : Odd t) :
    (s - 1) / 2 + s * ((t - 1) / 2) = (s * t - 1) / 2 := by
  obtain ⟨a, rfl⟩ := hs
  obtain ⟨b, rfl⟩ := ht
  have e : (2 * a + 1) * (2 * b + 1) - 1 = 2 * (a + (2 * a + 1) * b) := by
    rw [Nat.sub_eq_of_eq_add]; ring
  rw [e, Nat.mul_div_cancel_left _ two_pos]
  have e1 : (2 * a + 1 - 1) / 2 = a := by omega
  have e2 : (2 * b + 1 - 1) / 2 = b := by omega
  rw [e1, e2]

omit [NeZero n] in
/-- The centre of the arc `P` of the coarser division is the centre of the arc `t P` of the
finer one. -/
theorem blockCtr_blockCtr {s t m' : ℕ} [NeZero m'] (h' : t * m' = m) (P : ZMod m') :
    (blockCtr s (blockCtr t P : ZMod m) : ZMod n) = blockCtr (s * t) P := by
  have hlt : t * P.val < m := h' ▸ Nat.mul_lt_mul_of_pos_left P.val_lt
    (Nat.pos_of_ne_zero fun h0 => NeZero.ne m (by rw [← h', h0, zero_mul]))
  simp only [blockCtr, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, mul_assoc]

/-- The arc of the coarser division which contains the arc of a point is the arc of the coarser
division of the point: the arcs of `s t` points are unions of `t` arcs of `s` points. -/
theorem blockIdx_blockIdx {s t m' : ℕ} [NeZero m'] (h : s * m = n) (h' : t * m' = m)
    (hs : Odd s) (ht : Odd t) (v : ZMod n) :
    blockIdx t m' (blockIdx s m v) = blockIdx (s * t) m' v := by
  have h'' : s * t * m' = n := by rw [mul_assoc, h', h]
  symm
  rw [← cd_sub_blockCtr_le_iff_eq h'' (hs.mul ht), ← blockCtr_blockCtr h',
    ← half_add_mul_half hs ht, cd_sub_blockCtr_le_iff h hs]
  exact cd_sub_blockCtr_blockIdx_le h' ht _

/-- Each arc has `s` points. -/
theorem card_filter_blockIdx_eq {s : ℕ} (h : s * m = n) (hs : Odd s) (u : ZMod m) :
    (univ.filter fun v : ZMod n => blockIdx s m v = u).card = s := by
  have htr : ∀ u : ZMod m, (univ.filter fun v : ZMod n => blockIdx s m v = u).card =
      (univ.filter fun v : ZMod n => blockIdx s m v = 0).card := fun u => by
    refine Finset.card_bij (fun v _ => v - blockCtr s u) (fun v hv => ?_) (fun _ _ _ _ => ?_)
      (fun v hv => ⟨v + blockCtr s u, ?_, ?_⟩)
    · simp only [mem_filter, mem_univ, true_and] at hv ⊢
      rw [blockIdx_sub_blockCtr h hs, hv, sub_self]
    · exact sub_left_inj.1
    · simp only [mem_filter, mem_univ, true_and] at hv ⊢
      rw [blockIdx_add_blockCtr h hs, hv, zero_add]
    · exact add_sub_cancel_right _ _
  have hsum := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (ZMod n)))
    (t := (univ : Finset (ZMod m))) (f := blockIdx s m) (fun _ _ => mem_univ _)
  rw [Finset.sum_congr rfl fun u _ => htr u] at hsum
  simp only [sum_const, card_univ, ZMod.card, smul_eq_mul] at hsum
  rw [htr u]
  refine (Nat.eq_of_mul_eq_mul_left (NeZero.pos m) ?_).symm
  rw [← hsum, ← h, mul_comm]

/-! ### Comparison with the cells of `CoreLean.BlockLattice` -/

omit [NeZero n] [NeZero m] in
/-- The centre of an arc of `s` points is a multiple of `s`. -/
theorem isMul_blockCtr (s : ℕ) (u : ZMod m) : IsMul s (blockCtr s u : ZMod n) :=
  ⟨u.val, by simp [blockCtr]⟩

/-- A point is the centre of its arc if and only if it is a multiple of `s`. -/
theorem blockCtr_blockIdx_eq_self_iff {s : ℕ} (h : s * m = n) (hs : Odd s) {v : ZMod n} :
    (blockCtr s (blockIdx s m v) : ZMod n) = v ↔ IsMul s v := by
  refine ⟨fun hv => hv ▸ isMul_blockCtr s _, fun ⟨r, hr⟩ => ?_⟩
  have hc : (blockCtr s (r : ZMod m) : ZMod n) = v := hr ▸ blockCtr_eq_intCast h rfl
  rw [← hc, blockIdx_blockCtr h hs]

omit [NeZero n] in
/-- For `s = L^j`, the centre of the arc of a point is upstream's `CoreLean.Blocks.cen1`, the
coordinate of the point of `T^{(j)}` whose cell contains it. -/
theorem blockCtr_blockIdx_eq_cen1 {L j : ℕ} (h : L ^ j * m = n) (v : ZMod n) :
    (blockCtr (L ^ j) (blockIdx (L ^ j) m v) : ZMod n) = cen1 L j v := by
  rw [blockIdx, blockCtr_eq_intCast h (t := ((v.val + (L ^ j - 1) / 2) / L ^ j : ℕ))
    (Int.cast_natCast _), cen1, half, ← Nat.cast_mul, Int.cast_natCast]

end Block

/-! ### Grids of cubes -/

/-- A grid of cubes of the torus (Core, `def:grids`) on the lattice with `n` sites per
side: cubes of odd side `side`, in units of the spacing of the lattice, `num` of them in each
direction.  The cube of index `c : (ℤ / num ℤ)⁴` has the centre `side * c` and contains the sites
within `(side - 1) / 2` of its centre. -/
structure CubeGrid (n : ℕ) where
  /-- The side of the cubes, in units of the spacing of the lattice. -/
  side : ℕ
  /-- The number of cubes in each direction. -/
  num : ℕ
  /-- The side is odd, as every side `M L^j` of the Core is. -/
  odd_side : Odd side
  /-- The cubes tile the torus. -/
  side_mul_num : side * num = n

namespace CubeGrid

variable {n : ℕ} [NeZero n] (g : CubeGrid n)

instance : NeZero g.num := ⟨fun h0 => NeZero.ne n (by rw [← g.side_mul_num, h0, mul_zero])⟩

omit [NeZero n] in
theorem side_pos : 0 < g.side := g.odd_side.pos

/-- The indices of the cubes of the grid. -/
abbrev Idx := Fin 4 → ZMod g.num

/-- The centre `side * c` of the cube of index `c`. -/
def centre (c : g.Idx) : Site n := fun μ => blockCtr g.side (c μ)

/-- The sites of the cube of index `c`: those within the `ℓ^∞`-distance `(side - 1) / 2` of its
centre.  These are the sites of the closed cube `{z | |z - side * c|_∞ ≤ side / 2}` of the Core
(`def:grids`), none of which lies on its boundary since the side is odd. -/
def sites (c : g.Idx) : Finset (Site n) := siteBox (g.centre c) ((g.side - 1) / 2)

/-- The index of the cube of the grid which contains a site. -/
def cubeOf (x : Site n) : g.Idx := fun μ => blockIdx g.side g.num (x μ)

/-- The sites of a union of cubes of the grid, given by the `Finset` of their indices. -/
def unionSites (X : Finset g.Idx) : Finset (Site n) := univ.filter fun x => g.cubeOf x ∈ X

variable {g}

/-- A site lies in a cube if and only if the cube is the cube of the site. -/
theorem mem_sites {x : Site n} {c : g.Idx} : x ∈ g.sites c ↔ g.cubeOf x = c := by
  simp only [sites, mem_siteBox, dinf_le_iff, centre,
    cd_sub_blockCtr_le_iff_eq g.side_mul_num g.odd_side, funext_iff, cubeOf]

theorem mem_sites_cubeOf (x : Site n) : x ∈ g.sites (g.cubeOf x) := mem_sites.2 rfl

/-- Every site lies in exactly one cube of the grid. -/
theorem existsUnique_mem_sites (x : Site n) : ∃! c, x ∈ g.sites c :=
  ⟨_, mem_sites_cubeOf x, fun _ hc => (mem_sites.1 hc).symm⟩

/-- The cubes of a grid are disjoint. -/
theorem pairwise_disjoint_sites : Pairwise (Function.onFun Disjoint g.sites) :=
  fun _ _ hcc' => Finset.disjoint_left.2 fun _ hx hx' =>
    hcc' ((mem_sites.1 hx).symm.trans (mem_sites.1 hx'))

/-- The cubes of a grid cover the lattice. -/
theorem biUnion_sites : univ.biUnion g.sites = univ :=
  eq_univ_of_forall fun x => mem_biUnion.2 ⟨_, mem_univ _, mem_sites_cubeOf x⟩

@[simp]
theorem cubeOf_centre (c : g.Idx) : g.cubeOf (g.centre c) = c :=
  funext fun μ => blockIdx_blockCtr g.side_mul_num g.odd_side (c μ)

theorem centre_mem_sites (c : g.Idx) : g.centre c ∈ g.sites c := mem_sites.2 (cubeOf_centre c)

/-- Distinct cubes have distinct centres. -/
theorem centre_injective : Function.Injective g.centre :=
  fun c c' h => by rw [← cubeOf_centre (g := g) c, h, cubeOf_centre]

@[simp]
theorem centre_inj {c c' : g.Idx} : g.centre c = g.centre c' ↔ c = c' :=
  centre_injective.eq_iff

/-- Translating a site by the centre of the cube `u` translates its cube by `u`. -/
theorem cubeOf_add_centre (x : Site n) (u : g.Idx) :
    g.cubeOf (x + g.centre u) = g.cubeOf x + u :=
  funext fun μ => blockIdx_add_blockCtr g.side_mul_num g.odd_side (x μ) (u μ)

/-- The centre of the cube `-u` is the negative of the centre of `u`. -/
theorem centre_neg (u : g.Idx) : g.centre (-u) = -g.centre u :=
  funext fun μ => blockCtr_neg g.side_mul_num (u μ)

variable (g) in
/-- **The centres of the cubes are additive**: the centre of the cube `c + c'` is the sum of the
centres of `c` and `c'`; for instance that of `c + e_μ` is the centre of `c` moved by the side in
the direction `μ`. -/
theorem centre_add (c c' : g.Idx) : g.centre (c + c') = g.centre c + g.centre c' :=
  funext fun μ ↦ blockCtr_add g.side_mul_num (c μ) (c' μ)

variable (g) in
/-- **The ends of a bond of a grid are at the `ℓ^∞`-distance at most the side**: the centres of
the cubes `c` and `c + e_μ`. -/
theorem dinf_centre_add_unit_le (c : g.Idx) (μ : Fin 4) :
    Blocks.dinf (g.centre c) (g.centre (c + unit _ μ)) ≤ g.side := by
  refine Blocks.dinf_le_iff.2 fun ν ↦ ?_
  rw [g.centre_add, Pi.add_apply, sub_add_cancel_left, Blocks.cd_neg]
  have ht : ((if ν = μ then 1 else 0 : ℤ) : ZMod g.num) = unit g.num μ ν := by
    by_cases h : ν = μ
    · subst h; simp [unit]
    · simp [unit, h]
  change Blocks.cd (blockCtr g.side (unit g.num μ ν) : ZMod n) ≤ g.side
  rw [blockCtr_eq_intCast g.side_mul_num ht]
  refine (Blocks.cd_intCast_le _).trans ?_
  split_ifs <;> simp

open scoped Pointwise in
/-- **The union of the cubes of a translate**: translating a union of cubes by the vector `u` of
the indices translates its sites by the centre of `u`, a vector of the lattice of the centres
(the translations of Core `def:regular-terms`(v)). -/
theorem unionSites_vadd (u : g.Idx) (X : Finset g.Idx) :
    g.unionSites (u +ᵥ X) = g.centre u +ᵥ g.unionSites X := by
  ext x
  rw [← Finset.neg_vadd_mem_iff]
  simp only [unionSites, mem_filter, mem_univ, true_and]
  rw [← Finset.neg_vadd_mem_iff, vadd_eq_add, vadd_eq_add, ← centre_neg, add_comm (g.centre _),
    cubeOf_add_centre, add_comm]

/-! ### Comparison with the cells of `CoreLean.BlockLattice` -/

omit [NeZero n] in
/-- The centre of a cube has coordinates which are multiples of the side. -/
theorem isMul_centre (c : g.Idx) (μ : Fin 4) : IsMul g.side (g.centre c μ) :=
  isMul_blockCtr _ _

/-- A site is the centre of its cube if and only if its coordinates are multiples of the side. -/
theorem centre_cubeOf_eq_self_iff {x : Site n} :
    g.centre (g.cubeOf x) = x ↔ ∀ μ, IsMul g.side (x μ) := by
  simp only [funext_iff, centre, cubeOf, blockCtr_blockIdx_eq_self_iff g.side_mul_num g.odd_side]

/-- The centres of the cubes are the sites whose coordinates are multiples of the side (Core,
`def:grids`: the centres of the cubes of `π^M_j` form the lattice `(M a_j ℤ / ℓ_𝕋 ℤ)⁴`). -/
theorem mem_range_centre_iff {x : Site n} :
    x ∈ Set.range g.centre ↔ ∀ μ, IsMul g.side (x μ) :=
  ⟨fun ⟨c, hc⟩ μ => hc ▸ isMul_centre c μ,
    fun h => ⟨_, centre_cubeOf_eq_self_iff.2 h⟩⟩

/-- For a grid of side `L^j`, the centre of the cube of a site is upstream's
`CoreLean.Blocks.cen L j`, the point of `T^{(j)}` whose cell contains the site. -/
theorem centre_cubeOf_eq_cen {L j : ℕ} (hs : g.side = L ^ j) (x : Site n) :
    g.centre (g.cubeOf x) = cen L j x :=
  funext fun μ => by
    simp only [centre, cubeOf, cen, hs]
    exact blockCtr_blockIdx_eq_cen1 (hs ▸ g.side_mul_num) _

omit [NeZero n] in
/-- For a grid of side `L^j`, the centres of the cubes are points of `T^{(j)}` (Core,
`def:lattices`(ii), `def:grids`), upstream's `CoreLean.Blocks.InLat`. -/
theorem inLat_centre {L j : ℕ} (hs : g.side = L ^ j) (c : g.Idx) : InLat L j (g.centre c) :=
  fun μ => hs ▸ isMul_centre c μ

theorem sites_eq_filter (c : g.Idx) : g.sites c = univ.filter fun x => g.cubeOf x = c := by
  ext x
  simp [mem_sites]

/-- Every cube of the grid has `side⁴` sites. -/
theorem card_sites (c : g.Idx) : (g.sites c).card = g.side ^ 4 := by
  have : g.sites c = Fintype.piFinset fun μ =>
      univ.filter fun v : ZMod n => blockIdx g.side g.num v = c μ := by
    ext x
    simp [mem_sites, Fintype.mem_piFinset, funext_iff, cubeOf]
  rw [this, Fintype.card_piFinset]
  simp [card_filter_blockIdx_eq g.side_mul_num g.odd_side]

/-! ### Unions of cubes -/

@[simp]
theorem mem_unionSites {x : Site n} {X : Finset g.Idx} : x ∈ g.unionSites X ↔ g.cubeOf x ∈ X := by
  simp [unionSites]

theorem unionSites_eq_biUnion (X : Finset g.Idx) : g.unionSites X = X.biUnion g.sites := by
  ext x
  simp [mem_sites]

@[simp]
theorem unionSites_singleton (c : g.Idx) : g.unionSites {c} = g.sites c := by
  ext x
  simp [mem_sites]

@[simp]
theorem unionSites_empty : g.unionSites ∅ = ∅ := by
  ext x
  simp

@[simp]
theorem unionSites_univ : g.unionSites univ = univ := by
  ext x
  simp

theorem unionSites_union (X Y : Finset g.Idx) :
    g.unionSites (X ∪ Y) = g.unionSites X ∪ g.unionSites Y := by
  ext x
  simp

theorem unionSites_inter (X Y : Finset g.Idx) :
    g.unionSites (X ∩ Y) = g.unionSites X ∩ g.unionSites Y := by
  ext x
  simp

theorem unionSites_sdiff (X Y : Finset g.Idx) :
    g.unionSites (X \ Y) = g.unionSites X \ g.unionSites Y := by
  ext x
  simp

/-- The complement of a union of cubes is the union of the other cubes (the `X^c` of the Core,
`def:localisation`(ii)). -/
theorem unionSites_compl (X : Finset g.Idx) : g.unionSites Xᶜ = (g.unionSites X)ᶜ := by
  ext x
  simp

theorem unionSites_mono {X Y : Finset g.Idx} (h : X ⊆ Y) : g.unionSites X ⊆ g.unionSites Y :=
  fun _ hx => mem_unionSites.2 (h (mem_unionSites.1 hx))

@[simp]
theorem unionSites_subset_unionSites {X Y : Finset g.Idx} :
    g.unionSites X ⊆ g.unionSites Y ↔ X ⊆ Y := by
  refine ⟨fun h c hc => ?_, unionSites_mono⟩
  simpa using h (mem_unionSites.2 (by simpa using hc) : g.centre c ∈ g.unionSites X)

theorem unionSites_injective : Function.Injective g.unionSites := fun _ _ h =>
  Subset.antisymm (unionSites_subset_unionSites.1 h.le) (unionSites_subset_unionSites.1 h.ge)

@[simp]
theorem unionSites_inj {X Y : Finset g.Idx} : g.unionSites X = g.unionSites Y ↔ X = Y :=
  unionSites_injective.eq_iff

/-- A union of `#X` cubes has `#X side⁴` sites. -/
theorem card_unionSites (X : Finset g.Idx) : (g.unionSites X).card = X.card * g.side ^ 4 := by
  rw [unionSites_eq_biUnion, card_biUnion fun c _ c' _ h => pairwise_disjoint_sites h]
  simp [card_sites]

/-! ### The nesting of a grid in a coarser one -/

section Nesting

variable (g G : CubeGrid n)

/-- The index of the cube of the coarser grid `G` which contains the cube `c` of `g` (when the
side of `G` is a multiple of that of `g`, `CoreLean.WilsonLoop.CubeGrid.parent_cubeOf`). -/
def parent (c : g.Idx) : G.Idx := fun μ => blockIdx (G.side / g.side) G.num (c μ)

/-- The cubes of `g` which lie in the cube `Q` of the coarser grid `G`. -/
def children (Q : G.Idx) : Finset g.Idx := univ.filter fun c => parent g G c = Q

/-- A union `X` of cubes of the coarser grid `G` as a union of cubes of `g`: the cubes of `g` in
the cubes of `X`. -/
def refine (X : Finset G.Idx) : Finset g.Idx := univ.filter fun c => parent g G c ∈ X

/-- The smallest union of cubes of the coarser grid `G` which contains a union `Y` of cubes of
`g`: the cubes of `G` which contain a cube of `Y`. -/
def cover (Y : Finset g.Idx) : Finset G.Idx := Y.image (parent g G)

variable {g G}

omit [NeZero n] in
theorem odd_div_side (h : g.side ∣ G.side) : Odd (G.side / g.side) := by
  obtain ⟨t, ht⟩ := h
  rw [ht, Nat.mul_div_cancel_left _ g.side_pos]
  have hst : Odd (g.side * t) := ht ▸ G.odd_side
  exact Nat.Odd.of_mul_right hst

omit [NeZero n] in
theorem side_mul_div_side (h : g.side ∣ G.side) : g.side * (G.side / g.side) = G.side :=
  Nat.mul_div_cancel' h

omit [NeZero n] in
theorem div_side_mul_num (h : g.side ∣ G.side) : G.side / g.side * G.num = g.num := by
  refine Nat.eq_of_mul_eq_mul_left g.side_pos ?_
  rw [← mul_assoc, side_mul_div_side h, G.side_mul_num, g.side_mul_num]

/-- The cube of the coarser grid which contains the cube of `g` of a site is the cube of the
coarser grid of the site: every cube of `g` lies in exactly one cube of `G` (Core, the remark
after `def:grids`). -/
theorem parent_cubeOf (h : g.side ∣ G.side) (x : Site n) :
    parent g G (g.cubeOf x) = G.cubeOf x := by
  funext μ
  simp only [parent, cubeOf]
  rw [blockIdx_blockIdx g.side_mul_num (div_side_mul_num h) g.odd_side (odd_div_side h),
    side_mul_div_side h]

/-- The cube of the coarser grid which contains the centre of a cube of `g` is its parent. -/
theorem cubeOf_centre_eq_parent (h : g.side ∣ G.side) (c : g.Idx) :
    G.cubeOf (g.centre c) = parent g G c := by
  rw [← parent_cubeOf h, cubeOf_centre]

/-- The centre of a cube of `g` lies in the cube of the coarser grid which is its parent. -/
theorem centre_mem_sites_parent (h : g.side ∣ G.side) (c : g.Idx) :
    g.centre c ∈ G.sites (parent g G c) :=
  mem_sites.2 (cubeOf_centre_eq_parent h c)

@[simp]
theorem mem_children {Q : G.Idx} {c : g.Idx} : c ∈ children g G Q ↔ parent g G c = Q := by
  simp [children]

@[simp]
theorem mem_refine {X : Finset G.Idx} {c : g.Idx} : c ∈ refine g G X ↔ parent g G c ∈ X := by
  simp [refine]

omit [NeZero n] in
@[simp]
theorem mem_cover {Y : Finset g.Idx} {Q : G.Idx} :
    Q ∈ cover g G Y ↔ ∃ c ∈ Y, parent g G c = Q := by
  simp [cover]

theorem refine_singleton (Q : G.Idx) : refine g G {Q} = children g G Q := by
  ext c
  simp

/-- A union of cubes of the coarser grid has the same sites as its refinement. -/
@[simp]
theorem unionSites_refine (h : g.side ∣ G.side) (X : Finset G.Idx) :
    g.unionSites (refine g G X) = G.unionSites X := by
  ext x
  simp [parent_cubeOf h]

/-- A cube of the coarser grid is the union of the cubes of `g` in it. -/
theorem sites_eq_unionSites_children (h : g.side ∣ G.side) (Q : G.Idx) :
    G.sites Q = g.unionSites (children g G Q) := by
  rw [← refine_singleton, unionSites_refine h, unionSites_singleton]

/-- A cube of the grid of side `t s` is the union of `t⁴` cubes of the grid of side `s` (Core,
the remark after `def:grids`). -/
theorem card_children (h : g.side ∣ G.side) (Q : G.Idx) :
    (children g G Q).card = (G.side / g.side) ^ 4 := by
  have : children g G Q = Fintype.piFinset fun μ =>
      univ.filter fun v : ZMod g.num => blockIdx (G.side / g.side) G.num v = Q μ := by
    ext c
    simp [Fintype.mem_piFinset, funext_iff, parent]
  rw [this, Fintype.card_piFinset]
  simp [card_filter_blockIdx_eq (div_side_mul_num h) (odd_div_side h)]

/-- **A union of `k` cubes of side `t s` is the union of `t⁴ k` cubes of side `s`** (Core, the
remark after `def:grids`). -/
theorem card_refine (h : g.side ∣ G.side) (X : Finset G.Idx) :
    #(refine g G X) = #X * (G.side / g.side) ^ 4 := by
  rw [card_eq_sum_card_fiberwise fun c hc ↦ mem_refine.1 hc, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun Q hQ ↦ ?_
  rw [← card_children h Q]
  congr 1
  ext c
  simp only [mem_filter, mem_refine, mem_children]
  exact ⟨And.right, fun hc ↦ ⟨hc ▸ hQ, hc⟩⟩

theorem refine_mono {X X' : Finset G.Idx} (hX : X ⊆ X') : refine g G X ⊆ refine g G X' :=
  fun _ hc => mem_refine.2 (hX (mem_refine.1 hc))

omit [NeZero n] in
theorem cover_mono {Y Y' : Finset g.Idx} (hY : Y ⊆ Y') : cover g G Y ⊆ cover g G Y' :=
  image_subset_image hY

omit [NeZero n] in
/-- The cover of a union is the union of the covers. -/
theorem cover_union (Y Y' : Finset g.Idx) : cover g G (Y ∪ Y') = cover g G Y ∪ cover g G Y' :=
  image_union _ _

theorem refine_compl (X : Finset G.Idx) : refine g G Xᶜ = (refine g G X)ᶜ := by
  ext c
  simp

theorem refine_union (X X' : Finset G.Idx) :
    refine g G (X ∪ X') = refine g G X ∪ refine g G X' := by
  ext c
  simp

theorem refine_inter (X X' : Finset G.Idx) :
    refine g G (X ∩ X') = refine g G X ∩ refine g G X' := by
  ext c
  simp

/-- `cover` and `refine` form a Galois connection. -/
theorem cover_subset_iff {Y : Finset g.Idx} {X : Finset G.Idx} :
    cover g G Y ⊆ X ↔ Y ⊆ refine g G X := by
  simp [cover, subset_iff]

theorem subset_refine_cover (Y : Finset g.Idx) : Y ⊆ refine g G (cover g G Y) :=
  cover_subset_iff.1 Subset.rfl

theorem unionSites_subset_cover (h : g.side ∣ G.side) (Y : Finset g.Idx) :
    g.unionSites Y ⊆ G.unionSites (cover g G Y) := by
  rw [← unionSites_refine h]
  exact unionSites_mono (subset_refine_cover Y)

/-- `cover Y` is the smallest union of cubes of the coarser grid which contains `Y`. -/
theorem cover_subset_iff_unionSites (h : g.side ∣ G.side) {Y : Finset g.Idx}
    {X : Finset G.Idx} : cover g G Y ⊆ X ↔ g.unionSites Y ⊆ G.unionSites X := by
  rw [cover_subset_iff, ← unionSites_refine h, unionSites_subset_unionSites]

end Nesting

/-! ### The points of a lattice in a set -/

/-- The points of the lattice of the cells of the grid `c` in the set `S` of fine sites: the
indices of the cells whose centres lie in `S` (`T^{(j)} ∩ S` for the grid `π^1_j` of the cells of
`T^{(j)}`). -/
def pointsIn (c : CubeGrid n) (S : Finset (Site n)) : Finset c.Idx :=
  univ.filter fun z ↦ c.centre z ∈ S

@[simp]
theorem mem_pointsIn {c : CubeGrid n} {S : Finset (Site n)} {z : c.Idx} :
    z ∈ c.pointsIn S ↔ c.centre z ∈ S := by
  simp [pointsIn]

/-- The points of a lattice in a set increase with the set. -/
theorem pointsIn_mono {c : CubeGrid n} {S S' : Finset (Site n)} (h : S ⊆ S') :
    c.pointsIn S ⊆ c.pointsIn S' :=
  fun _ hz ↦ mem_pointsIn.2 (h (mem_pointsIn.1 hz))

/-- The points of the lattice of the cells of `c` in a union `X` of cubes of a coarser grid `G` are
the cubes of `c` in `X`. -/
theorem pointsIn_unionSites {c G : CubeGrid n} (h : c.side ∣ G.side) (X : Finset G.Idx) :
    c.pointsIn (G.unionSites X) = refine c G X := by
  ext z
  rw [mem_pointsIn, mem_unionSites, mem_refine, cubeOf_centre_eq_parent h]

/-- **A union of `k` cubes of side `t s` contains `t⁴ k` points of the lattice of side `s`**: a cube
of `π^M_j` contains `M⁴` points of `T^{(j)}`. -/
theorem card_pointsIn_unionSites {c G : CubeGrid n} (h : c.side ∣ G.side) (X : Finset G.Idx) :
    #(c.pointsIn (G.unionSites X)) = #X * (G.side / c.side) ^ 4 := by
  rw [pointsIn_unionSites h, card_refine h]

/-! ### Functions constant on the cubes -/

section BlockConst

variable (g) {K : Type*}

/-- **The function constant on the cubes of the grid** with the value `u(c)` on the cube `c`:
`u ∘ cubeOf`, for values in any type.  For the grid of the cells of `T^{(j)}` and a gauge
transformation `u` of `T^{(j)}` it is the block-constant lift `ũ` of `u` to `T^{(0)}`, which
equals `u(y)` on the block `B^j(y)` (Core, the proof of `thm:step-identity`, the gauge fixing, and
`lem:stage-invariance`), by which the straight extension is covariant
(`CoreLean.WilsonLoop.gridExt_gauge`).  Upstream's `CoreLean.RetainedSmallField.blockConst` is
the same notion for the determining blocks of a sequence of domains. -/
def blockConst (u : g.Idx → K) : Site n → K := fun x ↦ u (g.cubeOf x)

omit [NeZero n] in
@[simp]
theorem blockConst_apply (u : g.Idx → K) (x : Site n) : g.blockConst u x = u (g.cubeOf x) :=
  rfl

/-- At the centre of a cube the function constant on the cubes takes the value of the cube. -/
@[simp]
theorem blockConst_centre (u : g.Idx → K) (c : g.Idx) : g.blockConst u (g.centre c) = u c := by
  rw [blockConst_apply, cubeOf_centre]

omit [NeZero n] in
@[simp]
theorem blockConst_one [One K] : g.blockConst (1 : g.Idx → K) = 1 :=
  rfl

omit [NeZero n] in
theorem blockConst_mul [Mul K] (u v : g.Idx → K) :
    g.blockConst (u * v) = g.blockConst u * g.blockConst v :=
  rfl

omit [NeZero n] in
theorem blockConst_inv [Inv K] (u : g.Idx → K) : g.blockConst u⁻¹ = (g.blockConst u)⁻¹ :=
  rfl

/-- A function constant on the cubes determines its values on the cubes. -/
theorem blockConst_injective : Function.Injective (g.blockConst (K := K)) :=
  fun u v h ↦ funext fun c ↦ by rw [← g.blockConst_centre u c, h, blockConst_centre]

/-- **On nested grids**, a function constant on the cubes of the coarser grid `G` is constant on
the cubes of `g`, with the value of the cube of `G` which contains them (`parent_cubeOf`). -/
theorem blockConst_comp_parent {G : CubeGrid n} (h : g.side ∣ G.side) (u : G.Idx → K) :
    g.blockConst (u ∘ parent g G) = G.blockConst u :=
  funext fun x ↦ by rw [blockConst_apply, Function.comp_apply, parent_cubeOf h, blockConst_apply]

/-- **On nested grids**, a function constant on the cubes of the coarser grid `G` takes at the
centre of a cube of `g` the value of its parent (`cubeOf_centre_eq_parent`). -/
@[simp]
theorem blockConst_centre_of_dvd {G : CubeGrid n} (h : g.side ∣ G.side) (u : G.Idx → K)
    (c : g.Idx) : G.blockConst u (g.centre c) = u (parent g G c) := by
  rw [← g.blockConst_comp_parent h, blockConst_centre, Function.comp_apply]

end BlockConst

end CubeGrid

/-! ### The cells of a fine site and its neighbour -/

section Cells

variable {n m : ℕ} [NeZero n] [NeZero m]

omit [NeZero m] in
/-- The arc of `v + 1` is the arc of `v` or the next one. -/
theorem blockIdx_add_one {s : ℕ} (h : s * m = n) (hs : Odd s) (v : ZMod n) :
    blockIdx s m (v + 1) = blockIdx s m v ∨ blockIdx s m (v + 1) = blockIdx s m v + 1 := by
  set a := v.val with ha
  set k := (s - 1) / 2 with hk
  have hs0 : 0 < s := hs.pos
  have hks : k < s := by omega
  have hv : v + 1 = ((a + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, ha, ZMod.natCast_zmod_val, Nat.cast_one]
  have hlt : a < n := ZMod.val_lt v
  have key : blockIdx s m (v + 1) =
      (((a + k) / s + if s ∣ a + k + 1 then 1 else 0 : ℕ) : ZMod m) := by
    rw [← Nat.succ_div, blockIdx, hv, ZMod.val_natCast]
    rcases Nat.lt_or_ge (a + 1) n with h1 | h1
    · rw [Nat.mod_eq_of_lt h1, show a + 1 + (s - 1) / 2 = a + k + 1 by omega]
    · have e : a + 1 = n := by omega
      rw [e, Nat.mod_self, zero_add, Nat.div_eq_of_lt hks, show a + k + 1 = s * m + k by omega,
        Nat.mul_add_div hs0, Nat.div_eq_of_lt hks, add_zero, ZMod.natCast_self, Nat.cast_zero]
  rw [key, blockIdx]
  split_ifs
  · exact Or.inr (by push_cast; rfl)
  · exact Or.inl (by rw [add_zero])

variable (g : CubeGrid n)

/-- The cube of the neighbour `x + e_μ` of a site is the cube of the site or the next one in the
direction `μ`. -/
theorem CubeGrid.cubeOf_add_unit (x : Site n) (μ : Fin 4) :
    g.cubeOf (x + unit n μ) = g.cubeOf x ∨ g.cubeOf (x + unit n μ) = g.cubeOf x + unit g.num μ := by
  have hσ : ∀ σ, σ ≠ μ → g.cubeOf (x + unit n μ) σ = g.cubeOf x σ := fun σ hσ ↦ by
    simp [CubeGrid.cubeOf, unit, Pi.single_eq_of_ne hσ]
  have hμ : (x + unit n μ) μ = x μ + 1 := by simp [unit]
  rcases blockIdx_add_one g.side_mul_num g.odd_side (x μ) with h | h
  · refine Or.inl (funext fun σ ↦ ?_)
    by_cases hσμ : σ = μ
    · subst hσμ
      simp only [CubeGrid.cubeOf, hμ, h]
    · exact hσ σ hσμ
  · refine Or.inr (funext fun σ ↦ ?_)
    by_cases hσμ : σ = μ
    · subst hσμ
      simp only [CubeGrid.cubeOf, h, Pi.add_apply, unit, Pi.single_eq_same]
    · rw [hσ σ hσμ]
      simp [unit, Pi.single_eq_of_ne hσμ]

end Cells

/-! ### Sites along an equality of sizes -/

/-- The transport of a site along an equality of sizes commutes with the steps. -/
theorem natCast_val_add_unit {n n' : ℕ} [NeZero n] (h : n = n') (x : Site n) (μ : Fin 4) :
    (fun σ ↦ (((x + unit n μ) σ).val : ZMod n')) = (fun σ ↦ ((x σ).val : ZMod n')) + unit n' μ := by
  subst h
  simp only [ZMod.natCast_zmod_val]

end WilsonLoop

end CoreLean
