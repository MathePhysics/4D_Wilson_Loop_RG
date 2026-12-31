module

public import CoreLean.WilsonLoop.Core.CubeBoxCard
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes

/-!
# The localised blocking artefact: the exact splitting and the summation

Let `U` be a configuration on a fine lattice and `V` one on the lattice of the blocks of `L⁴` sites
(the application has `V = M(U)`, the average).  The *blocking artefact* with a weight `ζ` is the
difference `A(ζ, V) - A(ζ, U)` of the two actions, each plaquette weighted at its first corner
(Supplement, `eq:localised-artefact`).  To the coarse plaquette `p_{μν}(y)` one assigns the `L⁴`
fine plaquettes `p_{μν}(x)` with `x` in the block of `y`; this is a partition of the fine
plaquettes, and the artefact splits into the weighted sum of the *brackets*
`a(V(∂p')) - ∑_{p ↦ p'} a(U(∂p))` and the error of replacing the weight at `x` by the weight at `y`.

This file proves the splitting for independent `U`, `V` and arbitrary weights, bounds the error for
a weight which is localised in a cube and Lipschitz, and sums a bound of the brackets, which is a
hypothesis here: its derivation from the Hölder continuity of the curvature
(Supplement, `lem:average-curvature`, the proof of `prop:two-minima`) is not in this file.

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.blockBracket g V U μ ν y`: the bracket of the plaquette
  `p_{μν}(y)`.
* `CoreLean.WilsonLoop.IsLocalisedWeight a r Λ w`: a weight on the lattice of spacing `a`, bounded
  by one, with the Lipschitz constant `Λ`, supported in a cube of side `2 r`.

## Main statements

* `CoreLean.WilsonLoop.CubeGrid.weightedAction_sub_eq_block_sum_add`: the exact splitting.
* `CoreLean.WilsonLoop.CubeGrid.norm_weightedAction_blockConst_sub_le`: the error for weights
  which vanish outside the blocks of a finite set.
* `CoreLean.WilsonLoop.IsLocalisedWeight.card_meeting_le`: the number of blocks which the
  support of a localised weight meets.
* `CoreLean.WilsonLoop.IsLocalisedWeight.norm_weightedAction_centre_sub_le_step`: the error at
  the scale of a step.
* `CoreLean.WilsonLoop.IsLocalisedWeight.norm_artefact_le_of_blockBracket_le`: the summation of a
  bound of the brackets.

## Implementation notes

The coarse lattice is the lattice `Site g.num` of the indices of the blocks of a `CubeGrid`; for
the grid of side `L` on `Site (L * m)` it is `Site m`.  Lengths are physical: the fine lattice has
the spacing `a`, the coarse one `a₀ = g.side * a`, and the scale of the step is `aₙ`.  The centre of
the support is a point of the covering space `ℝ⁴`, not a site: the centre of a cube of the step has
coordinates which are odd multiples of `a₀ / 2` (Core, `def:step-cubes`).

The function `ζ_□` of a cube of a step is a localised weight at the scale of the step
(`Core/LocalisedArtefactStepCube.lean`), with a constant `c` in the place of the source's `20`.
The blocks which meet a set of sites are `CubeGrid.meeting`, and a weight of the coarse lattice is
read on the fine one as `CubeGrid.blockConst`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `eq:localised-artefact`, `lem:localised-artefact`, the
  proof of `prop:two-minima` ("The blocking artefact").
* Core (`BALABAN_CORE.tex`), `lem:action`(i), `def:step-cubes`, `eq:cube-partition`.
-/

@[expose] public section

open Finset Matrix

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Sums over the positive plaquettes -/

/-- A sum over the positive plaquettes whose terms vanish unless the first corner lies in `S`, and
are at most `C` there, is at most `6 #S C`: there are six positive orientations. -/
theorem norm_sum_positive_plaquettes_le {ι : Type*} [Fintype ι] (S : Finset ι)
    {F : ι → Fin 4 → Fin 4 → ℂ} {C : ℝ} (h0 : ∀ x ∉ S, ∀ μ ν, μ < ν → F x μ ν = 0)
    (hC : ∀ x ∈ S, ∀ μ ν, μ < ν → ‖F x μ ν‖ ≤ C) :
    ‖∑ x, ∑ μ, ∑ ν, if μ < ν then F x μ ν else 0‖ ≤ 6 * #S * C := by
  have hsupp : ∑ x, ∑ μ, ∑ ν, (if μ < ν then F x μ ν else 0) =
      ∑ x ∈ S, ∑ μ, ∑ ν, if μ < ν then F x μ ν else 0 := by
    refine (sum_subset (subset_univ S) fun x _ hx ↦ ?_).symm
    exact sum_eq_zero fun μ _ ↦ sum_eq_zero fun ν _ ↦ ite_eq_right_iff.2 (h0 x hx μ ν)
  have hsite : ∀ x ∈ S, ‖∑ μ, ∑ ν, if μ < ν then F x μ ν else 0‖ ≤ 6 * C := fun x hx ↦ by
    calc _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then C else 0 := by
          refine (norm_sum_le _ _).trans <| sum_le_sum fun μ _ ↦ (norm_sum_le _ _).trans <|
            sum_le_sum fun ν _ ↦ ?_
          split_ifs with h
          · exact hC x hx μ ν h
          · exact norm_zero.le
      _ = 6 * C := by simp [Fin.sum_univ_four]; ring
  rw [hsupp]
  refine (norm_sum_le_of_le S hsite).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  ring

namespace CubeGrid

variable (g : CubeGrid n)

/-! ### The splitting -/

/-- **The bracket of the coarse plaquette `p' = p_{μν}(y)`** (Supplement, the proofs of
`prop:two-minima` and `lem:localised-artefact`): `a(V(∂p')) - ∑_{p ↦ p'} a(U(∂p))`, the sum over the
fine plaquettes `p_{μν}(x)` parallel to `p'` whose first corners lie in the block of `y`. -/
def blockBracket (V : Config N g.num) (U : Config N n) (μ ν : Fin 4) (y : Site g.num) : ℂ :=
  actionTerm V μ ν y - ∑ x ∈ g.sites y, actionTerm U μ ν x

/-- The bracket of trivial configurations vanishes. -/
@[simp]
theorem blockBracket_one [NeZero N] (μ ν : Fin 4) (y : Site g.num) :
    g.blockBracket (1 : Config N g.num) 1 μ ν y = 0 := by
  simp [blockBracket]

/-- A sum over the fine sites is the sum over the blocks of the sums over their sites. -/
theorem sum_sites_eq_sum {E : Type*} [AddCommMonoid E] (f : Site n → E) :
    ∑ y : Site g.num, ∑ x ∈ g.sites y, f x = ∑ x, f x := by
  simp only [sites_eq_filter]
  exact sum_fiberwise univ g.cubeOf f

/-- The action with a weight which is constant on the blocks, summed over the blocks. -/
theorem weightedAction_blockConst (W : Site g.num → ℝ) (U : Config N n) :
    weightedAction (g.blockConst W) U =
      ∑ y : Site g.num, ∑ μ : Fin 4, ∑ ν : Fin 4,
        if μ < ν then (W y : ℂ) * ∑ x ∈ g.sites y, actionTerm U μ ν x else 0 := by
  rw [weightedAction_eq_plaquetteAction, plaquetteAction, ← g.sum_sites_eq_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun ν _ ↦ ?_
  split_ifs
  · rw [mul_sum]
    exact sum_congr rfl fun x hx ↦ by rw [blockConst_apply, mem_sites.1 hx]
  · exact sum_const_zero

/-- **The exact splitting of the localised artefact** (Supplement, the proof of
`lem:localised-artefact`): for configurations `V` of the coarse and `U` of the fine lattice and
weights `W`, `w` of their sites,
`A(W, V) - A(w, U) = ∑_{p'} W(x_{p'}) (a(V(∂p')) - ∑_{p ↦ p'} a(U(∂p)))
  + ∑_{p'} ∑_{p ↦ p'} (W(x_{p'}) - w(x_p)) a(U(∂p))`,
the second sum being the action of `U` with the weight `W ∘ cubeOf - w`, where `W ∘ cubeOf` is
`g.blockConst W`. -/
theorem weightedAction_sub_eq_block_sum_add (W : Site g.num → ℝ) (w : Site n → ℝ)
    (V : Config N g.num) (U : Config N n) :
    weightedAction W V - weightedAction w U =
      (∑ y : Site g.num, ∑ μ : Fin 4, ∑ ν : Fin 4,
        if μ < ν then (W y : ℂ) * g.blockBracket V U μ ν y else 0) +
      weightedAction (g.blockConst W - w) U := by
  have hbr : (∑ y : Site g.num, ∑ μ : Fin 4, ∑ ν : Fin 4,
      if μ < ν then (W y : ℂ) * g.blockBracket V U μ ν y else 0) =
      weightedAction W V - weightedAction (g.blockConst W) U := by
    rw [weightedAction_blockConst, weightedAction_eq_plaquetteAction, plaquetteAction]
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun y _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    split_ifs
    · rw [blockBracket, mul_sub]
    · rw [sub_zero]
  rw [weightedAction_sub, hbr]
  ring

/-! ### The error of the weight -/

variable {g}

/-- **The error of the weight** (Supplement, the second sum in the proof of
`lem:localised-artefact`): let the weights `W` and `w` vanish at the coarse sites outside `D` and on
their blocks, and differ by at most `d` on each block.  If the fine plaquettes at whose first
corners they differ are unitary with `|U(∂p) - 1| ≤ b`, the error is at most `3 #D L⁴ d b²`: six
orientations at each of the `#D L⁴` sites, and `a(U(∂p)) = ½ |U(∂p) - 1|²`.  All the plaquettes with
a first corner in a block of `D` are counted, also those which leave the block. -/
theorem norm_weightedAction_blockConst_sub_le [NeZero N] {W : Site g.num → ℝ} {w : Site n → ℝ}
    {U : Config N n} (D : Finset (Site g.num)) {d b : ℝ} (hW : ∀ y ∉ D, W y = 0)
    (hw : ∀ x, g.cubeOf x ∉ D → w x = 0) (hd : ∀ x, |g.blockConst W x - w x| ≤ d)
    (hU : ∀ x, g.blockConst W x ≠ w x → ∀ μ ν, μ < ν →
      ((plaq U μ ν x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ ∧
        hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ b) :
    ‖weightedAction (g.blockConst W - w) U‖ ≤ 3 * #D * (g.side : ℝ) ^ 4 * d * b ^ 2 := by
  have hd0 : 0 ≤ d := (abs_nonneg _).trans (hd 0)
  have hterm : ∀ x, ∀ μ ν, μ < ν →
      ‖(((g.blockConst W - w) x : ℝ) : ℂ) * actionTerm U μ ν x‖ ≤ d * (1 / 2 * b ^ 2) := by
    intro x μ ν hμν
    by_cases hx : g.blockConst W x = w x
    · rw [Pi.sub_apply, hx, sub_self, Complex.ofReal_zero, zero_mul, norm_zero]
      positivity
    obtain ⟨hu, hb⟩ := hU x hx μ ν hμν
    rw [actionTerm_eq_half_mul_hs_sq hu, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    have hs0 : 0 ≤ hs (((plaq U μ ν x : GLN) : Mat) - 1) := Real.sqrt_nonneg _
    gcongr
    exact hd x
  refine (norm_sum_positive_plaquettes_le (g.unionSites D) (fun x hx μ ν _ ↦ ?_)
    fun x _ ↦ hterm x).trans_eq ?_
  · rw [mem_unionSites] at hx
    simp [hW _ hx, hw x hx]
  · rw [card_unionSites]
    push_cast
    ring

end CubeGrid

/-! ### Localised weights -/

/-- **A localised weight** on the lattice of spacing `a`: the properties of the functions `ζ_□` of
the cubes of a step (Core, `def:step-cubes`) and of the weights of the Supplement,
`lem:artefact-increment`, which the bounds of the artefact use.  The weight is at most one in
modulus, has the Lipschitz constant `Λ` for the `ℓ^∞`-distance, and vanishes outside a cube of side
`2 r` of the torus: there is a centre `z ∈ ℝ⁴`, not necessarily a site, such that every site where
the weight does not vanish has a representative within `r` of `z` in each coordinate. -/
structure IsLocalisedWeight (a r Λ : ℝ) (w : Site n → ℝ) : Prop where
  /-- The weight is at most one in modulus. -/
  abs_le_one : ∀ x, |w x| ≤ 1
  /-- The weight has the Lipschitz constant `Λ` in physical units. -/
  abs_sub_le : ∀ x x', |w x - w x'| ≤ Λ * (a * dinf x x')
  /-- The support lies in a cube of side `2 r`. -/
  exists_centre : ∃ z : Fin 4 → ℝ, ∀ x, w x ≠ 0 → ∀ μ, ∃ k : ℤ, (k : ZMod n) = x μ ∧
    |a * k - z μ| ≤ r

namespace CubeGrid

variable (g : CubeGrid n)

/-- **The block of a representative**: a representative `k` of a coordinate of a site lies within
half a side of `side * j`, for a representative `j` of the coordinate of its block. -/
theorem exists_intCast_eq_cubeOf (x : Site n) (μ : Fin 4) {k : ℤ} (hk : (k : ZMod n) = x μ) :
    ∃ j : ℤ, (j : ZMod g.num) = g.cubeOf x μ ∧ 2 * |k - g.side * j| ≤ g.side := by
  have he : (x μ - g.centre (g.cubeOf x) μ).valMinAbs.natAbs ≤ (g.side - 1) / 2 :=
    dinf_le_iff.1 (g.dinf_centre_cubeOf_le x) μ
  obtain ⟨e, hedef⟩ : ∃ e, e = (x μ - g.centre (g.cubeOf x) μ).valMinAbs := ⟨_, rfl⟩
  rw [← hedef] at he
  have hcast : ((k - e : ℤ) : ZMod n) = ((g.side * (g.cubeOf x μ).val : ℤ) : ZMod n) := by
    rw [Int.cast_sub, hk, hedef, ZMod.coe_valMinAbs, sub_sub_cancel, centre, blockCtr]
    push_cast
    rfl
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hcast.symm
  refine ⟨(g.cubeOf x μ).val + g.num * t, by simp, ?_⟩
  have hn : (n : ℤ) = g.side * g.num := by exact_mod_cast g.side_mul_num.symm
  have hke : k - g.side * ((g.cubeOf x μ).val + g.num * t) = e := by
    rw [hn] at ht
    linear_combination ht
  have := g.side_pos
  rw [hke, Int.abs_eq_natAbs]
  omega

end CubeGrid

namespace IsLocalisedWeight

variable {g : CubeGrid n} {a r Λ : ℝ} {w : Site n → ℝ}

omit [NeZero n] in
variable (g) in
/-- The spacing `a₀ = side * a` of the blocks is positive. -/
private theorem side_mul_pos (ha : 0 < a) : 0 < g.side * a :=
  mul_pos (Nat.cast_pos.2 g.side_pos) ha

/-- **The blocks which meet the support of a localised weight lie in a box** of at most
`2 r / a₀ + 2` blocks per side, `a₀ = side * a` the spacing of the blocks: the support enlarged by
half a block has the side `2 r + a₀`.  The box may wrap around the torus. -/
theorem exists_meeting_subset_box (hw : IsLocalisedWeight a r Λ w) (ha : 0 < a) :
    ∃ x₀ : Site g.num, g.meeting (univ.filter (w · ≠ 0)) ⊆
      Cubes.box x₀ fun _ ↦ ⌊2 * r / (g.side * a) + 1⌋₊ + 1 := by
  obtain ⟨z, hz⟩ := hw.exists_centre
  obtain ⟨a₀, ha₀def⟩ : ∃ a₀, a₀ = g.side * a := ⟨_, rfl⟩
  have ha₀ : 0 < a₀ := ha₀def ▸ side_mul_pos g ha
  rw [← ha₀def]
  refine ⟨fun μ ↦ (⌈(z μ - r) / a₀ - 1 / 2⌉ : ℤ), fun y hy ↦ Cubes.mem_box.2 fun μ ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hy
  obtain ⟨k, hk, hkz⟩ := hz x (by simpa using hx) μ
  obtain ⟨j, hj, hkj⟩ := g.exists_intCast_eq_cubeOf x μ hk
  have hkj' : |a * k - a₀ * j| ≤ a₀ / 2 := by
    have h : (2 * |k - g.side * j| : ℝ) ≤ g.side := by exact_mod_cast hkj
    push_cast at h
    rw [ha₀def, show a * k - g.side * a * j = a * (k - g.side * j) by ring, abs_mul,
      abs_of_pos ha]
    linarith [mul_le_mul_of_nonneg_left h ha.le]
  obtain ⟨h₁, h₂⟩ := abs_le.1 hkz
  obtain ⟨h₃, h₄⟩ := abs_le.1 hkj'
  -- the representative of the block lies within `r + a₀ / 2` of the centre
  have hlow : (z μ - r) / a₀ - 1 / 2 ≤ j := by
    rw [sub_le_iff_le_add, div_le_iff₀ ha₀]
    linarith
  have hupp : (j : ℝ) ≤ (z μ - r) / a₀ - 1 / 2 + (2 * r / a₀ + 1) := by
    rw [show (z μ - r) / a₀ - 1 / 2 + (2 * r / a₀ + 1) = (z μ + r + a₀ / 2) / a₀ by
      field_simp; ring, le_div_iff₀ ha₀]
    linarith
  have h0 : ⌈(z μ - r) / a₀ - 1 / 2⌉ ≤ j := Int.ceil_le.2 hlow
  obtain ⟨m, hm⟩ := Int.le.dest h0
  have hmle : m ≤ ⌊2 * r / a₀ + 1⌋₊ := Nat.le_floor <| by
    have hm' : ((⌈(z μ - r) / a₀ - 1 / 2⌉ : ℤ) : ℝ) + m = j := by exact_mod_cast hm
    linarith [Int.le_ceil ((z μ - r) / a₀ - 1 / 2)]
  refine Cubes.mem_arc_iff_exists_int.2
    ⟨m, by positivity, by exact_mod_cast Nat.lt_succ_of_le hmle, ?_⟩
  rw [← hj, ← hm]
  push_cast
  rfl

/-- **The number of blocks which meet the support of a localised weight** is at most
`(2 r / a₀ + 2)⁴`, `a₀ = side * a` the spacing of the blocks. -/
theorem card_meeting_le (hw : IsLocalisedWeight a r Λ w) (ha : 0 < a) (hr : 0 ≤ r) :
    (#(g.meeting (univ.filter (w · ≠ 0))) : ℝ) ≤ (2 * r / (g.side * a) + 2) ^ 4 := by
  obtain ⟨x₀, hx₀⟩ := hw.exists_meeting_subset_box (g := g) ha
  have hcard := (card_le_card hx₀).trans (Cubes.card_box_le x₀ _)
  rw [prod_const, card_univ, Fintype.card_fin] at hcard
  refine (Nat.cast_le.2 hcard).trans ?_
  push_cast
  refine pow_le_pow_left₀ (by positivity) ?_ 4
  linarith [Nat.floor_le (show 0 ≤ 2 * r / (g.side * a) + 1 by positivity)]

/-- A localised weight vanishes at the centres of the blocks which do not meet its support. -/
theorem apply_centre_eq_zero {y : Site g.num}
    (hy : y ∉ g.meeting (univ.filter (w · ≠ 0))) : w (g.centre y) = 0 := by
  by_contra h
  exact hy <| CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2
    ⟨g.centre y, by simpa using h, CubeGrid.cubeOf_centre y⟩

/-- A localised weight changes by at most `Λ a₀ / 2` between a site and the centre of its block. -/
theorem abs_centre_sub_le (hw : IsLocalisedWeight a r Λ w) (ha : 0 < a) (hΛ : 0 ≤ Λ)
    (x : Site n) : |w (g.centre (g.cubeOf x)) - w x| ≤ Λ * (g.side * a) / 2 := by
  have h : (2 * dinf (g.centre (g.cubeOf x)) x : ℝ) ≤ g.side := by
    have := g.dinf_centre_cubeOf_le x
    rw [dinf_comm] at this
    exact_mod_cast show 2 * dinf (g.centre (g.cubeOf x)) x ≤ g.side by omega
  calc _ ≤ Λ * (a * dinf (g.centre (g.cubeOf x)) x) := hw.abs_sub_le _ _
    _ = Λ * a / 2 * (2 * dinf (g.centre (g.cubeOf x)) x) := by ring
    _ ≤ Λ * a / 2 * g.side := by gcongr
    _ = _ := by ring

variable [NeZero N] {U : Config N n} {b : ℝ}

/-- **The error of a localised weight** sampled at the centres of the blocks, for a general radius
`r` and Lipschitz constant `Λ`: at most `(3/2) (2 r / a₀ + 2)⁴ L⁴ Λ a₀ b²`, if the plaquettes at
whose first corners the two weights differ are unitary and at most `b`. -/
theorem norm_weightedAction_centre_sub_le (hw : IsLocalisedWeight a r Λ w) (ha : 0 < a)
    (hr : 0 ≤ r) (hΛ : 0 ≤ Λ)
    (hU : ∀ x, w (g.centre (g.cubeOf x)) ≠ w x → ∀ μ ν, μ < ν →
      ((plaq U μ ν x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ ∧
        hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ b) :
    ‖weightedAction (g.blockConst (fun y ↦ w (g.centre y)) - w) U‖ ≤
      3 * (2 * r / (g.side * a) + 2) ^ 4 * (g.side : ℝ) ^ 4 * (Λ * (g.side * a) / 2) * b ^ 2 := by
  refine (CubeGrid.norm_weightedAction_blockConst_sub_le (W := fun y ↦ w (g.centre y))
    (g.meeting (univ.filter (w · ≠ 0))) (fun y hy ↦ apply_centre_eq_zero hy) (fun x hx ↦ ?_)
    (hw.abs_centre_sub_le ha hΛ) hU).trans ?_
  · by_contra h
    exact hx <| CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, by simpa using h, rfl⟩
  · gcongr
    exact hw.card_meeting_le ha hr

/-! ### The scale of a step -/

variable {aₙ M ρ c : ℝ}

/-- The side `2 M aₙ / a₀ + 2` of the box in units of `a₀ ≤ aₙ`. -/
private theorem two_mul_div_add_two_le {a₀ : ℝ} (ha₀ : 0 < a₀) (haₙ : a₀ ≤ aₙ) (hM : 1 ≤ M) :
    2 * (M * aₙ) / a₀ + 2 ≤ 4 * M / (a₀ / aₙ) := by
  rw [div_div_eq_mul_div, div_add' _ _ _ ha₀.ne']
  gcongr
  nlinarith

/-- The number of blocks which meet the support of a weight of the scale `M aₙ` is at most
`(4 M / t₀)⁴`, `t₀ = a₀ / aₙ ≤ 1`. -/
theorem card_meeting_le_step (hw : IsLocalisedWeight a (M * aₙ) Λ w) (ha : 0 < a)
    (haₙ : g.side * a ≤ aₙ) (hM : 1 ≤ M) :
    (#(g.meeting (univ.filter (w · ≠ 0))) : ℝ) ≤ (4 * M / (g.side * a / aₙ)) ^ 4 := by
  have ha₀ := side_mul_pos g ha
  have hn : 0 < aₙ := ha₀.trans_le haₙ
  exact (hw.card_meeting_le ha (by positivity)).trans <|
    pow_le_pow_left₀ (by positivity) (two_mul_div_add_two_le ha₀ haₙ hM) 4

/-- **The error of the weight at the scale of a step** (Supplement, the second sum in the proof of
`lem:localised-artefact`): for a weight supported in a cube of side `2 M aₙ`, with the Lipschitz
constant `c / (M aₙ)`, and fine plaquettes of at most `ρ (a / aₙ)²`, the error is at most
`(3/2) c 4⁴ M³ ρ² (a₀ / aₙ)`.  With the constant `c = 20` of the source this is
`30 · 4⁴ M³ ρ² (a₀ / aₙ)`. -/
theorem norm_weightedAction_centre_sub_le_step
    (hw : IsLocalisedWeight a (M * aₙ) (c / (M * aₙ)) w) (ha : 0 < a) (haₙ : g.side * a ≤ aₙ)
    (hM : 1 ≤ M) (hc : 0 ≤ c)
    (hU : ∀ x, w (g.centre (g.cubeOf x)) ≠ w x → ∀ μ ν, μ < ν →
      ((plaq U μ ν x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ ∧
        hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ ρ * (a / aₙ) ^ 2) :
    ‖weightedAction (g.blockConst (fun y ↦ w (g.centre y)) - w) U‖ ≤
      3 / 2 * c * 4 ^ 4 * M ^ 3 * ρ ^ 2 * (g.side * a / aₙ) := by
  have ha₀ := side_mul_pos g ha
  have hn : 0 < aₙ := ha₀.trans_le haₙ
  have hM0 : 0 < M := by linarith
  have hL : (0 : ℝ) < g.side := Nat.cast_pos.2 g.side_pos
  calc _ ≤ 3 * (2 * (M * aₙ) / (g.side * a) + 2) ^ 4 * (g.side : ℝ) ^ 4 *
        (c / (M * aₙ) * (g.side * a) / 2) * (ρ * (a / aₙ) ^ 2) ^ 2 :=
        hw.norm_weightedAction_centre_sub_le ha (by positivity) (by positivity) hU
    _ ≤ 3 * (4 * M / (g.side * a / aₙ)) ^ 4 * (g.side : ℝ) ^ 4 *
        (c / (M * aₙ) * (g.side * a) / 2) * (ρ * (a / aₙ) ^ 2) ^ 2 := by
        gcongr
        exact two_mul_div_add_two_le ha₀ haₙ hM
    _ = _ := by field_simp

/-- **The summation of a bound of the brackets** (Supplement, the proof of
`lem:localised-artefact`): let the weight be as in `norm_weightedAction_centre_sub_le_step`,
and let the bracket of every coarse plaquette at whose first corner the weight does not vanish be at
most `B ρ² (a₀ / aₙ)^(4 + β₀)`, `β₀ ≤ 1`.  Then the localised artefact is at most
`C M⁴ ρ² (a₀ / aₙ)^β₀`, with `C = 4⁴ (6 B + (3/2) c)`, independent of the torus and of the spacings.

The bound of the brackets is a hypothesis; this is not `lem:localised-artefact`, which derives it
from the Hölder continuity of the curvature. -/
theorem norm_artefact_le_of_blockBracket_le {V : Config N g.num} {B β₀ : ℝ}
    (hw : IsLocalisedWeight a (M * aₙ) (c / (M * aₙ)) w) (ha : 0 < a) (haₙ : g.side * a ≤ aₙ)
    (hM : 1 ≤ M) (hc : 0 ≤ c) (hB : 0 ≤ B) (hβ₀ : β₀ ≤ 1)
    (hU : ∀ x, w (g.centre (g.cubeOf x)) ≠ w x → ∀ μ ν, μ < ν →
      ((plaq U μ ν x : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ ∧
        hs (((plaq U μ ν x : GLN) : Mat) - 1) ≤ ρ * (a / aₙ) ^ 2)
    (hV : ∀ y : Site g.num, w (g.centre y) ≠ 0 → ∀ μ ν, μ < ν →
      ‖g.blockBracket V U μ ν y‖ ≤ B * ρ ^ 2 * (g.side * a / aₙ) ^ (4 + β₀)) :
    ‖weightedAction (fun y ↦ w (g.centre y)) V - weightedAction w U‖ ≤
      4 ^ 4 * (6 * B + 3 / 2 * c) * M ^ 4 * ρ ^ 2 * (g.side * a / aₙ) ^ β₀ := by
  have ha₀ := side_mul_pos g ha
  have hn : 0 < aₙ := ha₀.trans_le haₙ
  have hcard := hw.card_meeting_le_step ha haₙ hM
  have herr := hw.norm_weightedAction_centre_sub_le_step ha haₙ hM hc hU
  obtain ⟨t, htdef⟩ : ∃ t, t = g.side * a / aₙ := ⟨_, rfl⟩
  have ht : 0 < t := by rw [htdef]; positivity
  have ht1 : t ≤ 1 := by rw [htdef]; exact (div_le_one hn).2 haₙ
  rw [← htdef] at hcard herr hV ⊢
  have htβ : t ≤ t ^ β₀ := by simpa using Real.rpow_le_rpow_of_exponent_ge ht ht1 hβ₀
  -- the sum of the brackets
  have hsum : ‖∑ y : Site g.num, ∑ μ : Fin 4, ∑ ν : Fin 4,
      if μ < ν then (w (g.centre y) : ℂ) * g.blockBracket V U μ ν y else 0‖ ≤
      6 * 4 ^ 4 * B * M ^ 4 * ρ ^ 2 * t ^ β₀ := by
    refine (norm_sum_positive_plaquettes_le (g.meeting (univ.filter (w · ≠ 0)))
      (C := B * ρ ^ 2 * t ^ (4 + β₀)) (fun y hy μ ν _ ↦ by simp [apply_centre_eq_zero hy])
      fun y _ μ ν hμν ↦ ?_).trans ?_
    · by_cases hy : w (g.centre y) = 0
      · rw [hy, Complex.ofReal_zero, zero_mul, norm_zero]
        positivity
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hw.abs_le_one _)).trans (hV y hy μ ν hμν)
    · calc _ ≤ 6 * (4 * M / t) ^ 4 * (B * ρ ^ 2 * t ^ (4 + β₀)) := by gcongr
        _ = _ := by
          rw [Real.rpow_add ht, show t ^ (4 : ℝ) = t ^ 4 from Real.rpow_natCast t 4]
          field_simp
  -- the error of the weight is of the order `M³ t ≤ M⁴ t ^ β₀`
  have herr' : 3 / 2 * c * 4 ^ 4 * M ^ 3 * ρ ^ 2 * t ≤
      3 / 2 * c * 4 ^ 4 * M ^ 4 * ρ ^ 2 * t ^ β₀ := by
    gcongr
    norm_num
  rw [g.weightedAction_sub_eq_block_sum_add]
  refine (norm_add_le _ _).trans ((add_le_add hsum (herr.trans herr')).trans_eq ?_)
  ring

end IsLocalisedWeight

end CoreLean.WilsonLoop

end
