module

public import CoreLean.RetainedLandauBoxGeometry
public import CoreLean.WilsonLoop.Core.CubeLayers
public import CoreLean.WilsonLoop.Core.MinimiserNearPoint
public import CoreLean.WilsonLoop.Proof.GroupExtent

/-!
# An aligned cube about a new group — [WL] `prop:new-deviation`, the region

The proof of [WL] `prop:new-deviation` applies [WL] `lem:background-gauge` to a cube `𝒬` about a
group `𝒢` of the deviation species at a traversal `𝔫`: the cube contains the domain of the group,
has the side at most `2 R_t + 1 + 2M` in the units of the scale of the group, and its
`15M`-neighbourhood `𝒬⁺` lies in the comparison region `B_∞(𝔫, R_{t+1})` of `𝒢` at `𝔫`
(`eq:local-field-size` and the paragraph before it).  The Lean form of `lem:background-gauge`,
`exists_gauge_background_norm_le`, takes the cube as a torus corner `x₀` with a fine side `q`
together with a `CoverGridBox` of equal sides whose first fine site, for the grid of an odd width
`w`, is the corner.  This file constructs both.

## Main statements

* `Cubes.mem_arc_of_cd_sub_le`, `Cubes.cd_sub_le_of_mem_arc`: an arc of the circle `ℤ / m ℤ`
  contains the points near a point of it, and lies near each of its points.
* `siteBox_subset_box_of_offset`, `box_subset_siteBox_of_offset`: the same for a ball and a box of
  the torus about a point at the offset `o` from the corner of the box.
* `exists_aligned_corner`: a point of `ℤ / n ℤ` can be moved down by less than a width `w ∣ n`
  to the first fine site of a cell of the grid of the width `w` centred at the multiples of `w`.
* `exists_aligned_box_between`: a box of `c` cells of the width `w` lies between the ball of
  radius `D` about a site and the ball of radius `c w - 1 - D`, if `2 D + w ≤ c w`.
* `InsertionGroup.exists_aligned_comparison_box`: the cube `𝒬` of [WL] `prop:new-deviation` for a
  group which embeds in the torus, aligned with the grid of a width `w s` dividing the side `M s`
  of its cubes, containing its dependence set, with `𝒬⁺` in its comparison region.

## Implementation notes

* [WL] takes for `𝒬` the *smallest* cube which is a union of cubes of the grid of the group and
  contains `B_∞(𝔫, R_t)`.  The cube here contains the dependence set `X^+_W` (the `ρ`-neighbourhood
  of the domain, which contains `X_W`), is aligned with the finer grid of the width `w s` which
  `exists_gauge_background_norm_le` asks for, and has the side `d s` with
  `2M ≤ d ≤ 2 R_t + 1 + 2M` in the units `s` of the scale of the group.  Only these properties of
  `𝒬` are used in [WL]'s proof.
* The corner is rounded *down*, in signed arithmetic, to the first fine site of a cell; the
  rounding error `e < w s ≤ M s` is absorbed by the collar `2 (s + ρ) ≤ M s` (`ρ = 8M` in [WL],
  `s` the diameter of a traversal).

## References

* [WL] `eq:insertion-deviation`, `def:dressed-loop`(ii), `lem:group-covering`(iv),
  `lem:background-gauge`, `prop:new-deviation`, `eq:local-field-size`.
-/

@[expose] public section

open Finset CoreLean.Blocks CoreLean.RetainedGauge

namespace CoreLean.WilsonLoop

/-! ### Arcs and boxes about an offset point -/

namespace Cubes

variable {m : ℕ} [NeZero m] {a x : ZMod m} {o D l r : ℕ}

/-- **An arc contains the points near a point of it**: if the point `a + o` of the arc
`a, …, a + l - 1` is at least `D` from both of its ends, the points within `D` of it lie in the
arc. -/
theorem mem_arc_of_cd_sub_le (hD : D ≤ o) (hl : o + D < l) (hx : cd (x - (a + (o : ZMod m))) ≤ D) :
    x ∈ arc a l := by
  obtain ⟨e, he, rfl⟩ := cd_sub_le_iff.1 hx
  refine mem_arc_iff_exists_int.2 ⟨o + e, by omega, by omega, ?_⟩
  push_cast
  ring

/-- **An arc lies near each of its points**: the points of the arc `a, …, a + l - 1` are within
`r` of its point `a + o` if `o ≤ r` and `l ≤ o + r + 1`. -/
theorem cd_sub_le_of_mem_arc (ho : o ≤ r) (hl : l ≤ o + r + 1) (hx : x ∈ arc a l) :
    cd (x - (a + (o : ZMod m))) ≤ r := by
  obtain ⟨k, hk₀, hkl, rfl⟩ := mem_arc_iff_exists_int.1 hx
  refine cd_sub_le_iff.2 ⟨k - o, by omega, ?_⟩
  push_cast
  ring

end Cubes

variable {n : ℕ} [NeZero n] {c y : Site n} {o l : Fin 4 → ℕ} {D r : ℕ}

/-- **A box contains the ball about a point of it** which is at least `D` from the faces: if
`y = c + o` with `D ≤ o_μ` and `o_μ + D < l_μ`, then `B_∞(y, D)` lies in the box of the sides
`l` with the corner `c`. -/
theorem siteBox_subset_box_of_offset (hy : ∀ μ, y μ = c μ + o μ) (hD : ∀ μ, D ≤ o μ)
    (hl : ∀ μ, o μ + D < l μ) : siteBox y D ⊆ Cubes.box c l := fun _ hx ↦
  Cubes.mem_box.2 fun μ ↦ Cubes.mem_arc_of_cd_sub_le (hD μ) (hl μ)
    (hy μ ▸ dinf_le_iff.1 (mem_siteBox.1 hx) μ)

/-- **A box lies in the ball about a point of it**: if `y = c + o` with `o_μ ≤ r` and
`l_μ ≤ o_μ + r + 1`, the box of the sides `l` with the corner `c` lies in `B_∞(y, r)`. -/
theorem box_subset_siteBox_of_offset (hy : ∀ μ, y μ = c μ + o μ) (ho : ∀ μ, o μ ≤ r)
    (hl : ∀ μ, l μ ≤ o μ + r + 1) : Cubes.box c l ⊆ siteBox y r := fun _ hx ↦
  mem_siteBox.2 <| dinf_le_iff.2 fun μ ↦ hy μ ▸
    Cubes.cd_sub_le_of_mem_arc (ho μ) (hl μ) (Cubes.mem_box.1 hx μ)

/-! ### Rounding a corner to a grid -/

/-- **Rounding down to a cell of a grid**: for a width `w ∣ n` and `D`, a point `u` of `ℤ / n ℤ`
moved down by `D + e` with some `e < w` is the first fine site `w k - ⌊w / 2⌋` of a cell of the
grid of the width `w` centred at the multiples of `w`. -/
theorem exists_aligned_corner (u : ZMod n) (D : ℕ) {w : ℕ} (hw : 0 < w) (hwn : w ∣ n) :
    ∃ e < w, ∃ k : ℤ, (w : ℤ) * k - (w / 2 : ℕ) = ((u - ((D + e : ℕ) : ZMod n)).val : ℤ) := by
  obtain ⟨b, hb⟩ := hwn
  set v : ℤ := (u.val : ℤ) - D
  have hw' : (0 : ℤ) < w := by exact_mod_cast hw
  set e : ℤ := (v + (w / 2 : ℕ)) % w
  have he₀ : 0 ≤ e := Int.emod_nonneg _ hw'.ne'
  have hev : (e.toNat : ℤ) = e := Int.toNat_of_nonneg he₀
  refine ⟨e.toNat, by have := Int.emod_lt_of_pos (v + (w / 2 : ℕ)) hw'; omega,
    (v + (w / 2 : ℕ)) / w - b * ((v - e) / n), ?_⟩
  have hcast : u - ((D + e.toNat : ℕ) : ZMod n) = ((v - e : ℤ) : ZMod n) := by
    conv_rhs => rw [← hev]
    simp only [v, Nat.cast_add, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  rw [hcast, ZMod.val_intCast, Int.emod_def (v - e)]
  have h₁ := Int.emod_def (v + (w / 2 : ℕ)) w
  have hn : (n : ℤ) = w * b := by exact_mod_cast hb
  rw [hn]
  linear_combination h₁

/-- **An aligned box between two balls**: for a width `w ∣ n` and `c ≥ 1` cells with
`2 D + w ≤ c w`, there are a `CoverGridBox` of `c` cells in each direction and a torus corner
`x₀`, its first fine site for the grid of the width `w`, whose box of the side `c w` contains the
ball `B_∞(y, D)` and lies in the ball `B_∞(y, c w - 1 - D)`. -/
theorem exists_aligned_box_between (y : Site n) {D w c : ℕ} (hw : 0 < w) (hwn : w ∣ n)
    (hc : 0 < c) (hq : 2 * D + w ≤ c * w) :
    ∃ (B : CoverGridBox) (x₀ : Site n), (∀ i, B.firstFine w 0 i = ((x₀ i).val : ℤ)) ∧
      (∀ i, B.cells i = c) ∧ siteBox y D ⊆ Cubes.box x₀ (fun _ ↦ c * w) ∧
      Cubes.box x₀ (fun _ ↦ c * w) ⊆ siteBox y (c * w - 1 - D) := by
  choose e he k hk using fun i ↦ exists_aligned_corner (y i) D hw hwn
  refine ⟨⟨k, fun _ ↦ c, fun _ ↦ hc⟩, fun i ↦ y i - ((D + e i : ℕ) : ZMod n),
    fun i ↦ by simpa [CoverGridBox.firstFine] using hk i, fun _ ↦ rfl, ?_, ?_⟩
  · exact siteBox_subset_box_of_offset (o := fun i ↦ D + e i) (fun μ ↦ (sub_add_cancel _ _).symm)
      (fun _ ↦ le_self_add) fun μ ↦ by have := he μ; omega
  · exact box_subset_siteBox_of_offset (o := fun i ↦ D + e i) (fun μ ↦ (sub_add_cancel _ _).symm)
      (fun μ ↦ by have := he μ; omega) fun μ ↦ by have := he μ; omega

/-! ### The cube of a new group -/

namespace InsertionGroup

variable {M s w m : ℕ} [NeZero m] {g : CubeGrid n} {κ : Type*} [DecidableEq κ] [Finite κ]
  {γ : κ → List (Bond n)} {h : s * m = n} {ℓ : κ → Loop m} {Λ : ℝ} {a : ℕ}

/-- **The dependence set lies near a traversal** ([WL] `lem:group-covering`(iv),
`def:dressed-loop`(ii)): at a traversal `𝔫` of a group, of the fine length `s = side / M`, the
`ρ`-neighbourhood of the domain lies within `R_t s + s + ρ` of each site of `𝔫`,
`t = t_𝔫(W)`, `R_t = R₀ (t + 1)`. -/
theorem dependenceSet_subset_siteBox (W : InsertionGroup g γ) {R₀ : ℕ} {p : κ × ℕ} (ρ : ℕ)
    (hside : g.side = M * s) (hγ : IsStepLoops γ s m h ℓ Λ a) (hp : p ∈ W.traversals M)
    (hR : 0 < R₀) {y : Site n} (hy : y ∈ traversalSites γ s p) :
    W.dependenceSet ρ ⊆ siteBox y (R₀ * (W.reachIndex M R₀ p + 1) * s + s + ρ) := by
  have hM : 0 < M := Nat.pos_of_mul_pos_right (hside ▸ g.side_pos : 0 < M * s)
  have hs : g.side / M = s := by rw [hside, Nat.mul_div_cancel_left _ hM]
  have hs₀ : 0 < s := Nat.pos_of_mul_pos_left (hside ▸ g.side_pos : 0 < M * s)
  have hreach := (reachIndex_spec (R₀ := R₀) hp (by rw [hs]; exact Nat.mul_pos hR hs₀)).2
  rw [hs] at hreach
  intro z hz
  obtain ⟨u, hu, hzu⟩ := mem_siteNbhd.1 hz
  obtain ⟨v, hv, huv⟩ := mem_siteNbhd.1 (hreach hu)
  have hvy := hγ.dinf_le_of_mem_traversalSites hv hy
  exact mem_siteBox.2 <| (dinf_triangle z u y).trans <|
    (Nat.add_le_add_left (dinf_triangle u v y) _).trans (by omega)

/-- **The cube of a new group** ([WL] `prop:new-deviation`, the region; `lem:background-gauge`):
for a group which embeds in the torus, made at a step whose cubes have the fine side
`side = M s`, at a traversal `𝔫` of its interval with `t = t_𝔫(W)`, and for a width `w ∣ M` and
a collar `2 (s + ρ) ≤ M s`, there is a cube of the fine side `d s < n`, with
`2M ≤ d ≤ 2 R_t + 1 + 2M` (`R_t = C_box M (t + 1)`), given as a torus corner `x₀` and a
`CoverGridBox` of `d / w` cells of the width `w s` in each direction whose first fine site is the
corner, which contains the dependence set `X^+_W` (the `ρ`-neighbourhood of the domain), and whose
`15 M s`-neighbourhood `𝒬⁺` lies in the comparison region of `W` at `𝔫`.

[WL] takes the smallest cube which is a union of cubes of the grid of the group and contains
`B_∞(𝔫, R_t)`; this cube is aligned with the finer grid of the width `w s` instead, and has the
same bound on its side (see the module docstring). -/
theorem exists_aligned_comparison_box (W : InsertionGroup g γ) (p : κ × ℕ) (ρ : ℕ)
    (hside : g.side = M * s) (hρ : 2 * (s + ρ) ≤ M * s) (hwM : w ∣ M)
    (hγ : IsStepLoops γ s m h ℓ Λ a) (hW : W.Embeds M (boxConstant * M) m)
    (hp : p ∈ W.traversals M) :
    ∃ (B : CoverGridBox) (x₀ : Site n) (d : ℕ),
      (∀ i, B.firstFine (w * s) 0 i = ((x₀ i).val : ℤ)) ∧
      (∀ i, B.cells i = B.cells 0) ∧ d = B.cells 0 * w ∧ d * s < n ∧
      2 * M ≤ d ∧
      d ≤ 2 * (boxConstant * M * (W.reachIndex M (boxConstant * M) p + 1)) + 1 + 2 * M ∧
      W.dependenceSet ρ ⊆ Cubes.box x₀ (fun _ ↦ d * s) ∧
      siteNbhd (Cubes.box x₀ (fun _ ↦ d * s)) (15 * (M * s)) ⊆
        W.comparisonRegion M (boxConstant * M) p := by
  have hM : 0 < M := Nat.pos_of_mul_pos_right (hside ▸ g.side_pos : 0 < M * s)
  have hs₀ : 0 < s := Nat.pos_of_mul_pos_left (hside ▸ g.side_pos : 0 < M * s)
  have hs : g.side / M = s := by rw [hside, Nat.mul_div_cancel_left _ hM]
  have hw : 0 < w := Nat.pos_of_dvd_of_pos hwM hM
  have hwM' : w * s ≤ M * s := Nat.mul_le_mul_right _ (Nat.le_of_dvd hM hwM)
  set X := boxConstant * M with hX
  set t := W.reachIndex M X p
  have hMX : 17 * M ≤ X := by rw [hX, boxConstant]; omega
  obtain ⟨y, hy⟩ := traversalSites_nonempty_of_mem_traversalsAt hp
  rw [hs] at hy
  set d := 2 * (X * (t + 1)) + 2 * M with hd
  have hwd : w ∣ d := by
    obtain ⟨b, hb⟩ := hwM
    exact ⟨2 * (boxConstant * b * (t + 1)) + 2 * b, by rw [hd, hX, hb]; ring⟩
  have hdw : d / w * w = d := Nat.div_mul_cancel hwd
  have hwn : w * s ∣ n := by
    rw [← g.side_mul_num, hside]
    exact (Nat.mul_dvd_mul_right hwM s).mul_right _
  set D := X * (t + 1) * s + s + ρ
  have hds : d * s = 2 * (X * (t + 1) * s) + 2 * (M * s) := by rw [hd]; ring
  obtain ⟨B, x₀, hcorner, hcells, hin, hout⟩ := exists_aligned_box_between y (D := D)
    (Nat.mul_pos hw hs₀) hwn (Nat.div_pos (Nat.le_of_dvd (by omega) hwd) hw)
    (by rw [← mul_assoc, hdw, hds]; omega)
  rw [← mul_assoc, hdw] at hin hout
  have hEmb : 2 * (X * (t + 2)) + 1 < m := hW.2 p hp
  have hcomp : W.comparisonRegion M X p = siteNbhd (traversalSites γ s p) (X * (t + 2) * s) := by
    rw [comparisonRegion, hs]
  refine ⟨B, x₀, d, hcorner, fun i ↦ (hcells i).trans (hcells 0).symm, by rw [hcells 0, hdw],
    ?_, by omega, by omega,
    (W.dependenceSet_subset_siteBox ρ hside hγ hp (by rw [hX, boxConstant]; omega) hy).trans hin,
    ?_⟩
  · rw [← h, mul_comm s]
    exact Nat.mul_lt_mul_of_pos_right (by nlinarith) hs₀
  · rw [hcomp]
    refine (siteNbhd_mono hout le_rfl).trans ((siteNbhd_siteBox_subset le_rfl).trans
      ((subset_biUnion_of_mem (fun z ↦ siteBox z _) hy).trans (siteNbhd_mono le_rfl ?_)))
    have : X * (t + 2) * s = X * (t + 1) * s + X * s := by ring
    have : 17 * (M * s) ≤ X * s := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hMX
    omega

end InsertionGroup

end CoreLean.WilsonLoop
