module

public import CoreLean.WilsonLoop.Core.ArcIndex
public import CoreLean.WilsonLoop.Core.BondPathFollowing
public import CoreLean.WilsonLoop.Core.SiteSets
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.Group.Pointwise.Interval

/-!
# Detours in a union of cubes

Let `Y` be a union of cubes of a grid of the torus.  Two points `p` and `q` of the closed set `Y`
which are closer in every coordinate than the side of the grid lie in the same cube or in two cubes
which touch, and two segments in `Y` with the total `ℓ¹`-length `|p - q|₁` join them (Core, the
proof of `lem:collar-geometry`(iii)).

The closed set `Y` is read in `ℝ⁴`, in units of the spacing: `cellHull Y` is the set of the points
within `1/2` of a point of `ℤ⁴` which lies over a site of `Y`.  The faces of the cubes contain no
site, since the side is odd.

## Main definitions

* `CoreLean.WilsonLoop.cellHull`: the closed set of `ℝ⁴` over a set of sites.

## Main statements

* `CoreLean.WilsonLoop.isClosed_cellHull`: it is closed.
* `CoreLean.WilsonLoop.CubeGrid.IsUnion.exists_detour`: the two segments.

## Implementation notes

The Core goes from `p` to `p'`, `q'` and `q`, where `p'` and `q'` have the coordinates of a common
corner in the directions in which the cubes differ, and those of `p` and of `q` in the others.  The
point `q'` alone suffices, since `p` and `q'` lie in the cube of `p`.

## References

* Core, `lem:collar-geometry`(iii), `def:grids`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Blocks SFBox

variable {n : ℕ}

/-! ### The closed set over a set of sites -/

/-- **The closed set of `ℝ⁴` over a set of sites**: the points within the `ℓ^∞`-distance `1/2` of a
point of `ℤ⁴` which lies over a site of `Y`. -/
def cellHull (Y : Finset (Site n)) : Set (Fin 4 → ℝ) :=
  {v | ∃ k : Fin 4 → ℤ, castS k ∈ Y ∧ ∀ ν, |v ν - k ν| ≤ 1 / 2}

/-- The points over the sites of `Y` lie in the closed set over `Y`. -/
theorem intCast_mem_cellHull {Y : Finset (Site n)} {k : Fin 4 → ℤ} (hk : castS k ∈ Y) :
    (fun ν ↦ (k ν : ℝ)) ∈ cellHull Y :=
  ⟨k, hk, fun ν ↦ by rw [sub_self, abs_zero]; norm_num⟩

theorem cellHull_mono {X Y : Finset (Site n)} (h : X ⊆ Y) : cellHull X ⊆ cellHull Y :=
  fun _ ⟨k, hk, hv⟩ ↦ ⟨k, h hk, hv⟩

/-- The set over `Y` is closed. -/
theorem isClosed_cellHull (Y : Finset (Site n)) : IsClosed (cellHull Y) := by
  have hemb : Topology.IsClosedEmbedding fun (k : Fin 4 → ℤ) ν ↦ (k ν : ℝ) :=
    Topology.IsClosedEmbedding.piMap fun _ ↦ Int.isClosedEmbedding_coe_real
  have h := (hemb.isClosedMap {k | castS k ∈ Y} (isClosed_discrete _)).add_right_of_isCompact
    (isCompact_closedBall (0 : Fin 4 → ℝ) (1 / 2))
  convert h using 1
  ext v
  simp only [cellHull, Set.mem_ofPred_eq, Set.mem_add, Set.mem_image, mem_closedBall_zero_iff]
  constructor
  · rintro ⟨k, hk, hv⟩
    refine ⟨_, ⟨k, hk, rfl⟩, v - fun ν ↦ (k ν : ℝ), ?_, add_sub_cancel _ _⟩
    exact (pi_norm_le_iff_of_nonneg (by norm_num)).2 fun ν ↦ hv ν
  · rintro ⟨_, ⟨k, hk, rfl⟩, w, hw, rfl⟩
    refine ⟨k, hk, fun ν ↦ ?_⟩
    simpa using (norm_le_pi_norm w ν).trans hw

/-- **A site near the closed set over `Y` is a neighbour of `Y`**: a point of `ℤ⁴` within `5/4` of a
point of the set is within `1` of one over a site of `Y`. -/
theorem exists_dinf_le_one_of_mem_cellHull [NeZero n] {Y : Finset (Site n)} {u : Fin 4 → ℤ}
    {v : Fin 4 → ℝ} (hv : v ∈ cellHull Y) (h : ∀ ν, |(u ν : ℝ) - v ν| ≤ 5 / 4) :
    ∃ y ∈ Y, dinf (castS u) y ≤ 1 := by
  obtain ⟨k, hk, hkv⟩ := hv
  refine ⟨_, hk, dinf_le_iff.2 fun ν ↦ ?_⟩
  have h₁ : |(u ν : ℝ) - k ν| < 2 := by
    linarith [abs_sub_le (u ν : ℝ) (v ν) (k ν), h ν, hkv ν]
  have h₂ : |u ν - k ν| < 2 := by exact_mod_cast h₁
  have h₃ : castS u ν - castS k ν = ((u ν - k ν : ℤ) : ZMod n) := by simp [castS]
  rw [h₃]
  rw [abs_lt] at h₂
  exact (cd_intCast_le _).trans (by omega)

/-- **Two sets which agree near a point have the same closed set near it**: if `U` and `Y` have the
same sites within the `ℓ^∞`-distance `ρ` of `x`, the closed sets over them agree within `ρ` of a
point of `ℤ⁴` over `x`. -/
theorem mem_cellHull_iff_of_forall_dinf_le [NeZero n] {U Y : Finset (Site n)} {ρ : ℕ}
    {k₀ : Fin 4 → ℤ} (h : ∀ w, dinf (castS k₀) w ≤ ρ → (w ∈ U ↔ w ∈ Y)) {v : Fin 4 → ℝ}
    (hv : ∀ ν, |v ν - k₀ ν| ≤ ρ) : v ∈ cellHull U ↔ v ∈ cellHull Y := by
  refine exists_congr fun k ↦ and_congr_left fun hk ↦ h _ (dinf_le_iff.2 fun ν ↦ ?_)
  have h₁ : |(k₀ ν : ℝ) - k ν| < ρ + 1 := by
    have := abs_sub_le (k₀ ν : ℝ) (v ν) (k ν)
    rw [abs_sub_comm (k₀ ν : ℝ) (v ν)] at this
    linarith [hv ν, hk ν]
  have h₂ : |k₀ ν - k ν| < ρ + 1 := by exact_mod_cast h₁
  have h₃ : castS k₀ ν - castS k ν = ((k₀ ν - k ν : ℤ) : ZMod n) := by simp [castS]
  rw [h₃]
  rw [abs_lt] at h₂
  exact (cd_intCast_le _).trans (by omega)

/-- A point `c` of the box which `p` and `q` span lies on a path of the length `|p - q|₁`. -/
theorem sum_abs_sub_add_sum_abs_sub_of_mem_uIcc {ι : Type*} [Fintype ι] {p q c : ι → ℝ}
    (hc : ∀ ν, c ν ∈ Set.uIcc (p ν) (q ν)) :
    ∑ ν, |p ν - c ν| + ∑ ν, |c ν - q ν| = ∑ ν, |p ν - q ν| := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun ν _ ↦ ?_
  rcases Set.mem_uIcc.1 (hc ν) with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    ring

/-! ### Arcs -/

/-- The point `v` lies within `s/2` of the centre `s u` of an arc if and only if it lies within
`1/2` of an integer of the arc `u`, for an odd side `s`. -/
theorem exists_arcIdx_eq_iff {s : ℕ} (hs : Odd s) {u : ℤ} {v : ℝ} :
    (∃ k : ℤ, arcIdx s k = u ∧ |v - k| ≤ 1 / 2) ↔ |v - s * u| ≤ s / 2 := by
  obtain ⟨h, rfl⟩ := hs
  have hh : (((2 * h + 1 : ℕ) : ℤ) - 1) / 2 = h := by push_cast; omega
  simp only [arcIdx_eq_iff ⟨h, rfl⟩, hh]
  constructor
  · rintro ⟨k, hk, hv⟩
    have hk' : |(k : ℝ) - (2 * h + 1 : ℕ) * u| ≤ h := by exact_mod_cast hk
    have := abs_sub_le v k ((2 * h + 1 : ℕ) * u)
    push_cast at *
    linarith
  · intro hv
    obtain ⟨c, hc⟩ : ∃ c : ℤ, ((2 * h + 1 : ℕ) : ℤ) * u = c := ⟨_, rfl⟩
    have hc' : ((2 * h + 1 : ℕ) : ℝ) * u = c := by exact_mod_cast hc
    rw [hc] at *
    rw [hc'] at hv
    push_cast at hv
    have hv' := abs_le.1 hv
    have hr := abs_le.1 (abs_sub_round v)
    rcases lt_or_ge (round v) (c - h) with h₁ | h₁
    · have h₂ : (round v : ℝ) ≤ c - h - 1 := by exact_mod_cast (by omega : round v ≤ c - h - 1)
      refine ⟨c - h, by rw [abs_le]; constructor <;> omega, ?_⟩
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    rcases lt_or_ge (c + h) (round v) with h₃ | h₃
    · have h₂ : (c : ℝ) + h + 1 ≤ round v := by exact_mod_cast (by omega : c + h + 1 ≤ round v)
      refine ⟨c + h, by rw [abs_le]; constructor <;> omega, ?_⟩
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact ⟨round v, by rw [abs_le]; constructor <;> omega, abs_sub_round v⟩

/-- `exists_mem_uIcc_arc_inter` for `a ≤ b`. -/
private theorem exists_mem_uIcc_arc_inter_of_le {s : ℝ} {u u' : ℤ} {a b : ℝ} (hle : a ≤ b)
    (hab : b - a < s) (ha : |a - s * u| ≤ s / 2) (hb : |b - s * u'| ≤ s / 2) :
    ∃ c ∈ Set.uIcc a b, |c - s * u| ≤ s / 2 ∧ |c - s * u'| ≤ s / 2 := by
  have hs : 0 < s := (sub_nonneg.2 hle).trans_lt hab
  have ha' := abs_le.1 ha
  have hb' := abs_le.1 hb
  rcases lt_trichotomy u u' with h | rfl | h
  · -- the arcs of the indices `u` and `u + 1`, which touch at `s u + s / 2`
    obtain rfl : u' = u + 1 := by
      refine le_antisymm (not_lt.1 fun hlt ↦ ?_) h
      have : (u : ℝ) + 2 ≤ u' := by exact_mod_cast (by omega : u + 2 ≤ u')
      nlinarith
    push_cast at hb' ⊢
    refine ⟨s * u + s / 2, ?_, ?_, ?_⟩
    · rw [Set.uIcc_of_le hle]
      constructor <;> linarith
    · rw [add_sub_cancel_left, abs_of_pos (half_pos hs)]
    · rw [show s * u + s / 2 - s * ((u : ℝ) + 1) = -(s / 2) by ring, abs_neg,
        abs_of_pos (half_pos hs)]
  · exact ⟨b, Set.right_mem_uIcc, hb, hb⟩
  · have : (u' : ℝ) + 1 ≤ u := by exact_mod_cast h
    have hab' : b = a := le_antisymm (by nlinarith) hle
    exact ⟨b, Set.right_mem_uIcc, hab' ▸ ha, hb⟩

/-- **Two points closer than the side lie in the same closed arc or in two arcs which touch**: there
is a point between them which lies in both arcs. -/
private theorem exists_mem_uIcc_arc_inter {s : ℝ} {u u' : ℤ} {a b : ℝ} (hab : |a - b| < s)
    (ha : |a - s * u| ≤ s / 2) (hb : |b - s * u'| ≤ s / 2) :
    ∃ c ∈ Set.uIcc a b, |c - s * u| ≤ s / 2 ∧ |c - s * u'| ≤ s / 2 := by
  have h := abs_lt.1 hab
  rcases le_total a b with hle | hle
  · exact exists_mem_uIcc_arc_inter_of_le hle (by linarith) ha hb
  · obtain ⟨c, hc, h₁, h₂⟩ := exists_mem_uIcc_arc_inter_of_le hle (by linarith) hb ha
    exact ⟨c, Set.uIcc_comm b a ▸ hc, h₂, h₁⟩

/-! ### Unions of cubes -/

namespace CubeGrid

variable [NeZero n] {g : CubeGrid n} {Y : Finset (Site n)}

/-- The cube of the site under a point of `ℤ⁴` has the indices of the arcs of its coordinates. -/
theorem cubeOf_castS (g : CubeGrid n) (w : Fin 4 → ℤ) :
    g.cubeOf (castS w) = fun ν ↦ (arcIdx g.side (w ν) : ZMod g.num) :=
  funext fun ν ↦ blockIdx_intCast g.side_mul_num g.odd_side (w ν)

/-- **The closed cubes of a union of cubes lie in the closed set over it**: with a point `k` over a
site of `Y` it contains the points whose coordinates lie in the closed arcs of those of `k`. -/
theorem IsUnion.mem_cellHull (hY : g.IsUnion Y) {k : Fin 4 → ℤ} (hk : castS k ∈ Y)
    {v : Fin 4 → ℝ} (h : ∀ ν, |v ν - g.side * arcIdx g.side (k ν)| ≤ g.side / 2) :
    v ∈ cellHull Y := by
  choose k' hk' hv using fun ν ↦ (exists_arcIdx_eq_iff g.odd_side).2 (h ν)
  exact ⟨k', hY _ hk (mem_sites.2 (by simp only [cubeOf_castS, hk'])), hv⟩

/-- **The detour in a union of cubes** (Core, the proof of `lem:collar-geometry`(iii)): two points
of the closed set over `Y` which are closer in every coordinate than the side of the grid are joined
by two segments, through a point `c` of the box which they span, and the boxes which `p, c` and
`c, q` span lie in the closed set over `Y`.  The two segments have the total length `|p - q|₁`
(`sum_abs_sub_add_sum_abs_sub_of_mem_uIcc`). -/
theorem IsUnion.exists_detour (hY : g.IsUnion Y) {p q : Fin 4 → ℝ} (hp : p ∈ cellHull Y)
    (hq : q ∈ cellHull Y) (hpq : ∀ ν, |p ν - q ν| < g.side) :
    ∃ c : Fin 4 → ℝ, (∀ ν, c ν ∈ Set.uIcc (p ν) (q ν)) ∧
      (∀ v : Fin 4 → ℝ, (∀ ν, v ν ∈ Set.uIcc (p ν) (c ν)) → v ∈ cellHull Y) ∧
      (∀ v : Fin 4 → ℝ, (∀ ν, v ν ∈ Set.uIcc (c ν) (q ν)) → v ∈ cellHull Y) := by
  obtain ⟨k, hk, hkp⟩ := hp
  obtain ⟨l, hl, hlq⟩ := hq
  have hkp' := fun ν ↦ (exists_arcIdx_eq_iff g.odd_side).1 ⟨k ν, rfl, hkp ν⟩
  have hlq' := fun ν ↦ (exists_arcIdx_eq_iff g.odd_side).1 ⟨l ν, rfl, hlq ν⟩
  choose c hc h₁ h₂ using fun ν ↦ exists_mem_uIcc_arc_inter (hpq ν) (hkp' ν) (hlq' ν)
  exact ⟨c, hc, fun v hv ↦ hY.mem_cellHull hk fun ν ↦
      Set.abs_sub_le_of_mem_uIcc (hkp' ν) (h₁ ν) (hv ν),
    fun v hv ↦ hY.mem_cellHull hl fun ν ↦
      Set.abs_sub_le_of_mem_uIcc (h₂ ν) (hlq' ν) (hv ν)⟩

end CubeGrid

end WilsonLoop

end CoreLean

end
