import CoreLean.WilsonLoop.Proof.SmallLoops

/-!
# The distance between two loops whose corners lie in a coarse lattice

This file proves [WL] `lem:separation`(ii) for loops on the torus, in the form of
[WL] `prop:loops-on-torus`(iv): if `C` and `C'` are loops on the torus `(ℤ / n ℤ)⁴` without a
common site, all of whose corners lie in `p_N(x_* + a ℤ⁴)`, where `a` divides `n`, then the
periodic distance between `|C|` and `|C'|` is at least `a`.

The proof is that of [WL]: a segment of the unfolding of `C` and one of `C'` are axis-parallel
intervals with end points in `x_* + a ℤ⁴`, and they are disjoint, since a common point would
give a common site; hence they are at distance at least `a`
(`CoreLean.WilsonLoop.exists_lattice_point_or_le_dist`).

`CoreLean.WilsonLoop.Loop.le_dist_refine` is the special case of two loops of a coarse lattice
read on a finer one.

## Main results

* `CoreLean.WilsonLoop.Loop.exists_mem_segSet`: every point of the unfolding of a loop with
  corners lies on a segment of the unfolding.
* `CoreLean.WilsonLoop.Loop.le_dist_of_dvd`: two points of the unfoldings are at
  `ℓ^∞`-distance at least `a`.
* `CoreLean.WilsonLoop.Loop.le_torusDist_of_dvd`: [WL] `lem:separation`(ii) on the torus.

## Implementation notes

The statement needs the two loops to have corners.  For a loop without corners the hypothesis
on the corners is empty, and the assertion fails: a closed line around the torus may pass at
distance `1` from a loop whose corners lie in `a ℤ⁴`.  [WL] `prop:loops-on-torus`(iv) states
[WL] `lem:separation` for loops on the torus without this restriction; part (i) holds for loops
without corners (`CoreLean.WilsonLoop.Loop.le_shortestSegment_of_dvd`,
`CoreLean.WilsonLoop.Loop.separation_eq_of_no_corner`), part (ii) does not.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

namespace Loop

variable {C : Loop n}

/-- Every point of the unfolding of a loop with corners lies on a segment of the unfolding: the
point at the arc length `t`, translated by the period `n k`, is a point of the lift after
enough turns, translated by another period. -/
theorem exists_mem_segSet [NeZero n] (hex : ∃ i, C.IsCornerAt i) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin 4 → ℤ) :
    ∃ i j k', C.IsSegment i j ∧ C.point t + periodShift n k ∈ C.segSet i j k' := by
  obtain ⟨c, hc⟩ := hex
  have hP : (1 : ℝ) ≤ C.perimeter := by exact_mod_cast C.perimeter_pos
  have hτ : (c : ℝ) ≤ t + ((c * C.perimeter : ℕ) : ℝ) := by
    push_cast
    nlinarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  obtain ⟨i, j, s, -, hiτ, hτj⟩ := exists_isSegment_of_le hc hτ
  refine ⟨i, j, k - (c : ℤ) • C.winding, s, t + ((c * C.perimeter : ℕ) : ℝ), hiτ, hτj, ?_⟩
  funext μ
  have := C.point_add_mul_perimeter ht c μ
  simp only [Pi.add_apply, periodShift, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, this]
  push_cast
  ring

/-- **[WL] `lem:separation`(ii)**, on the unfoldings: if two loops on the torus without a
common site have corners, all of which lie in `x_* + a ℤ⁴` (read on the lifts), where `a ≥ 1`
divides `n`, then every point of the unfolding of the first is at `ℓ^∞`-distance at least `a`
from every point of the unfolding of the second. -/
theorem le_dist_of_dvd [NeZero n] {C' : Loop n} (hdisj : ∀ x ∈ C.sites, x ∉ C'.sites) {a : ℕ}
    (ha : 0 < a) (hn : a ∣ n) (xs : Fin 4 → ℤ)
    (hcorner : ∀ i, C.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ)
    (hcorner' : ∀ i, C'.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C'.liftSite i μ - xs μ)
    (hex : ∃ i, C.IsCornerAt i) (hex' : ∃ i, C'.IsCornerAt i) {t t' : ℝ} (ht : 0 ≤ t)
    (ht' : 0 ≤ t') (k k' : Fin 4 → ℤ) :
    (a : ℝ) ≤ dist (C.point t + periodShift n k) (C'.point t' + periodShift n k') := by
  obtain ⟨i, j, l, s, hx⟩ := C.exists_mem_segSet hex ht k
  obtain ⟨i', j', l', s', hy⟩ := C'.exists_mem_segSet hex' ht' k'
  obtain ⟨X, u, v, huv, hsub, hlat⟩ := s.exists_axisInterval ha hn xs hcorner l
  obtain ⟨X', u', v', huv', hsub', hlat'⟩ := s'.exists_axisInterval ha hn xs hcorner' l'
  rcases exists_lattice_point_or_le_dist _ a huv huv' (hsub hx) (hsub' hy) with
    ⟨p, hp, hp'⟩ | hd
  · exfalso
    obtain ⟨m, -, -, hm⟩ := hlat p hp
    obtain ⟨m', -, -, hm'⟩ := hlat' p hp'
    refine hdisj _ (List.mem_map.2 ⟨_, List.getElem_mem (Nat.mod_lt m C.perimeter_pos), rfl⟩) ?_
    have hsite : (C.bonds[m % C.bonds.length]'(Nat.mod_lt _ C.perimeter_pos)).site =
        (C'.bonds[m' % C'.bonds.length]'(Nat.mod_lt _ C'.perimeter_pos)).site := by
      funext ν
      have h := congrArg (Int.cast : ℤ → ZMod n) ((hm ν).symm.trans (hm' ν))
      simpa [C.liftSite_cast, C'.liftSite_cast] using h
    rw [hsite]
    exact List.mem_map.2 ⟨_, List.getElem_mem (Nat.mod_lt m' C'.perimeter_pos), rfl⟩
  · exact hd

/-- **[WL] `lem:separation`(ii)** in the form of [WL] `prop:loops-on-torus`(iv): if two loops
on the torus without a common site have corners, all of which lie in `p_N(x_* + a ℤ⁴)`, where
`a ≥ 1` divides `N = n`, then the periodic distance between `|C|` and `|C'|` is at least `a`. -/
theorem le_torusDist_of_dvd [NeZero n] {C' : Loop n} (hdisj : ∀ x ∈ C.sites, x ∉ C'.sites)
    {a : ℕ} (ha : 0 < a) (hn : a ∣ n) (xs : Fin 4 → ℤ)
    (hcorner : ∀ i, C.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ)
    (hcorner' : ∀ i, C'.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C'.liftSite i μ - xs μ)
    (hex : ∃ i, C.IsCornerAt i) (hex' : ∃ i, C'.IsCornerAt i) {t t' : ℝ} (ht : 0 ≤ t)
    (ht' : 0 ≤ t') : (a : ℝ) ≤ torusDist n (C.point t) (C'.point t') := by
  obtain ⟨k, hk⟩ := exists_dist_le_torusDist (n := n) (C.point t) (C'.point t')
  have h := le_dist_of_dvd hdisj ha hn xs hcorner hcorner' hex hex' ht ht' 0 k
  rw [periodShift_zero, add_zero] at h
  exact h.trans hk

end Loop

end WilsonLoop

end CoreLean
