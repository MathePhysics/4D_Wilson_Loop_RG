module

public import CoreLean.WilsonLoop.Proof.SmallLoops

/-!
# The distance between two loops whose corners lie in a coarse lattice

This file proves [WL] `lem:separation`(ii) for loops on the torus, in the form of
[WL] `prop:loops-on-torus`(iv): if `C` and `C'` are loops on the torus `(ℤ / n ℤ)⁴` without a
common site, all of whose corners lie in `p_N(x_* + a ℤ⁴)` and each of which has a site in this
set, where `a` divides `n`, then the periodic distance between `|C|` and `|C'|` is at least `a`.

The proof is that of [WL].  A segment of the unfolding of a loop with corners is an
axis-parallel interval with end points in `x_* + a ℤ⁴`.  A segment of the unfolding of a loop
without corners is a line along a coordinate axis which passes over the site in
`p_N(x_* + a ℤ⁴)`, so that its other coordinates lie in `x_* + a ℤ`; such a line is the union
of intervals of length `a` with end points in `x_* + a ℤ⁴`
(`CoreLean.WilsonLoop.exists_mem_axisInterval`), so that the claim of the proof of
[WL] `lem:separation` (`CoreLean.WilsonLoop.exists_lattice_point_or_le_dist`) applies to it
unchanged.  A segment of `Ĉ` and one of `Ĉ'` are disjoint, since a common point of
`x_* + a ℤ⁴` would give a common site; hence they are at distance at least `a`.

`CoreLean.WilsonLoop.Loop.le_dist_refine` is the special case of two loops of a coarse lattice
read on a finer one.

## Main results

* `CoreLean.WilsonLoop.Loop.exists_mem_segSet`: every point of the unfolding of a loop with
  corners lies on a segment of the unfolding.
* `CoreLean.WilsonLoop.Loop.exists_axisInterval_of_dvd`: every point of the unfolding lies on an
  axis-parallel interval with end points in `x_* + a ℤ⁴` whose points in `x_* + a ℤ⁴` lie over
  sites of the loop.
* `CoreLean.WilsonLoop.Loop.le_dist_of_dvd`: two points of the unfoldings are at
  `ℓ^∞`-distance at least `a`.
* `CoreLean.WilsonLoop.Loop.le_torusDist_of_dvd`: [WL] `lem:separation`(ii) on the torus.

The other assertion of [WL] `prop:loops-on-torus`(iv), `δ(C) = N` for a loop without corners, is
`CoreLean.WilsonLoop.Loop.separation_eq_of_no_corner`.

## Implementation notes

The hypothesis that each loop has a site in `p_N(x_* + a ℤ⁴)` is that of [WL]
`prop:loops-on-torus`(iv) as corrected upstream (it was absent before, and the statement then
failed for a loop without corners: two parallel closed lines through neighbouring sites are at
distance one).  It is stated, like the hypothesis on the corners, on the lift: some `x̃_i` lies
in `x_* + a ℤ⁴`.  It matters only for a loop without corners; for a loop with corners it follows
from the hypothesis on the corners, a corner being a site.  An earlier version of these
statements assumed instead that both loops have corners (deviation ledger #12, settled by the
correction, and debt #423, removed here).
-/

@[expose] public section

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

/-- Every point of the unfolding of a loop whose corners lie in `x_* + a ℤ⁴` and which has a site
in this set (both read on the lift), where `a ≥ 1` divides `n`, lies on a closed axis-parallel
interval with end points in `x_* + a ℤ⁴` whose points in `x_* + a ℤ⁴` lie over sites of the loop
([WL] the proofs of `lem:separation` and `prop:loops-on-torus`(iv)).  For a loop with corners
the interval is a segment of the unfolding through the point; for a loop without corners it is
a piece of the line of the unfolding through the point, whose coordinates across the line lie in
`x_* + a ℤ`, since the line passes over the site in `x_* + a ℤ⁴`. -/
theorem exists_axisInterval_of_dvd [NeZero n] {a : ℕ} (ha : 0 < a) (hn : a ∣ n)
    (xs : Fin 4 → ℤ) (hcorner : ∀ i, C.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ)
    (hsite : ∃ i, ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ) {t : ℝ} (ht : 0 ≤ t)
    (k : Fin 4 → ℤ) :
    ∃ (X : Fin 4 → ℤ) (μ : Fin 4) (s s' : ℤ), s ≤ s' ∧
      C.point t + periodShift n k ∈ axisInterval (fun ν ↦ (xs ν : ℝ)) a X μ s s' ∧
      ∀ p : Fin 4 → ℤ, (fun ν ↦ (xs ν : ℝ) + (a : ℝ) * p ν) ∈
          axisInterval (fun ν ↦ (xs ν : ℝ)) a X μ s s' →
        (fun ν ↦ ((xs ν + a * p ν : ℤ) : ZMod n)) ∈ C.sites := by
  by_cases hex : ∃ i, C.IsCornerAt i
  · -- a segment of the unfolding
    obtain ⟨i, j, l, hseg, hx⟩ := C.exists_mem_segSet hex ht k
    obtain ⟨X, s, s', hs, hsub, hlat⟩ := hseg.exists_axisInterval ha hn xs hcorner l
    refine ⟨X, _, s, s', hs, hsub hx, fun p hp ↦ ?_⟩
    obtain ⟨m, -, -, hm⟩ := hlat p hp
    simpa only [hm] using C.cast_liftSite_add_mem_sites m l
  · -- a line of the unfolding
    obtain ⟨i, hi⟩ := hsite
    set μ := (C.orientAt 0).1
    -- across the line the coordinates are those of `x̃_0 + n k`, which lie in `x_* + a ℤ`
    have hdvd : ∀ ν, ν ≠ μ → (a : ℤ) ∣ C.liftSite 0 ν + n * k ν - xs ν := fun ν hν ↦ by
      have h := hi ν
      rw [C.liftSite_of_no_corner hex, Pi.add_apply, Pi.smul_apply, orientVec_apply_ne _ hν,
        smul_zero, add_zero] at h
      rw [add_sub_right_comm]
      exact h.add (Dvd.dvd.mul_right (Int.natCast_dvd_natCast.2 hn) _)
    set X : Fin 4 → ℤ := fun ν ↦ (C.liftSite 0 ν + n * k ν - xs ν) / a
    have hX : ∀ ν, ν ≠ μ → xs ν + a * X ν = C.liftSite 0 ν + n * k ν := fun ν hν ↦ by
      rw [Int.mul_ediv_cancel' (hdvd ν hν)]
      ring
    obtain ⟨s, hs⟩ := exists_mem_axisInterval (fun ν ↦ (xs ν : ℝ)) ha (x := X) (μ := μ)
      (y := C.point t + periodShift n k) fun ν hν ↦ by
        rw [Pi.add_apply, C.point_of_no_corner hex ht, orientVec_apply_ne _ hν, periodShift,
          Int.cast_zero, mul_zero, add_zero]
        exact_mod_cast (hX ν hν).symm
    refine ⟨X, μ, s, s + 1, by omega, hs, fun p hp ↦ C.cast_mem_sites_of_no_corner hex
      (k := k) fun ν hν ↦ ?_⟩
    have h : (xs ν : ℝ) + a * p ν = xs ν + a * X ν := hp.1 ν hν
    rw [← hX ν hν]
    exact_mod_cast h

/-- **[WL] `lem:separation`(ii)**, on the unfoldings, in the form of
[WL] `prop:loops-on-torus`(iv): if two loops on the torus without a common site have all their
corners in `x_* + a ℤ⁴`, and each has a site in this set (read on the lifts), where `a ≥ 1`
divides `n`, then every point of the unfolding of the first is at `ℓ^∞`-distance at least `a`
from every point of the unfolding of the second.  For a loop with corners the hypothesis on a
site follows from that on the corners. -/
theorem le_dist_of_dvd [NeZero n] {C' : Loop n} (hdisj : ∀ x ∈ C.sites, x ∉ C'.sites) {a : ℕ}
    (ha : 0 < a) (hn : a ∣ n) (xs : Fin 4 → ℤ)
    (hcorner : ∀ i, C.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ)
    (hcorner' : ∀ i, C'.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C'.liftSite i μ - xs μ)
    (hsite : ∃ i, ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ)
    (hsite' : ∃ i, ∀ μ, (a : ℤ) ∣ C'.liftSite i μ - xs μ) {t t' : ℝ} (ht : 0 ≤ t)
    (ht' : 0 ≤ t') (k k' : Fin 4 → ℤ) :
    (a : ℝ) ≤ dist (C.point t + periodShift n k) (C'.point t' + periodShift n k') := by
  obtain ⟨X, μ, s, s', hs, hx, hlat⟩ := C.exists_axisInterval_of_dvd ha hn xs hcorner hsite ht k
  obtain ⟨X', μ', u, u', hu, hy, hlat'⟩ :=
    C'.exists_axisInterval_of_dvd ha hn xs hcorner' hsite' ht' k'
  rcases exists_lattice_point_or_le_dist _ a hs hu hx hy with ⟨p, hp, hp'⟩ | hd
  · exact (hdisj _ (hlat p hp) (hlat' p hp')).elim
  · exact hd

/-- **[WL] `lem:separation`(ii)** in the form of [WL] `prop:loops-on-torus`(iv): if two loops
on the torus without a common site have all their corners in `p_N(x_* + a ℤ⁴)`, and each has a
site in this set (read on the lifts), where `a ≥ 1` divides `N = n`, then the periodic distance
between `|C|` and `|C'|` is at least `a`. -/
theorem le_torusDist_of_dvd [NeZero n] {C' : Loop n} (hdisj : ∀ x ∈ C.sites, x ∉ C'.sites)
    {a : ℕ} (ha : 0 < a) (hn : a ∣ n) (xs : Fin 4 → ℤ)
    (hcorner : ∀ i, C.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ)
    (hcorner' : ∀ i, C'.IsCornerAt i → ∀ μ, (a : ℤ) ∣ C'.liftSite i μ - xs μ)
    (hsite : ∃ i, ∀ μ, (a : ℤ) ∣ C.liftSite i μ - xs μ)
    (hsite' : ∃ i, ∀ μ, (a : ℤ) ∣ C'.liftSite i μ - xs μ) {t t' : ℝ} (ht : 0 ≤ t)
    (ht' : 0 ≤ t') : (a : ℝ) ≤ torusDist n (C.point t) (C'.point t') := by
  obtain ⟨k, hk⟩ := exists_dist_le_torusDist (n := n) (C.point t) (C'.point t')
  have h := le_dist_of_dvd hdisj ha hn xs hcorner hcorner' hsite hsite' ht ht' 0 k
  rw [periodShift_zero, add_zero] at h
  exact h.trans hk

end Loop

end WilsonLoop

end CoreLean
