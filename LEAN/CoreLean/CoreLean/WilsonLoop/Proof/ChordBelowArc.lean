module

public import CoreLean.WilsonLoop.Proof.Lift
public import CoreLean.WilsonLoop.Proof.TorusDist

/-!
# The distance on the torus is at most the distance along the loop

This file proves [WL] `eq:chord-below-arc` in the form of [WL] `prop:loops-on-torus`(iii): for
two points of a loop on the torus, the periodic `ℓ^∞`-distance is at most the length of the
shorter of the two arcs which join them,

`|x - y|_N ≤ d_C(x, y) ≤ P(C) / 2`.

"Along an arc every coordinate changes by at most the length of the arc" ([WL]
`eq:chord-below-arc`): the lift of the loop is parametrised by arc length and is `1`-Lipschitz, and
after one turn it returns to its initial point translated by a period of the torus.

## Main results

* `CoreLean.WilsonLoop.Loop.abs_point_sub_le`: the lift is `1`-Lipschitz in each coordinate.
* `CoreLean.WilsonLoop.Loop.torusDist_point_natCast`: at integer arc lengths the periodic distance
  of the points of two loops is the distance `dinf` of their sites `Loop.siteAt`;
  `CoreLean.WilsonLoop.Loop.dinf_siteAt_le`: the sites `x_a`, `x_b` are at most `b - a` apart.
* `CoreLean.WilsonLoop.Loop.point_add_perimeter`: after one turn the lift is translated by `n`
  times the winding vector.
* `CoreLean.WilsonLoop.Loop.torusDist_point_le_arcDist`: [WL] `eq:chord-below-arc`.
* `CoreLean.WilsonLoop.Loop.even_perimeter`: the perimeter is even if `n` is
  ([WL] `prop:loops-on-torus`(i)).
* `CoreLean.WilsonLoop.Loop.arcDist_le_half`: `d_C ≤ P(C) / 2`.
* `CoreLean.WilsonLoop.Loop.diam_le_half_of_closed`: [WL] `lem:corners`(iv), for a loop whose
  lift is closed; `CoreLean.WilsonLoop.Loop.smallDiameter_of_closed`: such a loop with
  `3 P(C) < 2 n` has small diameter.
* `CoreLean.WilsonLoop.Loop.torusDist_point_le_half`: two points of a loop are at periodic
  distance at most `P(C) / 2`, which gives [WL] `lem:arcs-around-set`(iii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- The displacement of an orientation has coordinates of modulus at most `1`. -/
theorem abs_orientVec_le (o : Fin 4 × Bool) (μ : Fin 4) : |(orientVec o μ : ℝ)| ≤ 1 := by
  unfold orientVec
  by_cases h : μ = o.1 <;> cases o.2 <;> simp [h]

namespace Loop

variable (C : Loop n)

/-- The sites of the lift move by at most one per bond in each coordinate. -/
theorem abs_liftSite_sub_le {a b : ℕ} (hab : a ≤ b) (μ : Fin 4) :
    |(C.liftSite b μ : ℝ) - C.liftSite a μ| ≤ (b : ℝ) - a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    have h := congrFun (C.liftSite_succ b) μ
    simp only [Pi.add_apply] at h
    have h1 := abs_orientVec_le (C.orientAt b) μ
    have h2 := abs_add_le ((C.liftSite b μ : ℝ) - C.liftSite a μ) (orientVec (C.orientAt b) μ : ℝ)
    rw [h]
    push_cast
    have e : (C.liftSite b μ : ℝ) + (orientVec (C.orientAt b) μ : ℝ) - C.liftSite a μ =
        (C.liftSite b μ : ℝ) - C.liftSite a μ + (orientVec (C.orientAt b) μ : ℝ) := by ring
    rw [e]
    linarith

/-- **The lift of a loop is `1`-Lipschitz** in each coordinate: along an arc every coordinate
changes by at most the length of the arc ([WL] `eq:chord-below-arc`). -/
theorem abs_point_sub_le {t t' : ℝ} (ht : 0 ≤ t) (htt' : t ≤ t') (μ : Fin 4) :
    |C.point t' μ - C.point t μ| ≤ t' - t := by
  have ht' : 0 ≤ t' := ht.trans htt'
  have hm1 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  have hm2 : t ≤ (⌊t⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one t).le
  have hm1' : (⌊t'⌋₊ : ℝ) ≤ t' := Nat.floor_le ht'
  have hm2' : t' ≤ (⌊t'⌋₊ : ℝ) + 1 := (Nat.lt_floor_add_one t').le
  have hp := C.point_of_mem_Icc ⌊t⌋₊ hm1 hm2 μ
  have hp' := C.point_of_mem_Icc ⌊t'⌋₊ hm1' hm2' μ
  have hσ := abs_le.1 (abs_orientVec_le (C.orientAt ⌊t⌋₊) μ)
  have hσ' := abs_le.1 (abs_orientVec_le (C.orientAt ⌊t'⌋₊) μ)
  rcases (Nat.floor_le_floor htt').eq_or_lt with heq | hlt
  · -- the two points lie on one bond
    rw [hp', hp, ← heq, abs_le]
    constructor <;> nlinarith
  · -- the first point, the end of its bond, the beginning of the bond of the second point
    have hsucc : (⌊t⌋₊ : ℝ) + 1 ≤ ⌊t'⌋₊ := by exact_mod_cast hlt
    have hmid := abs_le.1 (C.abs_liftSite_sub_le (Nat.succ_le_of_lt hlt) μ)
    have hnext := congrFun (C.liftSite_succ ⌊t⌋₊) μ
    simp only [Pi.add_apply] at hnext
    have hnextR : (C.liftSite (⌊t⌋₊ + 1) μ : ℝ) =
        C.liftSite ⌊t⌋₊ μ + orientVec (C.orientAt ⌊t⌋₊) μ := by exact_mod_cast hnext
    push_cast at hmid
    rw [hp', hp, abs_le]
    constructor <;> nlinarith

/-- **At integer arc lengths the periodic distance of the points of two loops is the distance of
their sites**: the points `x̃_i` and `x̃'_j` lie over the sites `x_i` and `x'_j`. -/
theorem torusDist_point_natCast [NeZero n] (C' : Loop n) (i j : ℕ) :
    torusDist n (C.point i) (C'.point j) = Blocks.dinf (C.siteAt i) (C'.siteAt j) := by
  have hp : ∀ (D : Loop n) (k : ℕ), D.point k = fun μ ↦ ((D.liftSite k μ : ℤ) : ℝ) :=
    fun D k ↦ funext fun μ ↦ by simp [Loop.point]
  rw [hp, hp, torusDist_intCast_eq_dinf, C.cast_liftSite_eq_siteAt, C'.cast_liftSite_eq_siteAt]

/-- **[WL] `eq:chord-below-arc` for the sites**: the sites `x_a` and `x_b`, `a ≤ b`, of a loop are
at `ℓ^∞`-distance at most `b - a`. -/
theorem dinf_siteAt_le [NeZero n] {a b : ℕ} (hab : a ≤ b) :
    Blocks.dinf (C.siteAt a) (C.siteAt b) ≤ b - a := by
  have h : (Blocks.dinf (C.siteAt a) (C.siteAt b) : ℝ) ≤ (b : ℝ) - a := by
    rw [← C.torusDist_point_natCast C]
    refine torusDist_le_of_forall fun μ ↦ ?_
    rw [abs_sub_comm]
    exact C.abs_point_sub_le (Nat.cast_nonneg a) (by exact_mod_cast hab) μ
  rw [← Nat.cast_sub hab] at h
  exact_mod_cast h

/-- After one turn the lift of a loop is translated by `x̃_P - x̃_0`. -/
theorem point_add_perimeter' {t : ℝ} (ht : 0 ≤ t) (μ : Fin 4) :
    C.point (t + C.perimeter) μ =
      C.point t μ + ((C.liftSite C.perimeter μ - C.liftSite 0 μ : ℤ) : ℝ) := by
  have h := congrFun (C.liftSite_add_perimeter' ⌊t⌋₊) μ
  simp only [Pi.add_apply, Pi.sub_apply] at h
  simp only [point, Nat.floor_add_natCast ht, Int.fract_add_natCast, h, C.orientAt_add_perimeter]
  push_cast
  ring

/-- After one turn the lift of a loop is translated by a period of the torus:
`x̃(t + P) = x̃(t) + n w(C)`, with the winding vector `w(C)` of
[WL] `def:loop-ensemble`(i). -/
theorem point_add_perimeter [NeZero n] {t : ℝ} (ht : 0 ≤ t) :
    C.point (t + C.perimeter) = C.point t + periodShift n C.winding := by
  funext μ
  rw [C.point_add_perimeter' ht, ← C.natCast_mul_winding]
  simp [periodShift]

/-- The lift of a loop which does not wind around the torus is periodic. -/
theorem point_add_perimeter_of_closed (h : C.liftSite C.perimeter = C.liftSite 0) {t : ℝ}
    (ht : 0 ≤ t) : C.point (t + C.perimeter) = C.point t := by
  funext μ
  rw [C.point_add_perimeter' ht, h]
  simp

/-- The perimeter is the sum of the numbers of the bonds of the eight orientations. -/
theorem perimeter_eq_sum_count :
    C.perimeter = ∑ μ : Fin 4, (C.orients.count (μ, true) + C.orients.count (μ, false)) := by
  have h : ∑ o : Fin 4 × Bool, (C.orients : Multiset (Fin 4 × Bool)).count o =
      Multiset.card (C.orients : Multiset (Fin 4 × Bool)) :=
    Multiset.sum_count_eq_card fun a _ ↦ Finset.mem_univ a
  simp only [Multiset.coe_count, Multiset.coe_card, Fintype.sum_prod_type, Fintype.sum_bool]
    at h
  rw [h]
  simp [orients, perimeter]

/-- **[WL] `prop:loops-on-torus`(i)**: on a torus with an even number of sites per side the
perimeter of a loop is even. -/
theorem even_perimeter [NeZero n] (hn : Even n) : Even C.perimeter := by
  rw [C.perimeter_eq_sum_count]
  refine Finset.even_sum _ fun μ _ ↦ ?_
  have h3 : (C.orients.count (μ, true) : ℤ) - C.orients.count (μ, false) = n * C.winding μ := by
    rw [← C.liftSite_perimeter_sub μ, C.natCast_mul_winding]
  have h4 : Even ((C.orients.count (μ, true) : ℤ) - C.orients.count (μ, false)) := by
    rw [h3]
    exact (Int.even_natCast n |>.2 hn).mul_right _
  have h5 : Even ((C.orients.count (μ, true) : ℤ) + C.orients.count (μ, false)) := by
    have e : (C.orients.count (μ, true) : ℤ) + C.orients.count (μ, false) =
        (C.orients.count (μ, true) : ℤ) - C.orients.count (μ, false) +
          2 * C.orients.count (μ, false) := by ring
    rw [e]
    exact h4.add (even_two_mul _)
  exact_mod_cast h5

/-- **[WL] `eq:chord-below-arc`**, `|x - y|_N ≤ d_C(x, y)`: the periodic `ℓ^∞`-distance of two
points of a loop is at most the length of the shorter of the two arcs which join them
([WL] `prop:loops-on-torus`(iii)). -/
theorem torusDist_point_le_arcDist [NeZero n] {t t' : ℝ} (ht : 0 ≤ t) (htP : t ≤ C.perimeter)
    (ht' : 0 ≤ t') (htP' : t' ≤ C.perimeter) :
    torusDist n (C.point t) (C.point t') ≤ C.arcDist t t' := by
  unfold arcDist
  refine le_min ?_ ?_
  · -- the arc from `t` to `t'`
    refine torusDist_le_of_forall fun μ ↦ ?_
    rcases le_total t t' with h | h
    · rw [abs_sub_comm, abs_sub_comm t t', abs_of_nonneg (by linarith : 0 ≤ t' - t)]
      exact C.abs_point_sub_le ht h μ
    · rw [abs_of_nonneg (by linarith : 0 ≤ t - t')]
      exact C.abs_point_sub_le ht' h μ
  · -- the other arc, through the end of the turn
    rcases le_total t t' with h | h
    · rw [abs_sub_comm t t', abs_of_nonneg (by linarith : 0 ≤ t' - t),
        ← torusDist_add_periodShift (C.point t) (C.point t') C.winding,
        ← C.point_add_perimeter ht]
      refine torusDist_le_of_forall fun μ ↦ ?_
      exact (C.abs_point_sub_le ht' (by linarith) μ).trans (by linarith)
    · rw [abs_of_nonneg (by linarith : 0 ≤ t - t')]
      rw [← torusDist_add_periodShift_right (C.point t) (C.point t') C.winding,
        ← C.point_add_perimeter ht']
      refine torusDist_le_of_forall fun μ ↦ ?_
      have := C.abs_point_sub_le ht (by linarith : t ≤ t' + C.perimeter) μ
      rw [abs_sub_comm] at this
      linarith

/-- `d_C(x, y) ≤ P(C) / 2` ([WL] `eq:chord-below-arc`). -/
theorem arcDist_le_half (t t' : ℝ) : C.arcDist t t' ≤ (C.perimeter : ℝ) / 2 := by
  unfold arcDist
  rcases le_total |t - t'| ((C.perimeter : ℝ) / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- Two points of a loop are at periodic `ℓ^∞`-distance at most `P(C) / 2`.  If
`4 Λ D ≥ P(C)`, every point of the loop is therefore within the distance `2 Λ D` of every other
([WL] `lem:arcs-around-set`(iii)). -/
theorem torusDist_point_le_half [NeZero n] {t t' : ℝ} (ht : 0 ≤ t) (htP : t ≤ C.perimeter)
    (ht' : 0 ≤ t') (htP' : t' ≤ C.perimeter) :
    torusDist n (C.point t) (C.point t') ≤ (C.perimeter : ℝ) / 2 :=
  (C.torusDist_point_le_arcDist ht htP ht' htP').trans (C.arcDist_le_half t t')

/-! ### Loops whose lift is closed ([WL] `lem:corners`(iv)) -/

/-- For a loop whose lift is closed, the `ℓ^∞`-distance of two points of the lift is at most the
length of the shorter of the two arcs between them ([WL] `eq:chord-below-arc`). -/
theorem dist_point_le_arcDist_of_closed (h : C.liftSite C.perimeter = C.liftSite 0) {t t' : ℝ}
    (ht : 0 ≤ t) (htP : t ≤ C.perimeter) (ht' : 0 ≤ t') (htP' : t' ≤ C.perimeter) :
    dist (C.point t) (C.point t') ≤ C.arcDist t t' := by
  have hper : ∀ u : ℝ, 0 ≤ u → C.point (u + C.perimeter) = C.point u := fun u hu ↦
    C.point_add_perimeter_of_closed h hu
  have hP : (0 : ℝ) ≤ C.perimeter := Nat.cast_nonneg _
  unfold arcDist
  refine le_min ?_ ?_
  · refine (dist_pi_le_iff (abs_nonneg _)).2 fun μ ↦ ?_
    rw [Real.dist_eq]
    rcases le_total t t' with hle | hle
    · rw [abs_sub_comm, abs_sub_comm t t', abs_of_nonneg (by linarith : 0 ≤ t' - t)]
      exact C.abs_point_sub_le ht hle μ
    · rw [abs_of_nonneg (by linarith : 0 ≤ t - t')]
      exact C.abs_point_sub_le ht' hle μ
  · rcases le_total t t' with hle | hle
    · rw [abs_sub_comm t t', abs_of_nonneg (by linarith : 0 ≤ t' - t)]
      refine (dist_pi_le_iff (by linarith)).2 fun μ ↦ ?_
      rw [Real.dist_eq, ← hper t ht]
      exact (C.abs_point_sub_le ht' (by linarith) μ).trans (by linarith)
    · rw [abs_of_nonneg (by linarith : 0 ≤ t - t')]
      refine (dist_pi_le_iff (by linarith)).2 fun μ ↦ ?_
      rw [Real.dist_eq, ← hper t' ht', abs_sub_comm]
      exact (C.abs_point_sub_le ht (by linarith) μ).trans (by linarith)

/-- **[WL] `lem:corners`(iv)**, `diam(C) ≤ P(C)/2`, for a loop whose lift is closed: the
`ℓ^∞`-diameter of the lift is at most half the perimeter. -/
theorem diam_le_half_of_closed (h : C.liftSite C.perimeter = C.liftSite 0) :
    Metric.diam (C.point '' Set.Icc (0 : ℝ) (C.perimeter : ℝ)) ≤ (C.perimeter : ℝ) / 2 := by
  refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
  rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
  exact (C.dist_point_le_arcDist_of_closed h ht.1 ht.2 ht'.1 ht'.2).trans
    (C.arcDist_le_half t t')

/-- A loop whose lift is closed and whose perimeter satisfies `3 P(C) < 2 n` has small diameter
([WL] `def:loop-ensemble`(ii)). -/
theorem smallDiameter_of_closed (h : C.liftSite C.perimeter = C.liftSite 0)
    (hP : 3 * (C.perimeter : ℝ) < 2 * n) : C.SmallDiameter :=
  ⟨h, by linarith [C.diam_le_half_of_closed h]⟩

end Loop

end WilsonLoop

end CoreLean
