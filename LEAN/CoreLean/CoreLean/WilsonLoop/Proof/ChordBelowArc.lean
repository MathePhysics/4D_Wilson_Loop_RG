import CoreLean.WilsonLoop.Proof.Lift

/-!
# The distance on the torus is at most the distance along the loop

This file proves [WL] `eq:chord-below-arc` in the form of [WL] `prop:loops-on-torus`(iii): for
two points of a loop on the torus, the periodic `ℓ^∞`-distance is at most the length of the
shorter of the two arcs which join them,

`|x - y|_N ≤ d_C(x, y) ≤ P(C) / 2`.

"Along an arc every coordinate changes by at most the length of the arc" ([WL] l.314): the lift
of the loop is parametrised by arc length and is `1`-Lipschitz, and after one turn it returns to
its initial point translated by a period of the torus.

## Main results

* `CoreLean.WilsonLoop.Loop.abs_point_sub_le`: the lift is `1`-Lipschitz in each coordinate.
* `CoreLean.WilsonLoop.Loop.exists_winding`, `CoreLean.WilsonLoop.Loop.point_add_perimeter`:
  after one turn the lift is translated by `n` times the winding vector.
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

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- The displacement of an orientation has coordinates of modulus at most `1`. -/
theorem abs_orientVec_le (o : Fin 4 × Bool) (μ : Fin 4) : |(orientVec o μ : ℝ)| ≤ 1 := by
  unfold orientVec
  by_cases h : μ = o.1 <;> cases o.2 <;> simp [h]

/-- The periodic distance is at most the `ℓ^∞`-distance. -/
theorem torusDist_le_of_forall {x y : Fin 4 → ℝ} {d : ℝ} (h : ∀ μ, |x μ - y μ| ≤ d) :
    torusDist n x y ≤ d := by
  unfold torusDist
  refine Finset.sup'_le _ _ fun μ _ ↦ le_trans ?_ (h μ)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 := round_le ((x μ - y μ) / n) 0
    rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos hnR, le_div_iff₀ hnR] at h1
    calc |x μ - y μ - n * round ((x μ - y μ) / n)|
        = |(x μ - y μ) / n - round ((x μ - y μ) / n)| * n := by
          rw [← abs_of_pos hnR, ← abs_mul, abs_of_pos hnR]
          congr 1
          field_simp
      _ ≤ |x μ - y μ| := h1

/-- The nearest multiple of `N` is at least as near as any other one. -/
theorem abs_sub_mul_round_div_le (N : ℕ) (d : ℝ) (z : ℤ) :
    |d - N * round (d / N)| ≤ |d - N * z| := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    have key : ∀ z : ℤ, |d - N * z| = N * |d / N - z| := fun z ↦ by
      rw [show d - N * z = N * (d / N - z) by field_simp, abs_mul, abs_of_pos hNR]
    rw [key, key]
    exact mul_le_mul_of_nonneg_left (round_le _ _) hNR.le

/-- The distance to the nearest multiple of `N` is even. -/
theorem abs_neg_sub_mul_round_div (N : ℕ) (d : ℝ) :
    |-d - N * round (-d / N)| = |d - N * round (d / N)| := by
  refine le_antisymm ?_ ?_
  · refine (abs_sub_mul_round_div_le N (-d) (-round (d / N))).trans_eq ?_
    rw [← abs_neg]
    congr 1
    push_cast
    ring
  · refine (abs_sub_mul_round_div_le N d (-round (-d / N))).trans_eq ?_
    rw [← abs_neg]
    congr 1
    push_cast
    ring

/-- The periodic distance is symmetric. -/
theorem torusDist_comm (N : ℕ) (x y : Fin 4 → ℝ) : torusDist N x y = torusDist N y x := by
  unfold torusDist
  congr 1
  funext μ
  rw [← abs_neg_sub_mul_round_div, neg_sub]

/-- The periodic distance of a point to itself vanishes. -/
@[simp]
theorem torusDist_self (N : ℕ) (x : Fin 4 → ℝ) : torusDist N x x = 0 := by
  simp [torusDist]

/-- The periodic distance is at most the `ℓ^∞`-distance. -/
theorem torusDist_le_dist (N : ℕ) (x y : Fin 4 → ℝ) : torusDist N x y ≤ dist x y :=
  torusDist_le_of_forall fun μ ↦ by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist x y μ

/-- The periodic distance does not change when the first point is translated by a period. -/
@[simp]
theorem torusDist_add_periodShift [NeZero n] (x y : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    torusDist n (x + periodShift n k) y = torusDist n x y := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  unfold torusDist
  congr 1
  funext μ
  have h1 : (x μ + n * (k μ : ℝ) - y μ) / n = (x μ - y μ) / n + (k μ : ℤ) := by
    field_simp
    ring
  simp only [Pi.add_apply, periodShift]
  rw [h1, round_add_intCast]
  push_cast
  congr 1
  ring

/-- The periodic distance does not change when the second point is translated by a period. -/
@[simp]
theorem torusDist_add_periodShift_right [NeZero n] (x y : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    torusDist n x (y + periodShift n k) = torusDist n x y := by
  rw [torusDist_comm, torusDist_add_periodShift, torusDist_comm]

/-- The period vectors of a lattice with `r` times as many sites per side, in its own units. -/
theorem periodShift_mul (r n : ℕ) (k : Fin 4 → ℤ) :
    periodShift (r * n) k = (r : ℝ) • periodShift n k := by
  funext μ
  simp only [periodShift, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **The periodic distance scales with the lattice**: on the torus with `r` times as many sites
per side, in units of its own bonds, the distance is `r` times as large. -/
theorem torusDist_smul {r : ℕ} (hr : 0 < r) (N : ℕ) (x y : Fin 4 → ℝ) :
    torusDist (r * N) ((r : ℝ) • x) ((r : ℝ) • y) = r * torusDist N x y := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  unfold torusDist
  rw [Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun d : ℝ ↦ (r : ℝ) * d)
    fun a b ↦ mul_max_of_nonneg a b hrR.le]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, Nat.cast_mul]
  rw [← mul_sub, mul_div_mul_left _ _ hrR.ne', mul_assoc, ← mul_sub, abs_mul, abs_of_pos hrR]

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
changes by at most the length of the arc ([WL] l.314). -/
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

/-- After one turn the lift of a loop returns to its initial point translated by a period of the
torus: `x̃_{i + P} = x̃_i + n w`, with the winding vector `w` of [WL] `def:loop-ensemble`(i). -/
theorem exists_winding [NeZero n] :
    ∃ w : Fin 4 → ℤ, ∀ (i : ℕ) (μ : Fin 4),
      C.liftSite (i + C.perimeter) μ = C.liftSite i μ + n * w μ := by
  have hdvd : ∀ μ, (n : ℤ) ∣ C.liftSite C.perimeter μ - C.liftSite 0 μ := by
    intro μ
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, C.liftSite_cast,
      C.liftSite_cast]
    have e : C.perimeter % C.bonds.length = 0 % C.bonds.length := by simp [perimeter]
    rw [C.getElem_congr (Nat.mod_lt _ C.perimeter_pos) e]
  choose w hw using hdvd
  refine ⟨w, fun i μ ↦ ?_⟩
  have h := congrFun (C.liftSite_add_perimeter' i) μ
  simp only [Pi.add_apply, Pi.sub_apply] at h
  rw [h, hw μ]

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
  obtain ⟨w, hw⟩ := C.exists_winding
  rw [C.perimeter_eq_sum_count]
  refine Finset.even_sum _ fun μ _ ↦ ?_
  have h1 := C.liftSite_perimeter_sub μ
  have h2 := hw 0 μ
  rw [Nat.zero_add] at h2
  have h3 : (C.orients.count (μ, true) : ℤ) - C.orients.count (μ, false) = n * w μ := by
    rw [← h1, h2]
    ring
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

variable {C} in
/-- After one turn the lift of a loop is translated by a period of the torus. -/
theorem point_add_perimeter {w : Fin 4 → ℤ}
    (hw : ∀ (i : ℕ) (μ : Fin 4), C.liftSite (i + C.perimeter) μ = C.liftSite i μ + n * w μ)
    {t : ℝ} (ht : 0 ≤ t) : C.point (t + C.perimeter) = C.point t + periodShift n w := by
  funext μ
  simp only [point, Pi.add_apply, periodShift, Nat.floor_add_natCast ht, Int.fract_add_natCast,
    hw, C.orientAt_add_perimeter]
  push_cast
  ring

/-- **[WL] `eq:chord-below-arc`**, `|x - y|_N ≤ d_C(x, y)`: the periodic `ℓ^∞`-distance of two
points of a loop is at most the length of the shorter of the two arcs which join them
([WL] `prop:loops-on-torus`(iii)). -/
theorem torusDist_point_le_arcDist [NeZero n] {t t' : ℝ} (ht : 0 ≤ t) (htP : t ≤ C.perimeter)
    (ht' : 0 ≤ t') (htP' : t' ≤ C.perimeter) :
    torusDist n (C.point t) (C.point t') ≤ C.arcDist t t' := by
  obtain ⟨w, hw⟩ := C.exists_winding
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
        ← torusDist_add_periodShift (C.point t) (C.point t') w, ← point_add_perimeter hw ht]
      refine torusDist_le_of_forall fun μ ↦ ?_
      exact (C.abs_point_sub_le ht' (by linarith) μ).trans (by linarith)
    · rw [abs_of_nonneg (by linarith : 0 ≤ t - t')]
      rw [← torusDist_add_periodShift_right (C.point t) (C.point t') w,
        ← point_add_perimeter hw ht']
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
  have hw : ∀ (i : ℕ) (μ : Fin 4),
      C.liftSite (i + C.perimeter) μ = C.liftSite i μ + n * (0 : Fin 4 → ℤ) μ := fun i μ ↦ by
    rw [C.liftSite_add_perimeter h]
    simp
  have hper : ∀ u : ℝ, 0 ≤ u → C.point (u + C.perimeter) = C.point u := fun u hu ↦ by
    rw [point_add_perimeter hw hu]
    funext μ
    simp [periodShift]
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
