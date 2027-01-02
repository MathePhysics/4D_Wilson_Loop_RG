module

public import CoreLean.WilsonLoop.ForMathlib.Data.List.CyclicTurns
public import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.ValMinAbs
public import CoreLean.WilsonLoop.Proof.RefineLift
import CoreLean.WilsonLoop.Proof.LoopLiftComparison

/-!
# Elementary loops: squares and axis circuits — [WL] `eq:recover-step`

The recovery of the step factor in [WL] (the paragraph "Recovery of the step factor" before
`eq:recover-step`) reads the ratios of conditional words on two families of loops: the squares
of sides `m d` in a coordinate plane, and the straight loop of one orientation which winds once
around the torus.  It also dilates a loop and its torus by `L^m`, which in Lean is
`Loop.refine`.  This file constructs the two families and computes the orientations and the
corners of all three, the data on which the exponent `Σ_v N_v a_v + Σ_c ζ_{v_c,w_c}` of a ratio
depends.

## Main definitions

* `CoreLean.WilsonLoop.Loop.square μ ν s n`: the square of side `s` at the origin of the torus
  with `n` sites per side, traversed in the orientations `+μ, +ν, -μ, -ν`, for `μ ≠ ν` and
  `1 ≤ s < n`.
* `CoreLean.WilsonLoop.Loop.axis μ n`: the straight loop of orientation `+μ` through the origin,
  which winds once around the torus, for `n ≥ 3`.

## Main statements

* `CoreLean.WilsonLoop.Loop.corners_eq_cyclicTurns`: the corners of a loop are the cyclic turns
  of its orientations (`List.cyclicTurns`).
* `CoreLean.WilsonLoop.Loop.orients_refine`, `CoreLean.WilsonLoop.Loop.corners_refine`: a loop
  read on a finer lattice has every orientation `r` times and the same corners.
* `CoreLean.WilsonLoop.Loop.orients_square`, `CoreLean.WilsonLoop.Loop.corners_square`: the
  square has `s` bonds of each of its four orientations and four corners which do not depend on
  `s`.
* `Loop.perimeter_square`, `Loop.cornerIsolation_square` give `4s` on every cover
  and `s/2` when `3s < n`, respectively.
* `CoreLean.WilsonLoop.Loop.orients_axis`, `CoreLean.WilsonLoop.Loop.corners_axis`: the axis
  loop has `n` bonds of the orientation `+μ` and no corner.
* `CoreLean.WilsonLoop.Loop.sum_map_orients_eq_sum_count`,
  `CoreLean.WilsonLoop.Loop.count_orients_sub_count`: a sum over the bonds by the numbers
  `N_v(C)`, and `N_{+μ}(C) - N_{-μ}(C) = n w_μ(C)` with the winding `w(C)`.
* `CoreLean.WilsonLoop.Loop.sum_map_orients_refine`,
  `CoreLean.WilsonLoop.Loop.sum_map_orients_square`,
  `CoreLean.WilsonLoop.Loop.sum_map_orients_axis`: the sums over the bonds of the three families.
* `CoreLean.WilsonLoop.Loop.two_le_size`: a torus which carries a loop has at least two sites per
  side.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`: `def:loop-ensemble`,
  `sec:coefficients` (the squares `C'`), the paragraph before `eq:recover-step`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

namespace Loop

/-- The corners of a loop are the cyclic turns of its orientations (the definition). -/
theorem corners_eq_cyclicTurns (C : Loop n) : C.corners = C.orients.cyclicTurns :=
  rfl

/-- A torus which carries a loop has at least two sites per side: on the torus with one site
there is one site, and a loop visits at least three. -/
theorem two_le_size [NeZero n] (C : Loop n) : 2 ≤ n := by
  by_contra h
  have hn : n = 1 := by have := NeZero.ne n; omega
  subst hn
  have := C.nodup.length_le_card
  simp only [List.length_map, Fintype.card_pi, ZMod.card, Finset.prod_const_one] at this
  have := C.three_le
  omega

/-- A sum over the bonds of a loop, by the numbers `N_v(C)` of its bonds of each orientation:
`Σ_b f(v_b) = Σ_μ (N_{+μ}(C) f(+μ) + N_{-μ}(C) f(-μ))`. -/
theorem sum_map_orients_eq_sum_count {M : Type*} [AddCommMonoid M] (C : Loop n)
    (f : Fin 4 × Bool → M) :
    (C.orients.map f).sum = ∑ μ,
      (C.orients.count (μ, true) • f (μ, true) + C.orients.count (μ, false) • f (μ, false)) := by
  rw [Finset.sum_list_map_count]
  refine (Finset.sum_subset (Finset.subset_univ _) fun v _ hv ↦ ?_).trans ?_
  · rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.2 hv), zero_smul]
  · rw [Fintype.sum_prod_type]
    simp [add_comm]

/-- **The winding counts the excess of the forward bonds** ([WL] `rem:winding`):
`N_{+μ}(C) - N_{-μ}(C) = n w_μ(C)`. -/
theorem count_orients_sub_count [NeZero n] (C : Loop n) (μ : Fin 4) :
    (C.orients.count (μ, true) : ℤ) - C.orients.count (μ, false) = n * C.winding μ := by
  rw [← C.liftSite_perimeter_sub μ, C.natCast_mul_winding]

/-! ### A loop read on a finer lattice -/

section Refine

variable [NeZero n] (C : Loop n) (r : ℕ) (hr : 0 < r)

/-- **The orientations of a loop read on a finer lattice**: every orientation `r` times. -/
theorem orients_refine :
    (C.refine r hr).orients = C.orients.flatMap fun v ↦ List.replicate r v := by
  simp only [orients, refine, refinePath, List.map_flatMap, map_orient_refineBond,
    List.flatMap_map]

/-- A loop read on a finer lattice has `r` times as many bonds of each orientation. -/
theorem count_orients_refine (v : Fin 4 × Bool) :
    (C.refine r hr).orients.count v = r * C.orients.count v := by
  rw [orients_refine]
  induction C.orients with
  | nil => simp
  | cons w l ih =>
    rw [List.flatMap_cons, List.count_append, ih, List.count_replicate, List.count_cons]
    by_cases h : w = v <;> simp [h, mul_add, add_comm]

/-- A sum over the bonds of a loop read on a finer lattice is `r` times the sum over the bonds of
the loop. -/
theorem sum_map_orients_refine {M : Type*} [AddCommMonoid M] (f : Fin 4 × Bool → M) :
    ((C.refine r hr).orients.map f).sum = r • (C.orients.map f).sum := by
  rw [orients_refine, List.sum_map_flatMap_replicate]

/-- **The corners of a loop read on a finer lattice are the corners of the loop**, in the same
order ([WL] `eq:lengths-at-step`: the lengths scale, the corners do not change). -/
theorem corners_refine : (C.refine r hr).corners = C.corners := by
  rw [corners_eq_cyclicTurns, corners_eq_cyclicTurns, orients_refine,
    List.cyclicTurns_flatMap_replicate hr]

end Refine

/-! ### The square -/

section Square

variable (μ ν : Fin 4)

/-- The site with the coordinates `a` in the direction `μ` and `b` in the direction `ν`, and `0` in
the other directions, for `μ ≠ ν`. -/
def planeSite (a b : ℤ) : Site n :=
  Pi.single μ (a : ZMod n) + Pi.single ν (b : ZMod n)

variable {μ ν}

theorem planeSite_apply_left (h : μ ≠ ν) (a b : ℤ) : (planeSite μ ν a b : Site n) μ = a := by
  simp [planeSite, h]

theorem planeSite_apply_right (h : μ ≠ ν) (a b : ℤ) : (planeSite μ ν a b : Site n) ν = b := by
  simp [planeSite, h.symm]

theorem planeSite_add_unit_left (a b : ℤ) :
    (planeSite μ ν a b : Site n) + unit n μ = planeSite μ ν (a + 1) b := by
  funext κ
  simp only [planeSite, unit, Pi.add_apply, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

theorem planeSite_add_unit_right (a b : ℤ) :
    (planeSite μ ν a b : Site n) + unit n ν = planeSite μ ν a (b + 1) := by
  funext κ
  simp only [planeSite, unit, Pi.add_apply, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

theorem planeSite_sub_unit_left (a b : ℤ) :
    (planeSite μ ν a b : Site n) - unit n μ = planeSite μ ν (a - 1) b := by
  funext κ
  simp only [planeSite, unit, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

theorem planeSite_sub_unit_right (a b : ℤ) :
    (planeSite μ ν a b : Site n) - unit n ν = planeSite μ ν a (b - 1) := by
  funext κ
  simp only [planeSite, unit, Pi.add_apply, Pi.sub_apply, Pi.single_apply]
  split_ifs <;> push_cast <;> ring

/-- The bonds of the square of side `s`: `s` bonds of each of the orientations `+μ, +ν, -μ, -ν`,
from the origin. -/
def squareBonds (s : ℕ) : List (Bond n) :=
  (List.range s).map (fun i ↦ ⟨planeSite μ ν i 0, μ, true⟩) ++
    (List.range s).map (fun i ↦ ⟨planeSite μ ν s i, ν, true⟩) ++
    (List.range s).map (fun i ↦ ⟨planeSite μ ν (s - i) s, μ, false⟩) ++
    (List.range s).map (fun i ↦ ⟨planeSite μ ν 0 (s - i), ν, false⟩)

/-- The bonds of the square form a closed path from the origin. -/
theorem isPathFromTo_squareBonds (s : ℕ) :
    IsPathFromTo (planeSite μ ν 0 0 : Site n) (squareBonds (μ := μ) (ν := ν) s)
      (planeSite μ ν 0 0) := by
  have h₁ := isPathFromTo_map_range (fun i : ℕ ↦ (⟨planeSite μ ν i 0, μ, true⟩ : Bond n))
    (fun j ↦ by simp [Bond.plus, planeSite_add_unit_left]) s
  have h₂ := isPathFromTo_map_range (fun i : ℕ ↦ (⟨planeSite μ ν s i, ν, true⟩ : Bond n))
    (fun j ↦ by simp [Bond.plus, planeSite_add_unit_right]) s
  have h₃ := isPathFromTo_map_range (fun i : ℕ ↦ (⟨planeSite μ ν (s - i) s, μ, false⟩ : Bond n))
    (fun j ↦ by simp [Bond.plus, planeSite_sub_unit_left, sub_sub]) s
  have h₄ := isPathFromTo_map_range (fun i : ℕ ↦ (⟨planeSite μ ν 0 (s - i), ν, false⟩ : Bond n))
    (fun j ↦ by simp [Bond.plus, planeSite_sub_unit_right, sub_sub]) s
  simp only [Nat.cast_zero, sub_zero, sub_self] at h₁ h₂ h₃ h₄
  exact ((h₁.append h₂).append h₃).append h₄

/-- The coordinates in the plane of `μ, ν` of the initial sites of the bonds of the square of
side `s`. -/
def squareCoords (s : ℕ) : List (ℤ × ℤ) :=
  (List.range s).map (fun i : ℕ ↦ ((i : ℤ), (0 : ℤ))) ++
    (List.range s).map (fun i : ℕ ↦ ((s : ℤ), (i : ℤ))) ++
    (List.range s).map (fun i : ℕ ↦ ((s : ℤ) - i, (s : ℤ))) ++
    (List.range s).map (fun i : ℕ ↦ ((0 : ℤ), (s : ℤ) - i))

theorem map_site_squareBonds (s : ℕ) :
    (squareBonds (μ := μ) (ν := ν) s).map Bond.site =
      (squareCoords s).map fun c ↦ (planeSite μ ν c.1 c.2 : Site n) := by
  simp [squareBonds, squareCoords, Function.comp_def]

theorem nodup_squareCoords (s : ℕ) : (squareCoords s).Nodup := by
  simp only [squareCoords, List.nodup_append, List.mem_append, List.mem_map, List.mem_range]
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  all_goals first
    | exact List.nodup_range.map fun i j h ↦ by simp only [Prod.ext_iff] at h; omega
    | (rintro _ ha _ ⟨j, hj, rfl⟩ h; simp only [Prod.ext_iff] at h ha; grind)

theorem bounds_of_mem_squareCoords {s : ℕ} {c : ℤ × ℤ} (hc : c ∈ squareCoords s) :
    0 ≤ c.1 ∧ c.1 ≤ s ∧ 0 ≤ c.2 ∧ c.2 ≤ s := by
  simp only [squareCoords, List.mem_append, List.mem_map, List.mem_range] at hc
  rcases hc with ((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩ <;>
    simp only <;> omega

/-- The bonds of the square visit no site twice, for `s < n`. -/
theorem nodup_map_site_squareBonds (h : μ ≠ ν) {s : ℕ} (hs : s < n) :
    ((squareBonds (μ := μ) (ν := ν) s).map Bond.site : List (Site n)).Nodup := by
  rw [map_site_squareBonds]
  refine (nodup_squareCoords s).map_on fun x hx y hy hxy ↦ ?_
  have bx := bounds_of_mem_squareCoords hx
  have bby := bounds_of_mem_squareCoords hy
  have h₁ := congrFun hxy μ
  have h₂ := congrFun hxy ν
  simp only [planeSite_apply_left h, planeSite_apply_right h] at h₁ h₂
  exact Prod.ext ((ZMod.intCast_eq_intCast_iff_of_abs_sub_lt (abs_lt.2 ⟨by omega, by omega⟩)).1 h₁)
    ((ZMod.intCast_eq_intCast_iff_of_abs_sub_lt (abs_lt.2 ⟨by omega, by omega⟩)).1 h₂)

variable (μ ν) in
/-- **The square of side `s`** at the origin of the torus with `n` sites per side, in the plane of
the directions `μ ≠ ν`: `s` bonds of each of the orientations `+μ, +ν, -μ, -ν`, for `1 ≤ s < n`
([WL] `sec:coefficients`, the squares `C'`; the paragraph before `eq:recover-step`). -/
def square (h : μ ≠ ν) (s : ℕ) (hs : 0 < s) (hsn : s < n) : Loop n where
  bonds := squareBonds (μ := μ) (ν := ν) s
  three_le := by simp [squareBonds]; omega
  closed := (isPathFromTo_squareBonds s).closed
  nodup := nodup_map_site_squareBonds h hsn

/-- The orientations of the square: `s` times each of `+μ, +ν, -μ, -ν`. -/
theorem orients_square (h : μ ≠ ν) {s : ℕ} (hs : 0 < s) (hsn : s < n) :
    (square μ ν h s hs hsn).orients =
      [(μ, true), (ν, true), (μ, false), (ν, false)].flatMap fun v ↦ List.replicate s v := by
  simp [square, orients, squareBonds, Bond.orient, Function.comp_def]

/-- A sum over the bonds of the square: `s (f(+μ) + f(+ν) + f(-μ) + f(-ν))`. -/
theorem sum_map_orients_square {M : Type*} [AddCommMonoid M] (h : μ ≠ ν) {s : ℕ} (hs : 0 < s)
    (hsn : s < n) (f : Fin 4 × Bool → M) :
    ((square μ ν h s hs hsn).orients.map f).sum =
      s • (f (μ, true) + f (ν, true) + f (μ, false) + f (ν, false)) := by
  rw [orients_square, List.sum_map_flatMap_replicate]
  simp [add_assoc]

/-- **The corners of the square** do not depend on its side: `(+μ, +ν)`, `(+ν, -μ)`, `(-μ, -ν)`
and `(-ν, +μ)`. -/
theorem corners_square (h : μ ≠ ν) {s : ℕ} (hs : 0 < s) (hsn : s < n) :
    (square μ ν h s hs hsn).corners =
      [((μ, true), (ν, true)), ((ν, true), (μ, false)), ((μ, false), (ν, false)),
        ((ν, false), (μ, true))] := by
  rw [corners_eq_cyclicTurns, orients_square, List.cyclicTurns_flatMap_replicate hs]
  simp [List.cyclicTurns, h, h.symm]

/-- The square of side `s` in the comparison before [WL] `eq:recover-step` has `4s` bonds. -/
theorem perimeter_square (h : μ ≠ ν) {s : ℕ} (hs : 0 < s) (hsn : s < n) :
    (square μ ν h s hs hsn).perimeter = 4 * s := by
  simp only [perimeter, square, squareBonds, List.length_append, List.length_map, List.length_range]
  omega

private theorem liftSite_perimeter_square (h : μ ≠ ν) {s : ℕ} (hs : 0 < s) (hsn : s < n) :
    (square μ ν h s hs hsn).liftSite (square μ ν h s hs hsn).perimeter =
      (square μ ν h s hs hsn).liftSite 0 := by
  funext ρ
  rw [← sub_eq_zero, liftSite_perimeter_sub, ← sum_orientVec_apply, sum_map_orients_square]
  simp [orientVec, add_assoc]

private theorem point_sub_mem_Icc_square_one (h : μ ≠ ν) (hn : 1 < n) (t : ℝ) (ρ : Fin 4) :
    (square μ ν h 1 one_pos hn).point t ρ -
      ((square μ ν h 1 one_pos hn).liftSite 0 ρ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
  let U := square μ ν h 1 one_pos hn
  have hP : U.perimeter = 4 := (perimeter_square h one_pos hn).trans (mul_one _)
  have ho : U.orients = [(μ, true), (ν, true), (μ, false), (ν, false)] := by
    simp [U, orients_square]
  have hc := liftSite_perimeter_square h one_pos hn
  change U.point t ρ - (U.liftSite 0 ρ : ℝ) ∈ _
  rw [point, ← U.liftSite_mod_perimeter hc, ← U.orientAt_mod_perimeter, hP]
  have hi : ⌊t⌋₊ % 4 < 4 := Nat.mod_lt _ (by norm_num)
  generalize ⌊t⌋₊ % 4 = i at hi ⊢
  have h₀ := Int.fract_nonneg t
  have h₁ := (Int.fract_lt_one t).le
  simp only [liftSite, Pi.add_apply, Finset.range_zero, Finset.sum_empty, Pi.zero_apply,
    add_zero, Int.cast_add, add_assoc, add_sub_cancel_left]
  interval_cases i <;> by_cases hμ : ρ = μ <;> by_cases hν : ρ = ν <;>
    simp [Finset.sum_range_succ, orientAt, ho, hP, orientVec, hμ, hν, h, h.symm, h₀, h₁]

/-- The isolation of a square of small diameter is half its side ([WL] `eq:corner-isolation`,
`eq:torus-lengths`, `prop:loops-on-torus`(vii)). The lift has diameter at most `s` by comparison
with a refined unit square. The side need not divide the period. -/
theorem cornerIsolation_square (h : μ ≠ ν) {s : ℕ} (hs : 0 < s) (hsn : s < n)
    (hwide : 3 * s < n) :
    (square μ ν h s hs hsn).cornerIsolation = (s : ℝ) / 2 := by
  let C := square μ ν h s hs hsn
  have hn : 1 < n := by omega
  let U := square μ ν h 1 one_pos hn
  have : NeZero n := ⟨by omega⟩
  have : NeZero s := ⟨hs.ne'⟩
  have ho : C.orients = (U.refine s hs).orients := by
    rw [orients_refine]
    simp [C, U, orients_square]
  have hc := liftSite_perimeter_square h hs hsn
  have hd : C.liftDiam ≤ s := by
    rw [liftDiam_eq_of_orients_eq ho]
    refine Metric.diam_le_of_forall_dist_le (Nat.cast_nonneg _) ?_
    rintro _ ⟨t, ht, rfl⟩ _ ⟨t', ht', rfl⟩
    rw [U.point_refine_eq s hs ht.1, U.point_refine_eq s hs ht'.1, dist_smul₀, Real.norm_natCast]
    refine mul_le_of_le_one_right (Nat.cast_nonneg _) ((dist_pi_le_iff zero_le_one).2 fun ρ ↦ ?_)
    rw [Real.dist_eq, abs_le]
    have hu := point_sub_mem_Icc_square_one h hn (t / s) ρ
    have hv := point_sub_mem_Icc_square_one h hn (t' / s) ρ
    constructor <;> linarith only [hu.1, hu.2, hv.1, hv.2]
  have hC : C.SmallDiameter := smallDiameter_iff.2 ⟨hc,
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 3)).trans_lt (by exact_mod_cast hwide)⟩
  have hD := smallDiameter_of_orients_eq ho hC
    (hC.2.trans_le (by exact_mod_cast Nat.le_mul_of_pos_left n hs))
  refine le_antisymm ?_ ?_
  · unfold cornerIsolation
    refine (min_le_of_right_le (min_le_right _ _)).trans_eq ?_
    rw [perimeter_square, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · rw [cornerIsolation_eq_of_orients_eq hC hD ho]
    refine le_trans ?_ (U.min_le_cornerIsolation_refine s hs)
    rw [show U.perimeter = 4 * 1 from perimeter_square h one_pos _, mul_one, Nat.cast_ofNat]
    exact le_min le_rfl (by linarith)

end Square

/-! ### The axis circuit -/

section Axis

variable (μ : Fin 4)

/-- The bonds of the straight loop of orientation `+μ` through the origin. -/
def axisBonds (n : ℕ) : List (Bond n) :=
  (List.range n).map fun i : ℕ ↦ ⟨Pi.single μ (i : ZMod n), μ, true⟩

/-- The bonds of the axis circuit form a closed path from the origin. -/
theorem isPathFromTo_axisBonds (n : ℕ) :
    IsPathFromTo (0 : Site n) (axisBonds μ n) 0 := by
  have h := isPathFromTo_map_range (fun i : ℕ ↦ (⟨Pi.single μ (i : ZMod n), μ, true⟩ : Bond n))
    (fun j ↦ by simp [Bond.plus, unit, ← Pi.single_add]) n
  simpa [axisBonds] using h

/-- The axis circuit visits no site twice. -/
theorem nodup_map_site_axisBonds (n : ℕ) : ((axisBonds μ n).map Bond.site).Nodup := by
  simp only [axisBonds, List.map_map]
  refine List.nodup_range.map_on fun i hi j hj hij ↦ ?_
  have h := congrFun hij μ
  simp only [Function.comp_apply, Pi.single_eq_same] at h
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt (List.mem_range.1 hi), Nat.mod_eq_of_lt (List.mem_range.1 hj)] at h

/-- **The axis circuit**: the straight loop of orientation `+μ` through the origin of the torus
with `n ≥ 3` sites per side, which winds once around the torus ([WL], the paragraph before
`eq:recover-step`: "the straight winding loop of orientation `v`"). -/
def axis (n : ℕ) (hn : 3 ≤ n) : Loop n where
  bonds := axisBonds μ n
  three_le := by simpa [axisBonds] using hn
  closed := (isPathFromTo_axisBonds μ n).closed
  nodup := nodup_map_site_axisBonds μ n

/-- The axis circuit has `n` bonds, all of orientation `+μ`. -/
theorem orients_axis (n : ℕ) (hn : 3 ≤ n) : (axis μ n hn).orients = List.replicate n (μ, true) := by
  simp [axis, orients, axisBonds, Bond.orient, Function.comp_def]

/-- A sum over the bonds of the axis circuit: `n f(+μ)`. -/
theorem sum_map_orients_axis {M : Type*} [AddCommMonoid M] (n : ℕ) (hn : 3 ≤ n)
    (f : Fin 4 × Bool → M) : ((axis μ n hn).orients.map f).sum = n • f (μ, true) := by
  rw [orients_axis, List.map_replicate, List.sum_replicate]

/-- The axis circuit has no corner. -/
theorem corners_axis (n : ℕ) (hn : 3 ≤ n) : (axis μ n hn).corners = [] := by
  simp [corners_eq_cyclicTurns, orients_axis, List.cyclicTurns, List.rotate_replicate]

end Axis

end Loop

end WilsonLoop

end CoreLean
