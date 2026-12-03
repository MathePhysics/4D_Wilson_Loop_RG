import CoreLean.WilsonLoop.Proof.Refine
import CoreLean.WilsonLoop.Proof.Separation

/-!
# The lengths of a loop read on a finer lattice

A loop at level `q`, read on the lattice of a step of the construction, consists of bonds of
which each is `a` bonds of that lattice, and its corners lie in a coset of `a ℤ⁴`
([WL] `lem:stopping-index`).  This file proves the consequences
[WL] `eq:lengths-at-step` for `CoreLean.WilsonLoop.Loop.refine`, with `a = r`:

`P(C_r) = r P(C)`, `s(C_r) ≥ r`, `δ(C_r) ≥ r`.

## Main results

* `CoreLean.WilsonLoop.Loop.orientAt_refine`: the orientations of the refined loop.
* `CoreLean.WilsonLoop.Loop.liftSite_refine_mul`: the lift of the refined loop at the sites of the
  coarse lattice is `r` times the lift of the loop.
* `CoreLean.WilsonLoop.Loop.dvd_of_isCornerAt_refine`,
  `CoreLean.WilsonLoop.Loop.dvd_liftSite_of_isCornerAt_refine`: the corners of the refined loop
  lie in `r ℤ⁴`.
* `CoreLean.WilsonLoop.Loop.le_shortestSegment_refine`,
  `CoreLean.WilsonLoop.Loop.le_separation_refine`,
  `CoreLean.WilsonLoop.Loop.min_le_cornerIsolation_refine`: [WL] `eq:lengths-at-step`.
* `CoreLean.WilsonLoop.Loop.isolationRatio_refine_le`: `P(C)/r(C) ≤ max(2 P_q(C), 8)` on every
  finer lattice.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

/-- The entries of a list in which every entry of `l` is repeated `r` times. -/
theorem getElem?_flatMap_replicate {α β : Type*} (l : List α) (f : α → β) {r : ℕ} (hr : 0 < r)
    (I : ℕ) : (l.flatMap fun x ↦ List.replicate r (f x))[I]? = (l[I / r]?).map f := by
  induction l generalizing I with
  | nil => simp
  | cons x l ih =>
    rw [List.flatMap_cons]
    by_cases h : I < r
    · rw [List.getElem?_append_left (by simpa using h)]
      simp [List.getElem?_replicate, h, Nat.div_eq_of_lt h]
    · have hle : r ≤ I := not_lt.1 h
      rw [List.getElem?_append_right (by simpa using hle), List.length_replicate, ih,
        Nat.div_eq_sub_div hr hle, List.getElem?_cons_succ]

/-- The orientations of the bonds of a bond read on the finer lattice. -/
theorem map_orient_refineBond (r : ℕ) (b : Bond n) :
    (refineBond r b).map Bond.orient = List.replicate r b.orient := by
  simp [refineBond, Bond.orient, Function.comp_def, List.eq_replicate_iff]

namespace Loop

variable [NeZero n] (C : Loop n) (r : ℕ) (hr : 0 < r)

/-- The orientation of the bond `I` of the refined loop is that of the bond `I / r` of the
loop. -/
theorem orientAt_refine (I : ℕ) : (C.refine r hr).orientAt I = C.orientAt (I / r) := by
  have h1 : (C.refine r hr).orients = C.bonds.flatMap fun b ↦ List.replicate r b.orient := by
    simp only [orients, refine, refinePath, List.map_flatMap, map_orient_refineBond]
  unfold orientAt
  rw [h1, C.perimeter_refine r hr, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    getElem?_flatMap_replicate _ _ hr, Nat.mod_mul_right_div_self]
  simp [orients, perimeter]

/-- The base site of the refined loop is the image of the base site of the loop. -/
theorem base_refine : (C.refine r hr).base = scaleSite r C.base := by
  have hpath := C.isPathFromTo_refinePath r
  have hlen : 0 < (refinePath r C.bonds).length := by
    rw [length_refinePath]
    exact Nat.mul_pos hr C.perimeter_pos
  show ((refinePath r C.bonds).map Bond.site).headD 0 = _
  cases h : refinePath r C.bonds with
  | nil => simp [h] at hlen
  | cons b γ =>
    rw [h] at hpath
    simpa using hpath.1

/-- The lift of the refined loop starts at `r` times the first site of the lift of the loop. -/
theorem liftSite_refine_zero (μ : Fin 4) :
    (C.refine r hr).liftSite 0 μ = r * C.liftSite 0 μ := by
  have hlt : r * (C.base μ).val < r * n := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) hr
  simp only [liftSite, Finset.range_zero, Finset.sum_empty, add_zero, C.base_refine r hr,
    scaleSite, ZMod.val_natCast_of_lt hlt]
  push_cast
  ring

/-- The lift of the refined loop along a bond of the loop. -/
theorem liftSite_refine_add (i j : ℕ) (hj : j ≤ r) :
    (C.refine r hr).liftSite (r * i + j) =
      (C.refine r hr).liftSite (r * i) + (j : ℤ) • orientVec (C.orientAt i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjr : j < r := hj
    have hdiv : (r * i + j) / r = i := by
      rw [Nat.mul_add_div hr, Nat.div_eq_of_lt hjr, add_zero]
    rw [← Nat.add_assoc, liftSite_succ, ih hjr.le, C.orientAt_refine r hr, hdiv, Nat.cast_succ,
      add_smul, one_smul, add_assoc]

/-- The lift of the refined loop at the sites of the coarse lattice is `r` times the lift of the
loop. -/
theorem liftSite_refine_mul (i : ℕ) (μ : Fin 4) :
    (C.refine r hr).liftSite (r * i) μ = r * C.liftSite i μ := by
  induction i with
  | zero => simpa using C.liftSite_refine_zero r hr μ
  | succ i ih =>
    have h := congrFun (C.liftSite_refine_add r hr i r le_rfl) μ
    rw [Nat.mul_succ, h, Pi.add_apply, ih, C.liftSite_succ]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring

/-- The corners of the refined loop are sites of the coarse lattice. -/
theorem dvd_of_isCornerAt_refine {I : ℕ} (h : (C.refine r hr).IsCornerAt I) : r ∣ I := by
  obtain ⟨h1, h2⟩ := h
  rw [C.orientAt_refine r hr, C.orientAt_refine r hr] at h2
  obtain ⟨I', rfl⟩ : ∃ I', I = I' + 1 := ⟨I - 1, by omega⟩
  by_contra hdvd
  apply h2
  rw [Nat.add_sub_cancel, Nat.succ_div, if_neg hdvd, add_zero]

/-- The corners of the refined loop lie in `r ℤ⁴`. -/
theorem dvd_liftSite_of_isCornerAt_refine {I : ℕ} (h : (C.refine r hr).IsCornerAt I)
    (μ : Fin 4) : (r : ℤ) ∣ (C.refine r hr).liftSite I μ - (0 : Fin 4 → ℤ) μ := by
  obtain ⟨i, rfl⟩ := C.dvd_of_isCornerAt_refine r hr h
  rw [C.liftSite_refine_mul r hr i μ, Pi.zero_apply, sub_zero]
  exact dvd_mul_right _ _

/-- **[WL] `eq:lengths-at-step`**, `s_k(C) ≥ a_k`: the shortest segment of a loop read on the
lattice with `r` times as many sites per side has at least `r` bonds. -/
theorem le_shortestSegment_refine : r ≤ (C.refine r hr).shortestSegment :=
  haveI : NeZero (r * n) := ⟨Nat.mul_ne_zero hr.ne' (NeZero.ne n)⟩
  (C.refine r hr).le_shortestSegment_of_dvd (dvd_mul_right r n) 0
    fun _ h ↦ C.dvd_liftSite_of_isCornerAt_refine r hr h

/-- **[WL] `eq:lengths-at-step`**, `δ_k(C) ≥ a_k`: the separation of a loop read on the lattice
with `r` times as many sites per side is at least `r`. -/
theorem le_separation_refine : (r : ℝ) ≤ (C.refine r hr).separation :=
  haveI : NeZero (r * n) := ⟨Nat.mul_ne_zero hr.ne' (NeZero.ne n)⟩
  (C.refine r hr).le_separation hr (dvd_mul_right r n) 0
    fun _ h ↦ C.dvd_liftSite_of_isCornerAt_refine r hr h

/-- The corner isolation of a loop read on the lattice with `r` times as many sites per side is
at least `min(r/2, r P(C)/8)`. -/
theorem min_le_cornerIsolation_refine :
    min ((r : ℝ) / 2) (r * C.perimeter / 8) ≤ (C.refine r hr).cornerIsolation := by
  haveI : NeZero (r * n) := ⟨Nat.mul_ne_zero hr.ne' (NeZero.ne n)⟩
  have h := (C.refine r hr).min_le_cornerIsolation hr (dvd_mul_right r n) 0
    fun _ h ↦ C.dvd_liftSite_of_isCornerAt_refine r hr h
  rwa [C.perimeter_refine r hr, Nat.cast_mul] at h

/-- The ratio `P/r` of a loop read on a finer lattice is bounded by the number of its bonds on
the lattice on which it is given: `P(C)/r(C) ≤ max(2 P_q(C), 8)`, whatever the finer lattice
([WL] l.3463: "every loop of an ensemble at level `q` has `r(C) ≥ u L^{-q} / 2`, and
`P(C)/r(C) ≤ 2 P_q(C)`"). -/
theorem isolationRatio_refine_le :
    (C.refine r hr).isolationRatio ≤ max (2 * (C.perimeter : ℝ)) 8 := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hP : (0 : ℝ) < C.perimeter := by exact_mod_cast C.perimeter_pos
  have hmin := C.min_le_cornerIsolation_refine r hr
  have hmpos : 0 < min ((r : ℝ) / 2) (r * C.perimeter / 8) := lt_min (by positivity) (by positivity)
  have hpos : 0 < (C.refine r hr).cornerIsolation := hmpos.trans_le hmin
  unfold isolationRatio
  rw [C.perimeter_refine r hr, Nat.cast_mul, div_le_iff₀ hpos]
  rcases le_total ((r : ℝ) / 2) (r * C.perimeter / 8) with h | h
  · rw [min_eq_left h] at hmin
    calc (r : ℝ) * C.perimeter = 2 * C.perimeter * (r / 2) := by ring
      _ ≤ max (2 * (C.perimeter : ℝ)) 8 * (C.refine r hr).cornerIsolation :=
          mul_le_mul (le_max_left _ _) hmin (by positivity) (by positivity)
  · rw [min_eq_right h] at hmin
    calc (r : ℝ) * C.perimeter = 8 * (r * C.perimeter / 8) := by ring
      _ ≤ max (2 * (C.perimeter : ℝ)) 8 * (C.refine r hr).cornerIsolation :=
          mul_le_mul (le_max_right _ _) hmin (by positivity) (by positivity)

end Loop

end WilsonLoop

end CoreLean
