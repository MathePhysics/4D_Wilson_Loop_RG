module

public import CoreLean.WilsonLoop.Proof.SmallLoops

/-!
# Loops with one lift on tori of different periods

Let `C` and `D` be loops on tori `(ℤ / n ℤ)⁴` and `(ℤ / m ℤ)⁴` of possibly different periods, whose
bonds have the same orientations in the same order.  Their lifts differ by a constant vector: the
lift starts at the representative of the initial site with coordinates in `[0, n)`, and for the
images of one loop of `ℤ⁴` these representatives may depend on the period.  The lengths of
[WL] `def:torus-lengths` which are read on the lift do not change under a translation, and agree.
The separation is read on the unfolding, which consists of all translates of the lift by the
periods and so depends on the torus; for loops of small diameter it is the separation of the lift,
by [WL] `prop:loops-on-torus`(vii), and agrees too.

No relation between `n` and `m` is assumed.

## Main results

* `CoreLean.WilsonLoop.Loop.point_eq_add_of_orients_eq`: the lifts differ by a constant vector.
* `CoreLean.WilsonLoop.Loop.liftSite_eq_of_orients_eq`,
  `CoreLean.WilsonLoop.Loop.point_eq_of_orients_eq`: the lifts agree if they start at one site.
* `CoreLean.WilsonLoop.Loop.liftDiam_eq_of_orients_eq`: the diameters of the lifts agree.
* `CoreLean.WilsonLoop.Loop.smallDiameter_of_orients_eq`: small diameter passes from `C` to `D` if
  the period of the torus of `D` exceeds three times the diameter.
* `CoreLean.WilsonLoop.Loop.shortestSegment_eq_of_orients_eq`,
  `CoreLean.WilsonLoop.Loop.separation_eq_of_orients_eq`,
  `CoreLean.WilsonLoop.Loop.cornerIsolation_eq_of_orients_eq`: `s(C) = s(D)`, and, for loops of
  small diameter, `δ(C) = δ(D)` and `r(C) = r(D)`.

## References

[WL] `def:loop-ensemble`, `def:torus-lengths`, `prop:loops-on-torus`(vii).
-/

public section

namespace CoreLean

namespace WilsonLoop

namespace Loop

variable {n m : ℕ} {C : Loop n} {D : Loop m}

/-! ### Quantities which depend only on the orientations -/

/-- The perimeter depends only on the orientations of the bonds. -/
theorem perimeter_eq_of_orients_eq (ho : C.orients = D.orients) : C.perimeter = D.perimeter := by
  rw [← C.length_orients, ← D.length_orients, ho]

/-- The cyclic sequence `v_i` of orientations depends only on the list of the orientations. -/
theorem orientAt_eq_of_orients_eq (ho : C.orients = D.orients) : C.orientAt = D.orientAt := by
  funext i
  rw [orientAt, orientAt, ho, perimeter_eq_of_orients_eq ho]

/-- The indices of the corners depend only on the orientations of the bonds. -/
theorem isCornerAt_eq_of_orients_eq (ho : C.orients = D.orients) :
    C.IsCornerAt = D.IsCornerAt := by
  funext i
  rw [IsCornerAt, IsCornerAt, orientAt_eq_of_orients_eq ho]

/-- The index intervals of the segments depend only on the orientations of the bonds. -/
theorem isSegment_eq_of_orients_eq (ho : C.orients = D.orients) : C.IsSegment = D.IsSegment := by
  funext i j
  rw [IsSegment, IsSegment, isCornerAt_eq_of_orients_eq ho]

/-- The shortest segment `s(C)` of [WL] `def:torus-lengths` depends only on the orientations of
the bonds. -/
theorem shortestSegment_eq_of_orients_eq (ho : C.orients = D.orients) :
    C.shortestSegment = D.shortestSegment := by
  rw [shortestSegment, shortestSegment, segmentLengths, segmentLengths,
    isSegment_eq_of_orients_eq ho, isCornerAt_eq_of_orients_eq ho, perimeter_eq_of_orients_eq ho]

/-! ### The lift -/

/-- The lifted sites of two loops with the same orientations differ by a constant vector, whatever
the periods of their tori. -/
theorem liftSite_eq_add_of_orients_eq (ho : C.orients = D.orients) (i : ℕ) :
    C.liftSite i = D.liftSite i + (C.liftSite 0 - D.liftSite 0) := by
  induction i with
  | zero => abel
  | succ i ih =>
    rw [C.liftSite_succ, D.liftSite_succ, ih, orientAt_eq_of_orients_eq ho]
    abel

/-- The lifts to `ℝ⁴` of two loops with the same orientations, parametrised by arc length, differ
by a constant vector, whatever the periods of their tori. -/
theorem point_eq_add_of_orients_eq (ho : C.orients = D.orients) (t : ℝ) :
    C.point t = D.point t + (C.point 0 - D.point 0) := by
  funext μ
  simp only [point, liftSite_eq_add_of_orients_eq ho ⌊t⌋₊, orientAt_eq_of_orients_eq ho,
    Pi.add_apply, Pi.sub_apply, Nat.floor_zero, Int.fract_zero]
  push_cast
  ring

/-- Two loops with the same orientations whose lifts start at the same site of `ℤ⁴` have the same
lifted sites, whatever the periods of their tori. -/
theorem liftSite_eq_of_orients_eq (hb : C.liftSite 0 = D.liftSite 0)
    (ho : C.orients = D.orients) : C.liftSite = D.liftSite := by
  funext i
  rw [liftSite_eq_add_of_orients_eq ho, hb, sub_self, add_zero]

/-- Two loops with the same orientations whose lifts start at the same site of `ℤ⁴` have the same
lift to `ℝ⁴`, parametrised by arc length. -/
theorem point_eq_of_orients_eq (hb : C.liftSite 0 = D.liftSite 0) (ho : C.orients = D.orients) :
    C.point = D.point := by
  funext t μ
  rw [point, point, liftSite_eq_of_orients_eq hb ho, orientAt_eq_of_orients_eq ho]

/-- The diameter of the lift, which enters [WL] `def:loop-ensemble`(ii), depends only on the
orientations of the bonds. -/
theorem liftDiam_eq_of_orients_eq (ho : C.orients = D.orients) : C.liftDiam = D.liftDiam := by
  have h : C.point '' Set.Icc (0 : ℝ) C.perimeter =
      (· + (C.point 0 - D.point 0)) '' (D.point '' Set.Icc (0 : ℝ) D.perimeter) := by
    rw [Set.image_image, perimeter_eq_of_orients_eq ho]
    exact Set.image_congr fun t _ ↦ point_eq_add_of_orients_eq ho t
  rw [liftDiam, liftDiam, h]
  exact (IsometryEquiv.addRight (C.point 0 - D.point 0)).isometry.diam_image _

/-- A loop with the orientations of a loop `C` of small diameter has small diameter
([WL] `def:loop-ensemble`(ii)) if the period of its torus exceeds three times the diameter of the
lift of `C`. -/
theorem smallDiameter_of_orients_eq (ho : C.orients = D.orients) (hC : C.SmallDiameter)
    (hm : 3 * C.liftDiam < m) : D.SmallDiameter := by
  refine smallDiameter_iff.2 ⟨?_, by rwa [← liftDiam_eq_of_orients_eq ho]⟩
  rw [liftSite_eq_add_of_orients_eq ho.symm, ← perimeter_eq_of_orients_eq ho, hC.1,
    add_sub_cancel]

/-! ### The separation and the corner isolation -/

/-- The translation which takes the lift of `D` to the lift of `C` takes the segments of the one to
the segments of the other. -/
theorem add_mem_segSet_iff_of_orients_eq (ho : C.orients = D.orients) {i j : ℕ}
    {x : Fin 4 → ℝ} : x + (C.point 0 - D.point 0) ∈ C.segSet i j 0 ↔ x ∈ D.segSet i j 0 := by
  simp only [segSet, Set.mem_ofPred_eq, periodShift_zero, add_zero]
  exact exists_congr fun t ↦ by rw [point_eq_add_of_orients_eq ho t, add_left_inj]

/-- The distances between non-adjacent segments of the lift of `D` occur for the lift of `C`. -/
theorem liftSeparationDists_subset_of_orients_eq (ho : C.orients = D.orients) :
    D.liftSeparationDists ⊆ C.liftSeparationDists := by
  rintro _ ⟨_, ⟨i, j, h, rfl⟩, _, ⟨i', j', h', rfl⟩, hne, hnadj, x, hx, y, hy, rfl⟩
  rw [← isSegment_eq_of_orients_eq ho] at h h'
  refine ⟨_, ⟨i, j, h, rfl⟩, _, ⟨i', j', h', rfl⟩, fun e ↦ hne ?_, ?_,
    _, (add_mem_segSet_iff_of_orients_eq ho).2 hx,
    _, (add_mem_segSet_iff_of_orients_eq ho).2 hy, (dist_add_right _ _ _).symm⟩
  · ext z
    rw [← add_mem_segSet_iff_of_orients_eq ho, e, add_mem_segSet_iff_of_orients_eq ho]
  · rintro ⟨_, ⟨c, hc, rfl⟩, h₁, h₂⟩
    rw [point_eq_add_of_orients_eq ho, add_mem_segSet_iff_of_orients_eq ho] at h₁ h₂
    rw [isCornerAt_eq_of_orients_eq ho] at hc
    exact hnadj ⟨_, ⟨c, hc, rfl⟩, h₁, h₂⟩

/-- The separation `δ(C₀)` of the lift ([WL] `def:lengths`) depends only on the orientations of the
bonds. -/
theorem liftSeparation_eq_of_orients_eq (ho : C.orients = D.orients) :
    C.liftSeparation = D.liftSeparation := by
  rw [liftSeparation, liftSeparation, (liftSeparationDists_subset_of_orients_eq ho.symm).antisymm
    (liftSeparationDists_subset_of_orients_eq ho)]

/-- The separations `δ(C)` and `δ(D)` of [WL] `def:torus-lengths` of two loops of small diameter
with the same orientations, on tori of possibly different periods, are equal: by
[WL] `prop:loops-on-torus`(vii) they are the separations of the lifts. -/
theorem separation_eq_of_orients_eq [NeZero n] [NeZero m] (hC : C.SmallDiameter)
    (hD : D.SmallDiameter) (ho : C.orients = D.orients) : C.separation = D.separation := by
  rw [C.separation_eq_liftSeparation hC, D.separation_eq_liftSeparation hD,
    liftSeparation_eq_of_orients_eq ho]

/-- The corner isolations `r(C)` and `r(D)` of [WL] `def:torus-lengths` of two loops of small
diameter with the same orientations, on tori of possibly different periods, are equal
([WL] `prop:loops-on-torus`(vii)). -/
theorem cornerIsolation_eq_of_orients_eq [NeZero n] [NeZero m] (hC : C.SmallDiameter)
    (hD : D.SmallDiameter) (ho : C.orients = D.orients) :
    C.cornerIsolation = D.cornerIsolation := by
  rw [cornerIsolation, cornerIsolation, separation_eq_of_orients_eq hC hD ho,
    shortestSegment_eq_of_orients_eq ho, perimeter_eq_of_orients_eq ho]

end Loop

end WilsonLoop

end CoreLean
