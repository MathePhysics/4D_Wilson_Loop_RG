module

public import CoreLean.WilsonLoop.Core.BoxEntry
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Group.StepSum
public import CoreLean.WilsonLoop.GaugeGroup.HSDist

/-!
# Matching two gauge fields on the entry bonds of a box

## Main definitions

* `boxEntryForest` is the forest of lines in direction `ν` through the box, each rooted at
  the point immediately before the box.

## Main statements

* `GField.existsUnique_gauge_eq_on_boxEntry` proves the existence and uniqueness part of
  `lem:box-gauges`(ii) in any direction, without plaquette bounds or agreement off the box.
* `GField.hsDist_gauge_le_of_boxEntry` bounds the discrepancy on every bond
  meeting the box by `2ℓ(ℓ + 1)ε`.
* `GField.hsDist_gauge_le_four_mul_sq_of_boxEntry` gives the `4ℓ²ε` estimate of
  Core `lem:box-gauges`(ii).

## Implementation notes

Index the edge `(x - e_ν, x)` by `x`. Its equation determines the gauge at `x` from the gauge
at its parent `x - e_ν`. The recursion along the lines and the uniqueness induction are both
in `EdgeForest.existsUnique_mul_mul_inv_eq`.

For the estimate, compare the paths around the two halves of a plaquette. On transverse
bonds we step down in direction `0` until the fields agree. The only remaining bonds leave
the upper face in direction `0`. There we step in direction `1` and use the transverse bound.

## References

* Core, `lem:box-gauges`(ii) and the critical orbit in the proof of `prop:free-data`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {m : ℕ} [NeZero m] {ℓv : Fin 4 → ℕ} {ν : Fin 4}

/-- The bonds `(x - e_ν, x)` ending in the box span it and form a forest rooted outside it
(Core, `lem:box-gauges`(ii), with `ν` in place of `0`). Only the side in direction `ν` needs
to be shorter than the torus. -/
def boxEntryForest (x₀ : Site m) (hℓ : ℓv ν < m) :
    EdgeForest (fun x : Site m ↦ s(x - unit m ν, x))
      (Cubes.box x₀ ℓv : Set (Site m)) (Cubes.box x₀ ℓv : Set (Site m)) where
  parent x := x - unit m ν
  parentEdge := id
  height x := (x ν - x₀ ν).val
  parentEdge_mem _ hx := hx
  ends_parentEdge _ _ := rfl
  height_lt x _ hp := by
    have h : ((x - unit m ν) ν - x₀ ν).val + 1 < m :=
      lt_of_le_of_lt (mem_box_iff_val.1 hp ν) hℓ
    have he := val_add_unit_sub h ν
    rw [sub_add_cancel, ite_eq_left rfl] at he
    exact he.symm ▸ Nat.lt_succ_self _
  exists_parentEdge_eq x hx := ⟨x, hx, rfl⟩

/-- **The unique gauge on the entry bonds**, Core `lem:box-gauges`(ii). In any direction
`ν` in which the box is shorter than the torus, exactly one transformation equal to `1`
off the box makes `V` agree with `V'` on the bonds of direction `ν` ending in the box.
This part uses neither smallness nor agreement on exterior bonds. -/
theorem GField.existsUnique_gauge_eq_on_boxEntry {N : ℕ} {G : GaugeGroup N}
    (V V' : GField G m) (x₀ : Site m) (hℓ : ℓv ν < m) :
    ∃! u : Site m → G.carrier, (∀ x ∉ Cubes.box x₀ ℓv, u x = 1) ∧
      ∀ x ∈ Cubes.box x₀ ℓv, V.gauge u ν (x - unit m ν) = V' ν (x - unit m ν) := by
  simp only [GField.gauge, sub_add_cancel]
  exact (boxEntryForest x₀ hℓ).existsUnique_mul_mul_inv_eq
    (src := fun x ↦ x - unit m ν) (tgt := id) (fun _ ↦ rfl)
    (fun x ↦ V ν (x - unit m ν)) (fun x ↦ V' ν (x - unit m ν)) (fun _ ↦ 1)

/-! ### Comparing the two paths across a plaquette -/

variable {N : ℕ} {G : GaugeGroup N}

namespace BoxEntry

open GaugeGroup

/-- Split the path starting in direction `0` into the plaquette and the other path
(`lem:box-gauges`(ii)). -/
private theorem mul_eq_hol_mul (V : GField G m) (ν : Fin 4) (x : Site m) :
    V 0 x * V ν (x + unit m 0) =
      V.hol (plaqPath 0 ν x) * (V ν x * V 0 (x + unit m ν)) := by
  have h : V.hol (plaqPath 0 ν x) =
      V 0 x * V ν (x + unit m 0) * (V 0 (x + unit m ν))⁻¹ * (V ν x)⁻¹ :=
    Subtype.ext (plaq_eq V.toConfig 0 ν x)
  rw [h]
  group

/-- Both steps of Core `lem:box-gauges`(ii). If one of the first two bonds agrees, the
deviation of the other costs at most the deviations on the opposite path and the two
plaquette errors. -/
private theorem plaq_step_le (V V' : GField G m) (ν : Fin 4) (x : Site m) {ε : ℝ}
    (hp : (plaqDev V (x, 0, ν) : ℝ) ≤ ε ∧ (plaqDev V' (x, 0, ν) : ℝ) ≤ ε)
    (he : V 0 x = V' 0 x ∨ V ν (x + unit m 0) = V' ν (x + unit m 0)) :
    hsDist (V 0 x) (V' 0 x) + hsDist (V ν (x + unit m 0)) (V' ν (x + unit m 0)) ≤
      hsDist (V ν x) (V' ν x) + hsDist (V 0 (x + unit m ν)) (V' 0 (x + unit m ν)) + 2 * ε := by
  have h : hsDist (V.hol (plaqPath 0 ν x)) (V'.hol (plaqPath 0 ν x)) ≤ 2 * ε := by
    rw [two_mul]
    refine (hsDist_triangle _ 1 _).trans ?_
    rw [hsDist_comm 1, hsDist_one_right, hsDist_one_right]
    exact add_le_add hp.1 hp.2
  have hpath : hsDist (V 0 x * V ν (x + unit m 0)) (V' 0 x * V' ν (x + unit m 0)) ≤
      hsDist (V ν x) (V' ν x) + hsDist (V 0 (x + unit m ν)) (V' 0 (x + unit m ν)) + 2 * ε := by
    rw [mul_eq_hol_mul, mul_eq_hol_mul V', add_comm _ (2 * ε)]
    exact (hsDist_mul_mul_le _ _ _ _).trans (add_le_add h (hsDist_mul_mul_le _ _ _ _))
  rcases he with h₀ | hν
  · rw [h₀, hsDist_mul_left] at hpath
    rwa [h₀, hsDist_self, zero_add]
  · rw [hν, hsDist_mul_right] at hpath
    rwa [hν, hsDist_self, add_zero]

/-! ### Summing the steps along a line -/

variable {V V' : GField G m} {x₀ : Site m} {ε : ℝ}
    (hℓ : ∀ μ, ℓv μ < m)
    (hs : IsEntrySupport x₀ ℓv 0 (fun ν x ↦ V ν x ≠ V' ν x))
    (hε : 0 ≤ ε)
    (hp : ∀ x μ, 0 < μ → (∃ y ∈ plaqCorners x 0 μ, y ∈ Cubes.box x₀ ℓv) →
      (plaqDev V (x, 0, μ) : ℝ) ≤ ε ∧ (plaqDev V' (x, 0, μ) : ℝ) ≤ ε)

include hℓ hs hε hp

/-- On transverse bonds the cost is at most `2ε` per step down the line of direction `0`
(Core, `lem:box-gauges`(ii)). Either end of the bond can witness the corner condition. -/
private theorem transverse_le (hν : 0 < ν) (x : Site m) :
    hsDist (V ν x) (V' ν x) ≤ ℓv 0 * (2 * ε) := by
  refine (Finset.le_sum_range_of_step_le (d := -unit m 0) (r := fun z ↦ (z 0 - x₀ 0).val)
    (f := fun z ↦ hsDist (V ν z) (V' ν z)) (g := fun _ ↦ 2 * ε) (ℓ := ℓv 0)
    (fun _ ↦ by positivity) ?_ ?_ ?_ x).trans_eq (by simp) <;>
    simp only [Ne, hsDist_eq_zero, ← sub_eq_add_neg]
  · exact fun _ ↦ hs.val_lt hν.ne'
  · exact fun _ _ ↦ hs.val_sub_unit_lt (hℓ 0) hν.ne'
  intro z hn
  have ha := hs.not_sub_unit hν.ne' hn
  have hb := hs.not_add_unit_sub_unit hν.ne' hn
  have hc : ∃ y ∈ plaqCorners (z - unit m 0) 0 ν, y ∈ Cubes.box x₀ ℓv := by
    rcases hs.meets hn with h | h
    · exact ⟨z, by simp [plaqCorners], h⟩
    · exact ⟨z + unit m ν, by simp [plaqCorners], h⟩
  have h := plaq_step_le V V' ν _ (hp _ ν hν hc) (Or.inl (not_ne_iff.mp ha))
  rwa [sub_add_cancel, not_ne_iff.mp ha, hsDist_self, zero_add, sub_add_eq_add_sub,
    not_ne_iff.mp hb, hsDist_self, add_zero] at h

/-- On the exit face, move in direction `1`. Each step costs one transverse deviation
and the two plaquette errors (Core, `lem:box-gauges`(ii)). -/
private theorem axial_le (x : Site m) :
    hsDist (V 0 x) (V' 0 x) ≤ ℓv 1 * (ℓv 0 * (2 * ε) + 2 * ε) := by
  refine (Finset.le_sum_range_of_step_le (d := unit m 1)
    (r := fun z ↦ ℓv 1 - 1 - (z 1 - x₀ 1).val) (f := fun z ↦ hsDist (V 0 z) (V' 0 z))
    (g := fun _ ↦ ℓv 0 * (2 * ε) + 2 * ε) (ℓ := ℓv 1)
    (fun _ ↦ by positivity) ?_ ?_ ?_ x).trans_eq (by simp [mul_add]) <;>
    simp only [Ne, hsDist_eq_zero]
  · exact fun _ hz ↦ hs.upper_dist_lt_side hz 1
  · exact fun _ ↦ hs.upper_dist_add_unit_lt (hℓ 1)
  intro z hz
  have he := hs.not_transverse_add_unit one_ne_zero hz
  have h := plaq_step_le V V' 1 z
    (hp z 1 zero_lt_one ⟨z, mem_plaqCorners_self _ _ _, hs.mem_box hz⟩)
    (Or.inr (not_ne_iff.mp he))
  rw [not_ne_iff.mp he, hsDist_self, add_zero, add_comm (hsDist (V 1 z) _), add_assoc] at h
  exact h.trans (by gcongr; exact transverse_le hℓ hs hε hp zero_lt_one z)

end BoxEntry

variable {V V' : GField G m}
    {x₀ : Site m} {ℓ ε : ℝ} (hℓm : ∀ μ, ℓv μ < m) (hℓ : ∀ μ, (ℓv μ : ℝ) ≤ ℓ)
    (hoff : ∀ μ x, x ∉ Cubes.box x₀ ℓv → x + unit m μ ∉ Cubes.box x₀ ℓv → V μ x = V' μ x)
    (hp : ∀ x μ, 0 < μ → (∃ y ∈ plaqCorners x 0 μ, y ∈ Cubes.box x₀ ℓv) →
      (plaqDev V (x, 0, μ) : ℝ) ≤ ε ∧ (plaqDev V' (x, 0, μ) : ℝ) ≤ ε)
    {u : Site m → G.carrier} (hu : ∀ x ∉ Cubes.box x₀ ℓv, u x = 1)
    (hen : ∀ x ∈ Cubes.box x₀ ℓv, V.gauge u 0 (x - unit m 0) = V' 0 (x - unit m 0))
    {x : Site m} (hb : x ∈ Cubes.box x₀ ℓv ∨ x + unit m ν ∈ Cubes.box x₀ ℓv)

include hℓ hp hb in
/-- A bond meeting the box witnesses positive side length and a plaquette with a corner
in the box, so no sign assumptions are needed in Core `lem:box-gauges`(ii). -/
private theorem BoxEntry.one_le_side_and_nonneg : 1 ≤ ℓ ∧ 0 ≤ ε := by
  obtain ⟨z, hz⟩ : (Cubes.box x₀ ℓv).Nonempty := hb.elim (fun h ↦ ⟨_, h⟩) (fun h ↦ ⟨_, h⟩)
  have hε : 0 ≤ ε := (NNReal.coe_nonneg _).trans
    (hp z 1 zero_lt_one ⟨z, mem_plaqCorners_self _ _ _, hz⟩).1
  have h1 : 1 ≤ ℓ := by
    have hpos : 1 ≤ ℓv 0 := (Nat.zero_le _).trans_lt (mem_box_iff_val.1 hz 0)
    exact le_trans (by exact_mod_cast hpos) (hℓ 0)
  exact ⟨h1, hε⟩

include hℓm hℓ hoff hp hu hen hb

open BoxEntry in
/-- **The entry gauge estimate**, Core `lem:box-gauges`(ii). Suppose `V` and `V'` agree
on every bond with both ends outside the box. For the unique gauge `u` matching them on
the entry bonds in direction `0`, the discrepancy on each bond meeting the box is at most
`2ℓ(ℓ + 1)ε`. Only plaquettes in planes `0μ` with a corner in the box need to be small. -/
theorem GField.hsDist_gauge_le_of_boxEntry :
    GaugeGroup.hsDist (V.gauge u ν x) (V' ν x) ≤ 2 * ℓ * (ℓ + 1) * ε := by
  obtain ⟨h1, hε⟩ := one_le_side_and_nonneg hℓ hp hb
  have hs : IsEntrySupport x₀ ℓv 0 (fun i y ↦ V.gauge u i y ≠ V' i y) := by
    refine isEntrySupport_ne (fun i y hy hy' ↦ ?_) hen
    rw [GField.gauge, hu y hy, hu _ hy', one_mul, inv_one, mul_one, hoff _ _ hy hy']
  have hp' : ∀ y μ, 0 < μ → (∃ w ∈ plaqCorners y 0 μ, w ∈ Cubes.box x₀ ℓv) →
      (plaqDev (V.gauge u) (y, 0, μ) : ℝ) ≤ ε ∧ (plaqDev V' (y, 0, μ) : ℝ) ≤ ε := by
    intro y μ hμ hc
    rw [plaqDev_gauge]
    exact hp y μ hμ hc
  rw [show 2 * ℓ * (ℓ + 1) * ε = ℓ * (ℓ * (2 * ε) + 2 * ε) by ring]
  rcases eq_or_ne ν 0 with rfl | hν
  · exact (axial_le hℓm hs hε hp' x).trans (by gcongr <;> apply hℓ)
  · refine (transverse_le hℓm hs hε hp' (Fin.pos_iff_ne_zero.mpr hν) x).trans ?_
    gcongr
    · exact hℓ 0
    · exact le_add_of_nonneg_of_le (by positivity) le_rfl

/-- The `4ℓ²ε` bound of Core `lem:box-gauges`(ii) on all bonds meeting the box. -/
theorem GField.hsDist_gauge_le_four_mul_sq_of_boxEntry :
    GaugeGroup.hsDist (V.gauge u ν x) (V' ν x) ≤ 4 * ℓ ^ 2 * ε := by
  obtain ⟨h1, hε⟩ := BoxEntry.one_le_side_and_nonneg hℓ hp hb
  refine (GField.hsDist_gauge_le_of_boxEntry hℓm hℓ hoff hp hu hen hb).trans ?_
  calc
    _ ≤ 2 * ℓ * (ℓ + ℓ) * ε := by gcongr
    _ = 4 * ℓ ^ 2 * ε := by ring

end CoreLean.WilsonLoop
