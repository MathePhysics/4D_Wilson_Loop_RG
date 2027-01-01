module

public import CoreLean.WilsonLoop.Proof.DeviationQuantity

/-!
# Separation of refined loops — [WL] `lem:cross-wrapping`

## Main statement

`Loop.mul_setDist_le_dinf_refine` scales the full distance between the two sets of
loop sites. This is the distance entering [WL] `eq:cross-bound`.

## Implementation notes

Lift the two refined sites so that the coordinate differences realize the periodic
distances. Their coarse bonds are products of integer intervals after rescaling.
In each coordinate choose closest points in the two intervals. Each resulting
lattice point is an endpoint of its bond, even if the fine site lies in the interior.

## References

[WL] `lem:separation`, `lem:stopping-index`, `lem:cross-wrapping`, `eq:cross-bound`.
-/

@[expose] public section

open CoreLean.Blocks

namespace CoreLean.WilsonLoop.Loop

variable {n r : ℕ} [NeZero n]

/-- In one coordinate of two bonds in [WL] `lem:separation`, the gap between the
closed intervals is attained at lattice points. -/
private theorem exists_natAbs_sub_le_of_mem_Icc {a b c d x y : ℤ} (hr : 0 < r)
    (hx : (r : ℤ) * a ≤ x ∧ x ≤ r * b) (hy : (r : ℤ) * c ≤ y ∧ y ≤ r * d) :
    ∃ p q : ℤ, (a ≤ p ∧ p ≤ b) ∧ (c ≤ q ∧ q ≤ d) ∧
      r * (p - q).natAbs ≤ (x - y).natAbs := by
  have hr' : 0 < (r : ℤ) := by exact_mod_cast hr
  have hab := le_of_mul_le_mul_left (hx.1.trans hx.2) hr'
  have hcd := le_of_mul_le_mul_left (hy.1.trans hy.2) hr'
  by_cases hbc : b < c
  · refine ⟨b, c, ⟨hab, le_rfl⟩, ⟨le_rfl, hcd⟩, ?_⟩
    rw [← Int.natAbs_natCast r, ← Int.natAbs_mul, mul_sub]
    have := mul_lt_mul_of_pos_left hbc hr'
    omega
  by_cases hda : d < a
  · refine ⟨a, d, ⟨le_rfl, hab⟩, ⟨hcd, le_rfl⟩, ?_⟩
    rw [← Int.natAbs_natCast r, ← Int.natAbs_mul, mul_sub]
    have := mul_lt_mul_of_pos_left hda hr'
    omega
  exact ⟨max a c, max a c, by omega, by omega, by simp⟩

/-- A lift of a refined site lies on a scaled coarse bond. Every integer point of
the unscaled box projects to a site of the loop ([WL] `lem:separation`). -/
private theorem exists_Icc_of_mem_sites_refine {C : Loop n} {hr : 0 < r}
    {x : Site (r * n)} (hx : x ∈ (C.refine r hr).sites) (z : Fin 4 → ℤ)
    (hz : ∀ i, (z i : ZMod (r * n)) = x i) :
    ∃ a b : Fin 4 → ℤ, (∀ i, (r : ℤ) * a i ≤ z i ∧ z i ≤ r * b i) ∧
      ∀ p : Fin 4 → ℤ, (∀ i, a i ≤ p i ∧ p i ≤ b i) → (fun i ↦ (p i : ZMod n)) ∈ C.sites := by
  let : NeZero r := ⟨hr.ne'⟩
  obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
  have hshift (i : Fin 4) : ∃ k : ℤ,
      z i - (C.refine r hr).liftSite j i = ((r * n : ℕ) : ℤ) * k := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    simp only [Int.cast_sub, hz, liftSite_cast, Nat.mod_eq_of_lt hj, sub_self]
  choose k hk using hshift
  obtain ⟨X, μ, s, t, -, hmem, hlat⟩ :=
    C.exists_axisInterval_refine r hr (t := j) (Nat.cast_nonneg _) k
  have he : (C.refine r hr).point j + periodShift (r * n) k = fun i ↦ (z i : ℝ) := by
    funext i
    simp only [Pi.add_apply, point_natCast, periodShift]
    exact_mod_cast (show (C.refine r hr).liftSite j i + ((r * n : ℕ) : ℤ) * k i = z i by
      linarith [hk i])
  rw [he] at hmem
  obtain ⟨hoff, hs, ht⟩ := hmem
  simp only [zero_add] at hoff hs ht
  refine ⟨Function.update X μ s, Function.update X μ t, ?_, ?_⟩
  · intro i
    by_cases hi : i = μ
    · subst i
      simp only [Function.update_self]
      constructor
      · exact_mod_cast hs
      · exact_mod_cast ht
    · simp only [Function.update_of_ne hi]
      exact le_antisymm_iff.mp (by exact_mod_cast (hoff i hi).symm)
  · intro p hp
    have hpμ := hp μ
    simp only [Function.update_self] at hpμ
    obtain ⟨m, hm⟩ := hlat p (by
      simp only [axisInterval, Set.mem_ofPred_eq, zero_add]
      refine ⟨fun i hi ↦ ?_, ?_, ?_⟩
      · have hpi := hp i
        simp only [Function.update_of_ne hi] at hpi
        rw [le_antisymm hpi.2 hpi.1]
      · gcongr
        exact hpμ.1
      · gcongr
        exact hpμ.2)
    simpa only [hm] using C.cast_liftSite_add_mem_sites m k

/-- [WL] `lem:cross-wrapping`, `eq:cross-bound`. Any pair of refined sites has fine
distance at least the refinement factor times the coarse distance between the loops. -/
theorem mul_setDist_le_dinf_refine {C D : Loop n} [NeZero r] {x y : Site (r * n)}
    (hx : x ∈ (C.refine r (NeZero.pos r)).sites) (hy : y ∈ (D.refine r (NeZero.pos r)).sites) :
    (r : ℕ∞) * setDist C.sites.toFinset D.sites.toFinset ≤ dinf x y := by
  let z (i : Fin 4) : ℤ := (x i).val
  let w (i : Fin 4) : ℤ := z i - (x i - y i).valMinAbs
  have hz (i) : (z i : ZMod (r * n)) = x i := by simp [z]
  have hw (i) : (w i : ZMod (r * n)) = y i := by
    simp only [w, Int.cast_sub, hz, ZMod.coe_valMinAbs, sub_sub_cancel]
  obtain ⟨a, b, hab, hC⟩ := exists_Icc_of_mem_sites_refine hx z hz
  obtain ⟨c, d, hcd, hD⟩ := exists_Icc_of_mem_sites_refine hy w hw
  choose p q hp hq hdist using fun i ↦
    exists_natAbs_sub_le_of_mem_Icc (NeZero.pos r) (hab i) (hcd i)
  let P : Site n := fun i ↦ p i
  let Q : Site n := fun i ↦ q i
  have hsites : setDist C.sites.toFinset D.sites.toFinset ≤ dinf P Q :=
    (Finset.inf_le (f := fun t ↦ infDinf t D.sites.toFinset)
      (List.mem_toFinset.mpr (hC p hp))).trans (infDinf_le (List.mem_toFinset.mpr (hD q hq)))
  refine (mul_le_mul' (le_refl (r : ℕ∞)) hsites).trans ?_
  suffices h : r * dinf P Q ≤ dinf x y by exact_mod_cast h
  rw [mul_comm, ← Nat.le_div_iff_mul_le (NeZero.pos r), dinf_le_iff]
  intro i
  rw [Nat.le_div_iff_mul_le (NeZero.pos r), mul_comm]
  change r * cd ((p i : ZMod n) - (q i : ZMod n)) ≤ _
  rw [← Int.cast_sub]
  refine (Nat.mul_le_mul_left r (cd_intCast_le _)).trans ((hdist i).trans ?_)
  simp only [w, sub_sub_cancel]
  exact cd_le_dinf x y i

end CoreLean.WilsonLoop.Loop
