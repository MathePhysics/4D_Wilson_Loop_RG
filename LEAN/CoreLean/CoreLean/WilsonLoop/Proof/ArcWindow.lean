module

public import CoreLean.WilsonLoop.Core.CyclicArcHull
public import CoreLean.WilsonLoop.Proof.ChordArc
public import CoreLean.WilsonLoop.Proof.StepLoops

/-!
# Windows about one bond of a loop

## Main statements

`IsStepLoops.mem_positions_extend_of_dinf_le` puts nearby bonds in an arc about
the first bond. `IsStepLoops.exists_dinf_le_start_of_mem_window` bounds the
distance back to that bond from any cube of an extended arc.

## Implementation notes

Use cyclic offsets, including when the extension fills the loop. All lengths
are in fine bonds.

## References

[WL] `lem:arcs-around-set`, `lem:cube-set-sizes`(ii).
-/

public section

open Finset

namespace CoreLean.WilsonLoop

open Fin.NatCast Fin.CommRing in
/-- The offset from the start after extension, modulo the perimeter
([WL] `sec:count`). -/
private theorem CyclicArc.offset_extend {P : ℕ} (A : CyclicArc P) (e : ℕ) (q : Fin P) :
    (q - (A.extend e).start).val = ((q - A.start).val + e) % P := by
  have : NeZero P := ⟨A.start.pos.ne'⟩
  have he := A.pos_extend_add e 0
  rw [zero_add, pos_eq_add, pos_zero] at he
  have heq : q - (A.extend e).start = q - A.start + (e : Fin P) := by
    conv_rhs => rw [← he]
    abel
  rw [heq, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]

/-- A cyclic ball around the start of a nonempty arc lies in its extension
([WL] `lem:arcs-around-set`). -/
private theorem CyclicArc.mem_extend_of_dist_le {P : ℕ} {A : CyclicArc P} (hA : 0 < A.len)
    {q : Fin P} {e : ℕ}
    (hd : min |(A.start.val : ℤ) - q.val| (P - |(A.start.val : ℤ) - q.val|) ≤ e) :
    q ∈ (A.extend e).positions := by
  have hb : (q - A.start).val ≤ e ∨ P ≤ (q - A.start).val + e := by
    rw [abs_eq_max_neg] at hd
    by_cases h : A.start ≤ q
    · rw [Fin.sub_val_of_le h]
      omega
    rw [Fin.val_sub, Nat.mod_eq_of_lt (by omega)]
    omega
  rw [mem_positions_iff_val_sub_lt, len_extend]
  refine lt_min (Fin.isLt _) ?_
  rw [offset_extend]
  rcases hb with h | h
  · exact (Nat.mod_le _ _).trans_lt (by omega)
  rw [Nat.mod_eq_sub_mod h]
  exact (Nat.mod_le _ _).trans_lt (by have := (q - A.start).isLt; omega)

namespace IsStepLoops

variable {n m s a : ℕ} [NeZero n] [NeZero m] {κ : Type*}
  {γ : κ → List (Bond n)} {h : s * m = n} {ℓ : κ → Loop m} {Λ : ℝ}

/-- A fine bond whose initial site is within `D` of the initial site of the
arc belongs to the extension by `⌊Λ D⌋` ([WL] `lem:arcs-around-set`(i)). -/
theorem mem_positions_extend_of_dinf_le (hγ : IsStepLoops γ s m h ℓ Λ a) (c : κ)
    {A : CyclicArc (γ c).length} (hA : 0 < A.len) {q : Fin (γ c).length} {D : ℕ}
    (hd : Blocks.dinf ((γ c).get A.start).site ((γ c).get q).site ≤ D) :
    q ∈ (A.extend ⌊Λ * D⌋₊).positions := by
  have hs : 0 < s := Nat.pos_of_mul_pos_right (h.symm ▸ NeZero.pos n : 0 < s * m)
  subst h
  revert A q
  rw [hγ.eq_bonds_refine hs c]
  intro A hA q hd
  let B := (ℓ c).refine s hs
  have hc : B.ChordArcLE Λ := (Loop.chordArcLE_refine_iff _ s hs).2 (hγ.chordArcLE c)
  have hsite (p : Fin B.bonds.length) : B.siteAt p = (B.bonds.get p).site := by
    simp [Loop.siteAt, Nat.mod_eq_of_lt p.isLt]
  have hd' : torusDist (s * m) (B.point A.start.val) (B.point q.val) ≤ D := by
    rw [B.torusDist_point_natCast, hsite, hsite]
    exact_mod_cast hd
  have hh := hc.arcDist_le (i := A.start.val) (j := q.val) A.start.isLt q.isLt hd'
  apply CyclicArc.mem_extend_of_dist_le hA
  rw [Int.natCast_floor_eq_floor (by have := hc.1; positivity)]
  apply Int.le_floor.2
  simpa only [Loop.arcDist, Loop.perimeter, Int.cast_min, Int.cast_abs, Int.cast_sub,
    Int.cast_natCast] using hh

/-- A cube of an extended arc is within the arc length plus one extension
of an end of its first bond ([WL] `lem:cube-set-sizes`(ii)). -/
theorem exists_dinf_le_start_of_mem_window (hγ : IsStepLoops γ s m h ℓ Λ a)
    (g : CubeGrid n) (c : κ) (A : CyclicArc (γ c).length) (e : ℕ) {Δ : g.Idx}
    (hΔ : Δ ∈ placeCubes g γ (CyclicArc.places ⟨c, A.extend e⟩)) :
    ∃ x ∈ g.sites Δ, ∃ y ∈ ({((γ c).get A.start).site, ((γ c).get A.start).plus} :
      Finset (Site n)), Blocks.dinf x y ≤ A.len + e := by
  let J : CyclicArc (γ c).length := ⟨A.start, 1, A.start.pos⟩
  have hsub : (A.extend e).positions ⊆ (J.extend (A.len + e)).positions := by
    intro q hq
    rw [CyclicArc.mem_positions_iff_val_sub_lt, CyclicArc.len_extend] at hq ⊢
    refine lt_min (Fin.isLt _) ?_
    rw [CyclicArc.offset_extend] at hq ⊢
    rw [add_comm A.len, ← add_assoc, ← Nat.mod_add_mod]
    exact (Nat.mod_le _ _).trans_lt (by simp only [J]; omega)
  have hsub' : CyclicArc.places (P := fun c ↦ (γ c).length) ⟨c, A.extend e⟩ ⊆
      CyclicArc.places ⟨c, J.extend (A.len + e)⟩ := map_subset_map.2 hsub
  obtain ⟨p, hp, hx⟩ := hγ.exists_dinf_le_of_mem_placeCubes_extend g c
    (A := J) (by exact Nat.one_pos) (A.len + e) (placeCubes_mono hsub' hΔ)
  obtain ⟨i, hi, rfl⟩ := CyclicArc.mem_positions.1 hp
  have : i = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)
  rw [this, CyclicArc.pos_zero] at hx
  exact hx

end IsStepLoops

end CoreLean.WilsonLoop
