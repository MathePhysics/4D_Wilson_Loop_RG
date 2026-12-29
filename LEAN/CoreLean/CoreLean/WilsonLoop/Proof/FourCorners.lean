module

public import CoreLean.WilsonLoop.Proof.ChordBelowArc
public import CoreLean.WilsonLoop.Proof.CornerCount
public import CoreLean.WilsonLoop.Proof.Separation

/-!
# A loop with corners has at least four

This file proves [WL] `lem:corners`(iii) in the form of [WL] `prop:loops-on-torus`(ii) for the
loops of `CoreLean.WilsonLoop.Loop`: a loop with a corner has at least four corners, and as many
segments.

The proof is that of [WL].  After one turn the lift of a loop is translated by a period, so
that the signed number of the bonds along each axis is a multiple of `n`, while a segment has
fewer than `n` bonds.  The axis of a segment therefore carries another bond of the same turn
(`CoreLean.WilsonLoop.Loop.IsSegment.exists_same_dir`), and this excludes one, two, and three
corners.

## Main results

* `CoreLean.WilsonLoop.Loop.IsCornerAt.dir_ne`: [WL] `lem:corners`(ii) for the corners of the
  lift.
* `CoreLean.WilsonLoop.Loop.IsSegment.exists_same_dir`: the axis of a segment carries a bond of
  the same turn outside the segment.
* `CoreLean.WilsonLoop.Loop.exists_four_corners`: four corners within one turn.
* `CoreLean.WilsonLoop.Loop.four_le_card_cornerIndices`,
  `CoreLean.WilsonLoop.Loop.four_le_length_corners`: a loop with a corner has at least four.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {n : ℕ}

namespace Loop

variable {C : Loop n}

/-- At a corner of the lift the incoming and the outgoing orientation are perpendicular
([WL] `lem:corners`(ii)). -/
theorem IsCornerAt.dir_ne {c : ℕ} (h : C.IsCornerAt c) :
    (C.orientAt (c - 1)).1 ≠ (C.orientAt c).1 := by
  obtain ⟨h1, h2⟩ := h
  have hlt : (c - 1) % C.bonds.length < C.bonds.length := Nat.mod_lt _ C.perimeter_pos
  have hidx : ((c - 1) % C.bonds.length + 1) % C.bonds.length = c % C.bonds.length := by
    rw [Nat.mod_add_mod, Nat.sub_add_cancel h1]
  rw [C.orientAt_eq_getElem, C.orientAt_eq_getElem] at h2 ⊢
  have key := C.dir_ne_of_orient_ne ((c - 1) % C.bonds.length) hlt (by
    rwa [C.getElem_congr (Nat.mod_lt _ C.perimeter_pos) hidx])
  rwa [C.getElem_congr (Nat.mod_lt _ C.perimeter_pos) hidx] at key

/-- The lift does not move along an axis which carries none of the bonds. -/
theorem liftSite_apply_eq_of_dir_ne {a b : ℕ} (hab : a ≤ b) {μ : Fin 4}
    (h : ∀ m, a ≤ m → m < b → (C.orientAt m).1 ≠ μ) : C.liftSite b μ = C.liftSite a μ := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hab ih =>
    have h1 := congrFun (C.liftSite_succ b) μ
    rw [h1, Pi.add_apply, orientVec_apply_ne _ (h b hab (Nat.lt_succ_self b)).symm, add_zero]
    exact ih fun m hm hmb ↦ h m hm (Nat.lt_succ_of_lt hmb)

/-- The next corner after a corner `x̃_i` comes within one turn. -/
theorem IsSegment.le_add_perimeter {i j : ℕ} (h : C.IsSegment i j) : j ≤ i + C.perimeter := by
  by_contra hcon
  exact h.not_isCornerAt (Nat.lt_add_of_pos_right C.perimeter_pos) (not_le.1 hcon)
    h.2.1.add_perimeter

/-- The axis of a segment carries a bond of the same turn outside the segment: otherwise the
number of bonds of the segment would be a nonzero multiple of `n`
([WL] `prop:loops-on-torus`(ii)). -/
theorem IsSegment.exists_same_dir [NeZero n] {i j : ℕ} (h : C.IsSegment i j) :
    ∃ m, j ≤ m ∧ m < i + C.perimeter ∧ (C.orientAt m).1 = (C.orientAt i).1 := by
  by_contra hcon
  push Not at hcon
  have h1 := liftSite_apply_eq_of_dir_ne h.le_add_perimeter (μ := (C.orientAt i).1)
    fun m hm hmP ↦ hcon m hm hmP
  have h2 := congrFun (h.liftSite_eq h.lt.le le_rfl) (C.orientAt i).1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h2
  rw [C.liftSite_add_perimeter_apply i, h2] at h1
  have hdvd : (n : ℤ) ∣ ((j - i : ℕ) : ℤ) := by
    rcases orientVec_apply_self (C.orientAt i) with hσ | hσ
    · rw [hσ, mul_one] at h1
      exact ⟨C.winding (C.orientAt i).1, by linarith⟩
    · rw [hσ, mul_neg, mul_one] at h1
      exact ⟨-C.winding (C.orientAt i).1, by linarith⟩
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt h.lt) (Int.natCast_dvd_natCast.1 hdvd)
  exact absurd h.sub_lt (not_lt.2 hle)

/-- **[WL] `lem:corners`(iii)**: a loop with a corner has four corners within one turn. -/
theorem exists_four_corners [NeZero n] {c₁ : ℕ} (h₁ : C.IsCornerAt c₁) :
    ∃ c₂ c₃ c₄, c₁ < c₂ ∧ c₂ < c₃ ∧ c₃ < c₄ ∧ c₄ < c₁ + C.perimeter ∧
      C.IsCornerAt c₂ ∧ C.IsCornerAt c₃ ∧ C.IsCornerAt c₄ := by
  obtain ⟨c₂, s₁⟩ := h₁.exists_isSegment
  obtain ⟨c₃, s₂⟩ := s₁.isCornerAt_right.exists_isSegment
  obtain ⟨c₄, s₃⟩ := s₂.isCornerAt_right.exists_isSegment
  obtain ⟨m, hm1, hm2, hm⟩ := s₁.exists_same_dir
  have hend := h₁.add_perimeter
  -- the directions of the first three segments
  have hd₂ : (C.orientAt c₂).1 ≠ (C.orientAt c₁).1 := by
    have := s₁.isCornerAt_right.dir_ne
    rw [s₁.orientAt_eq (m := c₂ - 1) (by have := s₁.lt; omega) (by have := s₁.lt; omega)]
      at this
    exact this.symm
  -- the third corner comes before the end of the turn
  have h3 : c₃ < c₁ + C.perimeter := by
    by_contra hcon
    have := s₂.orientAt_eq hm1 (lt_of_lt_of_le hm2 (not_lt.1 hcon))
    exact hd₂ (by rw [← this, hm])
  -- and so does the fourth
  have h4le : c₄ ≤ c₁ + C.perimeter := by
    by_contra hcon
    exact s₃.not_isCornerAt h3 (not_le.1 hcon) hend
  have h4 : c₄ < c₁ + C.perimeter := by
    refine lt_of_le_of_ne h4le fun heq ↦ ?_
    -- three segments: the third one has the direction of neither of the other two
    have hd₃ : (C.orientAt c₃).1 ≠ (C.orientAt c₁).1 := by
      have := hend.dir_ne
      rw [C.orientAt_add_perimeter, ← heq,
        s₃.orientAt_eq (m := c₄ - 1) (by have := s₃.lt; omega) (by have := s₃.lt; omega)] at this
      exact this
    rcases Nat.lt_or_ge m c₃ with hlt | hge
    · exact hd₂ (by rw [← s₂.orientAt_eq hm1 hlt, hm])
    · exact hd₃ (by rw [← s₃.orientAt_eq hge (heq ▸ hm2), hm])
  exact ⟨c₂, c₃, c₄, s₁.lt, s₂.lt, s₃.lt, h4, s₁.isCornerAt_right, s₂.isCornerAt_right,
    s₃.isCornerAt_right⟩

/-- A corner of the lift lies over a corner with an index in `1, …, P(C)`. -/
theorem IsCornerAt.mod {c : ℕ} (h : C.IsCornerAt c) :
    (c - 1) % C.perimeter + 1 ∈ C.cornerIndices := by
  classical
  have hP : 0 < C.perimeter := C.perimeter_pos
  have hc1 := h.1
  have hlt := Nat.mod_lt (c - 1) hP
  have hdec : (c - 1) % C.perimeter + 1 + (c - 1) / C.perimeter * C.perimeter = c := by
    have := Nat.mod_add_div (c - 1) C.perimeter
    rw [mul_comm] at this
    omega
  refine mem_cornerIndices.2 ⟨by omega, ?_⟩
  have h' : C.IsCornerAt ((c - 1) % C.perimeter + 1 + (c - 1) / C.perimeter * C.perimeter) := by
    rw [hdec]
    exact h
  exact IsCornerAt.of_add_mul_perimeter (c := (c - 1) / C.perimeter) (by omega) h'

/-- Two distinct indices within one turn are distinct modulo the perimeter. -/
theorem mod_add_one_ne_of_lt {P a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b < a + P) :
    (a - 1) % P + 1 ≠ (b - 1) % P + 1 := by
  intro h
  have hmod : (a - 1) % P = (b - 1) % P := by omega
  have hdvd := (Nat.modEq_iff_dvd' (by omega : a - 1 ≤ b - 1)).1 hmod
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- **[WL] `lem:corners`(iii)**, `prop:loops-on-torus`(ii): a loop with a corner has at least
four corners. -/
theorem four_le_card_cornerIndices [NeZero n] (h : ∃ c, C.IsCornerAt c) :
    4 ≤ C.cornerIndices.card := by
  classical
  obtain ⟨c₁, h₁⟩ := h
  obtain ⟨c₂, c₃, c₄, h12, h23, h34, h4, h₂, h₃, h₄⟩ := exists_four_corners h₁
  have hc1 := h₁.1
  set f : ℕ → ℕ := fun c ↦ (c - 1) % C.perimeter + 1 with hf
  have hnd : [f c₁, f c₂, f c₃, f c₄].Nodup := by
    have e12 : f c₁ ≠ f c₂ := mod_add_one_ne_of_lt hc1 h12 (by omega)
    have e13 : f c₁ ≠ f c₃ := mod_add_one_ne_of_lt hc1 (by omega) (by omega)
    have e14 : f c₁ ≠ f c₄ := mod_add_one_ne_of_lt hc1 (by omega) h4
    have e23 : f c₂ ≠ f c₃ := mod_add_one_ne_of_lt (by omega) h23 (by omega)
    have e24 : f c₂ ≠ f c₄ := mod_add_one_ne_of_lt (by omega) (by omega) (by omega)
    have e34 : f c₃ ≠ f c₄ := mod_add_one_ne_of_lt (by omega) h34 (by omega)
    simp [e12, e13, e14, e23, e24, e34]
  have hsub : [f c₁, f c₂, f c₃, f c₄].toFinset ⊆ C.cornerIndices := by
    intro x hx
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.mem_insert,
      Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact h₁.mod
    · exact h₂.mod
    · exact h₃.mod
    · exact h₄.mod
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hnd] at this

/-- A loop with a corner has at least four entries in the list `Loop.corners`. -/
theorem four_le_length_corners [NeZero n] (h : ∃ c, C.IsCornerAt c) : 4 ≤ C.corners.length := by
  rw [C.length_corners]
  exact four_le_card_cornerIndices h

/-- A loop with a corner has at least `4 s(C)` bonds, so that `s(C)/2 ≤ P(C)/8`: for a loop
with corners the corner isolation is `r(C) = min(s(C)/2, δ(C))`. -/
theorem four_mul_shortestSegment_le [NeZero n] (h : ∃ c, C.IsCornerAt c) :
    4 * C.shortestSegment ≤ C.perimeter :=
  (Nat.mul_le_mul_right _ (four_le_card_cornerIndices h)).trans C.card_cornerIndices_mul_le

end Loop

end WilsonLoop

end CoreLean
