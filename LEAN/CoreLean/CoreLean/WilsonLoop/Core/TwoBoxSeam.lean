module

public import CoreLean.WilsonLoop.Core.TwoBoxLoops

/-!
# The closed path of a seam bond in the tree of two boxes

The two paths of the tree of `(P, P')` to the ends of a seam bond `(x, x + e₀)`, `x₀ = y₀⁻`, bound a rectangle in a plane of the directions `0` and `1`,
which can meet `P'`. The boundary of the rectangle is translated in the direction `3` to a face of `P`, where the rectangle itself does not meet `P'`
(Core, the proof of `lem:box-extension`). The closed path is filled by the plaquettes which its boundary sweeps and by those of the last rectangle, at most
`5K²`, no plaquette twice (`LatticePath.Boxes.exists_isFilling_seam`).
-/

@[expose] public section

namespace CoreLean.WilsonLoop.LatticePath

/-- The boundary of the rectangle with the first corner `p` and the sides `n`, `m` in the directions `1`, `0`. -/
def rect (n m : ℕ) (p : Pt) : Path := walk p (seg 1 n ++ seg 0 m) * (walk p (seg 0 m ++ seg 1 n))⁻¹

theorem walk_seg_mul_down (p : Pt) (μ : Fin 4) (k : ℕ) : walk p (seg μ k) * walk (walkEnd p (seg μ k)) (down μ k) = 1 := by
  induction k with
  | zero => simp [seg, down, walk]
  | succ k ih =>
    have h1 : seg μ (k + 1) = seg μ k ++ [(μ, true)] := by rw [seg, List.replicate_succ']; rfl
    have h2 : down μ (k + 1) = (μ, false) :: down μ k := by rw [down, List.replicate_succ]; rfl
    rw [h1, h2, walk_append, walkEnd_append]
    simp only [walk, walkEnd, stepBd, stepTo, ite_true, Bool.false_eq_true, ite_false, add_sub_cancel_right, mul_one]
    calc _ = walk p (seg μ k) * walk (walkEnd p (seg μ k)) (down μ k) := by group
      _ = 1 := ih

/-- **The plaquettes of a rectangle** fill its boundary. -/
theorem exists_isFilling_rect (S : Pt → Prop) (n m : ℕ) (p : Pt)
    (hS : ∀ z : Pt, z 2 = p 2 → z 3 = p 3 → p 0 ≤ z 0 ∧ z 0 ≤ p 0 + m → p 1 ≤ z 1 ∧ z 1 ≤ p 1 + n → S z) :
    ∃ F : Multiset Plq, IsFilling (rect n m p) F ∧ F.card = n * m ∧ (∀ q ∈ F, q.In S) ∧
      ∀ q, F.count q ≤ if q.1 = (0, 1) ∧ p 1 ≤ q.2 1 then 1 else 0 := by
  induction n generalizing p with
  | zero => exact ⟨0, IsFilling.one.congr (by simp [rect, seg]) rfl, by simp, by simp, by simp⟩
  | succ n ih =>
    have c0 : (p + e 1) 0 = p 0 := by rw [Pi.add_apply, e_of_ne (by decide), add_zero]
    have c1 : (p + e 1) 1 = p 1 + 1 := by rw [Pi.add_apply, e_self]
    have c2 : (p + e 1) 2 = p 2 := by rw [Pi.add_apply, e_of_ne (by decide), add_zero]
    have c3 : (p + e 1) 3 = p 3 := by rw [Pi.add_apply, e_of_ne (by decide), add_zero]
    obtain ⟨F, hF, hc, hi, hn⟩ := ih (p + e 1) fun z z2 z3 z0 z1 => hS z (z2.trans c2) (z3.trans c3) (by rwa [c0] at z0) (by
      rw [c1] at z1; push_cast; omega)
    refine ⟨F + prism 1 p (seg 0 m), ((hF.conj (bd 1 p)).mul (isFilling_prism 1 p (seg 0 m)).inv).congr ?_ rfl, ?_, ?_, fun q => ?_⟩
    · have h1 : seg 1 (n + 1) = (1, true) :: seg 1 n := by rw [seg, List.replicate_succ]; rfl
      rw [rect, rect, h1]
      simp only [List.cons_append, walk_append, walk, walkEnd_add, stepBd, stepTo, ite_true]
      group
    · rw [Multiset.card_add, hc, card_prism, seg, List.length_replicate]; ring
    · intro q hq
      rcases Multiset.mem_add.1 hq with hq | hq
      · exact hi q hq
      · refine in_of_mem_prism (fun z hz => ?_) (fun z hz => ?_) hq <;> obtain ⟨a1, a2, a3⟩ := of_mem_verts_seg hz
        · exact hS z (a1 2 (by decide)) (a1 3 (by decide)) ⟨a2, a3⟩ (by rw [a1 1 (by decide)]; push_cast; omega)
        · rw [c0] at a2 a3
          exact hS z ((a1 2 (by decide)).trans c2) ((a1 3 (by decide)).trans c3) ⟨a2, a3⟩ (by rw [a1 1 (by decide), c1]; push_cast; omega)
    · have h1 := hn q
      have h2 := count_prism_seg_le (μ := 0) (ν := 1) (by decide) p m q
      rw [c1] at h1
      rw [Multiset.count_add]
      by_cases hq : q.1 = (0, 1) ∧ p 1 + 1 ≤ q.2 1
      · rw [ite_eq_right (fun h => by have := h.2.1; omega)] at h2
        rw [ite_eq_left hq] at h1
        rw [ite_eq_left ⟨hq.1, by omega⟩]; omega
      · rw [ite_eq_right hq] at h1
        have := h2.trans (ite_le_ite (Q := q.1 = (0, 1) ∧ p 1 ≤ q.2 1) (fun h => ⟨h.1, h.2.1.ge⟩) 1)
        omega

/-- The points over the boundary of the rectangle, with any coordinate `3`. -/
def Side (n m : ℕ) (p z : Pt) : Prop :=
  z 2 = p 2 ∧ (p 0 ≤ z 0 ∧ z 0 ≤ p 0 + m) ∧ (p 1 ≤ z 1 ∧ z 1 ≤ p 1 + n) ∧ (z 0 = p 0 ∨ z 0 = p 0 + m ∨ z 1 = p 1 ∨ z 1 = p 1 + n)

theorem side_of_mem {n m : ℕ} {p z : Pt} (h : z ∈ verts p (seg 1 n ++ seg 0 m) ∨ z ∈ verts p (seg 0 m ++ seg 1 n)) : Side n m p z ∧ z 3 = p 3 := by
  rcases h with h | h <;> rcases mem_verts_append.1 h with h | h <;> obtain ⟨a1, a2, a3⟩ := of_mem_verts_seg h
  · have b0 := a1 0 (by decide); have b2 := a1 2 (by decide); have b3 := a1 3 (by decide)
    refine ⟨⟨b2, ?_, ?_, ?_⟩, b3⟩ <;> omega
  · have b0 := a1 1 (by decide); have b2 := a1 2 (by decide); have b3 := a1 3 (by decide)
    simp only [walkEnd_seg_self, walkEnd_seg_of_ne _ (show (0 : Fin 4) ≠ 1 by decide), walkEnd_seg_of_ne _ (show (2 : Fin 4) ≠ 1 by decide),
      walkEnd_seg_of_ne _ (show (3 : Fin 4) ≠ 1 by decide)] at b0 b2 b3 a2 a3
    refine ⟨⟨b2, ?_, ?_, ?_⟩, b3⟩ <;> omega
  · have b0 := a1 1 (by decide); have b2 := a1 2 (by decide); have b3 := a1 3 (by decide)
    refine ⟨⟨b2, ?_, ?_, ?_⟩, b3⟩ <;> omega
  · have b0 := a1 0 (by decide); have b2 := a1 2 (by decide); have b3 := a1 3 (by decide)
    simp only [walkEnd_seg_self, walkEnd_seg_of_ne _ (show (1 : Fin 4) ≠ 0 by decide), walkEnd_seg_of_ne _ (show (2 : Fin 4) ≠ 0 by decide),
      walkEnd_seg_of_ne _ (show (3 : Fin 4) ≠ 0 by decide)] at b0 b2 b3 a2 a3
    refine ⟨⟨b2, ?_, ?_, ?_⟩, b3⟩ <;> omega

/-- The plaquettes between the boundary of the rectangle at `p` and its translate by `e₃`. -/
def belt (n m : ℕ) (p : Pt) : Multiset Plq := prism 3 p (seg 1 n ++ seg 0 m) + prism 3 p (seg 0 m ++ seg 1 n)

theorem card_belt (n m : ℕ) (p : Pt) : (belt n m p).card = 2 * (n + m) := by
  simp only [belt, Multiset.card_add, card_prism, List.length_append, seg, List.length_replicate]; ring

theorem coord_of_mem_prism_seg {μ ν : Fin 4} {p : Pt} {n : ℕ} {q : Plq} (h : q ∈ prism ν p (seg μ n)) {κ : Fin 4} (hκ : κ ≠ μ) :
    q.2 κ = p κ := by
  induction n generalizing p with
  | zero => simp [seg, prism] at h
  | succ n ih =>
    simp only [seg, List.replicate_succ, prism, stepTo, stepBase, ite_true, Multiset.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · rw [ih h, Pi.add_apply, e_of_ne hκ, add_zero]

theorem count_belt_le {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (p : Pt) (q : Plq) :
    (belt n m p).count q ≤ if q.1 ≠ (0, 1) ∧ q.2 3 = p 3 then 1 else 0 := by
  simp only [belt, prism_append, Multiset.count_add]
  have c1 := count_prism_seg_le (μ := 1) (ν := 3) (by decide) p n q
  have c2 := count_prism_seg_le (μ := 0) (ν := 3) (by decide) (walkEnd p (seg 1 n)) m q
  have c3 := count_prism_seg_le (μ := 0) (ν := 3) (by decide) p m q
  have c4 := count_prism_seg_le (μ := 1) (ν := 3) (by decide) (walkEnd p (seg 0 m)) n q
  rw [walkEnd_seg_of_ne _ (show (3 : Fin 4) ≠ 1 by decide)] at c2
  rw [walkEnd_seg_of_ne _ (show (3 : Fin 4) ≠ 0 by decide)] at c4
  -- the two sides of one direction differ in the other coordinate
  have h14 : (prism 3 p (seg 1 n)).count q = 0 ∨ (prism 3 (walkEnd p (seg 0 m)) (seg 1 n)).count q = 0 := by
    by_contra h
    rw [not_or] at h
    have h1 := coord_of_mem_prism_seg (Multiset.count_ne_zero.1 h.1) (show (0 : Fin 4) ≠ 1 by decide)
    have h2 := coord_of_mem_prism_seg (Multiset.count_ne_zero.1 h.2) (show (0 : Fin 4) ≠ 1 by decide)
    rw [walkEnd_seg_self] at h2; omega
  have h23 : (prism 3 (walkEnd p (seg 1 n)) (seg 0 m)).count q = 0 ∨ (prism 3 p (seg 0 m)).count q = 0 := by
    by_contra h
    rw [not_or] at h
    have h1 := coord_of_mem_prism_seg (Multiset.count_ne_zero.1 h.1) (show (1 : Fin 4) ≠ 0 by decide)
    have h2 := coord_of_mem_prism_seg (Multiset.count_ne_zero.1 h.2) (show (1 : Fin 4) ≠ 0 by decide)
    rw [walkEnd_seg_self] at h1; omega
  have m1 : (min 1 3, max 1 3) = ((1, 3) : Fin 4 × Fin 4) := by decide
  have m0 : (min 0 3, max 0 3) = ((0, 3) : Fin 4 × Fin 4) := by decide
  rw [m1] at c1 c4
  rw [m0] at c2 c3
  by_cases h1 : q.1 = (1, 3) ∧ q.2 3 = p 3
  · have hne : ¬ q.1 = (0, 3) := by rw [h1.1]; decide
    rw [ite_eq_right (fun h => hne h.1)] at c2 c3
    rw [ite_eq_left ⟨by rw [h1.1]; decide, h1.2⟩]
    have := c1.trans (ite_le_ite (Q := True) (fun _ => trivial) 1)
    have := c4.trans (ite_le_ite (Q := True) (fun _ => trivial) 1)
    simp only [ite_true] at *
    omega
  · rw [ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩)] at c1 c4
    have k2 := c2.trans (ite_le_ite (Q := q.1 ≠ (0, 1) ∧ q.2 3 = p 3) (fun h => ⟨by rw [h.1]; decide, h.2.1⟩) 1)
    have k3 := c3.trans (ite_le_ite (Q := q.1 ≠ (0, 1) ∧ q.2 3 = p 3) (fun h => ⟨by rw [h.1]; decide, h.2.1⟩) 1)
    omega

theorem walkEnd_rect (n m : ℕ) (p : Pt) : walkEnd p (seg 1 n ++ seg 0 m) = walkEnd p (seg 0 m ++ seg 1 n) := by
  funext κ
  simp only [walkEnd_append]
  by_cases h0 : κ = 0
  · subst h0; rw [walkEnd_seg_self, walkEnd_seg_of_ne _ (by decide), walkEnd_seg_of_ne _ (by decide), walkEnd_seg_self]
  · by_cases h1 : κ = 1
    · subst h1; simp [walkEnd_seg_self, walkEnd_seg_of_ne]
    · rw [walkEnd_seg_of_ne _ h0, walkEnd_seg_of_ne _ h1, walkEnd_seg_of_ne _ h1, walkEnd_seg_of_ne _ h0]

/-- The boundary of the rectangle is moved by one unit in the direction `3`. -/
theorem isFilling_rect_of_add {n m : ℕ} {p : Pt} {F : Multiset Plq} (h : IsFilling (rect n m (p + e 3)) F) :
    IsFilling (rect n m p) (belt n m p + F) := by
  refine (((isFilling_prism 3 p (seg 1 n ++ seg 0 m)).mul (h.conj (bd 3 p))).mul (isFilling_prism 3 p (seg 0 m ++ seg 1 n)).inv).congr ?_ ?_
  · rw [walkEnd_rect, rect, rect]; group
  · rw [belt]; abel

theorem isFilling_rect_add {n m : ℕ} {p : Pt} {F : Multiset Plq} (h : IsFilling (rect n m p) F) :
    IsFilling (rect n m (p + e 3)) (belt n m p + F) := by
  refine ((((isFilling_prism 3 p (seg 1 n ++ seg 0 m)).inv.mul h).mul (isFilling_prism 3 p (seg 0 m ++ seg 1 n))).conj (bd 3 p)⁻¹).congr ?_ ?_
  · rw [walkEnd_rect, rect, rect]; group
  · rw [belt]; abel

theorem in_of_mem_belt {S : Pt → Prop} {n m : ℕ} {p : Pt} (hS : ∀ z, Side n m p z → z 3 = p 3 ∨ z 3 = p 3 + 1 → S z) {q : Plq}
    (hq : q ∈ belt n m p) : q.In S := by
  have shift : ∀ z, Side n m (p + e 3) z ∧ z 3 = (p + e 3) 3 → S z := fun z ⟨hz, h3⟩ => by
    have c0 : (p + e 3) 0 = p 0 := by rw [Pi.add_apply, e_of_ne (by decide), add_zero]
    have c1 : (p + e 3) 1 = p 1 := by rw [Pi.add_apply, e_of_ne (by decide), add_zero]
    have c2 : (p + e 3) 2 = p 2 := by rw [Pi.add_apply, e_of_ne (by decide), add_zero]
    have c3 : (p + e 3) 3 = p 3 + 1 := by rw [Pi.add_apply, e_self]
    unfold Side at hz
    rw [c0, c1, c2] at hz
    exact hS z hz (.inr (h3.trans c3))
  rcases Multiset.mem_add.1 hq with hq | hq
  · exact in_of_mem_prism (fun z hz => hS z (side_of_mem (.inl hz)).1 (.inl (side_of_mem (.inl hz)).2)) (fun z hz => shift z (side_of_mem (.inl hz))) hq
  · exact in_of_mem_prism (fun z hz => hS z (side_of_mem (.inr hz)).1 (.inl (side_of_mem (.inr hz)).2)) (fun z hz => shift z (side_of_mem (.inr hz))) hq

theorem exists_isFilling_up (S : Pt → Prop) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (j : ℕ) (p : Pt)
    (hS : ∀ z, Side n m p z → p 3 ≤ z 3 ∧ z 3 ≤ p 3 + j → S z)
    (hS' : ∀ z : Pt, z 2 = p 2 → z 3 = p 3 + j → p 0 ≤ z 0 ∧ z 0 ≤ p 0 + m → p 1 ≤ z 1 ∧ z 1 ≤ p 1 + n → S z) :
    ∃ F : Multiset Plq, IsFilling (rect n m p) F ∧ F.card = j * (2 * (n + m)) + n * m ∧ (∀ q ∈ F, q.In S) ∧
      ∀ q, F.count q ≤ if q.1 = (0, 1) ∨ p 3 ≤ q.2 3 then 1 else 0 := by
  induction j generalizing p with
  | zero =>
    obtain ⟨F, h1, h2, h3, h4⟩ := exists_isFilling_rect S n m p fun z z2 z3 => hS' z z2 (by simpa using z3)
    exact ⟨F, h1, by simpa using h2, h3, fun q => (h4 q).trans (ite_le_ite (fun h => .inl h.1) 1)⟩
  | succ j ih =>
    have c0 : (p + e 3) 0 = p 0 := by rw [Pi.add_apply, e_of_ne (by decide), add_zero]
    have c1 : (p + e 3) 1 = p 1 := by rw [Pi.add_apply, e_of_ne (by decide), add_zero]
    have c2 : (p + e 3) 2 = p 2 := by rw [Pi.add_apply, e_of_ne (by decide), add_zero]
    have c3 : (p + e 3) 3 = p 3 + 1 := by rw [Pi.add_apply, e_self]
    obtain ⟨F, h1, h2, h3, h4⟩ := ih (p + e 3)
      (fun z hz h => by
        unfold Side at hz
        rw [c0, c1, c2] at hz; rw [c3] at h
        exact hS z hz (by push_cast; omega))
      (fun z z2 z3 z0 z1 => by
        rw [c0] at z0; rw [c1] at z1; rw [c2] at z2; rw [c3] at z3
        exact hS' z z2 (by push_cast; omega) z0 z1)
    refine ⟨belt n m p + F, isFilling_rect_of_add h1, by rw [Multiset.card_add, card_belt, h2]; ring, fun q hq => ?_, fun q => ?_⟩
    · rcases Multiset.mem_add.1 hq with hq | hq
      · exact in_of_mem_belt (fun z hz h => hS z hz (by push_cast; omega)) hq
      · exact h3 q hq
    · have k1 := count_belt_le hn hm p q
      have k2 := h4 q
      rw [c3] at k2
      rw [Multiset.count_add]
      by_cases hq : q.1 = (0, 1) ∨ p 3 + 1 ≤ q.2 3
      · rw [ite_eq_right (fun h => hq.elim h.1 fun h' => by have := h.2; omega)] at k1
        rw [ite_eq_left hq] at k2
        rw [ite_eq_left (hq.imp_right fun h => by omega)]; omega
      · rw [ite_eq_right hq] at k2
        have := k1.trans (ite_le_ite (Q := q.1 = (0, 1) ∨ p 3 ≤ q.2 3) (fun h => .inr h.2.ge) 1)
        omega

theorem exists_isFilling_low (S : Pt → Prop) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) (j : ℕ) (p : Pt)
    (hS : ∀ z, Side n m p z → p 3 - j ≤ z 3 ∧ z 3 ≤ p 3 → S z)
    (hS' : ∀ z : Pt, z 2 = p 2 → z 3 = p 3 - j → p 0 ≤ z 0 ∧ z 0 ≤ p 0 + m → p 1 ≤ z 1 ∧ z 1 ≤ p 1 + n → S z) :
    ∃ F : Multiset Plq, IsFilling (rect n m p) F ∧ F.card = j * (2 * (n + m)) + n * m ∧ (∀ q ∈ F, q.In S) ∧
      ∀ q, F.count q ≤ if q.1 = (0, 1) ∨ q.2 3 < p 3 then 1 else 0 := by
  induction j generalizing p with
  | zero =>
    obtain ⟨F, h1, h2, h3, h4⟩ := exists_isFilling_rect S n m p fun z z2 z3 => hS' z z2 (by simpa using z3)
    exact ⟨F, h1, by simpa using h2, h3, fun q => (h4 q).trans (ite_le_ite (fun h => .inl h.1) 1)⟩
  | succ j ih =>
    have c0 : (p - e 3) 0 = p 0 := by rw [Pi.sub_apply, e_of_ne (by decide), sub_zero]
    have c1 : (p - e 3) 1 = p 1 := by rw [Pi.sub_apply, e_of_ne (by decide), sub_zero]
    have c2 : (p - e 3) 2 = p 2 := by rw [Pi.sub_apply, e_of_ne (by decide), sub_zero]
    have c3 : (p - e 3) 3 = p 3 - 1 := by rw [Pi.sub_apply, e_self]
    have side : ∀ z, Side n m (p - e 3) z → Side n m p z := fun z hz => by
      unfold Side at hz ⊢
      rwa [c0, c1, c2] at hz
    obtain ⟨F, h1, h2, h3, h4⟩ := ih (p - e 3)
      (fun z hz h => by
        rw [c3] at h
        exact hS z (side z hz) (by push_cast; omega))
      (fun z z2 z3 z0 z1 => by
        rw [c0] at z0; rw [c1] at z1; rw [c2] at z2; rw [c3] at z3
        exact hS' z z2 (by push_cast; omega) z0 z1)
    refine ⟨belt n m (p - e 3) + F, (isFilling_rect_add h1).congr (by rw [sub_add_cancel]) rfl, by rw [Multiset.card_add, card_belt, h2]; ring,
      fun q hq => ?_, fun q => ?_⟩
    · rcases Multiset.mem_add.1 hq with hq | hq
      · exact in_of_mem_belt (fun z hz h => hS z (side z hz) (by rw [c3] at h; push_cast; omega)) hq
      · exact h3 q hq
    · have k1 := count_belt_le hn hm (p - e 3) q
      have k2 := h4 q
      rw [c3] at k1 k2
      rw [Multiset.count_add]
      by_cases hq : q.1 = (0, 1) ∨ q.2 3 < p 3 - 1
      · rw [ite_eq_right (fun h => hq.elim h.1 fun h' => by have := h.2; omega)] at k1
        rw [ite_eq_left hq] at k2
        rw [ite_eq_left (hq.imp_right fun h => by omega)]; omega
      · rw [ite_eq_right hq] at k2
        have := k1.trans (ite_le_ite (Q := q.1 = (0, 1) ∨ q.2 3 < p 3) (fun h => .inr (by have := h.2; omega)) 1)
        omega

namespace Boxes

variable {B : Boxes}

/-- **The closed path of a seam bond** (Core, the proof of `lem:box-extension`) is filled by at most `5K²` plaquettes of `P \ P'`, no one twice, if `P` has
at most `K` points on a side. -/
theorem exists_isFilling_seam {K : ℕ} (hK : ∀ ν, B.b ν - B.a ν < K) {x : Pt} (hx : B.Shell x) (h0 : x 0 = B.c 0) :
    ∃ F : Multiset Plq, IsFilling (B.tau x * bd 0 x * (B.tau (x + e 0))⁻¹) F ∧ F.card ≤ 5 * K ^ 2 ∧ (∀ q ∈ F, q.In B.Shell) ∧
      ∀ q, F.count q ≤ 1 := by
  obtain ⟨hb, κ, hκ⟩ := hx
  have b0 := hb 0; have b1 := hb 1; have b2 := hb 2; have b3 := hb 3
  have a0 := B.hac 0; have a1 := B.hac 1; have a2 := B.hac 2; have a3 := B.hac 3
  have c0 := B.hcd 0; have c1 := B.hcd 1; have c2 := B.hcd 2; have c3 := B.hcd 3
  have d0 := B.hdb 0; have d1 := B.hdb 1; have d2 := B.hdb 2; have d3 := B.hdb 3
  have g0 := hK 0; have g1 := hK 1; have g2 := hK 2; have g3 := hK 3
  have k0 : (x + e 0) 0 = x 0 + 1 := by rw [Pi.add_apply, e_self]
  have k1 : (x + e 0) 1 = x 1 := by rw [Pi.add_apply, e_of_ne (by decide), add_zero]
  have k2 : (x + e 0) 2 = x 2 := by rw [Pi.add_apply, e_of_ne (by decide), add_zero]
  have k3 : (x + e 0) 3 = x 3 := by rw [Pi.add_apply, e_of_ne (by decide), add_zero]
  -- the point where the two paths part, and the sides of the rectangle
  set p := walkEnd B.a (seg 3 (x 3 - B.a 3).toNat ++ seg 2 (x 2 - B.a 2).toNat) with hp
  have p0 : p 0 = B.a 0 := by simp [hp, walkEnd_append, walkEnd_seg_of_ne]
  have p1 : p 1 = B.a 1 := by simp [hp, walkEnd_append, walkEnd_seg_of_ne]
  have p2 : p 2 = x 2 := by simp [hp, walkEnd_append, walkEnd_seg_of_ne, walkEnd_seg_self]; omega
  have p3 : p 3 = x 3 := by simp [hp, walkEnd_append, walkEnd_seg_of_ne, walkEnd_seg_self]; omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n : ℤ) = x 1 - B.a 1 := ⟨(x 1 - B.a 1).toNat, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = B.b 0 - B.a 0 := ⟨(B.b 0 - B.a 0).toNat, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = x 0 - B.a 0 := ⟨(x 0 - B.a 0).toNat, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = B.b 0 - (x 0 + 1) := ⟨(B.b 0 - (x 0 + 1)).toNat, by omega⟩
  have hx' : ∀ μ, B.a μ ≤ (x + e 0) μ ∧ (x + e 0) μ ≤ B.b μ := fun μ => by
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, k0, k1, k2, k3] <;> omega
  -- the closed path is the boundary of the rectangle
  have hγ : B.tau x * bd 0 x * (B.tau (x + e 0))⁻¹ =
      walk B.a (seg 3 (x 3 - B.a 3).toNat ++ seg 2 (x 2 - B.a 2).toNat) * rect n m p *
        (walk B.a (seg 3 (x 3 - B.a 3).toNat ++ seg 2 (x 2 - B.a 2).toNat))⁻¹ := by
    have s1 : B.steps x = (seg 3 (x 3 - B.a 3).toNat ++ seg 2 (x 2 - B.a 2).toNat) ++ (seg 1 n ++ seg 0 r) := by
      rw [steps, ite_eq_left h0.le, show (x 1 - B.a 1).toNat = n by omega, show (x 0 - B.a 0).toNat = r by omega, List.append_assoc]
    have s2 : B.steps (x + e 0) = (seg 3 (x 3 - B.a 3).toNat ++ seg 2 (x 2 - B.a 2).toNat) ++ ((seg 0 m ++ seg 1 n) ++ down 0 k) := by
      simp only [steps, k0, k1, k2, k3]
      rw [ite_eq_right (by omega), show (x 1 - B.a 1).toNat = n by omega, show (B.b 0 - B.a 0).toNat = m by omega,
        show (B.b 0 - (x 0 + 1)).toNat = k by omega]
      simp only [List.append_assoc]
    have e1 : walkEnd p (seg 1 n ++ seg 0 r) = x := by
      have := walkEnd_steps hb; rwa [s1, walkEnd_append] at this
    have s3 : seg 0 m = seg 0 r ++ ((0, true) :: seg 0 k) := by
      rw [← seg_succ_append, seg, seg, seg, ← List.replicate_add]; congr 1; omega
    have e2 : walkEnd p (seg 0 m ++ seg 1 n) = walkEnd (x + e 0) (seg 0 k) := by
      rw [← walkEnd_rect, s3, ← List.append_assoc, walkEnd_append, e1]; rfl
    have w1 : walk p (seg 1 n ++ seg 0 m) = walk p (seg 1 n ++ seg 0 r) * (bd 0 x * walk (x + e 0) (seg 0 k)) := by
      rw [s3, ← List.append_assoc, walk_append, e1]; rfl
    have w2 := walk_seg_mul_down (x + e 0) 0 k
    rw [tau, tau, s1, s2, walk_append _ _ (seg 1 n ++ seg 0 r), walk_append _ _ ((seg 0 m ++ seg 1 n) ++ down 0 k), ← hp,
      walk_append p (seg 0 m ++ seg 1 n), e2, rect, w1, eq_inv_of_mul_eq_one_right w2]
    group
  have hb' : ∀ z : Pt, z 2 = p 2 → (p 0 ≤ z 0 ∧ z 0 ≤ p 0 + m) → (p 1 ≤ z 1 ∧ z 1 ≤ p 1 + n) → (B.a 3 ≤ z 3 ∧ z 3 ≤ B.b 3) →
      ∀ μ, B.a μ ≤ z μ ∧ z μ ≤ B.b μ := fun z z2 z0 z1 z3 μ => by
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega
  -- one of the coordinates `1`, `2`, `3` of `x` is outside the range of `P'`
  have hout : x 1 < B.c 1 ∨ B.d 1 < x 1 ∨ x 2 < B.c 2 ∨ B.d 2 < x 2 ∨ x 3 < B.c 3 ∨ B.d 3 < x 3 := by
    fin_cases κ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hκ <;> omega
  -- the sides, translated in the coordinate `3`, stay outside `P'`
  have hside : ∀ z, Side n m p z → (B.a 3 ≤ z 3 ∧ z 3 ≤ B.b 3) → (x 1 < B.c 1 ∨ B.d 1 < x 1 ∨ x 2 < B.c 2 ∨ B.d 2 < x 2 ∨ z 3 < B.c 3 ∨ B.d 3 < z 3) →
      B.Shell z := fun z ⟨z2, z0, z1, hz⟩ z3 ho => by
    refine ⟨hb' z z2 z0 z1 z3, ?_⟩
    rcases hz with hz | hz | hz | hz
    · exact ⟨0, .inl (by omega)⟩
    · exact ⟨0, .inr (by omega)⟩
    · exact ⟨1, .inl (by omega)⟩
    · rcases ho with ho | ho | ho | ho | ho | ho
      exacts [⟨1, .inl (by omega)⟩, ⟨1, .inr (by omega)⟩, ⟨2, .inl (by omega)⟩, ⟨2, .inr (by omega)⟩, ⟨3, .inl ho⟩, ⟨3, .inr ho⟩]
  have hcard : ∀ j : ℕ, j ≤ K → j * (2 * (n + m)) + n * m ≤ 5 * K ^ 2 := fun j hj => by
    have n1 : n ≤ K := by omega
    have m1 : m ≤ K := by omega
    calc j * (2 * (n + m)) + n * m ≤ K * (2 * (K + K)) + K * K :=
          Nat.add_le_add (Nat.mul_le_mul hj (Nat.mul_le_mul_left 2 (Nat.add_le_add n1 m1))) (Nat.mul_le_mul n1 m1)
      _ = 5 * K ^ 2 := by ring
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · refine ⟨0, IsFilling.one.congr ?_ rfl, by simp, by simp, by simp⟩
    rw [hγ, rect]; simp [seg]
  have hm0 : 0 < m := by omega
  have one : ∀ {F : Multiset Plq} {P : Plq → Prop} [DecidablePred P], (∀ q, F.count q ≤ if P q then 1 else 0) → ∀ q, F.count q ≤ 1 :=
    fun h q => (h q).trans (by split <;> simp)
  by_cases hup : (B.c 1 ≤ x 1 ∧ x 1 ≤ B.d 1) ∧ (B.c 2 ≤ x 2 ∧ x 2 ≤ B.d 2) ∧ B.d 3 < x 3
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = B.b 3 - x 3 := ⟨(B.b 3 - x 3).toNat, by omega⟩
    obtain ⟨F, h1, h2, h3, h4⟩ := exists_isFilling_up B.Shell hn0 hm0 j p
      (fun z hz h => hside z hz (by omega) (.inr (.inr (.inr (.inr (.inr (by omega)))))))
      (fun z z2 z3 z0 z1 => ⟨hb' z z2 z0 z1 (by omega), 3, .inr (by omega)⟩)
    exact ⟨F, (h1.conj _).congr hγ.symm rfl, h2.trans_le (hcard j (by omega)), h3, one h4⟩
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, (j : ℤ) = x 3 - B.a 3 := ⟨(x 3 - B.a 3).toNat, by omega⟩
    obtain ⟨F, h1, h2, h3, h4⟩ := exists_isFilling_low B.Shell hn0 hm0 j p
      (fun z hz h => hside z hz (by omega) (by omega))
      (fun z z2 z3 z0 z1 => ⟨hb' z z2 z0 z1 (by omega), 3, .inl (by omega)⟩)
    exact ⟨F, (h1.conj _).congr hγ.symm rfl, h2.trans_le (hcard j (by omega)), h3, one h4⟩

end Boxes

end CoreLean.WilsonLoop.LatticePath
