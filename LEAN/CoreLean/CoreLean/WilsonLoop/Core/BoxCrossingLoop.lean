module

public import CoreLean.WilsonLoop.Core.TreeLoopsTorus

/-!
# The closed path of a bond which enters the inner box

Let `P ⊃ P'` be boxes of points of `ℤ⁴`, and let `P⁻` be the box of the points of `P'` which do not lie in the outermost layer of `P'`. A bond from a point `x` of
`P \ P'` to a point `y` of the outermost layer of `P'` is closed by the path of the tree of `(P, P')` to `x`, by a path `σ` from the first corner of `P'` to `y` in
the outermost layer, and by the bond which joins the first corner of `P'` to the tree (Core, `lem:box-tree-values`, the changes (c) and (d) of the closed path).

* `LatticePath.Boxes.exists_isFilling_shrink`: the paths to a point of `P \ P'` in the trees of `(P, P⁻)` and of `(P, P')` differ by at most `5K²` plaquettes.
* `LatticePath.Boxes.exists_isFilling_crossing`: the closed path of the bond is filled by at most `40K²` plaquettes of `P \ P⁻`, no one more than `14` times.
* `LatticePath.Boxes.exists_isFilling_refine`: the path `σ` in the lattice with `L` times as many points on a side, from centre to centre of the blocks, closed by the
  paths of the tree of the next pair of boxes, is filled by at most `30K²` plaquettes, no one more than `10` times (the change (a)).

The path `σ` is the path of the tree of `(P', P⁻)`. It consists of increasing steps followed by decreasing steps of the direction `0`; the Core takes a path which is
monotone in each coordinate.
-/

@[expose] public section

namespace CoreLean.WilsonLoop.LatticePath

namespace Boxes

variable (B : Boxes)

/-- The boxes `(P, P⁻)`: the points of `P \ P⁻` are those of `P \ P'` and of the outermost layer of `P'`. -/
def shrink (h : ∀ μ, B.c μ + 1 < B.d μ) : Boxes where
  a := B.a
  b := B.b
  c μ := B.c μ + 1
  d μ := B.d μ - 1
  hac μ := (B.hac μ).trans (lt_add_one _)
  hcd μ := by have := h μ; omega
  hdb μ := by have := B.hdb μ; omega

/-- The boxes `(P', P⁻)`: the points of `P' \ P⁻` form the outermost layer of `P'`. -/
def surface (h : ∀ μ, B.c μ + 1 < B.d μ) : Boxes where
  a := B.c
  b := B.d
  c μ := B.c μ + 1
  d μ := B.d μ - 1
  hac μ := lt_add_one _
  hcd μ := by have := h μ; omega
  hdb μ := by omega

variable {B}

theorem Shell.shrink {h : ∀ μ, B.c μ + 1 < B.d μ} {x : Pt} (hx : B.Shell x) : (B.shrink h).Shell x :=
  ⟨hx.1, hx.2.imp fun μ hμ => hμ.imp (fun h1 => h1.trans (lt_add_one _)) fun h1 => (sub_one_lt _).trans h1⟩

theorem Shell.shrink_of_surface {h : ∀ μ, B.c μ + 1 < B.d μ} {x : Pt} (hx : (B.surface h).Shell x) : (B.shrink h).Shell x :=
  ⟨fun μ => ⟨(B.hac μ).le.trans (hx.1 μ).1, (hx.1 μ).2.trans (B.hdb μ).le⟩, hx.2⟩

/-- The first corner of `P'`, lowered in the coordinate `0`, lies in `P \ P'`. -/
theorem shell_corner_sub : B.Shell (B.c - e 0) := by
  refine ⟨fun μ => ?_, 0, Or.inl (by rw [Pi.sub_apply, e_self]; omega)⟩
  have h1 := B.hac μ; have h2 := B.hcd μ; have h3 := B.hdb μ
  by_cases hμ : μ = 0
  · subst hμ; rw [Pi.sub_apply, e_self]; omega
  · rw [Pi.sub_apply, e_of_ne hμ]; omega

/-- The two trees have the same path to `x`, unless `x₀` is the coordinate `0` of the first corner of `P⁻`. -/
theorem tau_shrink (h : ∀ μ, B.c μ + 1 < B.d μ) {x : Pt} (hx : x 0 ≠ B.c 0 + 1) : (B.shrink h).tau x = B.tau x := by
  have h' : x 0 ≤ (B.shrink h).c 0 ↔ x 0 ≤ B.c 0 := by change _ ≤ B.c 0 + 1 ↔ _; omega
  unfold tau steps
  by_cases hc : x 0 ≤ B.c 0
  · rw [ite_eq_left (h'.2 hc), ite_eq_left hc]; rfl
  · rw [ite_eq_right (mt h'.1 hc), ite_eq_right hc]; rfl

/-- **The paths of the two trees to one point** (Core, `lem:box-tree-values`, the change (c)): the closed path `τ'_x τ_x⁻¹` of the trees of `(P, P⁻)` and of `(P, P')`
is trivial, unless `x₀` is the coordinate `0` of the first corner of `P⁻`, when it is the closed path of a seam bond of the tree of `(P, P⁻)`. -/
theorem exists_isFilling_shrink (h : ∀ μ, B.c μ + 1 < B.d μ) {K : ℕ} (hK : ∀ ν, B.b ν - B.a ν < K) {x : Pt} (hx : B.Shell x) :
    ∃ F : Multiset Plq, IsFilling ((B.shrink h).tau x * (B.tau x)⁻¹) F ∧ F.card ≤ 5 * K ^ 2 ∧ (∀ q ∈ F, q.In (B.shrink h).Shell) ∧ ∀ q, F.count q ≤ 1 := by
  by_cases h0 : x 0 = B.c 0 + 1
  · obtain ⟨F, h1, h2, h3, h4⟩ := (B.shrink h).exists_isFilling_seam (K := K) hK (hx.shrink (h := h)) h0
    refine ⟨F, h1.congr ?_ rfl, h2, h3, h4⟩
    have hb := hx.1 0
    have hd := h 0; have hd' := B.hdb 0
    have e1 : (B.b 0 - x 0).toNat = (B.b 0 - (x + e 0) 0).toNat + 1 := by rw [Pi.add_apply, e_self]; omega
    have hxe : ∀ μ, B.a μ ≤ (x + e 0) μ ∧ (x + e 0) μ ≤ B.b μ := fun μ => by
      have := hx.1 μ
      by_cases hμ : μ = 0
      · subst hμ; rw [Pi.add_apply, e_self]; omega
      · rw [Pi.add_apply, e_of_ne hμ, add_zero]; exact this
    have e2 : B.steps x = (B.shrink h).steps (x + e 0) ++ [(0, false)] := by
      have h5 : ¬ x 0 ≤ B.c 0 := by omega
      have h6 : ¬ (x + e 0) 0 ≤ (B.shrink h).c 0 := by rw [Pi.add_apply, e_self]; change ¬ _ ≤ B.c 0 + 1; omega
      simp only [steps, ite_eq_right h5, ite_eq_right h6, e1]
      simp only [shrink, down, List.replicate_succ', List.append_assoc, Pi.add_apply, e_of_ne (show (3 : Fin 4) ≠ 0 by decide),
        e_of_ne (show (2 : Fin 4) ≠ 0 by decide), e_of_ne (show (1 : Fin 4) ≠ 0 by decide), add_zero]
    have e3 : walkEnd B.a ((B.shrink h).steps (x + e 0)) = x + e 0 := (B.shrink h).walkEnd_steps hxe
    have e4 : B.tau x = (B.shrink h).tau (x + e 0) * (bd 0 x)⁻¹ := by
      simp only [tau]
      rw [e2, walk_append, e3]
      simp [walk, stepBd, shrink]
    rw [e4]; group
  · exact ⟨0, IsFilling.one.congr (by rw [tau_shrink h h0, mul_inv_cancel]) rfl, by simp, by simp, by simp⟩

/-- A path which is monotone in the coordinate `0` has at most one seam bond. -/
theorem seams_le_one {τ : Bool} (x : Pt) (l : List Step) (hl : ∀ s ∈ l, s.2 = τ) : B.seams x l ≤ 1 := by
  suffices H : ∀ (l : List Step) (x : Pt), (∀ s ∈ l, s.2 = τ) → B.seams x l ≤ if (if τ then x 0 ≤ B.c 0 else B.c 0 < x 0) then 1 else 0 from
    (H l x hl).trans (by split_ifs <;> simp)
  intro l
  induction l with
  | nil => exact fun x _ => Nat.zero_le _
  | cons s l ih =>
    intro x hl
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    have h1 := ih (stepTo x s) hl.2
    obtain ⟨μ, σ⟩ := s
    obtain rfl : σ = τ := hl.1
    simp only [seams, stepBase, stepTo] at h1 ⊢
    by_cases hμ : μ = 0
    · subst hμ
      cases σ
      · simp only [Bool.false_eq_true, ite_false, Pi.sub_apply, e_self, true_and] at h1 ⊢
        split_ifs at h1 ⊢ <;> omega
      · simp only [ite_true, Pi.add_apply, e_self, true_and] at h1 ⊢
        split_ifs at h1 ⊢ <;> omega
    · cases σ
      · simp only [Bool.false_eq_true, ite_false, Pi.sub_apply, e_of_ne (Ne.symm hμ), sub_zero, hμ, false_and, zero_add] at h1 ⊢
        exact h1
      · simp only [ite_true, Pi.add_apply, e_of_ne (Ne.symm hμ), add_zero, hμ, false_and, ite_false, zero_add] at h1 ⊢
        exact h1

/-- The loops of the tree for a path of increasing steps followed by decreasing steps. -/
theorem exists_isFilling_append {K : ℕ} (hK : ∀ ν, B.b ν - B.a ν < K) (x : Pt) (l l' : List Step) (hl : ∀ y ∈ verts x (l ++ l'), B.Shell y)
    (h1 : ∀ s ∈ l, s.2 = true) (h2 : ∀ s ∈ l', s.2 = false) :
    ∃ F : Multiset Plq, IsFilling (B.tau x * walk x (l ++ l') * (B.tau (walkEnd x (l ++ l')))⁻¹) F ∧
      F.card ≤ 4 * K * (l ++ l').length + 10 * K ^ 2 ∧ (∀ q ∈ F, q.In B.Shell) ∧ ∀ q, F.count q ≤ 10 := by
  obtain ⟨F, a1, a2, a3, a4⟩ := exists_isFilling_path hK x l (fun y hy => hl y (mem_verts_append.2 (Or.inl hy))) (σ := fun _ => true) h1
  obtain ⟨F', b1, b2, b3, b4⟩ := exists_isFilling_path hK (walkEnd x l) l' (fun y hy => hl y (mem_verts_append.2 (Or.inr hy))) (σ := fun _ => false) h2
  have s1 := B.seams_le_one x l h1
  have s2 := B.seams_le_one (walkEnd x l) l' h2
  refine ⟨F + F', (a1.mul b1).congr ?_ rfl, ?_, fun q hq => (Multiset.mem_add.1 hq).elim (a3 q) (b3 q), fun q => ?_⟩
  · rw [walk_append, walkEnd_append]; group
  · have c1 : 4 * K * (l.length - B.seams x l) ≤ 4 * K * l.length := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have c2 : 4 * K * (l'.length - B.seams (walkEnd x l) l') ≤ 4 * K * l'.length := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have c3 : 5 * K ^ 2 * B.seams x l ≤ 5 * K ^ 2 := (Nat.mul_le_mul_left _ s1).trans (mul_one _).le
    have c4 : 5 * K ^ 2 * B.seams (walkEnd x l) l' ≤ 5 * K ^ 2 := (Nat.mul_le_mul_left _ s2).trans (mul_one _).le
    rw [Multiset.card_add, List.length_append, Nat.mul_add]
    omega
  · have c1 := a4 q; have c2 := b4 q
    rw [Multiset.count_add]; omega

/-- The path of the tree consists of increasing steps followed by decreasing steps, at most `5k` in all if the sides of `P` have at most `k` bonds. -/
theorem exists_steps_eq_append {k : ℕ} (hk : ∀ ν, B.b ν - B.a ν ≤ k) {x : Pt} (hx : ∀ μ, B.a μ ≤ x μ ∧ x μ ≤ B.b μ) :
    ∃ l l' : List Step, B.steps x = l ++ l' ∧ (∀ s ∈ l, s.2 = true) ∧ (∀ s ∈ l', s.2 = false) ∧ (B.steps x).length ≤ 5 * k := by
  have k0 := hk 0; have k1 := hk 1; have k2 := hk 2; have k3 := hk 3
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  by_cases h : x 0 ≤ B.c 0
  · refine ⟨B.steps x, [], (List.append_nil _).symm, fun s hs => ?_, by simp, ?_⟩
    · rw [steps, ite_eq_left h] at hs
      simp only [seg, List.mem_append, List.mem_replicate] at hs
      rcases hs with hs | hs | hs | hs <;> rw [hs.2]
    · rw [steps, ite_eq_left h]
      simp only [seg, List.length_append, List.length_replicate]
      omega
  · refine ⟨seg 3 (x 3 - B.a 3).toNat ++ (seg 2 (x 2 - B.a 2).toNat ++ (seg 0 (B.b 0 - B.a 0).toNat ++ seg 1 (x 1 - B.a 1).toNat)),
      down 0 (B.b 0 - x 0).toNat, ?_, fun s hs => ?_, fun s hs => ?_, ?_⟩
    · rw [steps, ite_eq_right h]; simp only [List.append_assoc]
    · simp only [seg, List.mem_append, List.mem_replicate] at hs
      rcases hs with hs | hs | hs | hs <;> rw [hs.2]
    · rw [(List.mem_replicate.1 hs).2]
    · rw [steps, ite_eq_right h]
      simp only [seg, down, List.length_append, List.length_replicate]
      omega

/-- **The closed path of a bond which enters the inner box** (Core, `lem:box-tree-values`, the changes (c) and (d)). Let `s` be a step from a point `x` of `P \ P'` to a
point `y` of the outermost layer of `P'`, and `σ` the path from the first corner of `P'` to `y` in this layer. The closed path which goes to `x` in the tree of
`(P, P')`, along the bond to `y`, back along `σ`, and back to the tree along the bond of the direction `0`, is filled by at most `40K²` plaquettes with their corners
in `P \ P⁻`, no one more than `14` times. -/
theorem exists_isFilling_crossing (h : ∀ μ, B.c μ + 1 < B.d μ) {K : ℕ} (hK : ∀ ν, B.b ν - B.a ν < K) {x : Pt} {s : Step} (hx : B.Shell x)
    (hy : (B.surface h).Shell (stepTo x s)) :
    ∃ F : Multiset Plq, IsFilling (B.tau x * stepBd x s * (walk B.c ((B.surface h).steps (stepTo x s)))⁻¹ * (bd 0 (B.c - e 0))⁻¹ * (B.tau (B.c - e 0))⁻¹) F ∧
      F.card ≤ 40 * K ^ 2 ∧ (∀ q ∈ F, q.In (B.shrink h).Shell) ∧ ∀ q, F.count q ≤ 14 := by
  set y := stepTo x s with hydef
  have hK1 : 4 ≤ K := by have := hK 0; have := B.hac 0; have := h 0; have := B.hdb 0; omega
  obtain ⟨F₁, a1, a2, a3, a4⟩ := exists_isFilling_shrink h hK hx
  obtain ⟨F₂, b1, b2, b3, b4⟩ := (B.shrink h).exists_isFilling_step (K := K) hK (hx.shrink (h := h)) (s := s) hy.shrink_of_surface
  obtain ⟨l, l', e1, e2, e3, e4⟩ := (B.surface h).exists_steps_eq_append (k := K - 3)
    (fun ν => by have := hK ν; have := B.hac ν; have := B.hdb ν; change B.d ν - B.c ν ≤ _; omega) hy.1
  have hend : walkEnd B.c (l ++ l') = y := e1 ▸ (B.surface h).walkEnd_steps hy.1
  have hc : stepTo (B.c - e 0) (0, true) = B.c := by simp [stepTo]
  obtain ⟨F₃, c1, c2, c3, c4⟩ := (B.shrink h).exists_isFilling_append (K := K) hK (B.c - e 0) ((0, true) :: l) l' (fun z hz => by
      simp only [List.cons_append, verts, List.mem_cons, hc] at hz
      rcases hz with rfl | hz
      · exact shell_corner_sub.shrink
      · rw [← e1] at hz
        exact ((B.surface h).shell_of_mem_verts hy hz).shrink_of_surface)
    (fun t ht => by rcases List.mem_cons.1 ht with rfl | ht; exacts [rfl, e2 t ht]) e3
  have hw : walk (B.c - e 0) ((0, true) :: l ++ l') = bd 0 (B.c - e 0) * walk B.c (l ++ l') := by
    simp only [List.cons_append, walk, hc]; rfl
  have hw' : walkEnd (B.c - e 0) ((0, true) :: l ++ l') = y := by
    simp only [List.cons_append, walkEnd, hc]; exact hend
  have ht : (B.shrink h).tau (B.c - e 0) = B.tau (B.c - e 0) := tau_shrink h (by rw [Pi.sub_apply, e_self]; omega)
  rw [hw, hw', ht] at c1
  refine ⟨F₁ + F₂ + F₃, ((a1.inv.mul b1).mul c1.inv).congr ?_ rfl, ?_, fun q hq => ?_, fun q => ?_⟩
  · rw [e1, ← hydef]; group
  · have hK2 : K ≤ K ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_left K (by omega)
    have d2 : F₂.card ≤ 5 * K ^ 2 := by
      refine b2.trans ?_
      split
      · exact le_rfl
      · omega
    have d3 : ((0, true) :: l ++ l').length ≤ 5 * K := by
      rw [e1] at e4
      simp only [List.cons_append, List.length_cons]
      omega
    have d4 : F₃.card ≤ 30 * K ^ 2 := c2.trans (by
      calc 4 * K * ((0, true) :: l ++ l').length + 10 * K ^ 2 ≤ 4 * K * (5 * K) + 10 * K ^ 2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ d3) _
        _ = 30 * K ^ 2 := by ring)
    rw [Multiset.card_add, Multiset.card_add]
    omega
  · rcases Multiset.mem_add.1 hq with hq | hq
    · exact (Multiset.mem_add.1 hq).elim (a3 q) (b3 q)
    · exact c3 q hq
  · have g1 := a4 q; have g2 := b4 q; have g3 := c4 q
    rw [Multiset.count_add, Multiset.count_add]
    split_ifs at g2 <;> omega

end Boxes

/-! ### The path in the finer lattice -/

/-- The steps of a path in the lattice with `L` times as many points on a side. -/
def refineSteps (L : ℕ) (l : List Step) : List Step := l.flatMap (List.replicate L)

theorem walkEnd_replicate (p : Pt) (s : Step) (n : ℕ) : walkEnd p (List.replicate n s) = p + (if s.2 then (n : ℤ) else -n) • e s.1 := by
  induction n generalizing p with
  | zero => simp [walkEnd]
  | succ n ih =>
    rw [List.replicate_succ, walkEnd, ih, stepTo]
    split <;> push_cast <;> module

theorem of_mem_verts_replicate {p z : Pt} {s : Step} {n : ℕ} (h : z ∈ verts p (List.replicate n s)) :
    ∃ m : ℕ, m ≤ n ∧ z = p + (if s.2 then (m : ℤ) else -m) • e s.1 := by
  induction n generalizing p with
  | zero => exact ⟨0, le_rfl, by simpa [verts] using h⟩
  | succ n ih =>
    rw [List.replicate_succ, verts, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, Nat.zero_le _, by simp⟩
    · obtain ⟨m, hm, rfl⟩ := ih h
      refine ⟨m + 1, Nat.succ_le_succ hm, ?_⟩
      rw [stepTo]
      split <;> push_cast <;> module

namespace Boxes

/-- The boxes `F` are the points of the finer lattice in `P'` and in the next box, which stays farther than a block from the complement of `P'`; the blocks of the
points of `P'` have `L = 2h + 1` points on a side, and `S` are the boxes of `P'` and `P⁻`. -/
structure IsRefinement (S F : Boxes) (L h : ℕ) : Prop where
  hL : L = 2 * h + 1
  hSc : ∀ μ, S.c μ = S.a μ + 1
  hSd : ∀ μ, S.d μ = S.b μ - 1
  hb : ∀ μ, F.b μ = F.a μ + L * (S.b μ - S.a μ + 1) - 1
  hc : ∀ μ, F.a μ + L ≤ F.c μ
  hd : ∀ μ, F.d μ + L ≤ F.b μ

/-- The centre of the block of the point `v` of `P'` in the finer lattice. -/
def centrePt (S F : Boxes) (L h : ℕ) (v : Pt) : Pt := fun μ => F.a μ + h + L * (v μ - S.a μ)

variable {S F : Boxes} {L h : ℕ}

theorem walkEnd_centrePt (v : Pt) (s : Step) : walkEnd (centrePt S F L h v) (List.replicate L s) = centrePt S F L h (stepTo v s) := by
  rw [walkEnd_replicate]
  funext μ
  by_cases hμ : μ = s.1
  · subst hμ; unfold stepTo; split <;> simp [centrePt, e_self] <;> ring
  · unfold stepTo; split <;> simp [centrePt, e_of_ne hμ]

theorem walkEnd_refineSteps (v : Pt) (l : List Step) :
    walkEnd (centrePt S F L h v) (refineSteps L l) = centrePt S F L h (walkEnd v l) := by
  induction l generalizing v with
  | nil => rfl
  | cons s l ih => rw [refineSteps, List.flatMap_cons, walkEnd_append, walkEnd_centrePt]; exact ih _

/-- The straight path between the centres of two blocks of the outermost layer of `P'` stays in the shell of the finer lattice: both blocks touch the complement of
`P'` in a direction other than that of the path. -/
theorem IsRefinement.shell_of_mem_verts_replicate (H : IsRefinement S F L h) {v z : Pt} {s : Step} (hv : S.Shell v) (hv' : S.Shell (stepTo v s))
    (hz : z ∈ verts (centrePt S F L h v) (List.replicate L s)) : F.Shell z := by
  obtain ⟨m, hm, rfl⟩ := of_mem_verts_replicate hz
  obtain ⟨hb, κ, hκ⟩ := hv
  obtain ⟨hb', κ', hκ'⟩ := hv'
  have hLh := H.hL
  have hL0 : (0 : ℤ) < L := by omega
  have hmL : (m : ℤ) ≤ L := by exact_mod_cast hm
  -- the coordinates of the path
  have coord : ∀ μ, F.a μ ≤ (centrePt S F L h v + (if s.2 then (m : ℤ) else -m) • e s.1) μ ∧
      (centrePt S F L h v + (if s.2 then (m : ℤ) else -m) • e s.1) μ ≤ F.b μ := by
    intro μ
    have b1 := hb μ; have b2 := hb' μ
    have b3 := H.hb μ
    have m1 : (0 : ℤ) ≤ L * (v μ - S.a μ) := mul_nonneg hL0.le (by omega)
    have m2 : (L : ℤ) * (v μ - S.a μ) ≤ L * (S.b μ - S.a μ) := mul_le_mul_of_nonneg_left (by omega) hL0.le
    have m3 : (L : ℤ) * (S.b μ - S.a μ + 1) = L * (S.b μ - S.a μ) + L := by ring
    by_cases hμ : μ = s.1
    · subst hμ
      simp only [Pi.add_apply, Pi.smul_apply, e_self, smul_eq_mul, mul_one, centrePt]
      simp only [stepTo] at b2
      split_ifs at b2 ⊢ with hs
      · rw [Pi.add_apply, e_self] at b2
        have m4 : (L : ℤ) * (v s.1 - S.a s.1) + L ≤ L * (S.b s.1 - S.a s.1) := by
          calc (L : ℤ) * (v s.1 - S.a s.1) + L = L * (v s.1 + 1 - S.a s.1) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) hL0.le
        omega
      · rw [Pi.sub_apply, e_self] at b2
        have m4 : (L : ℤ) ≤ L * (v s.1 - S.a s.1) := by
          calc (L : ℤ) = L * 1 := (mul_one _).symm
            _ ≤ _ := mul_le_mul_of_nonneg_left (by omega) hL0.le
        omega
    · simp only [Pi.add_apply, Pi.smul_apply, e_of_ne hμ, smul_eq_mul, mul_zero, add_zero, centrePt]
      omega
  -- a direction other than that of the step, in which `v` is extremal
  obtain ⟨ν, hν, hνe⟩ : ∃ ν, ν ≠ s.1 ∧ (v ν = S.a ν ∨ v ν = S.b ν) := by
    have g1 : v κ = S.a κ ∨ v κ = S.b κ := by
      have := hb κ; have := H.hSc κ; have := H.hSd κ; omega
    have g2 : stepTo v s κ' = S.a κ' ∨ stepTo v s κ' = S.b κ' := by
      have := hb' κ'; have := H.hSc κ'; have := H.hSd κ'; omega
    by_cases k1 : κ = s.1
    · by_cases k2 : κ' = s.1
      · exfalso
        subst k1; rw [k2] at g2
        have i1 := S.hcd s.1; have i2 := H.hSc s.1; have i3 := H.hSd s.1
        have i4 := hb s.1; have i5 := hb' s.1
        simp only [stepTo] at g2 i5
        split_ifs at g2 i5
        · rw [Pi.add_apply, e_self] at g2 i5; omega
        · rw [Pi.sub_apply, e_self] at g2 i5; omega
      · refine ⟨κ', k2, ?_⟩
        simp only [stepTo] at g2
        split_ifs at g2
        · rwa [Pi.add_apply, e_of_ne k2, add_zero] at g2
        · rwa [Pi.sub_apply, e_of_ne k2, sub_zero] at g2
    · exact ⟨κ, k1, g1⟩
  refine ⟨coord, ν, ?_⟩
  have c1 := H.hc ν; have c2 := H.hd ν; have c3 := H.hb ν
  simp only [Pi.add_apply, Pi.smul_apply, e_of_ne hν, smul_eq_mul, mul_zero, add_zero, centrePt]
  rcases hνe with g | g <;> rw [g]
  · left; rw [sub_self, mul_zero]; omega
  · right
    have m3 : (L : ℤ) * (S.b ν - S.a ν + 1) = L * (S.b ν - S.a ν) + L := by ring
    omega

/-- The centre of the block of a point of the outermost layer of `P'` lies in the shell of the finer lattice. -/
theorem IsRefinement.shell_centrePt (H : IsRefinement S F L h) {v : Pt} (hv : S.Shell v) : F.Shell (centrePt S F L h v) := by
  obtain ⟨hb, κ, hκ⟩ := hv
  have hLh := H.hL
  have hL0 : (0 : ℤ) < L := by omega
  refine ⟨fun μ => ?_, κ, ?_⟩
  · have b1 := hb μ; have b3 := H.hb μ
    have m1 : (0 : ℤ) ≤ L * (v μ - S.a μ) := mul_nonneg hL0.le (by omega)
    have m2 : (L : ℤ) * (v μ - S.a μ) ≤ L * (S.b μ - S.a μ) := mul_le_mul_of_nonneg_left (by omega) hL0.le
    have m3 : (L : ℤ) * (S.b μ - S.a μ + 1) = L * (S.b μ - S.a μ) + L := by ring
    simp only [centrePt]; omega
  · have g : v κ = S.a κ ∨ v κ = S.b κ := by
      have := hb κ; have := H.hSc κ; have := H.hSd κ; omega
    have c1 := H.hc κ; have c2 := H.hd κ; have c3 := H.hb κ
    simp only [centrePt]
    rcases g with g | g <;> rw [g]
    · left; rw [sub_self, mul_zero]; omega
    · right
      have m3 : (L : ℤ) * (S.b κ - S.a κ + 1) = L * (S.b κ - S.a κ) + L := by ring
      omega

theorem IsRefinement.shell_of_mem_verts (H : IsRefinement S F L h) {v z : Pt} {l : List Step} (hl : ∀ y ∈ verts v l, S.Shell y)
    (hz : z ∈ verts (centrePt S F L h v) (refineSteps L l)) : F.Shell z := by
  induction l generalizing v with
  | nil =>
    obtain rfl : z = centrePt S F L h v := by simpa [verts, refineSteps] using hz
    exact H.shell_centrePt (hl v (mem_verts_self _ _))
  | cons s l ih =>
    simp only [verts, List.mem_cons, forall_eq_or_imp] at hl
    rw [refineSteps, List.flatMap_cons, mem_verts_append, walkEnd_centrePt] at hz
    exact hz.elim (H.shell_of_mem_verts_replicate hl.1 (hl.2 _ (mem_verts_self _ _))) (ih hl.2)

/-- **The path in the outermost layer, in the finer lattice** (Core, `lem:box-tree-values`, the change (a)): the path from the centre of the block of the first corner of
`P'` to that of the block of `y`, along the straight paths of `L` bonds between the centres, closed by the paths of the tree of the next pair of boxes, is filled by at
most `30K²` plaquettes of its shell, no one more than `10` times. -/
theorem IsRefinement.exists_isFilling_refine (H : IsRefinement S F L h) {K : ℕ} (hK : ∀ ν, F.b ν - F.a ν < K) {y : Pt} (hy : S.Shell y) :
    ∃ Q : Multiset Plq, IsFilling (F.tau (centrePt S F L h S.a) * walk (centrePt S F L h S.a) (refineSteps L (S.steps y)) *
        (F.tau (centrePt S F L h y))⁻¹) Q ∧
      Q.card ≤ 30 * K ^ 2 ∧ (∀ q ∈ Q, q.In F.Shell) ∧ ∀ q, Q.count q ≤ 10 := by
  have hL0 : 0 < L := by have := H.hL; omega
  have hk : ∀ ν, S.b ν - S.a ν ≤ (K / L : ℕ) := fun ν => by
    have h1 := hK ν; have h2 := H.hb ν
    have m3 : (L : ℤ) * (S.b ν - S.a ν + 1) = (S.b ν - S.a ν) * L + L := by ring
    push_cast
    exact (Int.le_ediv_iff_mul_le (by exact_mod_cast hL0)).2 (by omega)
  obtain ⟨l, l', e1, e2, e3, e4⟩ := S.exists_steps_eq_append hk hy.1
  have hend : walkEnd S.a (l ++ l') = y := e1 ▸ S.walkEnd_steps hy.1
  have happ : refineSteps L (l ++ l') = refineSteps L l ++ refineSteps L l' := List.flatMap_append
  have hsgn : ∀ {τ : Bool} {l : List Step}, (∀ s ∈ l, s.2 = τ) → ∀ s ∈ refineSteps L l, s.2 = τ := fun hl s hs => by
    obtain ⟨t, ht, hs⟩ := List.mem_flatMap.1 hs
    rw [(List.mem_replicate.1 hs).2]; exact hl t ht
  have hlen : ∀ l : List Step, (refineSteps L l).length = L * l.length := fun l => by
    simp [refineSteps, List.length_flatMap, mul_comm]
  obtain ⟨Q, q1, q2, q3, q4⟩ := F.exists_isFilling_append hK (centrePt S F L h S.a) (refineSteps L l) (refineSteps L l') (fun z hz => by
      rw [← happ, ← e1] at hz
      exact H.shell_of_mem_verts (fun v hv => S.shell_of_mem_verts hy hv) hz) (hsgn e2) (hsgn e3)
  rw [← happ, walkEnd_refineSteps, hend] at q1
  refine ⟨Q, q1.congr (by rw [e1]) rfl, q2.trans ?_, q3, q4⟩
  have d1 : (refineSteps L l ++ refineSteps L l').length ≤ 5 * K := by
    rw [← happ, hlen, ← e1]
    calc L * (S.steps y).length ≤ L * (5 * (K / L)) := Nat.mul_le_mul_left _ e4
      _ = 5 * (L * (K / L)) := by ring
      _ ≤ 5 * K := Nat.mul_le_mul_left _ (Nat.mul_div_le K L)
  calc 4 * K * (refineSteps L l ++ refineSteps L l').length + 10 * K ^ 2 ≤ 4 * K * (5 * K) + 10 * K ^ 2 := Nat.add_le_add_right (Nat.mul_le_mul_left _ d1) _
    _ = 30 * K ^ 2 := by ring

end Boxes

end CoreLean.WilsonLoop.LatticePath
