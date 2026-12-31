module

public import CoreLean.WilsonLoop.Proof.PolymerVertexSum

/-!
# Marked connected sets rooted at an unmarked vertex

## Main statements

* `SimpleGraph.RootedSumLE.marked_connected` sums connected sets with a mark at a
  point covered by an unmarked vertex.
* `SimpleGraph.RootedSumLE.marked_bipartite` needs just the two one-sided neighbour
  estimates when all marks are on the right and all roots on the left.
* `CoreLean.WilsonLoop.Cubes.rootedSumLE_component_member` gives the sum at a cube
  of the polymer after summing its decorations, with the charges of [WL].

## Implementation notes

All bounds test arbitrary finite families, even on infinite graphs. A set may be
counted at several roots and at several marks. In the component and member graph
the contact cubes of members determine edges, but only components supply roots.

## References

[WL] `lem:tree-bound`(ii), `eq:count-conditions`, `eq:root-reduction`,
`prop:rooted-sums`(i),(v).
-/

public section

open Finset Real

namespace SimpleGraph

variable {ι κ : Type*}

/-- At a fixed unmarked root, every marked set contributes its full product to
at least one term in the marked sum of [WL] `lem:tree-bound`(ii). -/
private theorem sum_prod_le_of_unmarked_root {Γ : SimpleGraph ι} {w b : ι → ℝ}
    {marked : ι → Prop} {ε : ℝ}
    (hw : ∀ v, 0 ≤ w v) (hε : 0 ≤ ε)
    (ht : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, w q * exp (2 * b q) ≤ b p / 2)
    (hm : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p ∧ marked q) →
      ∑ q ∈ s, w q * exp (2 * b q) ≤ ε * b p / 2)
    {p : ι} (hp : ¬ marked p) (T : Finset (Finset ι))
    (hc : ∀ s ∈ T, s ∈ Γ.connectedFinsetsContaining p)
    (hmark : ∀ s ∈ T, ∃ q ∈ s, marked q) :
    ∑ s ∈ T, ∏ q ∈ s, w q ≤ ε * (w p * exp (2 * b p)) := by
  classical
  let m (q : ι) := if marked q then w q else 0
  have hm₀ (q) : 0 ≤ m q := by
    unfold m
    split <;> [exact hw q; exact le_rfl]
  have htm (v : ι) (s : Finset ι) (hs : ∀ q ∈ s, Γ.Adj q v) :
      ∑ q ∈ s, m q * exp (2 * b q) ≤ ε * b v / 2 := by
    simpa only [m, ite_mul, zero_mul, sum_filter] using
      hm v (s.filter marked) fun q hq ↦ ⟨hs q (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  have hb : 0 ≤ b p := by
    have h := ht p ∅ (by simp)
    rw [sum_empty] at h
    linarith
  calc
    _ ≤ w p * ∑ s ∈ T, ∑ q ∈ s.erase p, m q * ∏ i ∈ (s.erase p).erase q, w i := by
      rw [mul_sum]
      refine sum_le_sum fun s hs ↦ ?_
      obtain ⟨q, hq, hmq⟩ := hmark s hs
      have hq' := mem_erase.mpr ⟨show q ≠ p from fun e ↦ hp (e ▸ hmq), hq⟩
      rw [← mul_prod_erase s w (hc s hs).1, ← mul_prod_erase (s.erase p) w hq']
      refine mul_le_mul_of_nonneg_left ?_ (hw p)
      refine le_trans ?_ (single_le_sum (f := fun v ↦ m v * ∏ i ∈ (s.erase p).erase v, w i)
        (fun v _ ↦ mul_nonneg (hm₀ v) (prod_nonneg fun i _ ↦ hw i)) hq')
      simp [m, hmq]
    _ ≤ w p * (ε * b p * exp (b p / 2)) := by
      rw [← sum_subtype_of_mem _ hc]
      exact mul_le_mul_of_nonneg_left
        (sum_marked_le_mul_exp_of_tree_condition hw hm₀ hε ht htm p _) (hw p)
    _ = ε * (w p * (b p * exp (b p / 2))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_exp_half_le_exp_two_mul hb) (hw p)) hε

namespace RootedSumLE

open Classical in
/-- [WL] `prop:rooted-sums`(v) after `eq:root-reduction`. A connected set has
to contain a mark, and the point has to be covered by an unmarked vertex. The
marked neighbour bound supplies the factor `ε` even when several roots qualify. -/
theorem marked_connected (Γ : SimpleGraph ι) (K : ι → Finset κ)
    (w b : ι → ℝ) (marked : ι → Prop) [DecidablePred marked] (ε A : ℝ)
    (hw : ∀ v, 0 ≤ w v) (hε : 0 ≤ ε)
    (ht : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p) →
      ∑ q ∈ s, w q * exp (2 * b q) ≤ b p / 2)
    (hm : ∀ p (s : Finset ι), (∀ q ∈ s, Γ.Adj q p ∧ marked q) →
      ∑ q ∈ s, w q * exp (2 * b q) ≤ ε * b p / 2)
    (hr : RootedSumLE K (fun p ↦ ¬ marked p) (fun p ↦ w p * exp (2 * b p)) A) :
    RootedSumLE (fun s : Finset ι ↦ (s.filter (fun p ↦ ¬ marked p)).biUnion K)
      (fun s ↦ (Γ.induce (s : Set ι)).Connected ∧ ∃ q ∈ s, marked q)
      (fun s ↦ ∏ q ∈ s, w q) (ε * A) := by
  classical
  intro x T hT
  let R := (T.biUnion id).filter fun p ↦ x ∈ K p ∧ ¬ marked p
  have hR (p) (hp : p ∈ R) : x ∈ K p ∧ ¬ marked p := (mem_filter.mp hp).2
  calc
    _ ≤ ∑ p ∈ R, ∑ s ∈ T with p ∈ s, ∏ q ∈ s, w q := by
      refine sum_le_sum_sum_of_forall_exists_mem (fun s hs ↦ ?_)
        fun _ _ _ _ ↦ prod_nonneg fun q _ ↦ hw q
      obtain ⟨p, hp, hx⟩ := mem_biUnion.mp (hT s hs).1
      obtain ⟨hps, hpm⟩ := mem_filter.mp hp
      exact ⟨p, mem_filter.mpr ⟨mem_biUnion.mpr ⟨s, hs, hps⟩, hx, hpm⟩, mem_filter.mpr ⟨hs, hps⟩⟩
    _ ≤ ∑ p ∈ R, ε * (w p * exp (2 * b p)) := by
      refine sum_le_sum fun p hp ↦ sum_prod_le_of_unmarked_root hw hε ht hm (hR p hp).2 _
        (fun s hs ↦ ?_) (fun s hs ↦ (hT s (mem_filter.mp hs).1).2.2)
      exact ⟨(mem_filter.mp hs).2, (hT s (mem_filter.mp hs).1).2.1⟩
    _ ≤ ε * A := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (hr x R hR) hε

variable {P W : Type*}

/-- [WL] `prop:rooted-sums`(v) for any bipartite graph. At a left vertex
the marked bound suffices since `ε ≤ 1`. At a right vertex there are no marked
neighbours. Only the left vertices carry root sets. -/
theorem marked_bipartite [DecidableEq κ] {Γ : SimpleGraph (P ⊕ W)} {K : P → Finset κ}
    {u a : P → ℝ} {v b : W → ℝ} {ε A : ℝ}
    (hΓ : Γ ≤ completeBipartiteGraph P W)
    (hu : ∀ p, 0 ≤ u p) (hv : ∀ w, 0 ≤ v w) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hl : ∀ p (s : Finset W), (∀ w ∈ s, Γ.Adj (.inr w) (.inl p)) →
      ∑ w ∈ s, v w * exp (2 * b w) ≤ ε * a p / 2)
    (hr : ∀ w (s : Finset P), (∀ p ∈ s, Γ.Adj (.inl p) (.inr w)) →
      ∑ p ∈ s, u p * exp (2 * a p) ≤ b w / 2)
    (ha : ∀ p, 0 ≤ a p)
    (hroot : RootedSumLE K (fun _ ↦ True) (fun p ↦ u p * exp (2 * a p)) A) :
    RootedSumLE (fun s : Finset (P ⊕ W) ↦ s.toLeft.biUnion K)
      (fun s ↦ (Γ.induce (s : Set (P ⊕ W))).Connected ∧ s.toRight.Nonempty)
      (fun s ↦ (∏ p ∈ s.toLeft, u p) * ∏ w ∈ s.toRight, v w) (ε * A) := by
  let K' := Sum.elim K (fun _ : W ↦ ∅)
  let marked (i : P ⊕ W) := i.isRight = true
  let f (i : P ⊕ W) := Sum.elim u v i * exp (2 * Sum.elim a b i)
  have hleft (p : P) (s : Finset (P ⊕ W)) (hs : ∀ i ∈ s, Γ.Adj i (.inl p)) :
      ∑ i ∈ s, f i ≤ ε * a p / 2 := by
    have he : s.toLeft = ∅ := by
      refine eq_empty_of_forall_notMem fun q hq ↦ ?_
      simpa using hΓ (hs _ (mem_toLeft.mp hq))
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight, he, sum_empty, zero_add]
    exact hl p s.toRight fun w hw ↦ hs _ (mem_toRight.mp hw)
  have hright (w : W) (s : Finset (P ⊕ W)) (hs : ∀ i ∈ s, Γ.Adj i (.inr w)) :
      s.toRight = ∅ := by
    refine eq_empty_of_forall_notMem fun q hq ↦ ?_
    simpa using hΓ (hs _ (mem_toRight.mp hq))
  have hroot' : RootedSumLE K' (fun i ↦ ¬ marked i) f A := by
    intro x s hs
    have he : s.toRight = ∅ := eq_empty_of_forall_notMem fun w hw ↦
      (hs _ (mem_toRight.mp hw)).2 rfl
    rw [sum_sum_eq_sum_toLeft_add_sum_toRight, he, sum_empty, add_zero]
    exact hroot x s.toLeft fun p hp ↦ ⟨(hs _ (mem_toLeft.mp hp)).1, trivial⟩
  intro x T hT
  have hw : ∀ i, 0 ≤ Sum.elim u v i := Sum.rec hu hv
  suffices h : ∑ s ∈ T, ∏ i ∈ s, Sum.elim u v i ≤ ε * A by
    simpa only [prod_sum_eq_prod_toLeft_mul_prod_toRight, Sum.elim_inl, Sum.elim_inr] using h
  refine marked_connected Γ K' (Sum.elim u v) (Sum.elim a b) marked ε A hw hε ?_ ?_
    hroot' x T ?_
  · rintro (p | w) s hs
    · exact (hleft p s hs).trans (div_le_div_of_nonneg_right
        (mul_le_of_le_one_left (ha p) hε') (by norm_num))
    · rw [sum_sum_eq_sum_toLeft_add_sum_toRight, hright w s hs, sum_empty, add_zero]
      exact hr w s.toLeft fun p hp ↦ hs _ (mem_toLeft.mp hp)
  · rintro (p | w) s hs
    · exact hleft p s fun i hi ↦ (hs i hi).1
    · have he := hright w s fun i hi ↦ (hs i hi).1
      have hs₀ : s = ∅ := by
        refine eq_empty_of_forall_notMem ?_
        rintro (p | q) hi
        · simpa [marked] using (hs _ hi).2
        · exact notMem_empty q (he ▸ mem_toRight.mpr hi)
      rw [hs₀, sum_empty, mul_div_assoc]
      exact mul_nonneg hε (by simpa using hr w ∅ (by simp))
  · intro s hs
    obtain ⟨hx, hc, w, hw⟩ := hT s hs
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
    refine ⟨?_, hc, .inr w, mem_toRight.mp hw, rfl⟩
    let : DecidableEq κ := Classical.typeDecidableEq κ
    rw [mem_biUnion]
    exact ⟨.inl p, mem_filter.mpr ⟨mem_toLeft.mp hp, by simp [marked]⟩, hxp⟩

/-- The cover estimate for both sides of the graph in [WL] `prop:rooted-sums`(v).
The vertices being summed each meet at least one point of `t`. -/
theorem sum_le_card_mul_of_meets {K : ι → Finset κ} {f : ι → ℝ} {A : ℝ}
    (h : RootedSumLE K (fun _ ↦ True) f A) (hf : ∀ i, 0 ≤ f i)
    {s : Finset ι} {t : Finset κ} (hs : ∀ i ∈ s, ∃ x ∈ t, x ∈ K i) :
    ∑ i ∈ s, f i ≤ #t * A := by
  classical
  calc
    _ ≤ ∑ x ∈ t, ∑ i ∈ s with x ∈ K i, f i := by
      refine sum_le_sum_sum_of_forall_exists_mem (fun i hi ↦ ?_) fun _ _ i _ ↦ hf i
      obtain ⟨x, hx, hxi⟩ := hs i hi
      exact ⟨x, hx, mem_filter.mpr ⟨hi, hxi⟩⟩
    _ ≤ ∑ _x ∈ t, A :=
      sum_le_sum fun x _ ↦ h x _ fun _ hi ↦ ⟨(mem_filter.mp hi).2, trivial⟩
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end RootedSumLE

end SimpleGraph

namespace CoreLean.WilsonLoop.Cubes

open SimpleGraph CoreLean.PolymerGrid

variable {m L : ℕ} [NeZero m] {r κ' : ℝ}

/-- The unmarked roots of [WL] `prop:rooted-sums`(v). Sum the charged component
weights on all wall-connected unions containing the prescribed cube. -/
theorem rootedSumLE_component (hr : 10 ≤ r) :
    RootedSumLE (fun p : {p : Finset (Cube m) // IsConn p} ↦ p.val) (fun _ ↦ True)
      (fun p ↦ (L : ℝ) ^ 4 * exp (-κ') * exp (-(r - 3) * #p.val) * exp (2 * #p.val))
      ((L : ℝ) ^ 4 * exp (-κ')) := by
  intro x s hs
  let t := s.map (Function.Embedding.subtype _)
  have ht : ∀ p ∈ t, x ∈ p ∧ IsConn p := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hp
    exact ⟨(hs q hq).1, q.property⟩
  calc
    _ = (L : ℝ) ^ 4 * exp (-κ') * ∑ p ∈ t, exp (-(r - 5) * #p) := by
      rw [mul_sum, sum_subtype_map_embedding (s := s) (f := fun p ↦
        (L : ℝ) ^ 4 * exp (-κ') * exp (-(r - 3) * #p.val) * exp (2 * #p.val))]
      intro p _
      rw [mul_assoc _ (exp (-(r - 3) * #p.val)), ← exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) (sum_exp_connected_le hr x t ht)

/-- The connected-set sum at `Δ₀` in [WL] `prop:rooted-sums`(v). The sets `D w`
are the cubes meeting the dependence sets. `Y w` is the norm of the insertion
and `E` stands for `K_box 𝖤_k` in (i), restricted to these cubes. The numerical
hypotheses use just the shares of `eq:count-conditions` needed for the two charges. -/
theorem rootedSumLE_component_member {W : Type*} {D : W → Finset (Cube m)}
    {Y σ : W → ℝ} {ν u E : ℝ} (hY : ∀ w, 0 ≤ Y w)
    (hD : ∀ w, (#(D w) : ℝ) ≤ 625 * u * (σ w + 1))
    (hmem : RootedSumLE D (fun _ ↦ True) (fun w ↦ Y w * exp (ν / 16 * σ w)) E)
    (hE : exp (1 / 50) * E ≤ 1 / 2) (hν : ν / 32 ≤ 1 / 50 - 1 / 60)
    (hu : 0 < u) (hr : 10 ≤ r)
    (hκ : (L : ℝ) ^ 4 * exp (-κ') ≤ ν / (1.6 * 10 ^ 5 * u)) :
    RootedSumLE
      (fun s : Finset ({p : Finset (Cube m) // IsConn p} ⊕ W) ↦ s.toLeft.biUnion Subtype.val)
      (fun s ↦ ((pointGraph (Sum.elim Subtype.val D) ⊓ completeBipartiteGraph _ _).induce
        (s : Set ({p : Finset (Cube m) // IsConn p} ⊕ W))).Connected ∧ s.toRight.Nonempty)
      (fun s ↦ (∏ p ∈ s.toLeft, (L : ℝ) ^ 4 * exp (-κ') * exp (-(r - 3) * #p.val)) *
        ∏ w ∈ s.toRight, Y w * exp (1 / 60 + ν / 64 + 3 / 64 * ν * σ w))
      (2 * exp (1 / 50) * E * ((L : ℝ) ^ 4 * exp (-κ'))) := by
  let P := {p : Finset (Cube m) // IsConn p}
  let A := (L : ℝ) ^ 4 * exp (-κ')
  have hA : 0 ≤ A := by unfold A; positivity
  let ω (w : W) := Y w * exp (1 / 60 + ν / 64 + 3 / 64 * ν * σ w)
  let b (w : W) := ν / 128 * (σ w + 1)
  have hP := rootedSumLE_component (m := m) (L := L) (κ' := κ') hr
  have hE₀ := hmem.nonneg 0
  refine RootedSumLE.marked_bipartite
    (u := fun p : P ↦ A * exp (-(r - 3) * #p.val)) (a := fun p ↦ #p.val)
    (v := ω) (b := b) (ε := 2 * exp (1 / 50) * E)
    inf_le_right (fun p ↦ mul_nonneg hA (exp_pos _).le)
    (fun w ↦ mul_nonneg (hY w) (exp_pos _).le) (by positivity) (by linarith)
    ?_ ?_ (fun _ ↦ Nat.cast_nonneg _) hP
  · -- At a component, every neighbouring member is marked.
    intro p s hs
    have hmeet : ∀ w ∈ s, ∃ x ∈ p.val, x ∈ D w := by
      intro w hw
      exact (pointGraph_adj.mp ((hs w hw).1.symm)).2
    calc
      _ ≤ exp (1 / 50) * ∑ w ∈ s, Y w * exp (ν / 16 * σ w) := by
        rw [mul_sum]
        refine sum_le_sum fun w _ ↦ ?_
        unfold ω b
        rw [mul_assoc, ← exp_add, mul_left_comm (exp (1 / 50)), ← exp_add]
        exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (hY w)
      _ ≤ exp (1 / 50) * (#p.val * E) :=
        mul_le_mul_of_nonneg_left
          (hmem.sum_le_card_mul_of_meets (fun w ↦ mul_nonneg (hY w) (exp_pos _).le) hmeet)
          (exp_pos _).le
      _ = _ := by ring
  · -- At a member, count the possible components through the contact cubes.
    intro w s hs
    have hmeet : ∀ p ∈ s, ∃ x ∈ D w, x ∈ p.val := by
      intro p hp
      exact (pointGraph_adj.mp ((hs p hp).1.symm)).2
    have hσ : 0 ≤ σ w + 1 :=
      nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans (hD w)) (by positivity)
    have hκ' : A * (1.6 * 10 ^ 5 * u) ≤ ν :=
      (le_div_iff₀ (by positivity)).mp hκ
    calc
      _ ≤ #(D w) * A := hP.sum_le_card_mul_of_meets
        (fun p ↦ mul_nonneg (mul_nonneg hA (exp_pos _).le) (exp_pos _).le) hmeet
      _ ≤ 625 * u * (σ w + 1) * A := mul_le_mul_of_nonneg_right (hD w) hA
      _ = A * (1.6 * 10 ^ 5 * u) * (σ w + 1) / 256 := by ring
      _ ≤ ν * (σ w + 1) / 256 := by gcongr
      _ = b w / 2 := by unfold b; ring

end CoreLean.WilsonLoop.Cubes
