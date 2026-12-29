module

public import CoreLean.WilsonLoop.Core.TwoBoxTree

/-!
# The closed path of one bond in the tree of two boxes

For a bond from `x` to `x + e_μ` of `P \ P'` the closed path `τ_x (x, x + e_μ) τ_{x + e_μ}⁻¹` is filled by plaquettes of `P \ P'` (Core, the proofs of
`lem:box-extension` and `lem:tree-loops`). If the bond is not a seam bond, which is a bond `(x, x + e₀)` with `x₀ = y₀⁻`, the two paths agree up to the
segment of the coordinate `μ` and then run parallel, and the closed path bounds at most four strips of plaquettes
(`LatticePath.Boxes.exists_isFilling_bond`).
-/

@[expose] public section

namespace CoreLean.WilsonLoop.LatticePath

/-- The four corners of a plaquette satisfy `S`. -/
def Plq.In (S : Pt → Prop) (q : Plq) : Prop :=
  S q.2 ∧ S (q.2 + e q.1.1) ∧ S (q.2 + e q.1.2) ∧ S (q.2 + e q.1.1 + e q.1.2)

theorem Plq.in_plq {S : Pt → Prop} {μ ν : Fin 4} {y : Pt} (h0 : S y) (h1 : S (y + e μ)) (h2 : S (y + e ν)) (h3 : S (y + e μ + e ν)) :
    (plq μ ν y).In S := by
  rcases le_total μ ν with h | h
  · simp only [Plq.In, plq, min_eq_left h, max_eq_right h]; exact ⟨h0, h1, h2, h3⟩
  · simp only [Plq.In, plq, min_eq_right h, max_eq_left h]; exact ⟨h0, h2, h1, by rwa [add_right_comm]⟩

/-- The least and the greatest end of the bond of a step from `x` are the ends of the step. -/
theorem stepBase_mem (x : Pt) (s : Step) (S : Pt → Prop) (h0 : S x) (h1 : S (stepTo x s)) : S (stepBase x s) ∧ S (stepBase x s + e s.1) := by
  rcases s with ⟨μ, _ | _⟩
  · simpa [stepBase, stepTo] using ⟨h1, h0⟩
  · simpa [stepBase, stepTo] using ⟨h0, h1⟩

theorem mem_verts_self (x : Pt) (l : List Step) : x ∈ verts x l := by cases l <;> simp [verts]

/-- The plaquettes between a path and its translate have their corners on the two paths. -/
theorem in_of_mem_prism {S : Pt → Prop} {ν : Fin 4} {x : Pt} {l : List Step} (h1 : ∀ z ∈ verts x l, S z)
    (h2 : ∀ z ∈ verts (x + e ν) l, S z) {q : Plq} (hq : q ∈ prism ν x l) : q.In S := by
  induction l generalizing x with
  | nil => simp [prism] at hq
  | cons s l ih =>
    simp only [verts, List.mem_cons, forall_eq_or_imp] at h1 h2
    rw [stepTo_add] at h2
    rcases Multiset.mem_cons.1 hq with rfl | hq
    · obtain ⟨a1, a2⟩ := stepBase_mem x s S h1.1 (h1.2 _ (mem_verts_self _ _))
      obtain ⟨b1, b2⟩ := stepBase_mem x s (fun z => S (z + e ν)) h2.1 (h2.2 _ (mem_verts_self _ _))
      exact Plq.in_plq a1 a2 b1 b2
    · exact ih h1.2 h2.2 hq

theorem ite_le_ite {P Q : Prop} [Decidable P] [Decidable Q] (h : P → Q) (n : ℕ) : (if P then n else 0) ≤ if Q then n else 0 := by
  by_cases hP : P
  · rw [ite_eq_left hP, ite_eq_left (h hP)]
  · rw [ite_eq_right hP]; exact Nat.zero_le _

/-- **A strip of plaquettes along a segment** has no plaquette twice, and its plaquettes have the directions `μ`, `ν` and the coordinate `ν` of the
segment. -/
theorem count_prism_seg_le {μ ν : Fin 4} (hμ : ν ≠ μ) (p : Pt) (n : ℕ) (q : Plq) :
    (prism ν p (seg μ n)).count q ≤ if q.1 = (min μ ν, max μ ν) ∧ q.2 ν = p ν ∧ p μ ≤ q.2 μ then 1 else 0 := by
  induction n generalizing p with
  | zero => simp [seg, prism]
  | succ n ih =>
    have h := ih (p + e μ)
    simp only [Pi.add_apply, e_self, e_of_ne hμ, add_zero] at h
    have hc : (prism ν p (seg μ (n + 1))).count q = (prism ν (p + e μ) (seg μ n)).count q + if q = plq μ ν p then 1 else 0 := by
      simp only [seg, List.replicate_succ, prism, stepTo, stepBase, ite_true, Multiset.count_cons]
    rw [hc]
    by_cases hq : q = plq μ ν p
    · subst hq
      rw [ite_eq_right (fun h' => by have := h'.2.2; simp only [plq] at this; omega)] at h
      rw [ite_eq_left rfl, ite_eq_left ⟨rfl, rfl, le_rfl⟩]; omega
    · rw [ite_eq_right hq, add_zero]
      exact h.trans (ite_le_ite (fun h' => ⟨h'.1, h'.2.1, by have := h'.2.2; omega⟩) 1)

theorem count_prism_down_le {μ ν : Fin 4} (hμ : ν ≠ μ) (p : Pt) (n : ℕ) (q : Plq) :
    (prism ν p (down μ n)).count q ≤ if q.1 = (min μ ν, max μ ν) ∧ q.2 ν = p ν ∧ q.2 μ < p μ then 1 else 0 := by
  induction n generalizing p with
  | zero => simp [down, prism]
  | succ n ih =>
    have h := ih (p - e μ)
    simp only [Pi.sub_apply, e_self, e_of_ne hμ, sub_zero] at h
    have hc : (prism ν p (down μ (n + 1))).count q =
        (prism ν (p - e μ) (down μ n)).count q + if q = plq μ ν (p - e μ) then 1 else 0 := by
      simp only [down, List.replicate_succ, prism, stepTo, stepBase, Bool.false_eq_true, ite_false, Multiset.count_cons]
    rw [hc]
    by_cases hq : q = plq μ ν (p - e μ)
    · subst hq
      rw [ite_eq_right (fun h' => by have := h'.2.2; simp only [plq, Pi.sub_apply, e_self] at this; omega)] at h
      rw [ite_eq_left rfl, ite_eq_left ⟨rfl, by simp only [plq, Pi.sub_apply, e_of_ne hμ, sub_zero], by simp only [plq, Pi.sub_apply, e_self]; omega⟩]; omega
    · rw [ite_eq_right hq, add_zero]
      exact h.trans (ite_le_ite (fun h' => ⟨h'.1, h'.2.1, by have := h'.2.2; omega⟩) 1)

theorem strip_ne : ∀ {δ δ' μ : Fin 4}, δ ≠ δ' → μ ≠ δ → μ ≠ δ' → (min δ μ, max δ μ) ≠ (min δ' μ, max δ' μ) := by decide

/-- The closed path between two paths which agree along `l₁` and then run parallel at the distance one along `l₂`. -/
theorem isFilling_insert (a : Pt) (l₁ l₂ : List Step) (ν : Fin 4) :
    IsFilling (walk a (l₁ ++ l₂) * bd ν (walkEnd a (l₁ ++ l₂)) * (walk a (l₁ ++ (ν, true) :: l₂))⁻¹) (prism ν (walkEnd a l₁) l₂) := by
  refine ((isFilling_prism ν (walkEnd a l₁) l₂).conj (walk a l₁)).congr ?_ rfl
  simp only [walk_append, walkEnd_append, walk, stepBd, stepTo, ite_true]
  group

theorem seg_succ_append (μ : Fin 4) (n : ℕ) (l : List Step) : seg μ (n + 1) ++ l = seg μ n ++ (μ, true) :: l := by
  rw [seg, List.replicate_succ', List.append_assoc]; rfl

namespace Boxes

variable {B : Boxes}

/-- **The closed path of a bond which is not a seam bond** (Core, the proof of `lem:box-extension`) is filled by at most `4K` plaquettes of `P \ P'`, if
`P` has at most `K` points on a side. No plaquette occurs more than twice, and every one has the direction of the bond as one of its directions and lies
between the ends of the bond. -/
theorem exists_isFilling_bond {K : ℕ} (hK : ∀ ν, B.b ν - B.a ν < K) {x : Pt} {μ : Fin 4} (hx : B.Shell x) (hx' : B.Shell (x + e μ))
    (hs : ¬ (μ = 0 ∧ x 0 = B.c 0)) :
    ∃ F : Multiset Plq, IsFilling (B.tau x * bd μ x * (B.tau (x + e μ))⁻¹) F ∧ F.card ≤ 4 * K ∧ (∀ q ∈ F, q.In B.Shell) ∧
      ∀ q, F.count q ≤ if (q.1.1 = μ ∨ q.1.2 = μ) ∧ q.2 μ = x μ then 2 else 0 := by
  have hb := hx.1
  have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3
  have g0 := hK 0; have g1 := hK 1; have g2 := hK 2; have g3 := hK 3
  -- it is enough to give the common part and the parallel part of the two paths
  have main : ∀ l₁ l₂ : List Step, B.steps x = l₁ ++ l₂ → B.steps (x + e μ) = l₁ ++ (μ, true) :: l₂ → l₂.length ≤ 4 * K →
      (∀ q, (prism μ (walkEnd B.a l₁) l₂).count q ≤ if (q.1.1 = μ ∨ q.1.2 = μ) ∧ q.2 μ = x μ then 2 else 0) →
      ∃ F : Multiset Plq, IsFilling (B.tau x * bd μ x * (B.tau (x + e μ))⁻¹) F ∧ F.card ≤ 4 * K ∧ (∀ q ∈ F, q.In B.Shell) ∧
        ∀ q, F.count q ≤ if (q.1.1 = μ ∨ q.1.2 = μ) ∧ q.2 μ = x μ then 2 else 0 := by
    intro l₁ l₂ e1 e2 hl hc
    have he : walkEnd B.a (l₁ ++ l₂) = x := e1 ▸ walkEnd_steps hb
    refine ⟨_, (isFilling_insert B.a l₁ l₂ μ).congr ?_ rfl, (card_prism _ _ _).trans_le hl, fun q hq => in_of_mem_prism ?_ ?_ hq, hc⟩
    · rw [he, tau, tau, e1, e2]
    · exact fun z hz => shell_of_mem_verts hx (e1 ▸ mem_verts_append.2 (.inr hz))
    · refine fun z hz => shell_of_mem_verts hx' (e2 ▸ mem_verts_append.2 (.inr ?_))
      simp only [verts, stepTo, ite_true]
      exact List.mem_cons_of_mem _ hz
  have hadd : ∀ ν, (x + e μ) ν = x ν + if ν = μ then 1 else 0 := fun ν => by
    split
    · next h => subst h; rw [Pi.add_apply, e_self]
    · next h => rw [Pi.add_apply, e_of_ne h]
  have len : ∀ (ν : Fin 4) (n : ℕ), (seg ν n).length = n ∧ (down ν n).length = n := fun ν n => ⟨List.length_replicate, List.length_replicate⟩
  have hcast : ∀ ν, (x ν + 1 - B.a ν).toNat = (x ν - B.a ν).toNat + 1 := fun ν => by have := (hb ν).1; omega
  -- the counts in the strips of the three other directions
  have sum4 : ∀ (l : List Step) (p : Pt) (q : Plq), p μ = x μ →
      (∃ α β : Fin 4, μ ≠ α ∧ μ ≠ β ∧ α ≠ β ∧ ∃ n m k r : ℕ, ∃ γ : Fin 4, μ ≠ γ ∧ γ ≠ α ∧ γ ≠ β ∧
        l = seg γ r ++ (seg α n ++ (seg β m ++ down α k))) →
      (prism μ p l).count q ≤ if (q.1.1 = μ ∨ q.1.2 = μ) ∧ q.2 μ = x μ then 2 else 0 := by
    rintro l p q hp ⟨α, β, ha, hb', hab, n, m, k, r, γ, hc, hca, hcb, rfl⟩
    simp only [prism_append, Multiset.count_add]
    have c1 := count_prism_seg_le hc p r q
    have c2 := count_prism_seg_le ha (walkEnd p (seg γ r)) n q
    have c3 := count_prism_seg_le hb' (walkEnd (walkEnd p (seg γ r)) (seg α n)) m q
    have c4 := count_prism_down_le ha (walkEnd (walkEnd (walkEnd p (seg γ r)) (seg α n)) (seg β m)) k q
    simp only [walkEnd_seg_of_ne _ hc, walkEnd_seg_of_ne _ ha, walkEnd_seg_of_ne _ hb', hp] at c1 c2 c3 c4
    have dm : ∀ δ : Fin 4, q.1 = (min δ μ, max δ μ) → q.1.1 = μ ∨ q.1.2 = μ := fun δ h => by
      rw [h]; rcases le_total δ μ with h | h
      · exact .inr (max_eq_right h)
      · exact .inl (min_eq_right h)
    have dac := strip_ne hca hc ha
    have dbc := strip_ne hcb hc hb'
    have dab := strip_ne hab ha hb'
    split_ifs with hq
    · split_ifs at c1 c2 c3 c4 <;> first | omega | (exfalso; simp_all)
    · have n1 : ∀ δ (P : Prop), ¬ (q.1 = (min δ μ, max δ μ) ∧ q.2 μ = x μ ∧ P) := fun δ P h => hq ⟨dm δ h.1, h.2.1⟩
      rw [ite_eq_right (n1 _ _)] at c1 c2 c3 c4
      omega
  have k0 := hadd 0; have k1 := hadd 1; have k2 := hadd 2; have k3 := hadd 3
  have z : ∀ ν, seg ν 0 = [] ∧ down ν 0 = [] := fun ν => ⟨rfl, rfl⟩
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by omega
  · simp only [ite_true] at k0
    rw [ite_eq_right (by decide), add_zero] at k1 k2 k3
    rcases lt_trichotomy (x 0) (B.c 0) with hlt | heq | hgt
    · refine main (B.steps x) [] (List.append_nil _).symm ?_ (by simp) (fun q => by simp [prism])
      simp only [steps, k0, k1, k2, k3, hcast]
      rw [ite_eq_left hlt.le, ite_eq_left (by omega)]
      simp only [List.append_assoc]
      rw [← List.append_nil (seg 0 _), seg_succ_append]
    · exact absurd ⟨rfl, heq⟩ hs
    · -- the two paths differ by the last step only
      have hk : (B.b 0 - x 0).toNat = (B.b 0 - (x 0 + 1)).toNat + 1 := by have := hx'.1 0; omega
      refine ⟨0, IsFilling.one.congr ?_ rfl, by simp, by simp, by simp⟩
      have hl : B.steps x = B.steps (x + e 0) ++ [(0, false)] := by
        simp only [steps, k0, k1, k2, k3]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), hk, down, List.replicate_succ']
        simp only [List.append_assoc]; rfl
      rw [tau, tau, hl, walk_append, walkEnd_steps hx'.1]
      simp [walk, stepBd]
  · simp only [ite_true] at k1
    rw [ite_eq_right (by decide), add_zero] at k0 k2 k3
    by_cases hk : x 0 ≤ B.c 0
    · refine main (seg 3 (x 3 - B.a 3).toNat ++ (seg 2 (x 2 - B.a 2).toNat ++ seg 1 (x 1 - B.a 1).toNat)) (seg 0 (x 0 - B.a 0).toNat)
        ?_ ?_ ?_ fun q => sum4 _ _ q ?_ ⟨0, 2, by decide, by decide, by decide, (x 0 - B.a 0).toNat, 0, 0, 0, 3, by decide, by decide, by decide, ?_⟩
      · simp only [steps, ite_eq_left hk, List.append_assoc]
      · simp only [steps, k0, k1, k2, k3, hcast, ite_eq_left hk, List.append_assoc, seg_succ_append]
      · simp only [len]; omega
      · simp [walkEnd_append, walkEnd_seg_self, walkEnd_seg_of_ne]; omega
      · simp [z]
    · refine main (seg 3 (x 3 - B.a 3).toNat ++ (seg 2 (x 2 - B.a 2).toNat ++ (seg 0 (B.b 0 - B.a 0).toNat ++ seg 1 (x 1 - B.a 1).toNat)))
        (down 0 (B.b 0 - x 0).toNat)
        ?_ ?_ ?_ fun q => sum4 _ _ q ?_ ⟨0, 2, by decide, by decide, by decide, 0, 0, (B.b 0 - x 0).toNat, 0, 3, by decide, by decide, by decide, ?_⟩
      · simp only [steps, ite_eq_right hk, List.append_assoc]
      · simp only [steps, k0, k1, k2, k3, hcast, ite_eq_right hk, List.append_assoc, seg_succ_append]
      · simp only [len]; omega
      · simp [walkEnd_append, walkEnd_seg_self, walkEnd_seg_of_ne]; omega
      · simp [z]
  · simp only [ite_true] at k2
    rw [ite_eq_right (by decide), add_zero] at k0 k1 k3
    by_cases hk : x 0 ≤ B.c 0
    · refine main (seg 3 (x 3 - B.a 3).toNat ++ seg 2 (x 2 - B.a 2).toNat) (seg 1 (x 1 - B.a 1).toNat ++ seg 0 (x 0 - B.a 0).toNat)
        ?_ ?_ ?_ fun q => sum4 _ _ q ?_ ⟨0, 3, by decide, by decide, by decide, (x 0 - B.a 0).toNat, 0, 0, (x 1 - B.a 1).toNat, 1, by decide, by decide, by decide, ?_⟩
      · simp only [steps, ite_eq_left hk, List.append_assoc]
      · simp only [steps, k0, k1, k2, k3, hcast, ite_eq_left hk, List.append_assoc, seg_succ_append]
      · simp only [len, List.length_append]; omega
      · simp [walkEnd_append, walkEnd_seg_self, walkEnd_seg_of_ne]; omega
      · simp only [z, List.append_nil]
    · refine main (seg 3 (x 3 - B.a 3).toNat ++ seg 2 (x 2 - B.a 2).toNat)
        (seg 0 (B.b 0 - B.a 0).toNat ++ (seg 1 (x 1 - B.a 1).toNat ++ down 0 (B.b 0 - x 0).toNat))
        ?_ ?_ ?_ fun q => sum4 _ _ q ?_ ⟨0, 1, by decide, by decide, by decide, (B.b 0 - B.a 0).toNat, (x 1 - B.a 1).toNat, (B.b 0 - x 0).toNat, 0, 3, by decide, by decide, by decide, ?_⟩
      · simp only [steps, ite_eq_right hk, List.append_assoc]
      · simp only [steps, k0, k1, k2, k3, hcast, ite_eq_right hk, List.append_assoc, seg_succ_append]
      · simp only [len, List.length_append]; omega
      · simp [walkEnd_append, walkEnd_seg_self, walkEnd_seg_of_ne]; omega
      · simp only [z, List.nil_append]
  · simp only [ite_true] at k3
    rw [ite_eq_right (by decide), add_zero] at k0 k1 k2
    by_cases hk : x 0 ≤ B.c 0
    · refine main (seg 3 (x 3 - B.a 3).toNat) (seg 2 (x 2 - B.a 2).toNat ++ (seg 1 (x 1 - B.a 1).toNat ++ seg 0 (x 0 - B.a 0).toNat))
        ?_ ?_ ?_ fun q => sum4 _ _ q ?_ ⟨1, 0, by decide, by decide, by decide, (x 1 - B.a 1).toNat, (x 0 - B.a 0).toNat, 0, (x 2 - B.a 2).toNat, 2, by decide, by decide, by decide, ?_⟩
      · simp only [steps, ite_eq_left hk]
      · simp only [steps, k0, k1, k2, k3, hcast, ite_eq_left hk, seg_succ_append]
      · simp only [len, List.length_append]; omega
      · simp [walkEnd_seg_self]; omega
      · simp only [z, List.append_nil]
    · refine main (seg 3 (x 3 - B.a 3).toNat)
        (seg 2 (x 2 - B.a 2).toNat ++ (seg 0 (B.b 0 - B.a 0).toNat ++ (seg 1 (x 1 - B.a 1).toNat ++ down 0 (B.b 0 - x 0).toNat)))
        ?_ ?_ ?_ fun q => sum4 _ _ q ?_ ⟨0, 1, by decide, by decide, by decide, _, _, _, _, 2, by decide, by decide, by decide, rfl⟩
      · simp only [steps, ite_eq_right hk]
      · simp only [steps, k0, k1, k2, k3, hcast, ite_eq_right hk, seg_succ_append]
      · simp only [len, List.length_append]; omega
      · simp [walkEnd_seg_self]; omega

end Boxes

end CoreLean.WilsonLoop.LatticePath
