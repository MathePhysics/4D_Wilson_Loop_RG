module

public import CoreLean.WalkCalculusTerms

@[expose] public section

/-! # `lem:walk-calculus`(ii): (W3) of the products

BALABAN_CORE.tex, proof of `lem:walk-calculus`(ii), l. 9853: "the indices linked to a given index have their first
cubes with their radii among at most `N''` pairs, each contributing at most the constant of its family; summing over
`ι_n, …, ι_2` in turn gives at most `(N'')^{n-1}B_2⋯B_n` times the sum of `b_{ι_1}` over the indices with the given
first cube, which is at most `B_1`" (`chain_majorant`). -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity

variable {N : ℕ} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

/-- Consecutive walks of a tuple of indices are linked. -/
def ChainLinked {m : ℕ} {I : Fin (m + 1) → Type} (w : ∀ i, I i → RWalk hD RW) (ι : ∀ i, I i) : Prop :=
  ∀ i : Fin m, (w i.castSucc (ι i.castSucc)).Linked (w i.succ (ι i.succ))

open Classical in
/-- **(W3) of the products** (`lem:walk-calculus`(ii)): over a finite set of linked tuples whose first walk begins
with `(□, r)`, `Σ Π_i b_i ≤ N''^m Π_i B_i`; the indices linked to a given index have their first cubes with their
radii among at most `N''` keys (`card_linkKeys_le`), each contributing at most the constant of its family. -/
theorem chain_majorant (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) : ∀ (m : ℕ) (I : Fin (m + 1) → Type)
    (w : ∀ i, I i → RWalk hD RW) (b : ∀ i, I i → ℝ) (B : Fin (m + 1) → ℝ), (∀ i ι, 0 ≤ b i ι) → (∀ i, 0 ≤ B i) →
    (∀ i (q : Cube S hM hR) (r : ℕ) (s : Finset (I i)), (∀ ι ∈ s, (w i ι).first = (q, r)) → ∑ ι ∈ s, b i ι ≤ B i) →
    ∀ (q : Cube S hM hR) (r : ℕ) (s : Finset (∀ i, I i)),
      (∀ ι ∈ s, ChainLinked w ι ∧ (w 0 (ι 0)).first = (q, r)) →
      ∑ ι ∈ s, ∏ i, b i (ι i) ≤ countN2 S.L RW ^ m * ∏ i, B i
  | 0, I, w, b, B, hb, hB, hmaj, q, r, s, hs => by
    have hinj : Set.InjOn (fun ι : ∀ i : Fin 1, I i => ι 0) (s : Set _) := fun ι _ ι' _ h =>
      funext fun i => by rw [show i = 0 from Fin.ext (Nat.lt_one_iff.mp i.2)]; exact h
    have e : ∑ ι ∈ s, ∏ i, b i (ι i) = ∑ x ∈ s.image (fun ι => ι 0), b 0 x := by
      rw [Finset.sum_image hinj]
      exact Finset.sum_congr rfl fun ι _ => by simp
    rw [e]
    rw [pow_zero, one_mul, Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
    refine hmaj 0 q r _ fun x hx => ?_
    obtain ⟨ι, hι, rfl⟩ := Finset.mem_image.mp hx
    exact (hs ι hι).2
  | m + 1, I, w, b, B, hb, hB, hmaj, q, r, s, hs => by
    have hN : 0 ≤ countN2 S.L RW := by unfold countN2; positivity
    have hBt : 0 ≤ ∏ i : Fin (m + 1), B i.succ := Finset.prod_nonneg fun i _ => hB i.succ
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ι : ∀ i, I i => ι 0) (t := s.image fun ι => ι 0)
      (fun ι h => Finset.mem_image_of_mem _ h)]
    have hfib : ∀ x ∈ s.image (fun ι : ∀ i, I i => ι 0),
        ∑ ι ∈ s with ι 0 = x, ∏ i, b i (ι i) ≤ b 0 x * (countN2 S.L RW * (countN2 S.L RW ^ m * ∏ i : Fin (m + 1),
          B i.succ)) := by
      intro x _
      have e : ∑ ι ∈ s with ι 0 = x, ∏ i, b i (ι i) =
          b 0 x * ∑ ι ∈ s with ι 0 = x, ∏ j : Fin (m + 1), b j.succ (ι j.succ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ι hι => ?_
        rw [Fin.prod_univ_succ, (Finset.mem_filter.mp hι).2]
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (hb 0 x)
      -- the tails
      have hinj : Set.InjOn (fun ι : ∀ i, I i => Fin.tail ι) ((s.filter fun ι => ι 0 = x : Finset _) : Set _) := by
        intro ι hι ι' hι' h
        have h1 := (Finset.mem_filter.mp hι).2
        have h2 := (Finset.mem_filter.mp hι').2
        rw [← Fin.cons_self_tail ι, ← Fin.cons_self_tail ι']
        simp only at h
        rw [h, h1, h2]
      have e2 : ∑ ι ∈ s with ι 0 = x, ∏ j : Fin (m + 1), b j.succ (ι j.succ) =
          ∑ τ ∈ (s.filter fun ι => ι 0 = x).image (fun ι => Fin.tail ι), ∏ j : Fin (m + 1), b j.succ (τ j) := by
        rw [Finset.sum_image hinj]
        rfl
      rw [e2]
      set T := (s.filter fun ι : ∀ i, I i => ι 0 = x).image (fun ι => Fin.tail ι)
      have hT : ∀ τ ∈ T, ChainLinked (fun j => w j.succ) τ ∧ (w 0 x).Linked (w 1 (τ 0)) := by
        intro τ hτ
        obtain ⟨ι, hι, rfl⟩ := Finset.mem_image.mp hτ
        have h1 := (Finset.mem_filter.mp hι).2
        have hl := (hs ι (Finset.mem_filter.mp hι).1).1
        refine ⟨fun j => hl j.succ, ?_⟩
        have := hl 0
        rw [← h1]
        exact this
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun τ : ∀ j : Fin (m + 1), I j.succ => (w 1 (τ 0)).key)
        (t := linkKeys (w 0 x)) (fun τ hτ => key_mem_linkKeys (hT τ hτ).2)]
      have hk : ∀ k ∈ linkKeys (w 0 x), ∑ τ ∈ T with (w 1 (τ 0)).key = k, ∏ j : Fin (m + 1), b j.succ (τ j) ≤
          countN2 S.L RW ^ m * ∏ i : Fin (m + 1), B i.succ := by
        intro k _
        refine chain_majorant hsep m (fun j => I j.succ) (fun j => w j.succ) (fun j => b j.succ)
          (fun j => B j.succ) (fun j => hb j.succ) (fun j => hB j.succ) (fun j => hmaj j.succ) k.1 k.2 _
          fun τ hτ => ⟨(hT τ (Finset.mem_filter.mp hτ).1).1, ?_⟩
        have hkey := (Finset.mem_filter.mp hτ).2
        simp only [RWalk.key] at hkey
        rw [← hkey]
        rfl
      calc ∑ k ∈ linkKeys (w 0 x), ∑ τ ∈ T with (w 1 (τ 0)).key = k, ∏ j : Fin (m + 1), b j.succ (τ j)
          ≤ ∑ _k ∈ linkKeys (w 0 x), countN2 S.L RW ^ m * ∏ i : Fin (m + 1), B i.succ := Finset.sum_le_sum hk
        _ = (linkKeys (w 0 x)).card * (countN2 S.L RW ^ m * ∏ i : Fin (m + 1), B i.succ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ countN2 S.L RW * (countN2 S.L RW ^ m * ∏ i : Fin (m + 1), B i.succ) :=
          mul_le_mul_of_nonneg_right (card_linkKeys_le hsep (w 0 x)) (mul_nonneg (pow_nonneg hN _) hBt)
    calc ∑ x ∈ s.image (fun ι : ∀ i, I i => ι 0), ∑ ι ∈ s with ι 0 = x, ∏ i, b i (ι i)
        ≤ ∑ x ∈ s.image (fun ι : ∀ i, I i => ι 0),
            b 0 x * (countN2 S.L RW * (countN2 S.L RW ^ m * ∏ i : Fin (m + 1), B i.succ)) := Finset.sum_le_sum hfib
      _ = (∑ x ∈ s.image (fun ι : ∀ i, I i => ι 0), b 0 x) *
            (countN2 S.L RW * (countN2 S.L RW ^ m * ∏ i : Fin (m + 1), B i.succ)) := by rw [Finset.sum_mul]
      _ ≤ B 0 * (countN2 S.L RW * (countN2 S.L RW ^ m * ∏ i : Fin (m + 1), B i.succ)) := by
          refine mul_le_mul_of_nonneg_right (hmaj 0 q r _ fun x hx => ?_) (mul_nonneg hN (mul_nonneg
            (pow_nonneg hN _) hBt))
          obtain ⟨ι, hι, rfl⟩ := Finset.mem_image.mp hx
          exact (hs ι hι).2
      _ = countN2 S.L RW ^ (m + 1) * ∏ i, B i := by
          conv_rhs => rw [Fin.prod_univ_succ, pow_succ]
          ring

end WalkFamilies
end CoreLean

end
