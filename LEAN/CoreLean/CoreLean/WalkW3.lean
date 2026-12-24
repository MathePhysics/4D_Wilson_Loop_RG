module

public import CoreLean.WalkScalarWalks
public import CoreLean.WalkNeighbourCount
public import CoreLean.ScalarWalkExpansion

@[expose] public section

/-! # (W3) for the walks of `G′`

BALABAN_CORE.tex, l. 9820–9826. The walks with a given first cube and `n` further cubes are chains of length `n` of
adjacent cubes, at most `N′ⁿ` in number when every cube has at most `N′` neighbours (`card_chains_from_le`). With the
numbers `B(C/M)^n` and `2N′C ≤ M`, every finite set of walks with a given first cube has total number at most `2B`
(`ScalarWalkExpansion.walk_count`). -/

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal Finset

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

/-- `ofFn` of the entries of a list of length `n`, with any default, is the list. -/
lemma ofFn_getD_eq {α : Type*} (l : List α) (d : α) {n : ℕ} (h : l.length = n) :
    List.ofFn (fun i : Fin n => l.getD i d) = l := by
  subst h
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getD_eq_getElem _ _ h2]

open Classical in
/-- **(W3) for the walks of `G′`.** -/
theorem scalar_walk_majorant {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) {N' : ℕ}
    (hN' : ∀ q, (Finset.univ.filter (scalarDirichletAdjacent hM hR hD q)).card ≤ N') {B C M : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hM0 : 0 < M) (hcond : 2 * (N' : ℝ) * C ≤ M) (q : Cube S hM hR)
    (s : Finset {w : Cube S hM hR × List (Cube S hM hR) // (toDomainsDirichlet S hM hR hD).InD w.1 ∧
      List.IsChain (scalarDirichletAdjacent hM hR hD) (w.1 :: w.2)})
    (hs : ∀ j ∈ s, j.1.1 = q) :
    ∑ j ∈ s, B * (C / M) ^ j.1.2.length ≤ 2 * B := by
  classical
  -- the lengths are bounded by `K`
  obtain ⟨K, hK⟩ : ∃ K, ∀ j ∈ s, j.1.2.length < K :=
    ⟨(s.sup fun j => j.1.2.length) + 1, fun j hj => Nat.lt_succ_of_le (Finset.le_sup (f := fun j => j.1.2.length) hj)⟩
  -- the number of walks of each length
  have hcard : ∀ n, (s.filter fun j => j.1.2.length = n).card ≤ N' ^ n := by
    intro n
    let t : Finset (Fin n → Cube S hM hR) :=
      Finset.univ.filter fun f => List.IsChain (scalarDirichletAdjacent hM hR hD) (q :: List.ofFn f)
    have ht : t.card ≤ N' ^ n := by
      have h := card_chains_from_le (scalarDirichletAdjacent hM hR hD) hN' n q
      rwa [Fintype.card_subtype] at h
    refine le_trans (Finset.card_le_card_of_injOn (fun j => fun i : Fin n => j.1.2.getD i q) ?_ ?_) ht
    · intro j hj
      obtain ⟨hjs, hjn⟩ := Finset.mem_filter.1 hj
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [ofFn_getD_eq _ _ hjn, ← hs j hjs]
      exact j.2.2
    · intro j₁ hj₁ j₂ hj₂ he
      obtain ⟨hs₁, hn₁⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj₁)
      obtain ⟨hs₂, hn₂⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hj₂)
      have hl : j₁.1.2 = j₂.1.2 := by
        rw [← ofFn_getD_eq j₁.1.2 q hn₁, ← ofFn_getD_eq j₂.1.2 q hn₂]
        exact congrArg List.ofFn he
      exact Subtype.ext (Prod.ext ((hs j₁ hs₁).trans (hs j₂ hs₂).symm) hl)
  -- the sum by length
  have hmaps : ∀ j ∈ s, j.1.2.length ∈ Finset.range K := fun j hj => Finset.mem_range.2 (hK j hj)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  calc ∑ n ∈ Finset.range K, ∑ j ∈ s.filter (fun j => j.1.2.length = n), B * (C / M) ^ j.1.2.length
      = ∑ n ∈ Finset.range K, ((s.filter fun j => j.1.2.length = n).card : ℝ) * (B * (C / M) ^ n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.sum_congr rfl (fun j hj => by rw [(Finset.mem_filter.1 hj).2]), Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ n ∈ Finset.range K, (N' : ℝ) ^ n * (B * (C / M) ^ n) := by
        refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast hcard n
    _ ≤ 2 * B := ScalarWalkExpansion.walk_count (Nat.cast_nonneg _) hC hM0 hB hcond K

end CoreLean.WalkFamilies
