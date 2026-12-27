module

public import CoreLean.WilsonLoop.Core.Localisation

/-!
# The number of cubes of an enlargement

The enlargement `X^{∼k}` of a union `X` of cubes (`Cubes.enlargeIter`, Core `def:localisation`)
has at most `(2k + 1)⁴ #X` cubes: each cube has at most `2k + 1` neighbours at the circular
distance at most `k` in each of the four directions.

## Main statements

* `CoreLean.Blocks.card_filter_cd_sub_le`: at most `2k + 1` residues lie within the circular
  distance `k` of a residue.
* `CoreLean.WilsonLoop.Cubes.card_enlargeIter_le_two_mul_add_one`: `#X^{∼k} ≤ (2k + 1)⁴ #X`.
* `CoreLean.WilsonLoop.card_enlargeIter_le`: the weaker `#X^{∼k} ≤ (2(k + 1))⁴ #X`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes

variable {m : ℕ} [NeZero m]

/-- **At most `2k + 1` residues lie at the circular distance at most `k` from a residue**, the
sharp form of `CoreLean.card_cd_lt`. -/
theorem _root_.CoreLean.Blocks.card_filter_cd_sub_le (c : ZMod m) (k : ℕ) :
    #(univ.filter fun t : ZMod m ↦ Blocks.cd (t - c) ≤ k) ≤ 2 * k + 1 := by
  classical
  have hinj : Set.InjOn (fun t : ZMod m ↦ (t - c).valMinAbs)
      (univ.filter fun t : ZMod m ↦ Blocks.cd (t - c) ≤ k : Finset (ZMod m)) := by
    intro t _ t' _ h
    have := congrArg (fun z : ℤ ↦ (z : ZMod m)) h
    simp only [ZMod.coe_valMinAbs] at this
    exact sub_left_injective this
  have hmaps : ∀ t ∈ (univ.filter fun t : ZMod m ↦ Blocks.cd (t - c) ≤ k),
      (t - c).valMinAbs ∈ Icc (-(k : ℤ)) k := fun t ht ↦ by
    have h := (mem_filter.1 ht).2
    unfold Blocks.cd at h
    rw [mem_Icc]
    omega
  refine (card_le_card_of_injOn _ hmaps hinj).trans ?_
  rw [Int.card_Icc]
  omega

namespace Cubes

/-- **The enlargement `X^{∼k}` has at most `(2k + 1)⁴ #X` cubes.** -/
theorem card_enlargeIter_le_two_mul_add_one (k : ℕ) (X : Finset (Fin 4 → ZMod m)) :
    #(enlargeIter k X) ≤ (2 * k + 1) ^ 4 * #X := by
  classical
  have h1 : enlargeIter k X ⊆ X.biUnion fun c ↦
      Fintype.piFinset fun μ ↦ univ.filter fun t ↦ Blocks.cd (t - c μ) ≤ k := fun c' hc' ↦ by
    obtain ⟨c, hc, h⟩ := mem_enlargeIter.1 hc'
    exact mem_biUnion.2 ⟨c, hc, Fintype.mem_piFinset.2 fun μ ↦
      mem_filter.2 ⟨mem_univ _, near_iff'.1 h μ⟩⟩
  refine (card_le_card h1).trans
    ((card_biUnion_le_card_mul _ _ _ fun c _ ↦ ?_).trans_eq (mul_comm _ _))
  rw [Fintype.card_piFinset]
  exact (prod_le_prod fun μ _ ↦ Blocks.card_filter_cd_sub_le (c μ) k).trans_eq (by simp)

end Cubes

/-- **The enlargement `X^{∼k}` has at most `(2(k + 1))⁴ #X` cubes.** -/
theorem card_enlargeIter_le (k : ℕ) (X : Finset (Fin 4 → ZMod m)) :
    #(enlargeIter k X) ≤ (2 * (k + 1)) ^ 4 * #X :=
  (Cubes.card_enlargeIter_le_two_mul_add_one k X).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 4))

end CoreLean.WilsonLoop
