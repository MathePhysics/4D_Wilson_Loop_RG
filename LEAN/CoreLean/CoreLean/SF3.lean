module

public import CoreLean.ParamFinalA
public import CoreLean.ShortestPaths
public import CoreLean.SFFarTerm
public import CoreLean.LocalUnitsSource

@[expose] public section

/-! # `lem:step-field`, SF3: the pieces of a shortest path

The proof of `lem:step-field`(ii) reads the seminorm `[∇_𝐔A]_{β;y}` of `def:block-bounds` (`yMod`) at the pairs `(q, p)`
of a site `q` of the block `Δ(y)` and a site `p` of `Δ̃(y)` joined by a shortest path `π`: for `|q − p|_1 ≤ a_j` and
`dist_∞(y, p) < a_j`, `‖Ad_{𝐔(π)}(∇_𝐔A)(p) − (∇_𝐔A)(q)‖ ≤ (|q − p|_1/a_j)^β[∇_𝐔A]_{β;y}` (`piece_le`).
A shortest path splits into consecutive shortest paths (`shortest_split`).
* `dinf_bc_le'`, `piece_le`, `shortest_split`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SmallFieldBlocks Transports SFBounds

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- A site lies within `(a_j − a₀)/2` of the point of its block. -/
lemma dinf_bc_le' (q : Fine) :
    Blocks.dinf (bc S.toDomSeq q) q ≤ Blocks.half S.L (S.toDomSeq.sc (bc S.toDomSeq q)) := by
  rw [Blocks.dinf_comm, sc_bc]; exact dinf_bc_le q

/-- **The modulus at a pair of a site and a site of `Δ̃` of its block** (see the module documentation). -/
lemma piece_le (U : Config N (SequenceAverages.N0 S)) {β : ℝ} (A : Forms) (i : Fin 4 × Fin 4)
    {q p : Fine} {π : List (Bond (SequenceAverages.N0 S))} (hπ : IsShortest q p π) (hne : q ≠ p)
    (hlen : Blocks.half S.L (S.toDomSeq.sc (bc S.toDomSeq q)) + Blocks.d1 q p < S.L ^ S.toDomSeq.sc (bc S.toDomSeq q))
    (hd : Blocks.d1 q p ≤ S.L ^ S.toDomSeq.sc (bc S.toDomSeq q)) :
    ‖Ad (U.hol π) (Dfw (PairConcrete.aC S) U i.1 (A i.2) p) - Dfw (PairConcrete.aC S) U i.1 (A i.2) q‖ ≤
      ((Blocks.d1 q p : ℝ) / (S.L : ℝ) ^ S.toDomSeq.sc (bc S.toDomSeq q)) ^ β *
        yMod U β A ⟨bc S.toDomSeq q, bc_mem_detB S q⟩ := by
  have h3 := dinf_bc_le' (S := S) q
  have hq : Blocks.dinf (bc S.toDomSeq q) q < S.L ^ S.toDomSeq.sc (bc S.toDomSeq q) := by omega
  have hp : Blocks.dinf (bc S.toDomSeq q) p < S.L ^ S.toDomSeq.sc (bc S.toDomSeq q) := by
    have h1 := Blocks.dinf_triangle (bc S.toDomSeq q) q p
    have h2 := Blocks.dinf_le_d1 q p
    omega
  set y : Bp S := ⟨bc S.toDomSeq q, bc_mem_detB S q⟩ with hy
  set j := S.toDomSeq.sc (bc S.toDomSeq q)
  have hmem := le_csSup (yMod_bdd U β A y) ⟨i, q, p, π, hq, hp, hne, hd, hπ, rfl⟩
  have hd0 : 0 < Blocks.d1 q p := by
    rcases Nat.eq_zero_or_pos (Blocks.d1 q p) with h | h
    · exact absurd (eq_of_d1_eq_zero h) hne
    · exact h
  have hL : (0 : ℝ) < (S.L : ℝ) ^ j := by have := S.Lpos; positivity
  set r : ℝ := (Blocks.d1 q p : ℝ) / (S.L : ℝ) ^ j with hr
  have hr0 : 0 < r := div_pos (by exact_mod_cast hd0) hL
  have hrr : r ^ β * r ^ (-β) = 1 := by rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
  have hn := norm_nonneg (Ad (U.hol π) (Dfw (PairConcrete.aC S) U i.1 (A i.2) p) - Dfw (PairConcrete.aC S) U i.1 (A i.2) q)
  calc _ = r ^ β * (r ^ (-β) *
        ‖Ad (U.hol π) (Dfw (PairConcrete.aC S) U i.1 (A i.2) p) - Dfw (PairConcrete.aC S) U i.1 (A i.2) q‖) := by
        rw [← mul_assoc, hrr, one_mul]
    _ ≤ r ^ β * yMod U β A y := mul_le_mul_of_nonneg_left hmem (Real.rpow_nonneg hr0.le _)

section Split

variable {n : ℕ} [NeZero n]

/-- **A shortest path splits into two shortest paths** at any length. -/
lemma shortest_split {x x' : Site n} {γ : List (Bond n)} (hγ : IsShortest x x' γ) (k : ℕ) :
    IsShortest x (pend x (γ.take k)) (γ.take k) ∧ IsShortest (pend x (γ.take k)) x' (γ.drop k) := by
  obtain ⟨hP, hE, hL⟩ := hγ
  have hsplit : γ = γ.take k ++ γ.drop k := (List.take_append_drop k γ).symm
  rw [hsplit, isPath_append] at hP
  have hE' : pend (pend x (γ.take k)) (γ.drop k) = x' := by rw [← pend_append, ← hsplit, hE]
  have h1 := d1_pend_le hP.1
  have h2 := d1_pend_le hP.2
  rw [hE'] at h2
  have ht := d1_triangle x (pend x (γ.take k)) x'
  have hlen : (γ.take k).length + (γ.drop k).length = γ.length := by
    rw [← List.length_append, List.take_append_drop]
  exact ⟨⟨hP.1, rfl, by omega⟩, ⟨hP.2, hE', by omega⟩⟩

omit [NeZero n] in
/-- The end of a path whose bonds have their ends in a set, from a point of the set, lies in the set. -/
lemma pend_mem {X : Set (Site n)} {x : Site n} {γ : List (Bond n)} (hx : x ∈ X)
    (hγ : ∀ b ∈ γ, b.site ∈ X ∧ b.plus ∈ X) : pend x γ ∈ X := by
  induction γ generalizing x with
  | nil => exact hx
  | cons b γ ih =>
    exact ih (hγ b (by simp)).2 fun b' hb' => hγ b' (List.mem_cons_of_mem _ hb')

end Split

end WalkFamilies
end CoreLean
