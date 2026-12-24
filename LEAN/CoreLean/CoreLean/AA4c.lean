module

public import CoreLean.AA4b
public import CoreLean.SA2c

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA4c: the facts on `□̃⁹` for the second entry

For a walk cube `□` of `𝒟_j` with `□̃⁹ ⊂ Y^♯`: every site of `□̃⁹` lies in `Y^{♯∼}` with `j ≤ sc(x) + 1` and
`a_j ≤ La(x)` (AA1, AA3b); the points within `a₀` of a site of `□̃⁹` lie in `Y^{♯∼}` (`mem_tilde_of_near`), so the box of
every pair of sites of `□̃⁹` with offsets in `[0, 1]` lies in `Y^{♯∼}` (`pairBox_sub_of_enl`).
* `enl9_facts`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

/-- **The facts on `□̃⁹`** (see the module documentation). -/
theorem enl9_facts {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR
      (Set.univ : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))))
    (hnk : n < S.k) (hT10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {Ysh : Set (Tor (ellT S.L S.mT))} (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Ysh)
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q)
    (hsub : enl q 9 ⊆ fineSet S Ysh) :
    (∀ x ∈ enl q 9, x ∈ fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Ysh) ∧
      (q.1 : ℕ) ≤ S.toDomSeq.sc x + 1 ∧ sp S.L S.k q.1 ≤ (S.L : ℝ) * vectorBlockSpacing S x) ∧
    ∀ x ∈ enl q 9, ∀ x' ∈ enl q 9, ∀ (O : Finset (Fin 4 → ℤ)) (hO : O.Nonempty), (∀ o ∈ O, ∀ ν, 0 ≤ o ν) →
      (∀ o ∈ O, ∀ ν, o ν ≤ 1) → pairBox S O hO x x' ⊆ tilde S (gridSide S (S.L ^ S.mM) n) Ysh := by
  have hj : (q.1 : ℕ) ≤ n := scale_le_of_InD hD hq
  have hLM : (0 : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast pow_pos S.Lpos _
  have hs : 0 < gridSide S (S.L ^ S.mM) n := by
    simp only [gridSide]; exact mul_pos hLM (Lattices.sp_pos S.Lpos (k := S.k) n)
  have hp := ellT_eq_grid S hnk.le
  have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := Nat.mul_pos (by norm_num) (pow_pos S.Lpos _)
  have ha0s : SequenceAverages.a0 S < gridSide S (S.L ^ S.mM) n := by
    have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have h1 : (2 : ℝ) ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
      have : 2 ≤ S.L ^ S.mM := by
        have h3 := S.three_le_L
        have : 2 ≤ (20 + 2 * RW) * S.L * S.L ^ mw :=
          calc 2 ≤ 20 + 2 * RW := by omega
            _ ≤ (20 + 2 * RW) * S.L := Nat.le_mul_of_pos_right _ S.Lpos
            _ ≤ (20 + 2 * RW) * S.L * S.L ^ mw := Nat.le_mul_of_pos_right _ (pow_pos S.Lpos _)
        omega
      exact_mod_cast this
    have h2 : SequenceAverages.a0 S ≤ sp S.L S.k n := by
      simp only [Lattices.sp, SequenceAverages.a0]
      exact le_mul_of_one_le_left (eta_pos (k := S.k) S.Lpos).le (one_le_pow₀ hL1)
    have ha0 := SequenceAverages.a0_pos S
    simp only [gridSide]
    nlinarith
  refine ⟨fun x hx => ⟨Or.inl (hsub hx), ?_, ?_⟩, fun x hx x' hx' O hO hO0 hO1 => ?_⟩
  · have hd : dist ((walkSeq S n mw hmw hC).ef x) (cubeC hM hR (q := q)) ≤
        ((RW : ℝ) + 12) * sM (walkSeq S n mw hmw hC) q.1 := by
      refine (show dist _ _ ≤ (((9 : ℕ) : ℝ) + 1) * sM _ q.1 from hx).trans
        (mul_le_mul_of_nonneg_right ?_ (sM_pos _).le)
      have : (0 : ℝ) ≤ RW := by positivity
      push_cast; linarith
    exact sc_ge_near_walk hD hsz hq hd
  · exact aj_le_L_unit hD hsz hq (r := 0) (Nat.zero_le _) hx
  · obtain ⟨hs2, hT⟩ := box_sizes (L := S.L) (mM := S.mM) (mT := S.mT) (k := S.k) (mw := mw) (m := 9) (RW := RW)
      S.Lpos hj hnk (by omega) hsz S.mM_le
    have hT' : (9 + 1) * (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (q.1 : ℕ)) + 1 ≤
        (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k) := hT
    have h2' : 2 * (9 + 1) * (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (q.1 : ℕ)) ≤
        (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k) := by
      show 2 * (9 + 1) * S.L ^ (mw + (q.1 : ℕ)) ≤ S.L ^ (S.mT + S.k)
      calc 2 * (9 + 1) * S.L ^ (mw + (q.1 : ℕ)) ≤ S.L ^ S.mM * S.L ^ (n + 1) := hs2
        _ ≤ S.L ^ S.mT * S.L ^ S.k := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right S.Lpos (by omega))
        _ = S.L ^ (S.mT + S.k) := (pow_add _ _ _).symm
    have hball : ∀ y ∈ enl q 9, ∀ z, dist ((walkSeq S n mw hmw hC).ef y) z ≤
        SequenceAverages.a0 (walkSeq S n mw hmw hC) → z ∈ tilde S (gridSide S (S.L ^ S.mM) n) Ysh :=
      fun y hy (z : Tor (ellT S.L S.mT)) hz =>
        mem_tilde_of_near S hs hM0 hp hY (hsub hy) (lt_of_le_of_lt ((dist_comm z (S.ef y)).trans_le hz) ha0s)
    exact pairBox_sub_of_enl q 9 hT' h2' hball hx hx' O hO hO0 hO1

end WalkFamilies
end CoreLean

end
