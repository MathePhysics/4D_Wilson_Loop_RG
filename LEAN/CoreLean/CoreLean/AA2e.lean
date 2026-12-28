module

public import CoreLean.AA1
public import CoreLean.WalkSupport

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA2e: the box `□^e` lies in `Y^{♯∼} ∩ Ω_{j−1}`

The step "The gauge of the cube" (core l. 20627): the cube `□^e` of `prop:landau-variants` (the cover box of `□̃^{r+9}`
at the cell width `w = L^{m₁+j}`, enlarged by `R₁w`, `R₁ = 21L`) reduces into `□̃^{r+10}` (AA2d, `(R₁ + 1)w ≤ M_wa_j/a₀`
by `6LR₁M₁ ≤ M_w`), hence into `Ω_{j−1}` (AA1), and each of its points lies within `M_wa_j < Ma_n` of a site of
`□̃^{r+9} ⊂ Y^♯`, hence in `Y^{♯∼}` (AA2b).
* `bigBox_points`; `bigBox_support`: the box lies in every support of the step (`IsWalkSupport`) and in `Ω_{j−1}`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational

/-- **The box `□^e` lies in `Y^{♯∼} ∩ Ω_{j−1}`** (see the module documentation). -/
theorem bigBox_points {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hnk : n < S.k) (hT10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {m₁ : ℕ} (h126 : 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw)
    {Ysh : Set (Tor (ellT S.L S.mT))} (hY : IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Ysh)
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q) {r : ℕ} (hr : r ≤ RW)
    (hsub : enl q (r + 9) ⊆ fineSet S Ysh) (hw : Odd (S.L ^ (m₁ + (q.1 : ℕ))))
    {x : CoverSite}
    (hx : x ∈ (boxOf (S.L ^ (m₁ + (q.1 : ℕ))) hw.pos (cubeLo hM hR q (r + 9)) (cubeHi hM hR q (r + 9))
      (cubeLo_le_hi hM hR q (r + 9))).fineSites (S.L ^ (m₁ + (q.1 : ℕ))) (21 * S.L * S.L ^ (m₁ + (q.1 : ℕ)))) :
    projZ S x ∈ fineSet S (tilde S (gridSide S (S.L ^ S.mM) n) Ysh) ∩ S.toDomSeq.Ω ((q.1 : ℕ) - 1) := by
  have hj : (q.1 : ℕ) ≤ n := scale_le_of_InD hD hq
  have hL1 : 1 ≤ S.L := S.Lpos
  -- the sizes
  have hwm : S.L ^ (m₁ + (q.1 : ℕ)) + 21 * S.L * S.L ^ (m₁ + (q.1 : ℕ)) ≤
      (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (q.1 : ℕ)) := by
    change S.L ^ (m₁ + (q.1 : ℕ)) + 21 * S.L * S.L ^ (m₁ + (q.1 : ℕ)) ≤ S.L ^ (mw + (q.1 : ℕ))
    have h1 : 1 + 21 * S.L ≤ 6 * S.L * (21 * S.L) := by nlinarith
    have h2 : (1 + 21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw :=
      (Nat.mul_le_mul_right _ h1).trans h126
    rw [pow_add, pow_add]
    nlinarith [Nat.mul_le_mul_right (S.L ^ (q.1 : ℕ)) h2]
  have hT : (r + 9 + 1 + 1) * (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (q.1 : ℕ)) + 1 ≤
      (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k) :=
    box_half_size (L := S.L) (mM := S.mM) (mT := S.mT) (k := S.k) (mw := mw) (n := n) (RW := RW) hL1 hj hnk
      (by omega) hsz hT10
  obtain ⟨hx1, y, hy, hdist⟩ := coverBox_point (S := walkSeq S n mw hmw hC) hw (r + 9) _ hwm hT hx
  refine ⟨?_, ?_⟩
  · -- `Y^{♯∼}`
    have hyY : S.ef y ∈ Ysh := hsub hy
    have hs : 0 < gridSide S (S.L ^ S.mM) n := by
      simp only [gridSide]; have := Lattices.sp_pos S.Lpos (k := S.k) n; positivity
    have hp := ellT_eq_grid S hnk.le
    have hM0 : 0 < 2 * S.L ^ (S.mT + S.k - (S.mM + n)) := by positivity
    refine mem_tilde_of_near S hs hM0 hp hY hyY (lt_of_le_of_lt hdist ?_)
    -- `L^{m_w+j}a₀ < L^{m_M}a_n`
    change ((S.L ^ (mw + (q.1 : ℕ)) : ℕ) : ℝ) * eta S.L S.k < ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n
    have hlt : S.L ^ (mw + (q.1 : ℕ)) < S.L ^ S.mM * S.L ^ n := by
      have h1 : S.L ^ mw < S.L ^ S.mM := by
        have : 2 * S.L ^ mw ≤ S.L ^ S.mM := by
          have : 2 ≤ (20 + 2 * RW) * S.L := by nlinarith
          nlinarith [Nat.mul_le_mul_right (S.L ^ mw) this]
        have : 0 < S.L ^ mw := pow_pos S.Lpos _
        omega
      rw [pow_add]
      exact Nat.mul_lt_mul_of_lt_of_le h1 (Nat.pow_le_pow_right hL1 hj) (pow_pos S.Lpos _)
    have hlt' : ((S.L ^ (mw + (q.1 : ℕ)) : ℕ) : ℝ) < ((S.L ^ S.mM : ℕ) : ℝ) * (S.L : ℝ) ^ n := by
      exact_mod_cast hlt
    have heta := eta_pos (k := S.k) S.Lpos
    have e : ((S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k n = ((S.L ^ S.mM : ℕ) : ℝ) * (S.L : ℝ) ^ n * eta S.L S.k := by
      simp only [Lattices.sp]; ring
    rw [e]
    exact mul_lt_mul_of_pos_right hlt' heta
  · -- `Ω_{j−1}`
    have hd : dist ((walkSeq S n mw hmw hC).ef (projZ (walkSeq S n mw hmw hC) x)) (cubeC hM hR (q := q)) ≤
        ((RW : ℝ) + 12) * sM (walkSeq S n mw hmw hC) q.1 := by
      refine hx1.trans (mul_le_mul_of_nonneg_right ?_ (sM_pos _).le)
      have : (r : ℝ) ≤ RW := by exact_mod_cast hr
      push_cast; linarith
    have hsc : (q.1 : ℕ) ≤ S.toDomSeq.sc (projZ S x) + 1 := sc_ge_near_walk hD hsz hq hd
    exact (S.toDomSeq.mem_iff _ _).2 (by omega)

/-- **The box `□^e` lies in the support `W ∩ Ω_{j−1}` of the step**, at every cube of the walks. -/
theorem bigBox_support {S : SeqDom} {n mw RW : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw}
    {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
    {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
    {ΩD : Set (Tor (ellT (walkSeq S n mw hmw hC).L (walkSeq S n mw hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)]
    (hnk : n < S.k) (hT10 : 10 * S.L ^ S.mM < S.L ^ S.mT) (hsz : (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM)
    {m₁ : ℕ} (h126 : 6 * S.L * (21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw)
    {W : Set (Site (SequenceAverages.N0 S))} (hW : IsWalkSupport S n mw RW ΩD W)
    {q : Cube (walkSeq S n mw hmw hC) hM hR} (hq : (toDomainsDirichlet _ hM hR hD).InD q) {r : ℕ} (hr : r ≤ RW)
    (hw : Odd (S.L ^ (m₁ + (q.1 : ℕ))))
    {x : CoverSite}
    (hx : x ∈ (boxOf (S.L ^ (m₁ + (q.1 : ℕ))) hw.pos (cubeLo hM hR q (r + 9)) (cubeHi hM hR q (r + 9))
      (cubeLo_le_hi hM hR q (r + 9))).fineSites (S.L ^ (m₁ + (q.1 : ℕ))) (21 * S.L * S.L ^ (m₁ + (q.1 : ℕ)))) :
    projZ S x ∈ W ∩ S.toDomSeq.Ω ((q.1 : ℕ) - 1) := by
  have hj : (q.1 : ℕ) ≤ n := scale_le_of_InD hD hq
  have hL1 : 1 ≤ S.L := S.Lpos
  -- the sizes
  have hwm : S.L ^ (m₁ + (q.1 : ℕ)) + 21 * S.L * S.L ^ (m₁ + (q.1 : ℕ)) ≤
      (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (q.1 : ℕ)) := by
    change S.L ^ (m₁ + (q.1 : ℕ)) + 21 * S.L * S.L ^ (m₁ + (q.1 : ℕ)) ≤ S.L ^ (mw + (q.1 : ℕ))
    have h1 : 1 + 21 * S.L ≤ 6 * S.L * (21 * S.L) := by nlinarith
    have h2 : (1 + 21 * S.L) * S.L ^ m₁ ≤ S.L ^ mw :=
      (Nat.mul_le_mul_right _ h1).trans h126
    rw [pow_add, pow_add]
    nlinarith [Nat.mul_le_mul_right (S.L ^ (q.1 : ℕ)) h2]
  have hT : (r + 9 + 1 + 1) * (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mM + (q.1 : ℕ)) + 1 ≤
      (walkSeq S n mw hmw hC).L ^ ((walkSeq S n mw hmw hC).mT + (walkSeq S n mw hmw hC).k) :=
    box_half_size (L := S.L) (mM := S.mM) (mT := S.mT) (k := S.k) (mw := mw) (n := n) (RW := RW) hL1 hj hnk
      (by omega) hsz hT10
  obtain ⟨hx1, -⟩ := coverBox_point (S := walkSeq S n mw hmw hC) hw (r + 9) _ hwm hT hx
  have hd : dist ((walkSeq S n mw hmw hC).ef (projZ (walkSeq S n mw hmw hC) x)) (cubeC hM hR (q := q)) ≤
      ((RW : ℝ) + 12) * sM (walkSeq S n mw hmw hC) q.1 := by
    refine hx1.trans (mul_le_mul_of_nonneg_right ?_ (sM_pos _).le)
    have : (r : ℝ) ≤ RW := by exact_mod_cast hr
    push_cast; linarith
  refine ⟨hW.mem_of_near_cube hq (hd.trans (mul_le_mul_of_nonneg_right (by linarith) (sM_pos _).le)), ?_⟩
  have hsc : (q.1 : ℕ) ≤ S.toDomSeq.sc (projZ S x) + 1 := sc_ge_near_walk hD hsz hq hd
  exact (S.toDomSeq.mem_iff _ _).2 (by omega)

end WalkFamilies
end CoreLean

end
