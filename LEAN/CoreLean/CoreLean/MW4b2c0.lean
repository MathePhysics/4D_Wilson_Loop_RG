module

public import CoreLean.MW4b2b

@[expose] public section

/-! # `lem:minimiser-walks`(iv): the constant `C'_Δ` in the core's form

BALABAN_CORE.tex, `lem:minimiser-walks` (l. 10394): `C'_Δ = 160NC_QL⁹c₁(½, 2^{-5}δ_D)e^{18L²}`. The bound of a term
(`delta_term_blk_le`) gives `48NK_{C2}c_{se}L⁶c₁(¼, 2^{-4}δ_D)e^{2+12L}`; with `C_Q = K_{C2}c_{se}` this is at most the core's
constant: `c₁(α, δ)` depends on `αδ` only (`¼·2^{-4} = ½·2^{-5}`), `L⁶ ≤ L⁹`, `2 + 12L ≤ 18L²`, `48 ≤ 160`.
* `c1_mul_eq`, `cDelta_le`. -/

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages

/-- `c₁(α, δ)` depends on `αδ` only. -/
lemma c1_mul_eq (S : SeqDom) {α δ α' δ' : ℝ} (h : α * δ = α' * δ') :
    (S.toContSeq).c1 α δ = (S.toContSeq).c1 α' δ' := by
  unfold Summation.ContSeq.c1
  rw [h]

/-- **The constant of the bound of a term is at most the core's `C'_Δ`** with `C_Q = K_{C2}c_{se}`. -/
lemma cDelta_le (S : SeqDom) (N : ℕ) {KC2 δD : ℝ} (hK : 0 ≤ KC2) :
    48 * N * KC2 * (cse S) * (S.L : ℝ) ^ 6 * (S.toContSeq).c1 (1 / 4) (δD / 2 ^ 4) *
        Real.exp ((2 * (2 + 16 * (S.L : ℝ)) + (4 + 16 * (S.L : ℝ))) / 4) ≤
      160 * N * (KC2 * cse S) * (S.L : ℝ) ^ 9 * (S.toContSeq).c1 (1 / 2) (δD / 2 ^ 5) *
        Real.exp (18 * (S.L : ℝ) ^ 2) := by
  have hc : (S.toContSeq).c1 (1 / 4) (δD / 2 ^ 4) = (S.toContSeq).c1 (1 / 2) (δD / 2 ^ 5) :=
    c1_mul_eq S (by ring)
  rw [hc]
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hse := cse_nonneg S
  have hc1 : 0 ≤ (S.toContSeq).c1 (1 / 2) (δD / 2 ^ 5) := c1_nonneg (S := S) _ _
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hL6 : (S.L : ℝ) ^ 6 ≤ (S.L : ℝ) ^ 9 := pow_le_pow_right₀ hL1 (by norm_num)
  have hE : Real.exp ((2 * (2 + 16 * (S.L : ℝ)) + (4 + 16 * (S.L : ℝ))) / 4) ≤ Real.exp (18 * (S.L : ℝ) ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hA : 0 ≤ N * (KC2 * cse S) * (S.toContSeq).c1 (1 / 2) (δD / 2 ^ 5) := by positivity
  have hL6p : (0 : ℝ) ≤ (S.L : ℝ) ^ 6 := by positivity
  have hEp := Real.exp_pos ((2 * (2 + 16 * (S.L : ℝ)) + (4 + 16 * (S.L : ℝ))) / 4)
  calc 48 * N * KC2 * (cse S) * (S.L : ℝ) ^ 6 * (S.toContSeq).c1 (1 / 2) (δD / 2 ^ 5) *
        Real.exp ((2 * (2 + 16 * (S.L : ℝ)) + (4 + 16 * (S.L : ℝ))) / 4)
      = 48 * (N * (KC2 * cse S) * (S.toContSeq).c1 (1 / 2) (δD / 2 ^ 5)) * ((S.L : ℝ) ^ 6 *
          Real.exp ((2 * (2 + 16 * (S.L : ℝ)) + (4 + 16 * (S.L : ℝ))) / 4)) := by ring
    _ ≤ 160 * (N * (KC2 * cse S) * (S.toContSeq).c1 (1 / 2) (δD / 2 ^ 5)) * ((S.L : ℝ) ^ 9 *
          Real.exp (18 * (S.L : ℝ) ^ 2)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right (by norm_num) hA) (mul_le_mul hL6 hE hEp.le (by positivity))
          (by positivity) (by positivity)
    _ = 160 * N * (KC2 * cse S) * (S.L : ℝ) ^ 9 * (S.toContSeq).c1 (1 / 2) (δD / 2 ^ 5) *
        Real.exp (18 * (S.L : ℝ) ^ 2) := by ring

end WalkFamilies
end CoreLean

end
