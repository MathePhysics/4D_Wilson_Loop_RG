module

public import CoreLean.RemRows
public import CoreLean.RemRowsAll

@[expose] public section

/-! # The layer norm of the data on the rows of `Z(σ)` from the field on those rows

The proof of `lem:remainder-local`: the field with parameters reads `𝔟 = PΛB'` on the rows of `Z(σ)` only, where the
quadruple is admissible; so its layer norm there needs the bound of `B'` at those rows only. At a row `c` of the layer
`n` the datum is `P(a_c^{-1}B(b))`, with the weight `a_c`, so the layer norm on `Z` is at most `‖P‖M` if
`‖B(b)‖ ≤ M` at the bonds `b` of the rows of `Z` of the layer `n` (`rowsZ_layerNorm_le`); the rows of the other layers
vanish.
* `rowsZ_layerNorm_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths WalkLocal BlockFormDirichlet PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The layer norm on `Z` of `PΛB` is at most `‖P‖M`** if `‖B(b)‖ ≤ M` at the bonds `b` of the rows of `Z` of the
layer `n`. -/
theorem rowsZ_layerNorm_le (hG : G.LieInput) (S : SeqDom) (n : ℕ)
    (Z : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))) (B : Form1 N (nn (hS S) S.mT S.k n)) {M : ℝ}
    (hM : 0 ≤ M)
    (hB : ∀ c : LBond (oldSeq S n), c.val.2.1 ∈ Z → c.scale = n → ‖B c.val.2.2 (crd S n c.val.2.1)‖ ≤ M) :
    retainedTripleSetLayerNorm Z (fun _ => 1)
        (WalkFamilies.rowsOf Z (WalkFamilies.rowsAll (S := oldSeq S n)
          (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n B)))) ≤
      ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ * M := by
  set K := ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖
  have hK : 0 ≤ K := norm_nonneg _
  refine (retainedTripleSetLayerNorm_le Z (fun _ => 1) _ (mul_nonneg hK hM)).2 fun c => ?_
  have hac := LBond.ac_pos c.val
  rw [WalkFamilies.rowsOf_rowsAll_apply]
  simp only [retainedAverageLayerWeight, neg_neg, Real.rpow_one, one_mul]
  have h1 := ((G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)).le_opNorm
    (constraintRowL S n B ⟨c.val, Set.mem_univ _, Set.mem_univ _⟩)
  have h2 : c.val.ac * ‖constraintRowL S n B ⟨c.val, Set.mem_univ _, Set.mem_univ _⟩‖ ≤ M := by
    rw [constraintRowL_apply]
    split_ifs with hsc
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hac, ← mul_assoc,
        mul_inv_cancel₀ hac.ne', one_mul]
      exact hB c.val c.prop hsc
    · rw [norm_zero, mul_zero]; exact hM
  calc c.val.ac * ‖rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n B)
        ⟨c.val, Set.mem_univ _, Set.mem_univ _⟩‖
      ≤ c.val.ac * (K * ‖constraintRowL S n B ⟨c.val, Set.mem_univ _, Set.mem_univ _⟩‖) :=
        mul_le_mul_of_nonneg_left h1 hac.le
    _ = K * (c.val.ac * ‖constraintRowL S n B ⟨c.val, Set.mem_univ _, Set.mem_univ _⟩‖) := by ring
    _ ≤ K * M := mul_le_mul_of_nonneg_left h2 hK

end RetainedUnit
end CoreLean
