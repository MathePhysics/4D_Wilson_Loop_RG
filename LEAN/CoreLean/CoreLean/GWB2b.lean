module

public import CoreLean.GWB2a

@[expose] public section

/-! # `lem:g-walks`: the gradient of `h_□` against the local spacing

BALABAN_CORE.tex, proof of `thm:walks` for `G` (the factor `V_□`, `m_ha_{j(y'')} ≤ C_h`): the hypothesis `hmC` of `g_BB`,
`|h_□(z − e_μ) − h_□(z)|·L^{j_□(z)} ≤ K_h` with `K_h = 776 max(C, 3)L + 3` and the local scale `j_□(z) ≤ j + 1`
(`cubeT_sc_le`), from the Lipschitz bound `|h_□(x) − h_□(y)| ≤ K_h|x − y|_∞a₀/s_j` (`hWDir_lip`) and
`L^{j+1}a₀ ≤ s_j` (`pow_succ_a0_le`).
* `hmC_cubeT`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SFBounds WalkBridge SequenceOperators WalkLocal PartitionUnity SmallFieldBlocks

variable {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- **The gradient of `h_□` against the spacing of the local sequence.** -/
lemma hmC_cubeT {q : Cube S hM hR} (hq : (toDomainsDirichlet S hM hR hD).InD q) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ x y, |prof x - prof y| ≤ C * |x - y|) (μ : Fin 4) (z : Site (SequenceAverages.N0 S)) :
    |hWDir S hM hR hD q (z - unit _ μ) - hWDir S hM hR hD q z| *
        ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^
          ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc z ≤
      776 * max C 3 * S.L + 3 := by
  have hs := sM_pos (S := S) q.1
  have heta := eta_pos (k := S.k) S.Lpos
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hK : (0 : ℝ) ≤ 776 * max C 3 * S.L + 3 := by
    have : (0 : ℝ) ≤ max C 3 := le_max_of_le_right (by norm_num)
    positivity
  have h1 := hWDir_lip S hM hR hD hC0 hC q (z - unit _ μ) z
  have hd : (Blocks.dinf (z - unit _ μ) z : ℝ) ≤ 1 := by
    have h := dinf_add_unit (z - unit _ μ) μ
    rw [sub_add_cancel, Blocks.dinf_comm] at h
    exact_mod_cast h
  have hsc := CoreLean.WalkLocal.sc_cube_le_succ hM hR (inD_of_inDdir S hM hR hD hq) hme heM z
  have hpow : ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^
      ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc z ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
    pow_le_pow_right₀ hL1 hsc
  have hpa : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) * eta S.L S.k ≤ sM S q.1 := pow_succ_a0_le (S := S) q.1 hM
  have hs' : 0 < sM S q.1 := hs
  have h2 : |hWDir S hM hR hD q (z - unit _ μ) - hWDir S hM hR hD q z| ≤
      (776 * max C 3 * S.L + 3) / sM S q.1 * eta S.L S.k := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg hK hs'.le))
    calc (Blocks.dinf (z - unit _ μ) z : ℝ) * eta S.L S.k ≤ 1 * eta S.L S.k :=
          mul_le_mul_of_nonneg_right hd heta.le
      _ = eta S.L S.k := one_mul _
  calc |hWDir S hM hR hD q (z - unit _ μ) - hWDir S hM hR hD q z| *
        ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).L : ℝ) ^
          ((cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM).toDomSeq).sc z
      ≤ (776 * max C 3 * S.L + 3) / sM S q.1 * eta S.L S.k * (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
        mul_le_mul h2 hpow (by positivity) (by positivity)
    _ = (776 * max C 3 * S.L + 3) / sM S q.1 * ((S.L : ℝ) ^ ((q.1 : ℕ) + 1) * eta S.L S.k) := by
        ring
    _ ≤ (776 * max C 3 * S.L + 3) / sM S q.1 * sM S q.1 :=
        mul_le_mul_of_nonneg_left hpa (div_nonneg hK hs'.le)
    _ = 776 * max C 3 * S.L + 3 := div_mul_cancel₀ _ hs'.ne'

end WalkFamilies
end CoreLean

end
