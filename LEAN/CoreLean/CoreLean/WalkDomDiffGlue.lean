/-
Weighted distances used in `lem:domain-difference`(iii) of BALABAN_CORE.tex on the fine model: a site and its neighbours
are at the weighted distance at most `1` (`dF_le_near`, the `ℓ¹`-distance of a bond being `1`), and a site and the
centre of its block of the local sequence of a cube at the weighted distance at most `2` (`dF_bc_le` in the local
sequence, whose weighted distance is at least the given one, `dF_cube_ge`).

* `d1_add_unit_le`, `d1_sub_unit_le`, `dF_nbr_le`, `dF_bcT_le`.
-/
module

public import CoreLean.WalkBondAd

@[expose] public section

open Set

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom Blocks SmallFieldBlocks SFBounds WalkBridge

/-- The `ℓ¹`-distance of a forward bond is at most `1`. -/
lemma d1_add_unit_le {n : ℕ} [NeZero n] (z : Site n) (μ : Fin 4) : d1 z (z + unit n μ) ≤ 1 := by
  unfold d1
  rw [Finset.sum_eq_single μ]
  · refine (cd_le_dinf z (z + unit n μ) μ).trans ?_
    rw [dinf_comm]; exact dinf_add_unit z μ
  · intro ν _ hν
    have : z ν - (z + unit n μ) ν = 0 := by simp [unit, Pi.single_eq_of_ne hν]
    rw [this, cd_zero]
  · intro h; exact absurd (Finset.mem_univ μ) h

/-- The `ℓ¹`-distance of a backward bond is at most `1`. -/
lemma d1_sub_unit_le {n : ℕ} [NeZero n] (z : Site n) (μ : Fin 4) : d1 z (z - unit n μ) ≤ 1 := by
  unfold d1
  rw [Finset.sum_eq_single μ]
  · refine (cd_le_dinf z (z - unit n μ) μ).trans ?_
    rw [dinf_comm]; exact dinf_sub_unit z μ
  · intro ν _ hν
    have : z ν - (z - unit n μ) ν = 0 := by simp [unit, Pi.single_eq_of_ne hν]
    rw [this, cd_zero]
  · intro h; exact absurd (Finset.mem_univ μ) h

/-- **A site and its neighbours are at the weighted distance at most `1`.** -/
lemma dF_nbr_le {S : SeqDom} (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (z : Site (SequenceAverages.N0 S)) (μ : Fin 4) :
    S.dF z (z + unit _ μ) ≤ 1 ∧ S.dF z (z - unit _ μ) ≤ 1 := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hp1 : (1 : ℝ) ≤ (S.L : ℝ) ^ ((S.toDomSeq).sc z) := one_le_pow₀ hL1
  have hq1 : (1 : ℝ) ≤ (S.L : ℝ) ^ ((S.toDomSeq).sc z - 1) := one_le_pow₀ hL1
  have key : ∀ z' : Site (SequenceAverages.N0 S), dinf z z' ≤ 1 → d1 z z' ≤ 1 → S.dF z z' ≤ 1 := by
    intro z' h1 h2
    have hlt : (dinf z z' : ℝ) < 2 * (S.L : ℝ) ^ (S.toDomSeq).sc z := by
      have : (dinf z z' : ℝ) ≤ 1 := by exact_mod_cast h1
      linarith
    refine (S.dF_le_near hRM z z' hlt).trans ?_
    rw [div_le_one (by positivity)]
    have : (d1 z z' : ℝ) ≤ 1 := by exact_mod_cast h2
    linarith
  refine ⟨key _ ?_ (d1_add_unit_le z μ), key _ ?_ (d1_sub_unit_le z μ)⟩
  · rw [dinf_comm]; exact dinf_add_unit z μ
  · rw [dinf_comm]; exact dinf_sub_unit z μ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **A site and the centre of its local block are at the weighted distance at most `2`.** -/
lemma dF_bcT_le (z : Site (SequenceAverages.N0 S)) :
    S.dF z (bc (cubeT hM hR hq hme heM).toDomSeq z) ≤ 2 :=
  (dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _).trans (dF_bc_le (cubeT hM hR hq hme heM) z)

end WalkLocal
end CoreLean

end
