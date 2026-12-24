/-
The step from the frame of the local sequence to the blocks of the given sequence in the block `L²` norms
(BALABAN_CORE.tex, `lem:walk-cube`(ii)), for an arbitrary set `P` of points of `𝐁`: the operator depends on its argument
only through the values on the blocks of `P`, and satisfies a block bound for the arguments supported in one block of
`P`. With `P = ptsQ` it covers `E' = h_□G'_□K'(h_□)` (whose argument enters through `K'(h_□)` on the blocks which meet
the support of `h_□`), with the points within the distance `2` of the support it covers `F𝒟𝒟'`.

* `S_level_L2g`: the bound `Σ_{z ∈ P} Ke^{-δd(y, z)}ν_z` for `μ` with `‖μ‖_{2,Δ(z)} ≤ ν_z` on `P`.
-/
module

public import CoreLean.WalkUnitsL2S

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
/-- **From the frame of the local sequence to the blocks of the given sequence, for a set `P` of points of `𝐁`.** -/
theorem S_level_L2g [NeZero N] (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (P : Finset (Site (SequenceAverages.N0 S)))
    (AU AV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    {y : Site (SequenceAverages.N0 S)}
    (hAU : ∀ μ, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y,
      hs2 (AU μ x) = hs2 (AV (SFCov.AdL0 (cubeT hM hR hq hme heM) (fun z => (u z)⁻¹) μ) x))
    (hloc : ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ l l' : Site (SequenceAverages.N0 S) → Mat,
      (∀ z, bc S.toDomSeq z ∈ P → l z = l' z) → AV l x = AV l' x)
    (hframe : ∀ z ∈ P, ∀ (l : Site (SequenceAverages.N0 S) → Mat),
        (∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc z) z → l x' = 0) →
        Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, hs2 (AV l x)) ≤
          K * (Real.exp (-(δ * (cubeT hM hR hq hme heM).dF y z)) * Real.sqrt (∑ x, hs2 (l x))))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ P, Real.sqrt (∑ x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc z) z, hs2 (μ x')) ≤ ν z) :
    Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, hs2 (AU μ x)) ≤
      ∑ z ∈ P, K * (Real.exp (-(δ * S.dF y z)) * ν z) := by
  classical
  set T := cubeT hM hR hq hme heM
  set By := Blk S.toDomSeq ((S.toDomSeq).sc y) y
  set lam : Site (SequenceAverages.N0 S) → Mat := fun z =>
    if bc S.toDomSeq z ∈ P then SFCov.AdL0 T (fun z => (u z)⁻¹) μ z else 0 with hlam
  have hl : ∀ x ∈ By, AV (SFCov.AdL0 T (fun z => (u z)⁻¹) μ) x = AV lam x :=
    fun x hx => hloc x hx _ _ fun z hz => by simp only [hlam, if_pos hz]
  have hstep1 : ∑ x ∈ By, hs2 (AU μ x) = ∑ x, hs2 (indF By (AV lam) x) := by
    rw [l2_ind]
    exact Finset.sum_congr rfl fun x hx => by rw [hAU μ x hx, hl x hx]
  have hdec : indF By (AV lam) = ∑ z ∈ detB S.toDomSeq, indF By (AV (blkPart S.toDomSeq z lam)) := by
    have e : AV lam = ∑ z ∈ detB S.toDomSeq, AV (blkPart S.toDomSeq z lam) := by
      conv_lhs => rw [← sum_blkPart S.toDomSeq lam]
      exact map_sum AV _ _
    rw [e]
    exact indF_sum By _ _
  set Λ : Site (SequenceAverages.N0 S) → ℝ := fun z => if z ∈ P then ν z else 0 with hΛdef
  have hnz : ∀ z x', blkPart S.toDomSeq z lam x' ≠ 0 →
      bc S.toDomSeq x' = z ∧ z ∈ P ∧ hs2 (blkPart S.toDomSeq z lam x') = hs2 (μ x') := by
    intro z x' hne
    have hb : bc S.toDomSeq x' = z := by
      by_contra hb; apply hne; simp only [blkPart, if_neg hb]
    have hn : bc S.toDomSeq x' ∈ P := by
      by_contra hc; apply hne; simp only [blkPart, if_pos hb, hlam, if_neg hc]
    refine ⟨hb, hb ▸ hn, ?_⟩
    simp only [blkPart, if_pos hb, hlam, if_pos hn]
    show hs2 (Ad (u x')⁻¹ (μ x')) = hs2 (μ x')
    have e := hs_Ad_unitary (hu x') (Ad (u x')⁻¹ (μ x'))
    rw [← Ad_mul, mul_inv_cancel, Ad_one] at e
    rw [← hs_sq, ← hs_sq, ← e]
  have hpart : ∀ z ∈ detB S.toDomSeq,
      Real.sqrt (∑ x, hs2 (indF By (AV (blkPart S.toDomSeq z lam)) x)) ≤
        K * (Real.exp (-(δ * T.dF y z)) * Λ z) := by
    intro z hz
    by_cases hzP : z ∈ P
    · have hΛz : Λ z = ν z := by simp only [hΛdef]; exact if_pos hzP
      rw [hΛz, l2_ind]
      refine (hframe z hzP _ (blkPart_supp S.toDomSeq hz lam)).trans ?_
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hK
      refine le_trans (Real.sqrt_le_sqrt ?_) (hν z hzP)
      rw [← Finset.sum_subset (Finset.subset_univ (Blk S.toDomSeq ((S.toDomSeq).sc z) z)) (fun x' _ hx' => by
        by_contra hc
        have hne : blkPart S.toDomSeq z lam x' ≠ 0 := fun h0 => hc (by rw [h0, hs2_zero0])
        obtain ⟨hbS, -, -⟩ := hnz z x' hne
        apply hx'
        have := mem_blk_bc S x'
        rwa [hbS] at this)]
      refine Finset.sum_le_sum fun x' _ => ?_
      by_cases h0 : blkPart S.toDomSeq z lam x' = 0
      · rw [h0, hs2_zero0]; exact hs2_nonneg _
      · exact le_of_eq (hnz z x' h0).2.2
    · have h0 : blkPart S.toDomSeq z lam = 0 := by
        funext x'
        by_contra hne
        exact hzP (hnz z x' hne).2.1
      rw [h0, map_zero]
      have : ∑ x, hs2 (indF By (0 : Site (SequenceAverages.N0 S) → Mat) x) = 0 := by
        simp only [indF, Pi.zero_apply, ite_self]; simp [hs2, ntr]
      rw [this, Real.sqrt_zero]
      have hΛz : Λ z = 0 := by simp only [hΛdef]; exact if_neg hzP
      rw [hΛz, mul_zero, mul_zero]
  rw [hstep1, hdec]
  refine (l2_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hpart).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
    (sum_conv (S := S) (detB S.toDomSeq) P K hK (fun z => Real.exp (-(δ * T.dF y z)))
      (fun z => Real.exp (-(δ * S.dF y z))) ν hν0 (fun z => (Real.exp_pos _).le) fun z _ => ?_)
  · simp only [hΛdef]
  · refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hδ))
    exact dF_cube_ge hM hR hme heM hq (le_refl 0 |>.trans (by norm_num)) y z

/-- **The sites within the distance `1` of the support of `h_□` lie in the blocks of `ptsQ`.** -/
lemma bc_mem_ptsQ_of_near {z w : Site (SequenceAverages.N0 S)} (hzw : Blocks.dinf z w ≤ 1)
    (hw : hW S hM hR q w ≠ 0) : bc S.toDomSeq z ∈ ptsQ hM hR (q := q) := by
  classical
  refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨z, Finset.mem_univ _, rfl⟩, z, rfl, w, ?_, hw⟩
  exact (Blocks.dinf_comm w z).trans_le hzw

end WalkLocal
end CoreLean

end
