/-
The bounds of `lem:walk-units`(iv) on the blocks of the given sequence (BALABAN_CORE.tex, `lem:walk-cube`(i), (ii)), in the
block `L²` norms `‖v‖_{2,Δ(y)}`: the blocks near a cube are those of its local sequence (`Blk` depends only on the scale
and the lattice), and the weighted distance of the local sequence is at least that of the given one.

* `l2_ind`: the `L²` norm on a block as the norm of the restriction;
* `S_level_L2`: for an operator at `𝐔` whose values on the block of `y` have the Hilbert–Schmidt norms of an operator
  at `V` applied to `Ad_u⁻¹μ`, which depends only on the values within the distance `1` of the support of `h_□` and
  satisfies a block `L²` bound for the arguments supported in one block of `ptsQ`, the bound
  `Σ_{z ∈ ptsQ} Ke^{-δd(y, z)}ν_z` for `μ` with `‖μ‖_{2,Δ(z)} ≤ ν_z`.
-/
module

public import CoreLean.WalkUnitsL2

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

/-- The restriction of a form to a set of sites. -/
def indF {n : ℕ} (B : Finset (Site n)) (v : Site n → Matrix (Fin N) (Fin N) ℂ) : Site n → Matrix (Fin N) (Fin N) ℂ :=
  fun x => if x ∈ B then v x else 0

lemma l2_ind {n : ℕ} [NeZero n] (B : Finset (Site n)) (v : Site n → Matrix (Fin N) (Fin N) ℂ) :
    ∑ x, hs2 (indF B v x) = ∑ x ∈ B, hs2 (v x) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ B) (fun x _ hx => by simp only [indF, if_neg hx]; simp [hs2, ntr])]
  exact Finset.sum_congr rfl fun x hx => by simp only [indF, if_pos hx]

lemma indF_sum {n : ℕ} [NeZero n] {ι : Type*} (B : Finset (Site n)) (s : Finset ι)
    (f : ι → Site n → Matrix (Fin N) (Fin N) ℂ) : indF B (∑ i ∈ s, f i) = ∑ i ∈ s, indF B (f i) := by
  classical
  funext x
  simp only [indF, Finset.sum_apply]
  split_ifs <;> simp

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
/-- **From the frame of the local sequence to the blocks of the given sequence, in the block `L²` norms.** -/
theorem S_level_L2 [NeZero N] (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (AU AV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    {y : Site (SequenceAverages.N0 S)}
    (hAU : ∀ μ, ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y,
      hs2 (AU μ x) = hs2 (AV (SFCov.AdL0 (cubeT hM hR hq hme heM) (fun z => (u z)⁻¹) μ) x))
    (hloc : ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, ∀ l l' : Site (SequenceAverages.N0 S) → Mat,
      (∀ z, (∃ w, Blocks.dinf z w ≤ 1 ∧ hW S hM hR q w ≠ 0) → l z = l' z) → AV l x = AV l' x)
    (hframe : ∀ z ∈ ptsQ hM hR (q := q), ∀ (l : Site (SequenceAverages.N0 S) → Mat),
        (∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc z) z → l x' = 0) →
        Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, hs2 (AV l x)) ≤
          K * (Real.exp (-(δ * (cubeT hM hR hq hme heM).dF y z)) * Real.sqrt (∑ x, hs2 (l x))))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q),
      Real.sqrt (∑ x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc z) z, hs2 (μ x')) ≤ ν z) :
    Real.sqrt (∑ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y) y, hs2 (AU μ x)) ≤
      ∑ z ∈ ptsQ hM hR (q := q), K * (Real.exp (-(δ * S.dF y z)) * ν z) := by
  classical
  set T := cubeT hM hR hq hme heM
  set h := hW S hM hR q
  set By := Blk S.toDomSeq ((S.toDomSeq).sc y) y
  -- the argument restricted to the sites within the distance `1` of the support of `h`
  set lam : Site (SequenceAverages.N0 S) → Mat := fun z =>
    if ∃ w, Blocks.dinf z w ≤ 1 ∧ h w ≠ 0 then SFCov.AdL0 T (fun z => (u z)⁻¹) μ z else 0 with hlam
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
  set Λ : Site (SequenceAverages.N0 S) → ℝ := fun z => if z ∈ ptsQ hM hR (q := q) then ν z else 0 with hΛdef
  have hnz : ∀ z x', blkPart S.toDomSeq z lam x' ≠ 0 →
      bc S.toDomSeq x' = z ∧ z ∈ ptsQ hM hR (q := q) ∧ hs2 (blkPart S.toDomSeq z lam x') = hs2 (μ x') := by
    intro z x' hne
    have hb : bc S.toDomSeq x' = z := by
      by_contra hb; apply hne; simp only [blkPart, if_neg hb]
    have hn : ∃ w, Blocks.dinf x' w ≤ 1 ∧ h w ≠ 0 := by
      by_contra hc; apply hne; simp only [blkPart, if_pos hb, hlam, if_neg hc]
    have hP : bc S.toDomSeq x' ∈ ptsQ hM hR (q := q) := by
      obtain ⟨w, hw1, hw2⟩ := hn
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨x', Finset.mem_univ _, rfl⟩, x', rfl, w, ?_, hw2⟩
      exact (Blocks.dinf_comm w x').trans_le hw1
    refine ⟨hb, hb ▸ hP, ?_⟩
    simp only [blkPart, if_pos hb, hlam, if_pos hn]
    show hs2 (Ad (u x')⁻¹ (μ x')) = hs2 (μ x')
    have e := hs_Ad_unitary (hu x') (Ad (u x')⁻¹ (μ x'))
    rw [← Ad_mul, mul_inv_cancel, Ad_one] at e
    rw [← hs_sq, ← hs_sq, ← e]
  have hpart : ∀ z ∈ detB S.toDomSeq,
      Real.sqrt (∑ x, hs2 (indF By (AV (blkPart S.toDomSeq z lam)) x)) ≤
        K * (Real.exp (-(δ * T.dF y z)) * Λ z) := by
    intro z hz
    by_cases hzP : z ∈ ptsQ hM hR (q := q)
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
    (sum_conv (S := S) (detB S.toDomSeq) (ptsQ hM hR (q := q)) K hK (fun z => Real.exp (-(δ * T.dF y z)))
      (fun z => Real.exp (-(δ * S.dF y z))) ν hν0 (fun z => (Real.exp_pos _).le) fun z _ => ?_)
  · simp only [hΛdef]
  · refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hδ))
    exact dF_cube_ge hM hR hme heM hq (le_refl 0 |>.trans (by norm_num)) y z

end WalkLocal
end CoreLean

end
