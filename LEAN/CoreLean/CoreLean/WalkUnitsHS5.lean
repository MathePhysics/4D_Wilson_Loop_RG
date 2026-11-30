/-
The block decomposition from the frame of the local sequence to the given sequence (BALABAN_CORE.tex, `lem:walk-cube`(ii)),
with the locality of the operator on a set `P` of sites of the blocks of `ptsQ`: the operators `E' = hG'K'(h)` read
their argument on the blocks which meet the support of `h`, not only within the distance `1` of it.

* `S_level_HP`: the Hölder norm with the transports of `V^u`;
* `S_level_VP`: the value at a site;
* `units_ii_assembleP`: `units_ii_assemble` with the locality on `P`.
-/
import CoreLean.WalkUnitsHS4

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

/-- The pieces of the restriction of `Ad_u⁻¹μ` to `P` on the blocks: non-zero only on the blocks of `ptsQ`, with the
Hilbert–Schmidt norms of `μ`. -/
lemma blkPart_P [NeZero N] (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (P : Site (SequenceAverages.N0 S) → Prop)
    [DecidablePred P] (hP : ∀ z, P z → bc S.toDomSeq z ∈ ptsQ hM hR (q := q)) (μ : Site (SequenceAverages.N0 S) → Mat)
    (z x' : Site (SequenceAverages.N0 S))
    (hne : blkPart S.toDomSeq z (fun z => if P z then SFCov.AdL0 (cubeT hM hR hq hme heM) (fun z => (u z)⁻¹) μ z
      else 0) x' ≠ 0) :
    bc S.toDomSeq x' = z ∧ z ∈ ptsQ hM hR (q := q) ∧
      hs (blkPart S.toDomSeq z (fun z => if P z then SFCov.AdL0 (cubeT hM hR hq hme heM) (fun z => (u z)⁻¹) μ z
        else 0) x') = hs (μ x') := by
  have hb : bc S.toDomSeq x' = z := by
    by_contra hb; apply hne; simp only [blkPart, if_neg hb]
  have hn : P x' := by
    by_contra hc; apply hne; simp only [blkPart, if_pos hb, if_neg hc]
  refine ⟨hb, hb ▸ hP x' hn, ?_⟩
  simp only [blkPart, if_pos hb, if_pos hn]
  show hs (Ad (u x')⁻¹ (μ x')) = hs (μ x')
  have e := hs_Ad_unitary (hu x') (Ad (u x')⁻¹ (μ x'))
  rw [← Ad_mul, mul_inv_cancel, Ad_one] at e
  exact e.symm

set_option maxHeartbeats 12800000 in
/-- **From the frame to the given sequence in the Hölder norms, with the locality on `P`.** -/
theorem S_level_HP [NeZero N] (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (AU AV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) (ζ : Site (SequenceAverages.N0 S) → ℝ)
    {K δ β : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ) {j : ℕ} {y : Site (SequenceAverages.N0 S)}
    (P : Site (SequenceAverages.N0 S) → Prop) (hP : ∀ z, P z → bc S.toDomSeq z ∈ ptsQ hM hR (q := q))
    (hAU : ∀ μ x, ζ x ≠ 0 →
      AU μ x = Ad (u x) (AV (SFCov.AdL0 (cubeT hM hR hq hme heM) (fun z => (u z)⁻¹) μ) x))
    (hloc : ∀ x, ∀ l l' : Site (SequenceAverages.N0 S) → Mat, (∀ z, P z → l z = l' z) → AV l x = AV l' x)
    (hframe : ∀ z ∈ ptsQ hM hR (q := q), ∀ (l : Site (SequenceAverages.N0 S) → Mat),
        (∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc z) z → l x' = 0) → ∀ Λ : ℝ, 0 ≤ Λ → (∀ x', hs (l x') ≤ Λ) →
        Transports.holderNorm S.L j (SmallPlaquettes.triv : Config N (SequenceAverages.N0 S)) β
          (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AV l x) ≤
          K * (Real.exp (-(δ * (cubeT hM hR hq hme heM).dF y z)) * Λ))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → hs (μ x') ≤ ν z) :
    Transports.holderNorm S.L j ((SmallPlaquettes.triv : Config N (SequenceAverages.N0 S)).gauge u) β
        (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AU μ x) ≤
      ∑ z ∈ ptsQ hM hR (q := q), K * (Real.exp (-(δ * S.dF y z)) * ν z) := by
  classical
  set T := cubeT hM hR hq hme heM
  have hA0 : ∀ W : GLN, Ad W (0 : Mat) = 0 := fun W => by simp [Ad]
  set lam : Site (SequenceAverages.N0 S) → Mat := fun z =>
    if P z then SFCov.AdL0 T (fun z => (u z)⁻¹) μ z else 0 with hlam
  have hl : ∀ x, AV (SFCov.AdL0 T (fun z => (u z)⁻¹) μ) x = AV lam x :=
    fun x => hloc x _ _ fun z hz => by simp only [hlam, if_pos hz]
  have hfun : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AU μ x) =
      (fun (_ : Unit) x => Ad (u x) (((ζ x : ℝ) : ℂ) • AV lam x)) := by
    funext _ x
    by_cases hz : ζ x = 0
    · simp only [hz, Complex.ofReal_zero, zero_smul, hA0]
    · rw [hAU μ x hz, hl x, Ad_smul]
  rw [hfun, SFBounds.holderNorm_gauge_unitary _ _ _ u hu]
  have hdec : (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AV lam x) =
      (fun (_ : Unit) x => ∑ z ∈ detB S.toDomSeq, ((ζ x : ℝ) : ℂ) • AV (blkPart S.toDomSeq z lam) x) := by
    funext _ x
    rw [← Finset.smul_sum]
    congr 1
    have e : AV lam = ∑ z ∈ detB S.toDomSeq, AV (blkPart S.toDomSeq z lam) := by
      conv_lhs => rw [← sum_blkPart S.toDomSeq lam]
      exact map_sum AV _ _
    rw [e, Finset.sum_apply]
  rw [hdec]
  refine (SFBounds.holderNorm_sum_le S _ _).trans ?_
  set Λ : Site (SequenceAverages.N0 S) → ℝ := fun z => if z ∈ ptsQ hM hR (q := q) then ν z else 0 with hΛdef
  have hnz := blkPart_P hM hR hq hme heM u hu P hP μ
  have hpart : ∀ z ∈ detB S.toDomSeq,
      Transports.holderNorm S.L j (SmallPlaquettes.triv : Config N (SequenceAverages.N0 S)) β
          (fun (_ : Unit) x => ((ζ x : ℝ) : ℂ) • AV (blkPart S.toDomSeq z lam) x) ≤
        K * (Real.exp (-(δ * T.dF y z)) * Λ z) := by
    intro z hz
    by_cases hzP : z ∈ ptsQ hM hR (q := q)
    · have hΛz : Λ z = ν z := by simp only [hΛdef]; exact if_pos hzP
      rw [hΛz]
      refine hframe z hzP _ (blkPart_supp S.toDomSeq hz lam) (ν z) (hν0 z) fun x' => ?_
      by_cases h0 : blkPart S.toDomSeq z lam x' = 0
      · rw [h0, SupportCont.hs_zero]; exact hν0 z
      · obtain ⟨hb, -, he⟩ := hnz z x' h0
        rw [he]; exact hν z hzP x' hb
    · have h0 : blkPart S.toDomSeq z lam = 0 := by
        funext x'
        by_contra hne
        exact hzP (hnz z x' hne).2.1
      rw [h0, map_zero]
      have hΛz : Λ z = 0 := by simp only [hΛdef]; exact if_neg hzP
      rw [hΛz, mul_zero, mul_zero]
      refine (Transports.holderNorm_le_iff le_rfl).2 fun c x x' γ hne hd hγ => ?_
      simp only [Pi.zero_apply, smul_zero, hA0, sub_self, norm_zero, mul_zero, le_refl]
  refine (Finset.sum_le_sum hpart).trans ?_
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun z _ => ?_))
    (sum_conv (S := S) (detB S.toDomSeq) (ptsQ hM hR (q := q)) K hK (fun z => Real.exp (-(δ * T.dF y z)))
      (fun z => Real.exp (-(δ * S.dF y z))) ν hν0 (fun z => (Real.exp_pos _).le) fun z _ => ?_)
  · simp only [hΛdef]
  · refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hδ))
    exact dF_cube_ge hM hR hme heM hq (le_refl 0 |>.trans (by norm_num)) y z

set_option maxHeartbeats 12800000 in
/-- **From the frame to the given sequence at a site, with the locality on `P`.** -/
theorem S_level_VP [NeZero N] (u : Site (SequenceAverages.N0 S) → GLN)
    (hu : ∀ x, ((u x : GLN) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (AU AV : Module.End ℂ (Site (SequenceAverages.N0 S) → Mat)) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    {y x0 : Site (SequenceAverages.N0 S)}
    (P : Site (SequenceAverages.N0 S) → Prop) (hP : ∀ z, P z → bc S.toDomSeq z ∈ ptsQ hM hR (q := q))
    (hAU : ∀ μ, AU μ x0 = Ad (u x0) (AV (SFCov.AdL0 (cubeT hM hR hq hme heM) (fun z => (u z)⁻¹) μ) x0))
    (hloc : ∀ l l' : Site (SequenceAverages.N0 S) → Mat, (∀ z, P z → l z = l' z) → AV l x0 = AV l' x0)
    (hframe : ∀ z ∈ ptsQ hM hR (q := q), ∀ (l : Site (SequenceAverages.N0 S) → Mat),
        (∀ x', x' ∉ Blk S.toDomSeq ((S.toDomSeq).sc z) z → l x' = 0) → ∀ Λ : ℝ, 0 ≤ Λ → (∀ x', hs (l x') ≤ Λ) →
        hs (AV l x0) ≤ K * (Real.exp (-(δ * (cubeT hM hR hq hme heM).dF y z)) * Λ))
    (μ : Site (SequenceAverages.N0 S) → Mat) (ν : Site (SequenceAverages.N0 S) → ℝ) (hν0 : ∀ z, 0 ≤ ν z)
    (hν : ∀ z ∈ ptsQ hM hR (q := q), ∀ x', bc S.toDomSeq x' = z → hs (μ x') ≤ ν z) :
    hs (AU μ x0) ≤ ∑ z ∈ ptsQ hM hR (q := q), K * (Real.exp (-(δ * S.dF y z)) * ν z) := by
  classical
  set T := cubeT hM hR hq hme heM
  set lam : Site (SequenceAverages.N0 S) → Mat := fun z =>
    if P z then SFCov.AdL0 T (fun z => (u z)⁻¹) μ z else 0 with hlam
  have hl : AV (SFCov.AdL0 T (fun z => (u z)⁻¹) μ) x0 = AV lam x0 :=
    hloc _ _ fun z hz => by simp only [hlam, if_pos hz]
  rw [hAU μ, hs_Ad_unitary (hu x0), hl]
  have e : AV lam x0 = ∑ z ∈ detB S.toDomSeq, AV (blkPart S.toDomSeq z lam) x0 := by
    have e' : AV lam = ∑ z ∈ detB S.toDomSeq, AV (blkPart S.toDomSeq z lam) := by
      conv_lhs => rw [← sum_blkPart S.toDomSeq lam]
      exact map_sum AV _ _
    rw [e', Finset.sum_apply]
  rw [e]
  refine (RegularAverages.hs_sum_le _ _).trans ?_
  set Λ : Site (SequenceAverages.N0 S) → ℝ := fun z => if z ∈ ptsQ hM hR (q := q) then ν z else 0 with hΛdef
  have hnz := blkPart_P hM hR hq hme heM u hu P hP μ
  have hpart : ∀ z ∈ detB S.toDomSeq, hs (AV (blkPart S.toDomSeq z lam) x0) ≤
      K * (Real.exp (-(δ * T.dF y z)) * Λ z) := by
    intro z hz
    by_cases hzP : z ∈ ptsQ hM hR (q := q)
    · have hΛz : Λ z = ν z := by simp only [hΛdef]; exact if_pos hzP
      rw [hΛz]
      refine hframe z hzP _ (blkPart_supp S.toDomSeq hz lam) (ν z) (hν0 z) fun x' => ?_
      by_cases h0 : blkPart S.toDomSeq z lam x' = 0
      · rw [h0, SupportCont.hs_zero]; exact hν0 z
      · obtain ⟨hb, -, he⟩ := hnz z x' h0
        rw [he]; exact hν z hzP x' hb
    · have h0 : blkPart S.toDomSeq z lam = 0 := by
        funext x'
        by_contra hne
        exact hzP (hnz z x' hne).2.1
      rw [h0, map_zero]
      have hΛz : Λ z = 0 := by simp only [hΛdef]; exact if_neg hzP
      rw [hΛz, mul_zero, mul_zero, Pi.zero_apply, SupportCont.hs_zero]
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
