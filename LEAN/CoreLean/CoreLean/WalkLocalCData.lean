/-
The kernel of `h_□C_□h_□` on the data of the given sequence (BALABAN_CORE.tex, the proof of the statements of `thm:walks`
on the block inverse: "the operator `h_□C_□h_□` has the block bound `(B_sf, -4, δ)` in `□`, … read in the given blocks on
`□`"): near the cube the local points of `𝐁` are the given ones with the same scales, the local weighted distance is at
least the given one (`dF_cube_ge`), and `|h_□| ≤ 1`; so a kernel bound of the local block inverse at the walk
configuration (`local_C_kernel`) gives one for `h_□C'_□h_□` on the site functions.

* `sum_BPtT_le`: a sum over the local points of a function supported near the cube is at most the sum over `𝐁`;
* `hCh_kernel`.
-/
module

public import CoreLean.WalkXKernel

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

include hq in
/-- **A sum over the local points of a function supported near the cube is at most the sum over `𝐁`.** -/
lemma sum_BPtT_le (F : Site (SequenceAverages.N0 S) → ℝ) (hF0 : ∀ z, 0 ≤ F z)
    (hFs : ∀ z, F z ≠ 0 → dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1) :
    ∑ b' : SequenceIndex.BPt (cubeT hM hR hq hme heM), F (ptOfBP (cubeT hM hR hq hme heM) b') ≤
      ∑ y' : Bp S, F y'.1 := by
  classical
  have e1 : ∑ b' : SequenceIndex.BPt (cubeT hM hR hq hme heM), F (ptOfBP (cubeT hM hR hq hme heM) b') =
      ∑ z ∈ detB (cubeT hM hR hq hme heM).toDomSeq, F z := by
    rw [sum_BPt (cubeT hM hR hq hme heM) (fun b' => F (ptOfBP (cubeT hM hR hq hme heM) b'))]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [dif_pos hz, ptOfBP_toBP (cubeT hM hR hq hme heM) z hz]
  rw [e1, Finset.sum_coe_sort (detB S.toDomSeq) F]
  calc ∑ z ∈ detB (cubeT hM hR hq hme heM).toDomSeq, F z
      = ∑ z ∈ (detB (cubeT hM hR hq hme heM).toDomSeq).filter (fun z => F z ≠ 0), F z :=
        (Finset.sum_filter_ne_zero _).symm
    _ ≤ ∑ z ∈ detB S.toDomSeq, F z := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun z hz => ?_) fun z _ _ => hF0 z
        obtain ⟨hzT, hz0⟩ := Finset.mem_filter.1 hz
        exact (detB_near_iff hM hR hq hme heM (hFs z hz0)).1 hzT

open scoped Classical in
include hq in
/-- **The kernel of `h_□C'_□h_□` on the given data**, from a kernel bound of the local block inverse. -/
theorem hCh_kernel [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {Kc θ : ℝ} (hKc : 0 ≤ Kc) (hθ : 0 ≤ θ)
    (hloc : ∀ (b b' : SequenceIndex.BPt (cubeT hM hR hq hme heM)) (Z : Mat),
      hs (blockInvD (cubeT hM hR hq hme heM) hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
          (cubeD (S := S) hM hR hq hme heM) (Pi.single b' Z) b) ≤
        Kc * (((S.L : ℝ) ^ (4 * ((cubeT hM hR hq hme heM).toDomSeq).sc (ptOfBP (cubeT hM hR hq hme heM) b))))⁻¹ *
          (Real.exp (-(θ * (cubeT hM hR hq hme heM).dF (ptOfBP (cubeT hM hR hq hme heM) b)
            (ptOfBP (cubeT hM hR hq hme heM) b'))) * hs Z))
    (f : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) :
    nrmD S (CoreLean.WalkLocal.hq hM hR q (CqD hM hR hq hme heM hG U (CoreLean.WalkLocal.hq hM hR q f))) y ≤
      Real.sqrt N * Kc * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1))⁻¹ *
        ∑ y' : Bp S, Real.exp (-(θ * dB S y y')) * nrmD S f y' := by
  classical
  set T := cubeT hM hR hq hme heM
  set g : Site (SequenceAverages.N0 S) → Mat := CoreLean.WalkLocal.hq hM hR q f with hgd
  set C := blockInvD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 (cubeD (S := S) hM hR hq hme heM) with hCd
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hsN := Real.sqrt_nonneg (N : ℝ)
  have hRHS0 : 0 ≤ Real.sqrt N * Kc * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1))⁻¹ *
      ∑ y' : Bp S, Real.exp (-(θ * dB S y y')) * nrmD S f y' := by
    have : 0 ≤ ∑ y' : Bp S, Real.exp (-(θ * dB S y y')) * nrmD S f y' :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (by unfold nrmD; positivity)
    positivity
  have hmem := hW_mem S hM hR q y.1
  show ‖((hW S hM hR q y.1 : ℝ) : ℂ) • (CqD hM hR hq hme heM hG U g) y.1‖ ≤ _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hmem.1]
  by_cases h0 : hW S hM hR q y.1 = 0
  · rw [h0, zero_mul]; exact hRHS0
  have hd := dist_lt_of_hW_ne hM hR (q := q) h0
  have hsM := sM_pos (S := S) q.1
  have hsc := sc_near_eq hM hR hq hme heM (x := y.1) (by linarith)
  have hyT : y.1 ∈ detB T.toDomSeq := (detB_near_iff hM hR hq hme heM (y := y.1) (by linarith)).2 y.2
  set b := toBP T y.1 hyT with hbd
  have hpb : ptOfBP T b = y.1 := ptOfBP_toBP T y.1 hyT
  -- the value at `y`
  have hval : (CqD hM hR hq hme heM hG U g) y.1 = C (RpL T g) b := (dif_pos hyT)
  set ν := RpL T g with hνd
  have hdec : ν = ∑ b' : SequenceIndex.BPt T, Pi.single b' (ν b') := (Finset.univ_sum_single ν).symm
  have hCsum : C ν b = ∑ b' : SequenceIndex.BPt T, C (Pi.single b' (ν b')) b := by
    conv_lhs => rw [hdec]
    rw [map_sum, Finset.sum_apply]
  -- the terms
  set F : Site (SequenceAverages.N0 S) → ℝ := fun z => Real.exp (-(θ * S.dF y.1 z)) * ‖g z‖ with hFd
  have hF0 : ∀ z, 0 ≤ F z := fun z => mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have hFs : ∀ z, F z ≠ 0 → dist (S.ef z) (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := fun z hz => by
    by_contra hfar
    apply hz
    have hz0 : hW S hM hR q z = 0 := by
      by_contra hne
      have := dist_lt_of_hW_ne hM hR (q := q) hne
      linarith
    have : g z = 0 := by
      show ((hW S hM hR q z : ℝ) : ℂ) • f z = 0
      rw [hz0]; simp
    simp only [hFd, this, norm_zero, mul_zero]
  have hterm : ∀ b' : SequenceIndex.BPt T, ‖C (Pi.single b' (ν b')) b‖ ≤
      Real.sqrt N * Kc * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1))⁻¹ * F (ptOfBP T b') := by
    intro b'
    have h1 := hloc b b' (ν b')
    have hdd : S.dF (ptOfBP T b) (ptOfBP T b') ≤ T.dF (ptOfBP T b) (ptOfBP T b') :=
      dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) _ _
    have hscb : ((S.L : ℝ) ^ (4 * (T.toDomSeq).sc (ptOfBP T b))) = (S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1) := by
      rw [hpb, hsc]
    rw [hscb] at h1
    have hexp : Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) ≤ Real.exp (-(θ * S.dF y.1 (ptOfBP T b'))) := by
      refine Real.exp_le_exp.2 ?_
      rw [← hpb]
      have := mul_le_mul_of_nonneg_left hdd hθ
      linarith
    have hν : hs (ν b') ≤ ‖g (ptOfBP T b')‖ := hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _
    have hLi : (0 : ℝ) ≤ ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1))⁻¹ := by positivity
    calc ‖C (Pi.single b' (ν b')) b‖ ≤ Real.sqrt N * hs (C (Pi.single b' (ν b')) b) := CoreLean.opNorm_le_sqrt_mul_hs _
      _ ≤ Real.sqrt N * (Kc * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1))⁻¹ *
            (Real.exp (-(θ * T.dF (ptOfBP T b) (ptOfBP T b'))) * hs (ν b'))) :=
          mul_le_mul_of_nonneg_left h1 hsN
      _ ≤ Real.sqrt N * (Kc * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1))⁻¹ *
            (Real.exp (-(θ * S.dF y.1 (ptOfBP T b'))) * ‖g (ptOfBP T b')‖)) := by gcongr; exact hs_nonneg _
      _ = _ := by simp only [hFd]; ring
  have hsum := sum_BPtT_le hM hR hq hme heM F hF0 hFs
  have hFle : ∀ y' : Bp S, F y'.1 ≤ Real.exp (-(θ * dB S y y')) * nrmD S f y' := fun y' => by
    simp only [hFd, dB, nrmD]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    show ‖((hW S hM hR q y'.1 : ℝ) : ℂ) • f y'.1‖ ≤ ‖f y'.1‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hW_mem S hM hR q y'.1).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hW_mem S hM hR q y'.1).2
  have hK0 : 0 ≤ Real.sqrt N * Kc * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1))⁻¹ := by positivity
  rw [hval, hCsum]
  calc hW S hM hR q y.1 * ‖∑ b' : SequenceIndex.BPt T, C (Pi.single b' (ν b')) b‖
      ≤ 1 * ∑ b' : SequenceIndex.BPt T, ‖C (Pi.single b' (ν b')) b‖ :=
        mul_le_mul hmem.2 (norm_sum_le _ _) (norm_nonneg _) zero_le_one
    _ ≤ ∑ b' : SequenceIndex.BPt T, Real.sqrt N * Kc * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1))⁻¹ *
          F (ptOfBP T b') := by rw [one_mul]; exact Finset.sum_le_sum fun b' _ => hterm b'
    _ = Real.sqrt N * Kc * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1))⁻¹ *
          ∑ b' : SequenceIndex.BPt T, F (ptOfBP T b') := by rw [Finset.mul_sum]
    _ ≤ Real.sqrt N * Kc * ((S.L : ℝ) ^ (4 * (S.toDomSeq).sc y.1))⁻¹ * ∑ y' : Bp S, F y'.1 :=
        mul_le_mul_of_nonneg_left hsum hK0
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ => hFle y') hK0

end WalkLocal
end CoreLean

end
