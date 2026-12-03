/-
Auxiliary statements for the five terms of `lem:projection-difference`(iii) (BALABAN_CORE.tex): a source restricted to
the blocks of a set of points is the sum of its pieces on these blocks (`BB_src_pieces`, the step "the argument of
`𝒟(G' - G'_□)` is supported in the blocks of the points of `□`"); `Q'^*` reads the data only at the points of `𝐁`
(`Qsd_ptI_chi`); the local block inverse does not see the projection `π` of the data supported in `□` (`CqD_EB`),
so that the bound of `C - C_□` of (ii), stated for the data `Eν = ν`, holds for all data supported in `□`
(`Cdiff_BB`, with the factor `√N` of `π`).

* `BB_src_pieces`; `Qsd_ptI_chi`; `EB_hmul`; `CqD_EB`; `Cdiff_BB`.
-/
import CoreLean.WalkProjIIIBB
import CoreLean.WalkProjDiffC

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  CompressedInverse BlockCalc WalkIdentities WalksG

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open scoped Classical in
set_option maxHeartbeats 1600000 in
/-- **A source restricted to the blocks of `Ys` is the sum of its pieces**: if `[Ag]_y ≤ Ka_y^pe^{-κd(y, y'')}g_s` for
`y ∈ Xo` and the sources `g` supported in the block of a point `y'' ∈ Ys` with `|g| ≤ g_s`, then `1_{Xo}A1_{Ys}` has the
block bound `(K, p, κ)` from `Ys` to `Xo`. -/
theorem BB_src_pieces {T : SeqDom} (A : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat)) {K κ : ℝ} {p : ℤ}
    (hK : 0 ≤ K) (Xo Ys : Finset (Bp T))
    (hA : ∀ (g : Site (SequenceAverages.N0 T) → Mat) (y'' : Bp T), y'' ∈ Ys → ∀ {gs : ℝ}, 0 ≤ gs →
      (∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y''.1) y''.1 → g x = 0) → (∀ x, ‖g x‖ ≤ gs) →
      ∀ y ∈ Xo, nrmB T (A g) y ≤ K * aB T y ^ p * Real.exp (-(κ * dB T y y'')) * gs) :
    BB (aB T) (dB T) (fun f => hmul (blkI T Xo) (A (hmul (blkI T Ys) f))) (nrmB T) (nrmB T) Xo Ys K p κ := by
  intro f y
  refine ⟨fun hy => by rw [nrmB_blkI, if_neg hy], fun hy => ?_⟩
  rw [nrmB_blkI, if_pos hy]
  -- the pieces
  have hsplit : hmul (blkI T Ys) f = ∑ y' ∈ Ys, hmul (blkI T {y'}) f := by
    funext x
    rw [Finset.sum_apply]
    show ((blkI T Ys x : ℝ) : ℂ) • f x = ∑ y' ∈ Ys, ((blkI T {y'} x : ℝ) : ℂ) • f x
    by_cases hx : (⟨bc T.toDomSeq x, bc_mem_detB T x⟩ : Bp T) ∈ Ys
    · rw [Finset.sum_eq_single_of_mem _ hx (fun b _ hb => by
        unfold blkI; rw [if_neg (by rw [Finset.mem_singleton]; exact fun h => hb h.symm)]; simp)]
      unfold blkI; rw [if_pos hx, if_pos (Finset.mem_singleton_self _)]
    · rw [Finset.sum_eq_zero (fun b hb => by
        unfold blkI
        rw [if_neg (by rw [Finset.mem_singleton]; rintro rfl; exact hx hb)]; simp)]
      unfold blkI; rw [if_neg hx]; simp
  have hsupp : ∀ y' : Bp T, ∀ x, x ∉ Blk T.toDomSeq ((T.toDomSeq).sc y'.1) y'.1 → hmul (blkI T {y'}) f x = 0 := by
    intro y' x hx
    show ((blkI T {y'} x : ℝ) : ℂ) • f x = 0
    unfold blkI
    rw [if_neg]
    · simp
    · rw [Finset.mem_singleton]
      intro h
      apply hx
      have h1 : bc T.toDomSeq x = y'.1 := congrArg Subtype.val h
      rw [← h1]
      exact mem_blk_bc T x
  have hbound : ∀ y' : Bp T, ∀ x, ‖hmul (blkI T {y'}) f x‖ ≤ nrmB T f y' := by
    intro y' x
    by_cases hx : x ∈ Blk T.toDomSeq ((T.toDomSeq).sc y'.1) y'.1
    · show ‖((blkI T {y'} x : ℝ) : ℂ) • f x‖ ≤ _
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (blkI_abs _ _)).trans (norm_le_nrmB f y' hx)
    · rw [hsupp y' x hx, norm_zero]; exact nrmB_nonneg _ _
  rw [hsplit, map_sum]
  refine (nrmB_sum_le _ _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y' hy' => ?_
  refine (hA _ y' hy' (nrmB_nonneg _ _) (hsupp y') (hbound y') y hy).trans (le_of_eq ?_)
  ring

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- The local sequence of the cube (a notation, so that its terms stay syntactic). -/
local notation "TT" => cubeT hM hR hq hme heM

open scoped Classical in
/-- **`Q'^*` reads the data only at the points of `𝐁`**: `Q'^*(1_{□∩𝐁}χμ) = Q'^*(χμ)`. -/
lemma Qsd_ptI_chi [NeZero N] (U : Config N (SequenceAverages.N0 S)) (μ : Site (SequenceAverages.N0 S) → Mat) :
    Qsd S U (hmul (ptI S (inF hM hR (q := q))) (hmulL (inC hM hR (q := q)) μ)) =
      Qsd S U (hmulL (inC hM hR (q := q)) μ) := by
  show QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (RpL S _) =
    QpseqStar S (fun _ => True) (fun W => LogM (W : Mat)) U (RpL S _)
  congr 1
  funext b
  show ((ptI S (inF hM hR (q := q)) (ptOfBP S b) : ℝ) : ℂ) • (((inC hM hR (q := q) (ptOfBP S b) : ℝ) : ℂ) •
    μ (ptOfBP S b)) = ((inC hM hR (q := q) (ptOfBP S b) : ℝ) : ℂ) • μ (ptOfBP S b)
  have hb : ptOfBP S b ∈ detB S.toDomSeq := (ptOfBP_spec S b).1
  by_cases h0 : inC hM hR (q := q) (ptOfBP S b) = 0
  · rw [h0]; simp
  · have hmem : (⟨ptOfBP S b, hb⟩ : Bp S) ∈ inF hM hR (q := q) := Finset.mem_filter.2 ⟨Finset.mem_univ _, h0⟩
    unfold ptI
    rw [dif_pos hb, if_pos hmem]
    simp

/-- **`E` commutes with a real multiplier.** -/
lemma EB_hmul [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (ψ : Site (SequenceAverages.N0 S) → ℝ)
    (μ : Site (SequenceAverages.N0 S) → Mat) : EB hG (hmul ψ μ) = hmul ψ (EB hG μ) := by
  funext z
  show extB S (piFun hG _ (RpL S (hmul ψ μ))) z = ((ψ z : ℝ) : ℂ) • extB S (piFun hG _ (RpL S μ)) z
  by_cases hz : z ∈ detB S.toDomSeq
  · rw [show extB S (piFun hG _ (RpL S (hmul ψ μ))) z = piProj hG (hmul ψ μ (ptOfBP S (toBP S z hz))) from dif_pos hz,
      show extB S (piFun hG _ (RpL S μ)) z = piProj hG (μ (ptOfBP S (toBP S z hz))) from dif_pos hz,
      ptOfBP_toBP S z hz]
    exact proj_smul hG (ψ z) (μ z)
  · rw [show extB S (piFun hG _ (RpL S (hmul ψ μ))) z = 0 from dif_neg hz,
      show extB S (piFun hG _ (RpL S μ)) z = 0 from dif_neg hz, smul_zero]

include hq in
/-- **`C_□E = C_□` on the data supported in `□`**: the compressed inverse reads its argument through the projection
`π` on the local Dirichlet blocks, which contain the points of `□`. -/
lemma CqD_EB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {ν : Site (SequenceAverages.N0 S) → Mat} (hν : hmul (inC hM hR (q := q)) ν = ν) :
    CqD hM hR hq hme heM hG U (EB (S := S) hG ν) = CqD hM hR hq hme heM hG U ν := by
  have hs := sM_pos (S := S) q.1
  have hP : ∀ x, piB TT hG (cubeD (S := S) hM hR hq hme heM) (piB TT hG (cubeD (S := S) hM hR hq hme heM) x) =
      piB TT hG (cubeD (S := S) hM hR hq hme heM) x := fun x => piB_idem TT hG _ x
  have hkey : piB TT hG (cubeD (S := S) hM hR hq hme heM) (RpL TT (EB (S := S) hG ν)) =
      piB TT hG (cubeD (S := S) hM hR hq hme heM) (RpL TT ν) := by
    funext b
    simp only [piB, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hBD
    · have hzT : ptOfBP TT b ∈ detB (TT).toDomSeq := (ptOfBP_spec TT b).1
      rw [show (RpL TT) (EB (S := S) hG ν) b = EB (S := S) hG ν (ptOfBP TT b) from rfl,
        show (RpL TT) ν b = ν (ptOfBP TT b) from rfl]
      by_cases h0 : inC hM hR (q := q) (ptOfBP TT b) = 0
      · have hz0 : ν (ptOfBP TT b) = 0 := by
          rw [← hν]; show ((inC hM hR (q := q) (ptOfBP TT b) : ℝ) : ℂ) • ν (ptOfBP TT b) = 0; rw [h0]; simp
        have hE0 : (EB (S := S) hG ν) (ptOfBP TT b) = 0 := by
          rw [← hν, EB_hmul]; show ((inC hM hR (q := q) (ptOfBP TT b) : ℝ) : ℂ) • _ = 0; rw [h0]; simp
        rw [hz0, hE0]
      · have hzc := inC_ne hM hR h0
        have hzS : ptOfBP TT b ∈ detB S.toDomSeq :=
          (detB_near_iff hM hR hq hme heM (y := ptOfBP TT b) (by linarith)).1 hzT
        rw [show (EB (S := S) hG ν) (ptOfBP TT b) = piProj hG (ν (ptOfBP S (toBP S (ptOfBP TT b) hzS))) from dif_pos hzS,
          ptOfBP_toBP S (ptOfBP TT b) hzS, piProj_idem]
    · rfl
  funext z
  by_cases hzT : z ∈ detB (TT).toDomSeq
  · rw [show (CqD hM hR hq hme heM hG U (EB (S := S) hG ν)) z = blockInvD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq hme heM) (RpL TT (EB (S := S) hG ν)) (toBP TT z hzT) from dif_pos hzT,
      show (CqD hM hR hq hme heM hG U ν) z = blockInvD TT hG (fun _ => True) (fun W => LogM (W : Mat)) U 1
        (cubeD (S := S) hM hR hq hme heM) (RpL TT ν) (toBP TT z hzT) from dif_pos hzT]
    unfold blockInvD
    rw [← cinv_P hP (RpL TT (EB (S := S) hG ν)), hkey, cinv_P hP]
  · rw [show (CqD hM hR hq hme heM hG U (EB (S := S) hG ν)) z = 0 from dif_neg hzT,
      show (CqD hM hR hq hme heM hG U ν) z = 0 from dif_neg hzT]

open scoped Classical in
set_option maxHeartbeats 3200000 in
include hq in
/-- **The bound of `C - C_□` as a block bound of data from `□` to `□`**: from the bound of (ii) for the data `Eν = ν`
supported in `□`, with the factor `√N` of `π`. -/
theorem Cdiff_BB [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S))
    {Bd δd : ℝ} (hBd : 0 ≤ Bd)
    (hCd : ∀ ν : Site (SequenceAverages.N0 S) → Mat, EB hG ν = ν → hmul (inC hM hR (q := q)) ν = ν →
      ∀ y ∈ inF hM hR (q := q), ‖CB hG U ν y.1 - CqD hM hR hq hme heM hG U ν y.1‖ ≤
        Bd * aB S y ^ (-4 : ℤ) * ∑ y' ∈ inF hM hR (q := q), Real.exp (-(δd * dB S y y')) * nrmD S ν y') :
    BB (aB S) (dB S)
      (fun μ => hmul (ptI S (inF hM hR (q := q))) ((CBL hG U - CqD hM hR hq hme heM hG U)
        (hmulL (inC hM hR (q := q)) μ)))
      (nrmD S) (nrmD S) (inF hM hR (q := q)) (inF hM hR (q := q)) (Bd * Real.sqrt N) (-4) δd := by
  intro μ y
  refine ⟨fun hy => by rw [nrmD_ptI, if_neg hy], fun hy => ?_⟩
  rw [nrmD_ptI, if_pos hy]
  set ν := hmulL (inC hM hR (q := q)) μ with hνd
  have hinC2 : ∀ z, inC hM hR (q := q) z * inC hM hR (q := q) z = inC hM hR (q := q) z := fun z => by
    unfold inC; split_ifs <;> norm_num
  have hνν : hmul (inC hM hR (q := q)) ν = ν := by
    funext z
    show ((inC hM hR (q := q) z : ℝ) : ℂ) • (((inC hM hR (q := q) z : ℝ) : ℂ) • μ z) =
      ((inC hM hR (q := q) z : ℝ) : ℂ) • μ z
    rw [smul_smul, ← Complex.ofReal_mul, hinC2]
  have hE1 : EB hG (EB hG ν) = EB hG ν := EB_idem hG ν
  have hE2 : hmul (inC hM hR (q := q)) (EB hG ν) = EB hG ν := by rw [← EB_hmul, hνν]
  have hCB : CB hG U (EB hG ν) = CB hG U ν := by unfold CB; rw [EB_idem]
  have hCq := CqD_EB hM hR hq hme heM hG U hνν
  have h := hCd (EB hG ν) hE1 hE2 y hy
  rw [hCB, hCq] at h
  show ‖CB hG U ν y.1 - CqD hM hR hq hme heM hG U ν y.1‖ ≤ _
  refine h.trans ?_
  have hsum : ∑ y' ∈ inF hM hR (q := q), Real.exp (-(δd * dB S y y')) * nrmD S (EB hG ν) y' ≤
      Real.sqrt N * ∑ y' ∈ inF hM hR (q := q), Real.exp (-(δd * dB S y y')) * nrmD S μ y' := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y' _ => ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    -- `|πν(y')| ≤ √N|ν(y')| ≤ √N|μ(y')|`
    show ‖EB hG ν y'.1‖ ≤ Real.sqrt N * ‖μ y'.1‖
    rw [show EB hG ν y'.1 = piProj hG (ν (ptOfBP S (toBP S y'.1 y'.2))) from dif_pos y'.2, ptOfBP_toBP S y'.1 y'.2]
    refine (opNorm_proj_le hG _).trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    show ‖((inC hM hR (q := q) y'.1 : ℝ) : ℂ) • μ y'.1‖ ≤ ‖μ y'.1‖
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (inC_abs hM hR _)
  calc Bd * aB S y ^ (-4 : ℤ) * ∑ y' ∈ inF hM hR (q := q), Real.exp (-(δd * dB S y y')) * nrmD S (EB hG ν) y'
      ≤ Bd * aB S y ^ (-4 : ℤ) * (Real.sqrt N * ∑ y' ∈ inF hM hR (q := q),
          Real.exp (-(δd * dB S y y')) * nrmD S μ y') :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hBd (zpow_pos (aB_pos S y) _).le)
    _ = _ := by ring

end WalkLocal
end CoreLean

end
