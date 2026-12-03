import CoreLean.WalkClippedVectorKernel
import CoreLean.WalkDirichletProjectionComparison
import CoreLean.WalkDirichletProjectionLocalOutside
import CoreLean.WalkDirichletProjectionVectorBridge
import CoreLean.WalkVectorDirichletNorms

/-! The projection difference applied to the cutoff local vector Green operator. -/

namespace CoreLean
namespace WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  SequenceOperators CompressedInverse BlockCalc
open scoped Matrix.Norms.L2Operator

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms

set_option maxHeartbeats 1900000 in
-- On an active cube the retained operator is the physical clipped operator.
/-- Identify the Green operator of an active walk cube with its clipped
physical inverse. -/
theorem vectorCubeGreen_active (U : Config N (SequenceAverages.N0 S))
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let C := scalarCubeDir (S := S) hM hR hme heM hD q
    vectorCubeGreen hM hR hme heM hD hG U q =
      GsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
        (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne') := by
  classical
  dsimp only
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let C := scalarCubeDir (S := S) hM hR hme heM hD q
  let Δ : Op := DeltaAD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 C
    (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos T).ne')
  have hΔ : vectorCubeOp hM hR hme heM hD hG U q = Δ := by
    unfold vectorCubeOp
    exact dite_eq_left hq
  exact congrArg (fun D : Op => cinv (piF1 hG C) D) hΔ

open scoped Classical in
set_option maxHeartbeats 4000000 in
-- The cutoffs restrict both sites to blocks that agree with the clipped sequence.
/-- The local vector Green operator between retained cutoffs has a
second-order profile on the blocks of the given sequence. -/
theorem vector_cutoff_green_block_profile (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {Bv Bg ρ : ℝ} (hBv : 0 ≤ Bv) (hρ : 0 ≤ ρ)
    (hρv : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N)
    (hkernel : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg)
    (y₀ : Bp S) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ μ x, ‖J μ x‖ ≤ m)
    (hsupp : ∀ μ x, bc S.toDomSeq x ≠ y₀.1 → J μ x = 0) (y : Bp S) :
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let B := 8 * Real.sqrt N * SequenceAverages.a0 S ^ 2 * Bv
    nrmB1 S (H (F (H J))) y ≤
      if y ∈ ptsB hM hR q then B * aB S y ^ (2 : ℤ) * Real.exp (-(ρ * dB S y y₀)) * m else 0 := by
  classical
  dsimp only
  let hqt := inD_of_inDdir S hM hR hD hq
  let T := cubeT hM hR hqt hme heM
  let h := hWDir S hM hR hD q
  let H : Op := HL h
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let B := 8 * Real.sqrt N * SequenceAverages.a0 S ^ 2 * Bv
  have hCut (x : Fine) : h x ∈ Set.Icc (0 : ℝ) 1 :=
    (toDomainsDirichlet S hM hR hD).pu_mem q (lift S x)
  have hmem {x : Fine} (hx : h x ≠ 0) :
      (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) ∈ ptsB hM hR q :=
    dir_cutoff_block_mem hM hR hD hx
  have hnear (z : Bp S) (hz : z ∈ ptsB hM hR q) {x : Fine} (hx : bc S.toDomSeq x = z.1) :
      dist (S.ef x) (cubeC (S := S) hM hR (q := q)) ≤ 3 * sM S q.1 := by
    have hh := near_of_ptsQ hM hR hqt hM3 ((mem_ptsB hM hR).mp hz) hx
    linarith [sM_pos (S := S) q.1]
  have hbc (z : Bp S) (hz : z ∈ ptsB hM hR q) {x : Fine} (hx : bc S.toDomSeq x = z.1) :
      bc T.toDomSeq x = z.1 :=
    (bc_local_eq hM hR hqt hme heM (hnear z hz hx)).trans hx
  have hdet (z : Bp S) (hz : z ∈ ptsB hM hR q) : z.1 ∈ detB T.toDomSeq :=
    (detB_near_iff hM hR hqt hme heM (hnear z hz (bc_of_detB S z.2))).mpr z.2
  have hnorm (μ : Fin 4) (x : Fine) : ‖(H J) μ x‖ ≤ m := by
    change ‖(h x : ℂ) • J μ x‖ ≤ m
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hCut x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hCut x).2).trans (hJ μ x)
  have hsource (μ : Fin 4) (x : Fine) (hx : (H J) μ x ≠ 0) :
      h x ≠ 0 ∧ bc S.toDomSeq x = y₀.1 := by
    refine ⟨fun hh => hx ?_, ?_⟩
    · change (h x : ℂ) • J μ x = 0
      simp [hh]
    · by_contra hh
      apply hx
      change (h x : ℂ) • J μ x = 0
      rw [hsupp μ x hh, smul_zero]
  change nrmB1 S (H (F (H J))) y ≤
    if y ∈ ptsB hM hR q then B * aB S y ^ (2 : ℤ) * Real.exp (-(ρ * dB S y y₀)) * m else 0
  by_cases hy : y ∈ ptsB hM hR q
  · rw [ite_eq_left hy]
    have hB : 0 ≤ B := by dsimp only [B]; positivity
    by_cases hy₀ : y₀ ∈ ptsB hM hR q
    · have hJloc (μ : Fin 4) (x : Site (SequenceAverages.N0 T))
          (hx : (T.L : ℝ) ^ T.toDomSeq.sc y₀.1 ≤ (Blocks.dinf x y₀.1 : ℝ)) : (H J) μ x = 0 := by
        by_contra hn
        have e := hbc y₀ hy₀ (hsource μ x hn).2
        have hxB := mem_blk_bc T x
        rw [e] at hxB
        exact (not_le_of_gt (dinf_lt_of_blk T hxB)) hx
      have hnsq (x : Site (SequenceAverages.N0 T)) : nsq (fun i => (H J) i x) ≤ (2 * m) ^ 2 := by
        unfold nsq
        calc
          _ ≤ ∑ μ : Fin 4, m ^ 2 := by
            refine Finset.sum_le_sum fun μ _ => ?_
            have hh := (hs_le_opNorm (NeZero.pos N) ((H J) μ x)).trans (hnorm μ x)
            rw [← Real.sq_sqrt (hs2_nonneg ((H J) μ x))]
            exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hh 2
          _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      have hval (x : Site (SequenceAverages.N0 T)) (hx : x ∈ Blk T.toDomSeq (T.toDomSeq.sc y.1) y.1) :
          √(nsq fun i => F (H J) i x) ≤ SequenceAverages.a0 T ^ 2 *
            (Bv * Real.exp (-(7 / 8 * dsf1 T N * T.dF y.1 y₀.1)) *
              ((T.L : ℝ) ^ (2 * T.toDomSeq.sc y.1) * (2 * m))) := by
        let UT : Config N (SequenceAverages.N0 T) := U
        let JT : Form1 N (SequenceAverages.N0 T) := H J
        let FT : Module.End ℂ (Form1 N (SequenceAverages.N0 T)) := F
        have hk : ClippedVectorKernel T UT FT Bv Bg := hkernel
        have hz : DsUc UT (0 : Fin 4 → Form1 N (SequenceAverages.N0 T)) = 0 := by
          funext μ z
          simp [DsUc, Dbw, Ad]
        have hv := hk.values (hdet y hy) (hdet y₀ hy₀) hx (J := JT) (K := 0) (Γ := 0)
          (by positivity : 0 ≤ 2 * m) le_rfl hJloc (fun _ _ _ _ => rfl) hnsq
          (by intro μ z; simp [nsq, hs2, ntr])
        rw [hz, add_zero, mul_zero, add_zero] at hv
        exact hv
      have ha : (T.L : ℝ) ^ (2 * T.toDomSeq.sc y.1) = aB S y ^ (2 : ℤ) := by
        have hs := sc_near_eq hM hR hqt hme heM (hnear y hy (bc_of_detB S y.2))
        have hL : T.L = S.L := rfl
        rw [hs, hL]
        simp only [aB, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, pow_mul']
      have hdist : dB S y y₀ ≤ T.dF y.1 y₀.1 := dF_cube_ge hM hR hme heM hqt (r := 0) (by norm_num) _ _
      have hexp : Real.exp (-(7 / 8 * dsf1 T N * T.dF y.1 y₀.1)) ≤ Real.exp (-(ρ * dB S y y₀)) :=
        Real.exp_le_exp.mpr (neg_le_neg
          (mul_le_mul hρv hdist (dB_nonneg S y y₀) (hρ.trans hρv)))
      let b := 2 * Real.sqrt N * SequenceAverages.a0 S ^ 2 * Bv * aB S y ^ (2 : ℤ) *
        Real.exp (-(ρ * dB S y y₀)) * m
      have hb : 0 ≤ b := by
        have := (zpow_pos (aB_pos S y) (2 : ℤ)).le
        dsimp only [b]
        positivity
      have hn (μ : Fin 4) : nrmB S ((H (F (H J))) μ) y ≤ b := by
        refine nrmB_le_of hb fun x hx => ?_
        by_cases hh : h x = 0
        · simpa [H, HL_apply, hmul, hh] using hb
        have hx' := mem_blk_bc T x
        rw [hbc y hy (bc_of_mem_blk S.toDomSeq y.2 hx)] at hx'
        have hv := hval x hx'
        change ‖(h x : ℂ) • F (H J) μ x‖ ≤ b
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hCut x).1]
        refine (mul_le_of_le_one_left (norm_nonneg _) (hCut x).2).trans
          ((opNorm_le_sqrt_mul_hs _).trans ?_)
        refine (mul_le_mul_of_nonneg_left ((hs_le_sqrt_nsq (fun i => F (H J) i x) μ).trans hv)
          (Real.sqrt_nonneg _)).trans ?_
        rw [ha, show SequenceAverages.a0 T = SequenceAverages.a0 S from rfl]
        dsimp only [b]
        calc
          _ ≤ Real.sqrt N * (SequenceAverages.a0 S ^ 2 *
              (Bv * Real.exp (-(ρ * dB S y y₀)) * (aB S y ^ (2 : ℤ) * (2 * m)))) := by
            have := (zpow_pos (aB_pos S y) (2 : ℤ)).le
            gcongr
          _ = _ := by ring
      unfold nrmB1
      refine (Finset.sum_le_sum fun μ _ => hn μ).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [b, B]
      push_cast
      ring
    · have hzero : H J = 0 := by
        funext μ x
        by_contra hn
        have ⟨hh, he⟩ := hsource μ x hn
        exact hy₀ ((Subtype.ext he : (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = y₀) ▸ hmem hh)
      rw [hzero, map_zero, map_zero]
      have hnorm0 : nrmB1 S (0 : Forms) y = 0 := by
        unfold nrmB1
        refine Finset.sum_eq_zero fun μ _ => le_antisymm ?_ (nrmB_nonneg _ _)
        exact nrmB_le_of le_rfl fun x _ => by simp
      rw [hnorm0]
      have := (zpow_pos (aB_pos S y) (2 : ℤ)).le
      positivity
  · rw [ite_eq_right hy]
    unfold nrmB1
    refine Finset.sum_nonpos fun μ _ => nrmB_le_of le_rfl fun x hx => ?_
    have hh : h x = 0 := by
      by_contra h₀
      exact hy ((Subtype.ext (bc_of_mem_blk S.toDomSeq y.2 hx) :
        (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S) = y) ▸ hmem h₀)
    simp [H, HL_apply, hmul, hh]

private theorem vector_block_norm_nonneg (v : Forms) (y : Bp S) : 0 ≤ nrmB1 S v y :=
  Finset.sum_nonneg fun μ _ => nrmB_nonneg (v μ) y

open scoped Classical in
set_option maxHeartbeats 2200000 in
-- The block partition is applied to each component of the initial source.
/-- The quadratic cutoff Green profile extends from one block to the
vector block seminorm. -/
theorem vector_cutoff_green_BB (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    {Bv Bg ρ : ℝ} (hBv : 0 ≤ Bv) (hρ : 0 ≤ ρ)
    (hρv : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N)
    (hkernel : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg) :
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    BB (aB S) (dB S) (H * F * H : Op) (nrmB1 S) (nrmB1 S) (ptsB hM hR q) Finset.univ
      (8 * Real.sqrt N * SequenceAverages.a0 S ^ 2 * Bv) 2 ρ := by
  classical
  dsimp only
  let H : Op := HL (hWDir S hM hR hD q)
  let A : Op := H * vectorCubeGreen hM hR hme heM hD hG U q * H
  let P (y : Bp S) (v : Forms) : Forms := fun μ => blkPart S.toDomSeq y.1 (v μ)
  let b := 8 * Real.sqrt N * SequenceAverages.a0 S ^ 2 * Bv
  have hb : 0 ≤ b := by dsimp only [b]; positivity
  have hP (v : Forms) : ∑ y : Bp S, P y v = v := by
    funext μ
    rw [Finset.sum_apply]
    exact sum_blkPart_Bp S (v μ)
  have hP₁ (v : Forms) (y : Bp S) : nrmB1 S (P y v) y ≤ nrmB1 S v y :=
    Finset.sum_le_sum fun μ _ => blkPart_nrmB_le S y (v μ)
  have hsum (ys : Finset (Bp S)) (g : Bp S → Forms) (y : Bp S) :
      nrmB1 S (∑ z ∈ ys, g z) y ≤ ∑ z ∈ ys, nrmB1 S (g z) y := by
    unfold nrmB1
    calc
      _ ≤ ∑ μ : Fin 4, ∑ z ∈ ys, nrmB S (g z μ) y := by
        refine Finset.sum_le_sum fun μ _ => ?_
        rw [Finset.sum_apply]
        exact nrmB_sum_le ys (fun z => g z μ) y
      _ = _ := Finset.sum_comm
  change BB (aB S) (dB S) A (nrmB1 S) (nrmB1 S) (ptsB hM hR q) Finset.univ b 2 ρ
  refine BB_of_single A.toAddMonoidHom P hP hP₁ vector_block_norm_nonneg hsum
    (fun y => mul_nonneg hb (zpow_pos (aB_pos S y) _).le) ?_
  intro v z y
  have hnorm (μ : Fin 4) (x : Fine) : ‖(P z v) μ x‖ ≤ nrmB1 S (P z v) z :=
    (norm_blkPart_le S z (v μ) x).trans
      (Finset.single_le_sum (f := fun μ => nrmB S ((P z v) μ) z)
        (fun _ _ => nrmB_nonneg _ _) (Finset.mem_univ μ))
  have hsrc (μ : Fin 4) (x : Fine) (hx : bc S.toDomSeq x ≠ z.1) : (P z v) μ x = 0 := by
    simp [P, blkPart, hx]
  have h := vector_cutoff_green_block_profile hM hR hme heM hD hG U hM3 q hq
    hBv hρ hρv hkernel z (P z v) (vector_block_norm_nonneg (P z v) z) hnorm hsrc y
  refine h.trans_eq ?_
  split_ifs <;> ring

open scoped Classical in
set_option maxHeartbeats 3200000 in
-- The cutoff selects just the intermediate block window of the projection difference.
/-- The forward projection-difference contribution to the vector
remainder has block order zero. The physical spacing factors cancel. -/
theorem vector_projection_difference_contribution_bound
    (U : Config N (SequenceAverages.N0 S))
    (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (Yo : Finset (Bp S)) {Bv Bg b ρ c : ℝ} (hBv : 0 ≤ Bv) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 4 * dB S y z)) ≤ c)
    (hρv : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ρ ≤ 7 / 8 * dsf1 T N)
    (hkernel : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Pl : Module.End ℂ (Fine → Mat) := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let A := vectorDirichletDP hG S U D
    let Al : Op := vectorDirichletDP hG T U Dl
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let I := ptsB hM hR q
    (∀ κ ν : Fin 4, BB (aB S) (dB S)
      (fun f => hmul (blkI S Yo) ((DfwL S U κ * (P - Pl) * DbwL S U ν : Module.End ℂ (Fine → Mat))
        (hmul (blkI S I) f))) (nrmB S) (nrmB S) Yo I b (-2) ρ) →
    BB (aB S) (dB S) (HL (blkI S Yo) * (A - Al) * H * F * H : Op)
      (nrmB1 S) (nrmB1 S) Yo Finset.univ
      (c * (S.L : ℝ) ^ 2 * (32 * Real.sqrt N * b * Bv)) 0 (ρ / 2) := by
  classical
  dsimp only
  intro hproj
  let H : Op := HL (hWDir S hM hR hD q)
  let F := vectorCubeGreen hM hR hme heM hD hG U q
  let I := ptsB hM hR q
  let h := hWDir S hM hR hD q
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let A : Op := vectorDirichletDP hG S U (S.ef ⁻¹' ΩD) -
    (show Op from vectorDirichletDP hG T U (scalarCubeDir (S := S) hM hR hme heM hD q))
  have hcut (v : Forms) : HL (blkI S I) (H v) = H v := by
    funext μ x
    by_cases hx : h x = 0
    · change (blkI S I x : ℂ) • ((h x : ℂ) • v μ x) = (h x : ℂ) • v μ x
      rw [hx, Complex.ofReal_zero, zero_smul, smul_zero]
    · have hm := dir_cutoff_block_mem hM hR hD hx
      have hh : blkI S I x = 1 := by unfold blkI; exact ite_eq_left hm
      change (blkI S I x : ℂ) • H v μ x = _
      rw [hh, Complex.ofReal_one, one_smul]
  have hp := vector_dirichlet_projection_difference_BB hM hR hme heM hD hG U q hq Yo I hb hproj
  have hv := vector_cutoff_green_BB hM hR hme heM hD hG U hM3 q hq hBv hρ hρv hkernel
  have hL₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hε₀ := div_nonneg (Real.log_nonneg hL₁) (by positivity : 0 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
  have hρ' : (1 / 2 : ℝ) * ρ / 2 = ρ / 4 := by ring
  have h := BB_comp (aB_pos S) (dB_nonneg S) (fun y z w => S.dF_triangle y.1 z.1 w.1)
    hL₁ hε₀ (aB_up S) (aB_dn S) vector_block_norm_nonneg vector_block_norm_nonneg
    (by positivity : 0 ≤ 4 * ‖(((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹)‖ ^ 2 * b)
    (by positivity : 0 ≤ 8 * Real.sqrt N * SequenceAverages.a0 S ^ 2 * Bv) hρ
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by rwa [hρ', show (2 : ℤ).natAbs = 2 by norm_num, Nat.cast_ofNat]) (by rwa [hρ']) hp hv
  have ha := (SequenceAverages.a0_pos S).ne'
  have hcoef :
      (4 * ‖(((SequenceAverages.a0 S : ℝ) : ℂ)⁻¹)‖ ^ 2 * b) *
        (8 * Real.sqrt N * SequenceAverages.a0 S ^ 2 * Bv) =
      32 * Real.sqrt N * b * Bv := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (SequenceAverages.a0_pos S).le]
    field_simp [ha] <;> ring
  rw [show (-2 + 2 : ℤ) = 0 by norm_num, show (2 : ℤ).natAbs = 2 by norm_num,
    show (1 - 1 / 2 : ℝ) * ρ = ρ / 2 by ring, hcoef] at h
  refine BB_congr (fun v => ?_) h
  have hHV : HL (blkI S I) (((H * F * H : Op) v)) = (H * F * H : Op) v :=
    hcut ((F * H : Op) v)
  simp only [Function.comp_apply, Module.End.mul_apply]
  change (HL (blkI S Yo)) (A (HL (blkI S I) ((H * F * H : Op) v))) =
    (HL (blkI S Yo)) (A ((H * F * H : Op) v))
  rw [hHV]

open scoped Classical in
set_option maxHeartbeats 3600000 in
-- Outside the cube both projections contribute, with the gain from the stencil distance.
/-- The unmasked forward projection-difference contribution to the
vector remainder has order zero on every output block. -/
theorem vector_projection_difference_all_outputs_bound
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hML : 6 * S.L + 12 ≤ S.L ^ S.mM)
    {Bv Bg b bG bL σ c : ℝ}
    (hBv : 0 ≤ Bv) (hb : 0 ≤ b) (hbG : 0 ≤ bG) (hbL : 0 ≤ bL) (hσ : 0 ≤ σ)
    (hε : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ σ / 4 / 4)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(σ / 4 / 4 * dB S y z)) ≤ c)
    (hεT : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ σ / 4)
    (hσv : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      σ / 4 ≤ 7 / 8 * dsf1 T N)
    (hkernel : let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
      ClippedVectorKernel T U (vectorCubeGreen hM hR hme heM hD hG U q) Bv Bg) :
    let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
    let D := S.ef ⁻¹' ΩD
    let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
    let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
    let Pl : Module.End ℂ (Fine → Mat) := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
    let A := vectorDirichletDP hG S U D
    let Al : Op := vectorDirichletDP hG T U Dl
    let H : Op := HL (hWDir S hM hR hD q)
    let F := vectorCubeGreen hM hR hme heM hD hG U q
    let I := ptsB hM hR q
    let Z := inF hM hR (q := q)
    let gap := (S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3)
    let B := b + bG * Real.exp (-(σ / 2 * gap)) +
      bL * (S.L : ℝ) ^ 4 * Real.exp (3 * σ) * Real.exp (-(σ / 4 * gap))
    (∀ κ ν : Fin 4, BB (aB S) (dB S)
      (fun f => hmul (blkI S Z) ((DfwL S U κ * (P - Pl) * DbwL S U ν : Module.End ℂ (Fine → Mat))
        (hmul (blkI S I) f))) (nrmB S) (nrmB S) Z I b (-2) (σ / 4)) →
    (∀ κ ν : Fin 4, BB (aB S) (dB S) (DfwL S U κ * P * DbwL S U ν : Module.End ℂ (Fine → Mat))
      (nrmB S) (nrmB S) Finset.univ Finset.univ bG (-2) σ) →
    (∀ κ ν : Fin 4, BB (aB T) (dB T) (DfwL S U κ * Pl * DbwL S U ν : Module.End ℂ (Fine → Mat))
      (nrmB T) (nrmB T) Finset.univ Finset.univ bL (-2) σ) →
    BB (aB S) (dB S) ((A - Al) * H * F * H : Op)
      (nrmB1 S) (nrmB1 S) Finset.univ Finset.univ
      (c * (S.L : ℝ) ^ 2 * (32 * Real.sqrt N * B * Bv)) 0 (σ / 4 / 2) := by
  dsimp only
  intro hIn hGlobal hLocal
  let T := cubeT hM hR (inD_of_inDdir S hM hR hD hq) hme heM
  let D := S.ef ⁻¹' ΩD
  let Dl := scalarCubeDir (S := S) hM hR hme heM hD q
  let P := PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 D
  let Pl : Module.End ℂ (Fine → Mat) := PsD T hG (fun _ => True) (fun W => LogM (W : Mat)) U 1 Dl
  let I := ptsB hM hR q
  let gap := (S.L : ℝ) ^ S.mM / (4 * (S.L : ℝ) ^ 3)
  let B := b + bG * Real.exp (-(σ / 2 * gap)) +
    bL * (S.L : ℝ) ^ 4 * Real.exp (3 * σ) * Real.exp (-(σ / 4 * gap))
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hεS : 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ σ / 4 :=
    hε.trans (by linarith)
  have hScalar (κ ν : Fin 4) :
      BB (aB S) (dB S)
        (fun f => (DfwL S U κ * (P - Pl) * DbwL S U ν : Module.End ℂ (Fine → Mat))
          (hmul (blkI S I) f)) (nrmB S) (nrmB S) Finset.univ I B (-2) (σ / 4) :=
    block_dirichlet_projection_difference_all_outputs hM hR hme heM hD hG
      U q hq hML I (ptsB_subset_projectionNearF hM hR q)
      κ ν hb hbG hbL hσ hεS hεT (hIn κ ν) (hGlobal κ ν) (hLocal κ ν)
  have hP (κ ν : Fin 4) :
      BB (aB S) (dB S)
        (fun f => hmul (blkI S (Finset.univ : Finset (Bp S)))
          ((DfwL S U κ * (P - Pl) * DbwL S U ν : Module.End ℂ (Fine → Mat))
            (hmul (blkI S I) f))) (nrmB S) (nrmB S) Finset.univ I B (-2) (σ / 4) :=
    BB_blk_out (Xo := Finset.univ) (hScalar κ ν)
  have h := vector_projection_difference_contribution_bound hM hR hme heM hD hG U hM3
    q hq (Finset.univ : Finset (Bp S)) (b := B) (ρ := σ / 4)
    hBv hB (by positivity : 0 ≤ σ / 4) hε hsum hσv hkernel hP
  have hmask : HL (blkI S (Finset.univ : Finset (Bp S))) = (1 : Op) := by
    refine LinearMap.ext fun v => ?_
    funext μ x
    change (blkI S Finset.univ x : ℂ) • v μ x = v μ x
    simp [blkI]
  rw [hmask, one_mul] at h
  exact h

end WalkLocal
end CoreLean
