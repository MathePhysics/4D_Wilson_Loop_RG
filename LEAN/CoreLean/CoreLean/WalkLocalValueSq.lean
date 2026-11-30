/-
The local block bound of `G'^2_□` used in `lem:domain-difference`(iii) of BALABAN_CORE.tex, on the fine model: for a point
`y'` of `𝐁` within `2Ma_j` of the centre of `□` and a `0`-form `g` supported in `Δ(y')` with `|g| ≤ g_s`,
`|(G'^2_□g)(z')| ≤ (√N C_v)²L^{2(j+1)}c₁(7/32, δ)·a^□(z')²e^{-(21/32)δd(y^□(z'), y')}g_s` at every site `z'`.

In the frame of the cube `G'^2_□ = Ad_u G'_V^2 Ad_u⁻¹`; the inner `G'_Vλ` is bounded on the local blocks by `local_value_T`
(the bound of `local_value` in the local distance), and the outer by `values_frame`; the local layers are at most
`j + 1` (`sc_cube_le_succ`), and the chain is summed in the local sequence at the rate `(7/32)δ`, keeping `(21/32)δ`.

* `local_value_T`, `sc_cube_le_succ`, `local_value_sq`.
-/
import CoreLean.WalkDomDiffDsrc

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
  (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

set_option maxHeartbeats 1600000 in
include hq in
/-- **The local block bound of `G'_□` at every site, in the local distance.** -/
theorem local_value_T [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (g : Site (SequenceAverages.N0 S) → Mat) {y' : Site (SequenceAverages.N0 S)} (hy'B : y' ∈ detB S.toDomSeq)
    (hy'c : dist (S.ef y') (cubeC hM hR (q := q)) ≤ 2 * sM S q.1) {gs : ℝ} (hgs : 0 ≤ gs)
    (hgsupp : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → g x = 0) (hgb : ∀ x, ‖g x‖ ≤ gs)
    (z' : Site (SequenceAverages.N0 S)) :
    ‖Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) g z'‖ ≤
      Real.sqrt N * Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
          (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) *
        (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') *
        Real.exp (-(7 / 8 * δ * (cubeT hM hR hq hme heM).dF (bc (cubeT hM hR hq hme heM).toDomSeq z') y')) * gs := by
  classical
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hδ := H.hδ0
  set D := cubeLoc hM hR hme heM (r := 0) hq
  have hWc := isWalkCube_of_InD hM hR hq
  have heta := eta_pos (k := S.k) S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsMpos := sM_pos (S := S) q.1
  set T := cubeT hM hR hq hme heM with hTd
  set lam := SFCov.AdL0 T (fun x => (u x)⁻¹) g with hlam
  set K := Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) with hKd
  have hK0 : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hcn.1
  -- the value in the frame of the local sequence
  have hval : Gp' T.toDomSeq U (Wf T U) (cubeD (S := S) hM hR hq hme heM) g z' =
      Ad (u z') (Gp' T.toDomSeq (cfgX (truncD T (cubeD (S := S) hM hR hq hme heM) B))
        (Wf T (cfgX (truncD T (cubeD (S := S) hM hR hq hme heM) B))) (cubeD (S := S) hM hR hq hme heM) lam z') := by
    have e3 : Gp' T.toDomSeq U (Wf T U) (cubeD (S := S) hM hR hq hme heM) g =
        SFCov.AdL0 T u (Gp' T.toDomSeq (cfgX (truncD T (cubeD (S := S) hM hR hq hme heM) B))
          (Wf T (cfgX (truncD T (cubeD (S := S) hM hR hq hme heM) B))) (cubeD (S := S) hM hR hq hme heM) lam) := by
      rw [hGp]; rfl
    exact congrArg (fun v => v z') e3
  rw [hval, SupportCont.opNorm_Ad_unitary (hu z')]
  -- the sources on the local blocks: `g_s` at `y'`, `0` elsewhere
  set Λ : Site (SequenceAverages.N0 S) → ℝ := fun z => if z = y' then gs else 0 with hΛd
  have hΛ : ∀ z, 0 ≤ Λ z := fun z => by simp only [hΛd]; split_ifs; exacts [hgs, le_rfl]
  have hbd : ∀ z ∈ detB T.toDomSeq, ∀ x' ∈ Blk T.toDomSeq (T.toDomSeq.sc z) z, hs (lam x') ≤ Λ z := by
    intro z hz x' hx'
    by_cases hg0 : g x' = 0
    · have : lam x' = 0 := by
        change Ad (u x')⁻¹ (g x') = 0
        rw [hg0]; simp [Ad]
      rw [this]
      simpa [hs, hs2, ntr] using hΛ z
    · have hx'B : x' ∈ Blk S.toDomSeq ((S.toDomSeq).sc y') y' := by
        by_contra h; exact hg0 (hgsupp x' h)
      -- `x'` is near the centre, where the two sequences agree
      have hsc' : (S.toDomSeq).sc y' ≤ (q.1 : ℕ) + 1 := sc_le_of_near hM hR hq (by linarith)
      have hdx := dist_blk_le hx'B
      have hpow : (S.L : ℝ) ^ (S.toDomSeq).sc y' * eta S.L S.k ≤ sM S q.1 := by
        have h1 : (S.L : ℝ) ^ (S.toDomSeq).sc y' ≤ (S.L : ℝ) ^ ((q.1 : ℕ) + 1) :=
          pow_le_pow_right₀ (by linarith) hsc'
        have h2 : (S.L : ℝ) ^ ((q.1 : ℕ) + 1) ≤ (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ) := by
          rw [pow_succ, mul_comm]
          exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) (by omega)) (by positivity)
        have e : sM S q.1 = ((S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ (q.1 : ℕ)) * eta S.L S.k := by
          simp only [sM, sp]; push_cast; ring
        rw [e]; exact mul_le_mul_of_nonneg_right (h1.trans h2) heta.le
      have hnear : dist (S.ef x') (cubeC hM hR (q := q)) ≤ 3 * sM S q.1 := by
        have := dist_triangle (S.ef x') (S.ef y') (cubeC hM hR (q := q))
        linarith
      have hscx : T.toDomSeq.sc x' = S.toDomSeq.sc x' :=
        sc_local_eq D fun n => agree hR hme heM (le_refl 0 |>.trans (by norm_num)) hWc x'
          (hnear.trans (by push_cast; linarith)) n
      have hbS : bc S.toDomSeq x' = y' := bc_of_mem_blk S.toDomSeq hy'B hx'B
      have hbT : bc T.toDomSeq x' = bc S.toDomSeq x' := by unfold bc; rw [hscx]; rfl
      have hbz : bc T.toDomSeq x' = z := bc_of_mem_blk T.toDomSeq hz hx'
      have hzy : z = y' := hbz.symm.trans (hbT.trans hbS)
      have hΛz : Λ z = gs := by simp only [hΛd]; exact if_pos hzy
      rw [hΛz]
      calc hs (lam x') = hs (g x') := by
            change hs (Ad (u x')⁻¹ (g x')) = hs (g x')
            have e := hs_Ad_unitary (hu x') (Ad (u x')⁻¹ (g x'))
            rw [← Ad_mul, mul_inv_cancel, Ad_one] at e
            exact e.symm
        _ ≤ ‖g x'‖ := hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _
        _ ≤ gs := hgb x'
  have hF := values_frame H (bc_mem_detB T z') (mem_blk_bc T z') lam Λ hΛ hbd
  refine hF.trans ?_
  -- only the term of `y'` remains, and the local distance is at least the given one
  set R := K * (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') *
    Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z') y')) * gs with hRd
  have hpow : ((T.L : ℝ) ^ (2 * T.toDomSeq.sc (bc T.toDomSeq z'))) = (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') :=
    congrArg (fun k => (S.L : ℝ) ^ (2 * k)) (sc_bc T.toDomSeq z')
  have hterm : ∀ z ∈ detB T.toDomSeq,
      Real.sqrt N * (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
        (T.L : ℝ) ^ (2 * T.toDomSeq.sc (bc T.toDomSeq z'))) *
        (Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z') z)) * Λ z) ≤ if z = y' then R else 0 := by
    intro z _
    by_cases hzy : z = y'
    · rw [if_pos hzy, hzy]
      have hΛy : Λ y' = gs := by simp [hΛd]
      rw [hΛy, hpow]
      have hLp : (0 : ℝ) ≤ (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') := by positivity
      calc Real.sqrt N * (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (S.L : ℝ) ^ (2 * T.toDomSeq.sc z')) *
            (Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z') y')) * gs)
          = K * (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') *
            Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z') y')) * gs := by simp only [hKd]; ring
        _ ≤ R := le_of_eq (by simp only [hRd])
    · rw [if_neg hzy]
      have hΛz : Λ z = 0 := by simp only [hΛd]; exact if_neg hzy
      rw [hΛz]; simp
  refine (Finset.sum_le_sum hterm).trans ?_
  have hsum1 : (∑ i ∈ detB T.toDomSeq, if i = y' then R else 0) = if y' ∈ detB T.toDomSeq then R else 0 := by
    convert Finset.sum_ite_eq' (detB T.toDomSeq) y' (fun _ => R)
  refine le_trans (le_of_eq hsum1) ?_
  have hR0 : 0 ≤ R := by simp only [hRd]; positivity
  split_ifs
  · exact le_rfl
  · exact hR0

include hq in
/-- **The layers of the local sequence are at most `j + 1`.** -/
lemma sc_cube_le_succ (x : Site (SequenceAverages.N0 S)) :
    (cubeT hM hR hq hme heM).toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := by
  by_contra hc
  push_neg at hc
  set D := cubeLoc hM hR hme heM (r := 0) hq
  have h1 : x ∈ (cubeT hM hR hq hme heM).toDomSeq.Ω ((q.1 : ℕ) + 2) :=
    ((cubeT hM hR hq hme heM).toDomSeq.mem_iff x _).2 (by omega)
  have h2 : S.ef x ∈ D.tgt ((q.1 : ℕ) + 2) := D.Ωl_subset_tgt (by omega) h1
  have hj : D.j = (q.1 : ℕ) := rfl
  rw [D.tgt_gt (by rw [hj]; omega)] at h2
  exact h2

set_option maxHeartbeats 3200000 in
include hq in
/-- **The local block bound of `G'^2_□` at every site.** -/
theorem local_value_sq [NeZero N] (hM3 : 3 ≤ S.mM) (U : Config N (SequenceAverages.N0 S))
    (B : Fin 4 → Site (SequenceAverages.N0 S) → Mat) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hu : ∀ x, ((u x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) {α₁ η δ : ℝ}
    (H : ScalarHyp (cubeT hM hR hq hme heM) (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B) α₁
      (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))) η
      (cubeD (S := S) hM hR hq hme heM) δ)
    (hGp : Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) =
      SFCov.AdL0 (cubeT hM hR hq hme heM) u *
        Gp' (cubeT hM hR hq hme heM).toDomSeq
          (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B))
          (Wf (cubeT hM hR hq hme heM) (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)))
          (cubeD (S := S) hM hR hq hme heM) * SFCov.AdL0 (cubeT hM hR hq hme heM) (fun x => (u x)⁻¹))
    (g : Site (SequenceAverages.N0 S) → Mat) {y' : Site (SequenceAverages.N0 S)} (hy'B : y' ∈ detB S.toDomSeq)
    (hy'c : dist (S.ef y') (cubeC hM hR (q := q)) ≤ 2 * sM S q.1) {gs : ℝ} (hgs : 0 ≤ gs)
    (hgsupp : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → g x = 0) (hgb : ∀ x, ‖g x‖ ≤ gs)
    (hRMT : ((cubeT hM hR hq hme heM).toContSeq).r1 (7 / 32) δ ≤
      (((cubeT hM hR hq hme heM).R * (cubeT hM hR hq hme heM).L ^ (cubeT hM hR hq hme heM).mM : ℕ) : ℝ))
    (z' : Site (SequenceAverages.N0 S)) :
    ‖Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM)
        (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U) (cubeD (S := S) hM hR hq hme heM) g)
        z'‖ ≤
      (Real.sqrt N * Cv (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
          (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4)) ^ 2 * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) *
          ((cubeT hM hR hq hme heM).toContSeq).c1 (7 / 32) δ *
        (S.L : ℝ) ^ (2 * (cubeT hM hR hq hme heM).toDomSeq.sc z') *
        Real.exp (-(21 / 32 * δ * S.dF (bc (cubeT hM hR hq hme heM).toDomSeq z') y')) * gs := by
  classical
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hδ := H.hδ0
  set T := cubeT hM hR hq hme heM with hTd
  set V := cfgX (truncD T (cubeD (S := S) hM hR hq hme heM) B) with hVd
  set lam : Site (SequenceAverages.N0 S) → Mat := fun x => Ad (u x)⁻¹ (g x) with hlamd
  set K := Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) with hKd
  have hK0 : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hcn.1
  set w1 := Gp' T.toDomSeq U (Wf T U) (cubeD (S := S) hM hR hq hme heM) g with hw1d
  set v1 := Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM) lam with hv1d
  -- the frame of the cube
  have hw1 : w1 = SFCov.AdL0 T u v1 := by
    simp only [hw1d, hv1d]; rw [hGp]; rfl
  have hinv : SFCov.AdL0 T (fun x => (u x)⁻¹) w1 = v1 := by
    rw [hw1]
    funext x
    change Ad (u x)⁻¹ (Ad (u x) (v1 x)) = v1 x
    exact Ad_inv_Ad _ _
  have hval : Gp' T.toDomSeq U (Wf T U) (cubeD (S := S) hM hR hq hme heM) w1 z' =
      Ad (u z') (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM) v1 z') := by
    have e3 : Gp' T.toDomSeq U (Wf T U) (cubeD (S := S) hM hR hq hme heM) w1 =
        SFCov.AdL0 T u (Gp' T.toDomSeq V (Wf T V) (cubeD (S := S) hM hR hq hme heM)
          (SFCov.AdL0 T (fun x => (u x)⁻¹) w1)) := by
      rw [hGp]; rfl
    rw [hinv] at e3
    exact congrArg (fun v => v z') e3
  rw [hval, SupportCont.opNorm_Ad_unitary (hu z')]
  -- the inner bound on the local blocks
  have hloc := local_value_T hM hR hq hme heM hM3 U B u hu H hGp g hy'B hy'c hgs hgsupp hgb
  set Λ1 : Site (SequenceAverages.N0 S) → ℝ := fun z =>
    K * (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) * Real.exp (-(7 / 8 * δ * T.dF z y')) * gs with hΛ1d
  have hΛ1 : ∀ z, 0 ≤ Λ1 z := fun z => by simp only [hΛ1d]; positivity
  have hbd1 : ∀ z ∈ detB T.toDomSeq, ∀ x'' ∈ Blk T.toDomSeq (T.toDomSeq.sc z) z, hs (v1 x'') ≤ Λ1 z := by
    intro z hz x'' hx''
    have hb : bc T.toDomSeq x'' = z := bc_of_mem_blk T.toDomSeq hz hx''
    have hsc : T.toDomSeq.sc x'' = T.toDomSeq.sc z := sc_of_mem_blk T hz hx''
    have hwx : w1 x'' = Ad (u x'') (v1 x'') := by rw [hw1]; rfl
    calc hs (v1 x'') ≤ ‖v1 x''‖ := hs_le_opNorm (Nat.pos_of_ne_zero (NeZero.ne N)) _
      _ = ‖w1 x''‖ := by rw [hwx, SupportCont.opNorm_Ad_unitary (hu x'')]
      _ ≤ K * (S.L : ℝ) ^ (2 * T.toDomSeq.sc x'') * Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq x'') y')) * gs :=
          hloc x''
      _ = Λ1 z := by
          simp only [hΛ1d]
          rw [show T.dF (bc T.toDomSeq x'') y' = T.dF z y' from congrArg (fun a => T.dF a y') hb,
            show (S.L : ℝ) ^ (2 * T.toDomSeq.sc x'') = (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) from
              congrArg (fun k => (S.L : ℝ) ^ (2 * k)) hsc]
  -- the outer bound
  have hF := values_frame H (bc_mem_detB T z') (mem_blk_bc T z') v1 Λ1 hΛ1 hbd1
  refine hF.trans ?_
  set w := bc T.toDomSeq z' with hwd
  have hpow : ((T.L : ℝ) ^ (2 * T.toDomSeq.sc w)) = (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') :=
    congrArg (fun k => (S.L : ℝ) ^ (2 * k)) (sc_bc T.toDomSeq z')
  have hLj : (0 : ℝ) ≤ (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) := by positivity
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  set P := K * K * (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) * gs *
    Real.exp (-(21 / 32 * δ * T.dF w y')) with hPd
  have hP0 : 0 ≤ P := by simp only [hPd]; positivity
  have hterm : ∀ z ∈ detB T.toDomSeq,
      Real.sqrt N * (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (T.L : ℝ) ^ (2 * T.toDomSeq.sc w)) *
        (Real.exp (-(7 / 8 * δ * T.dF w z)) * Λ1 z) ≤ P * Real.exp (-(7 / 32 * δ * T.dF w z)) := by
    intro z _
    rw [hpow]
    have hsz : (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) ≤ (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) :=
      pow_le_pow_right₀ hL1 (by
        have h : T.toDomSeq.sc z ≤ (q.1 : ℕ) + 1 := sc_cube_le_succ hM hR hq hme heM z
        omega)
    have hd1 : 0 ≤ T.dF w z := ENNReal.toReal_nonneg
    have hd2 : 0 ≤ T.dF z y' := ENNReal.toReal_nonneg
    have htri := T.dF_triangle w z y'
    have hexp : Real.exp (-(7 / 8 * δ * T.dF w z)) * Real.exp (-(7 / 8 * δ * T.dF z y')) ≤
        Real.exp (-(21 / 32 * δ * T.dF w y')) * Real.exp (-(7 / 32 * δ * T.dF w z)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h1 := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 21 / 32 * δ)
      have h2 := mul_nonneg hδ.le hd1
      have h3 := mul_nonneg hδ.le hd2
      nlinarith
    simp only [hΛ1d, hPd, hKd]
    have hE1 := Real.exp_pos (-(7 / 8 * δ * T.dF w z))
    have hE2 := Real.exp_pos (-(7 / 8 * δ * T.dF z y'))
    have hC := hcn.1
    calc Real.sqrt N * (Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) * (S.L : ℝ) ^ (2 * T.toDomSeq.sc z')) *
          (Real.exp (-(7 / 8 * δ * T.dF w z)) * (Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) *
            (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) * Real.exp (-(7 / 8 * δ * T.dF z y')) * gs))
        = (Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) *
            (Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') *
            (S.L : ℝ) ^ (2 * T.toDomSeq.sc z) * gs *
            (Real.exp (-(7 / 8 * δ * T.dF w z)) * Real.exp (-(7 / 8 * δ * T.dF z y'))) := by ring
      _ ≤ (Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) *
            (Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4)) * (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') *
            (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) * gs *
            (Real.exp (-(21 / 32 * δ * T.dF w y')) * Real.exp (-(7 / 32 * δ * T.dF w z))) := by
          have hK2 : 0 ≤ Real.sqrt N * Cv T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) := hK0
          gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hsumT := T.summation_fine (by norm_num : (0 : ℝ) < 7 / 32) hδ hRMT (bc_mem_detB T z')
  have hdd : S.dF w y' ≤ T.dF w y' := dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) w y'
  have hexp2 : Real.exp (-(21 / 32 * δ * T.dF w y')) ≤ Real.exp (-(21 / 32 * δ * S.dF w y')) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hdd (by positivity : (0 : ℝ) ≤ 21 / 32 * δ)
    linarith
  calc P * ∑ z ∈ detB T.toDomSeq, Real.exp (-(7 / 32 * δ * T.dF w z))
      ≤ P * (T.toContSeq).c1 (7 / 32) δ := mul_le_mul_of_nonneg_left hsumT hP0
    _ = K ^ 2 * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) * (T.toContSeq).c1 (7 / 32) δ *
          (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') * Real.exp (-(21 / 32 * δ * T.dF w y')) * gs := by
        simp only [hPd]; ring
    _ ≤ K ^ 2 * (S.L : ℝ) ^ (2 * ((q.1 : ℕ) + 1)) * (T.toContSeq).c1 (7 / 32) δ *
          (S.L : ℝ) ^ (2 * T.toDomSeq.sc z') * Real.exp (-(21 / 32 * δ * S.dF w y')) * gs := by
        have hc1 : 0 ≤ (T.toContSeq).c1 (7 / 32) δ := by unfold Summation.ContSeq.c1; positivity
        gcongr
    _ = _ := rfl

end WalkLocal
end CoreLean

end
