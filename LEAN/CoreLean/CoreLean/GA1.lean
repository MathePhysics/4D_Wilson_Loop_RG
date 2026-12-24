module

public import CoreLean.WalkGpTKerD
public import CoreLean.WalkLocalValue

@[expose] public section

/-! # `lem:g-walks`: the local bound of `D_κG'_□` at every site

BALABAN_CORE.tex, proof of `lem:g-walks`, "terms of one cube" (l. 9968): "By the local block bounds …:
`𝒜_□ ≔ χDG'_□Q'^*χ`, `(2B_sf, 1, δ)`". The local bound of `D_κG'_□` on a source in one block near `□`, at every site: for
a point `y'` of `𝐁` within `2Ma_j` of the centre of `□` and a `0`-form `g` supported in `Δ(y')` with `|g| ≤ g_s`,
`|(D_κG'_□g)(z')| ≤ √N C_g L^{j^□(z')} e^{-(7/8)δ d(y^□(z'), y')} g_s`.
In the frame of the cube, `D_{𝐔,κ}(Ad_uw)(z') = Ad_{u(z')}(D_{V,κ}w)(z')` at the sites `z'` near the Dirichlet domain
(`Dfw_gauge_at`), where the bound is `grad_frame` with the sources on the local blocks bounded by `g_s` at `y'` and by `0`
elsewhere, as in `local_value`; at the other sites both values of `G'_□g` entering the difference vanish (`Gp'_out`).
* `local_grad`. -/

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

include hq in
/-- **The local bound of `D_κG'_□` at every site.** -/
theorem local_grad [NeZero N] (U : Config N (SequenceAverages.N0 S))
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
    (hbond : ∀ μ z, z ∈ nearD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) →
      U μ z = (cfgX (truncD (cubeT hM hR hq hme heM) (cubeD (S := S) hM hR hq hme heM) B)).gauge u μ z)
    (κ : Fin 4) (g : Site (SequenceAverages.N0 S) → Mat) {y' : Site (SequenceAverages.N0 S)}
    (hy'B : y' ∈ detB S.toDomSeq)
    (hy'c : dist (S.ef y') (cubeC hM hR (q := q)) ≤ 2 * sM S q.1) {gs : ℝ} (hgs : 0 ≤ gs)
    (hgsupp : ∀ x, x ∉ Blk S.toDomSeq ((S.toDomSeq).sc y') y' → g x = 0) (hgb : ∀ x, ‖g x‖ ≤ gs)
    (z' : Site (SequenceAverages.N0 S)) :
    ‖Dfw 1 U κ (Gp' (cubeT hM hR hq hme heM).toDomSeq U (Wf (cubeT hM hR hq hme heM) U)
        (cubeD (S := S) hM hR hq hme heM) g) z'‖ ≤
      Real.sqrt N * Cg (cubeT hM hR hq hme heM) δ (Csc (cubeT hM hR hq hme heM) N)
          (4 * N * ((cubeT hM hR hq hme heM).L : ℝ) ^ 4) α₁ *
        (S.L : ℝ) ^ ((cubeT hM hR hq hme heM).toDomSeq.sc z') *
        Real.exp (-(7 / 8 * δ * S.dF (bc (cubeT hM hR hq hme heM).toDomSeq z') y')) * gs := by
  classical
  have hcn := CoreLean.WalkLocal.consts_nonneg (N := N) H
  have hδ := H.hδ0
  set D := cubeLoc hM hR hme heM (r := 0) hq
  have hWc := isWalkCube_of_InD hM hR hq
  have heta := eta_pos (k := S.k) S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hsMpos := sM_pos (S := S) q.1
  set T := cubeT hM hR hq hme heM with hTd
  set lam : Site (SequenceAverages.N0 S) → Mat := fun x => Ad (u x)⁻¹ (g x) with hlam
  set K := Real.sqrt N * Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ with hKd
  have hK0 : 0 ≤ K := mul_nonneg (Real.sqrt_nonneg _) hcn.2
  set R := K * (S.L : ℝ) ^ (T.toDomSeq.sc z') *
    Real.exp (-(7 / 8 * δ * S.dF (bc T.toDomSeq z') y')) * gs with hRd
  have hR0 : 0 ≤ R := by simp only [hRd]; positivity
  by_cases hxN : z' ∈ nearD T (cubeD (S := S) hM hR hq hme heM)
  · -- the value in the frame of the local sequence
    have hval : Dfw 1 U κ (Gp' T.toDomSeq U (Wf T U) (cubeD (S := S) hM hR hq hme heM) g) z' =
        Ad (u z') (Dfw 1 (cfgX (truncD T (cubeD (S := S) hM hR hq hme heM) B)) κ
          (Gp' T.toDomSeq (cfgX (truncD T (cubeD (S := S) hM hR hq hme heM) B))
            (Wf T (cfgX (truncD T (cubeD (S := S) hM hR hq hme heM) B))) (cubeD (S := S) hM hR hq hme heM) lam) z') := by
      rw [hGp]
      exact Dfw_gauge_at U _ u κ z' (hbond κ z' hxN) _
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
    have hF := grad_frame H (bc_mem_detB T z') (mem_blk_bc T z') κ lam Λ hΛ hbd
    refine hF.trans ?_
    have hpow : ((T.L : ℝ) ^ (T.toDomSeq.sc (bc T.toDomSeq z'))) = (S.L : ℝ) ^ (T.toDomSeq.sc z') :=
      congrArg (fun k => (S.L : ℝ) ^ k) (sc_bc T.toDomSeq z')
    have hterm : ∀ z ∈ detB T.toDomSeq,
        Real.sqrt N * (Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ *
          (T.L : ℝ) ^ (T.toDomSeq.sc (bc T.toDomSeq z'))) *
          (Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z') z)) * Λ z) ≤ if z = y' then R else 0 := by
      intro z _
      by_cases hzy : z = y'
      · rw [if_pos hzy, hzy]
        have hΛy : Λ y' = gs := by simp [hΛd]
        rw [hΛy, hpow]
        have hdd : S.dF (bc T.toDomSeq z') y' ≤ T.dF (bc T.toDomSeq z') y' :=
          dF_cube_ge hM hR hme heM hq (r := 0) (by norm_num) (bc T.toDomSeq z') y'
        have hexp : Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z') y')) ≤
            Real.exp (-(7 / 8 * δ * S.dF (bc T.toDomSeq z') y')) := by
          refine Real.exp_le_exp.2 ?_
          have := mul_le_mul_of_nonneg_left hdd (by positivity : (0 : ℝ) ≤ 7 / 8 * δ)
          linarith
        have hLp : (0 : ℝ) ≤ (S.L : ℝ) ^ (T.toDomSeq.sc z') := by positivity
        calc Real.sqrt N * (Cg T δ (Csc T N) (4 * N * (T.L : ℝ) ^ 4) α₁ * (S.L : ℝ) ^ (T.toDomSeq.sc z')) *
              (Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z') y')) * gs)
            = K * (S.L : ℝ) ^ (T.toDomSeq.sc z') *
              Real.exp (-(7 / 8 * δ * T.dF (bc T.toDomSeq z') y')) * gs := by simp only [hKd]; ring
          _ ≤ R := by simp only [hRd]; gcongr
      · rw [if_neg hzy]
        have hΛz : Λ z = 0 := by simp only [hΛd]; exact if_neg hzy
        rw [hΛz]; simp
    refine (Finset.sum_le_sum hterm).trans ?_
    have hsum1 : (∑ i ∈ detB T.toDomSeq, if i = y' then R else 0) = if y' ∈ detB T.toDomSeq then R else 0 := by
      convert Finset.sum_ite_eq' (detB T.toDomSeq) y' (fun _ => R)
    refine le_trans (le_of_eq hsum1) ?_
    split_ifs
    · exact le_rfl
    · exact hR0
  · -- outside the neighbourhood of the Dirichlet domain the difference vanishes
    have hx0 : z' ∉ cubeD (S := S) hM hR hq hme heM := fun h => hxN (mem_nearD_of_mem h)
    let zT : Site (SequenceAverages.N0 T) := z'
    have hx1 : zT + unit (SequenceAverages.N0 T) κ ∉ cubeD (S := S) hM hR hq hme heM := fun h =>
      hxN ⟨_, h, by
        have h1 := SFBounds.dinf_add_unit' T zT κ
        first
          | exact h1
          | exact (Blocks.dinf_comm _ _).trans_le h1⟩
    have e0 := Gp'_out T.toDomSeq U (Wf T U) (cubeD (S := S) hM hR hq hme heM) g hx0
    have e1 := Gp'_out T.toDomSeq U (Wf T U) (cubeD (S := S) hM hR hq hme heM) g hx1
    have h0 : Dfw (n := SequenceAverages.N0 T) 1 U κ
        (Gp' T.toDomSeq U (Wf T U) (cubeD (S := S) hM hR hq hme heM) g) z' = 0 := by
      simp only [Dfw, inv_one, one_smul]
      rw [e0, e1, sub_zero]
      simp [Ad]
    exact le_trans (le_of_eq ((congrArg norm h0).trans norm_zero)) hR0

end WalkLocal
end CoreLean

end
