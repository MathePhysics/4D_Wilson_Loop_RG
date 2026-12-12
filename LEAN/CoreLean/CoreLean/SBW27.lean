import CoreLean.SBW26

/-! # `lem:scalar-block-inverse-walks`: the second `G'_□` of `𝒵'_□`

BALABAN_CORE.tex, proof of `lem:scalar-block-inverse-walks`, "terms of one cube" (l. 9937): "In the same way, with the
local block bound `(c_ΣL²B_sf², 4, ½δ)` of `G'^2_□` and `a^□(z')² ≤ L⁴a_{j(y₁)}²`, `𝒵'_□` has the block bound
`(K'_Ze^{-δM_w/(8L³)}, -2, δ/16)` in `□̃⁶`." The local bound of `G'^2_□` is obtained by applying the block kernel of the
second `G'_□` in the blocks of the local sequence to the local bound of the first:
* `cubeT_sc_le`: the layers of the local sequence have indices at most `j + 1`, so `a^□(z) ≤ La_j`;
* `vbs_ratio_Z2`: `a₀²L^{2(j+1)}a_{j(y')}^{-4} ≤ L⁸a_{j(y'')}^{-2}` for `j ≤ j(y') + 1`, `j(y'') ≤ j + 1`;
* `second_local_gen`: for a sequence `T`, a distance `d ≤ d_T` with the triangle inequality, an input
  `‖w(x)‖ ≤ B_sΛ^{2j_T(x)}e^{-ρd(y_T(x), y')}g_s` and an operator `P` with the block kernel
  `‖Pw‖_y ≤ B_lΛ^{2j_T(y)}Σ_z e^{-(7/8)δd_T(y, z)}‖w‖_z`, `2ρ ≤ (7/8)δ`, the output has
  `‖(Pw)(z'')‖ ≤ B_lB_sΛ^{2J}c·Λ^{2j_T(z'')}e^{-ρd(y_T(z''), y')}g_s`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators SFBox WalkBridge PartitionUnity
  WalkLocal

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The layers of the local sequence have indices at most `j + 1`.** -/
lemma cubeT_sc_le {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {q : (WalkBridge.toScales S hM hR).Idx}
    (hq : (WalkBridge.toDomains S hM hR).InD q) {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    (x : Site (SequenceAverages.N0 S)) : (cubeT hM hR hq hme heM).toDomSeq.sc x ≤ (q.1 : ℕ) + 1 := by
  by_contra h
  push_neg at h
  have h1 := ((cubeT hM hR hq hme heM).toDomSeq.mem_iff x ((q.1 : ℕ) + 2)).2 (by omega)
  have h2 : (cubeT hM hR hq hme heM).ef x ∈ (cubeLoc hM hR hme heM (r := 0) hq).Ωl ((q.1 : ℕ) + 2) := h1
  have := layer_le hM hR hme heM (r := 0) hq h2
  omega

/-- **The spacings of `𝒵'_□`**: `a₀²L^{2(j+1)}a_{j(y')}^{-4} ≤ L⁸a_{j(y'')}^{-2}` for `j ≤ j(y') + 1` and
`j(y'') ≤ j + 1`. -/
lemma vbs_ratio_Z2 {S : SeqDom} {j : ℕ} {y' y'' : Site (SequenceAverages.N0 S)} (h1 : j ≤ S.toDomSeq.sc y' + 1)
    (h2 : S.toDomSeq.sc y'' ≤ j + 1) :
    SequenceAverages.a0 S ^ 2 * (S.L : ℝ) ^ (2 * (j + 1)) * WalkLocal.vectorBlockSpacing S y' ^ (-4 : ℤ) ≤
      (S.L : ℝ) ^ 8 * WalkLocal.vectorBlockSpacing S y'' ^ (-2 : ℤ) := by
  have ha := SequenceAverages.a0_pos S
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have e4 : WalkLocal.vectorBlockSpacing S y' ^ (-4 : ℤ) =
      ((SequenceAverages.a0 S) ^ 4 * (S.L : ℝ) ^ (4 * S.toDomSeq.sc y'))⁻¹ := by
    unfold WalkLocal.vectorBlockSpacing
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, mul_pow, ← pow_mul, mul_comm 4]
  have e2 : WalkLocal.vectorBlockSpacing S y'' ^ (-2 : ℤ) =
      ((SequenceAverages.a0 S) ^ 2 * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y''))⁻¹ := by
    unfold WalkLocal.vectorBlockSpacing
    rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, mul_pow, ← pow_mul, mul_comm 2]
  rw [e4, e2]
  have hp : (S.L : ℝ) ^ (2 * (j + 1)) * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y'') ≤
      (S.L : ℝ) ^ 8 * (S.L : ℝ) ^ (4 * S.toDomSeq.sc y') := by
    rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  have hA : 0 < (SequenceAverages.a0 S) ^ 4 * (S.L : ℝ) ^ (4 * S.toDomSeq.sc y') := by positivity
  have hB : 0 < (SequenceAverages.a0 S) ^ 2 * (S.L : ℝ) ^ (2 * S.toDomSeq.sc y'') := by positivity
  rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_le_div_iff₀ hA hB]
  have h4 : (SequenceAverages.a0 S) ^ 4 = (SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2 := by ring
  rw [h4]
  have := mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ (SequenceAverages.a0 S) ^ 2 * (SequenceAverages.a0 S) ^ 2)
  nlinarith

open scoped Classical in
/-- **The local bound of `Pw`** from the local bound of `w` and the block kernel of `P` in the blocks of `T`. -/
theorem second_local_gen (T : SeqDom) (P : Module.End ℂ (Site (SequenceAverages.N0 T) → Mat))
    (w : Site (SequenceAverages.N0 T) → Mat) (d : Site (SequenceAverages.N0 T) → Site (SequenceAverages.N0 T) → ℝ)
    (hdtri : ∀ a b c, d a c ≤ d a b + d b c) (hdT : ∀ a b, d a b ≤ T.dF a b)
    {J : ℕ} (hsc : ∀ x, T.toDomSeq.sc x ≤ J) {y' : Site (SequenceAverages.N0 T)}
    {Λ Bs Bl ρ δ c gs : ℝ} (hΛ : 1 ≤ Λ) (hBs : 0 ≤ Bs) (hBl : 0 ≤ Bl) (hρ : 0 ≤ ρ) (h2ρ : 2 * ρ ≤ 7 / 8 * δ)
    (hgs : 0 ≤ gs)
    (hw : ∀ x, ‖w x‖ ≤ Bs * Λ ^ (2 * T.toDomSeq.sc x) * Real.exp (-(ρ * d (bc T.toDomSeq x) y')) * gs)
    (hP : ∀ y : Bp T, nrmB T (P w) y ≤ Bl * Λ ^ (2 * T.toDomSeq.sc y.1) *
      ∑ z : Bp T, Real.exp (-(7 / 8 * δ * T.dF y.1 z.1)) * nrmB T w z)
    (hsum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ * dB T y z)) ≤ c) (z'' : Site (SequenceAverages.N0 T)) :
    ‖P w z''‖ ≤ (Bl * Bs * Λ ^ (2 * J) * c) * Λ ^ (2 * T.toDomSeq.sc z'') *
      Real.exp (-(ρ * d (bc T.toDomSeq z'') y')) * gs := by
  set yb : Bp T := ⟨bc T.toDomSeq z'', SFBounds.bc_mem_detB T z''⟩ with hyb
  have h1 : ‖P w z''‖ ≤ nrmB T (P w) yb := norm_le_nrmB (P w) yb (SFBounds.mem_blk_bc T z'')
  have hΛJ : 0 ≤ Λ ^ (2 * J) := by positivity
  set K0 := Bs * Λ ^ (2 * J) * gs with hK0
  have hK00 : 0 ≤ K0 := by positivity
  -- the block norms of the input
  have hnw : ∀ z : Bp T, nrmB T w z ≤ K0 * Real.exp (-(ρ * d z.1 y')) := fun z =>
    nrmB_le_of (mul_nonneg hK00 (Real.exp_pos _).le) fun x hx => by
      have hb : bc T.toDomSeq x = z.1 := bc_of_mem_blk T.toDomSeq z.2 hx
      have hpow : Λ ^ (2 * T.toDomSeq.sc x) ≤ Λ ^ (2 * J) := pow_le_pow_right₀ hΛ (by have := hsc x; omega)
      refine (hw x).trans ?_
      rw [hb]
      calc Bs * Λ ^ (2 * T.toDomSeq.sc x) * Real.exp (-(ρ * d z.1 y')) * gs
          ≤ Bs * Λ ^ (2 * J) * Real.exp (-(ρ * d z.1 y')) * gs :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hBs)
              (Real.exp_pos _).le) hgs
        _ = K0 * Real.exp (-(ρ * d z.1 y')) := by rw [hK0]; ring
  -- the decay of a term
  have hterm : ∀ z : Bp T, Real.exp (-(7 / 8 * δ * T.dF yb.1 z.1)) * (K0 * Real.exp (-(ρ * d z.1 y'))) ≤
      K0 * Real.exp (-(ρ * d yb.1 y')) * Real.exp (-(ρ * dB T yb z)) := fun z => by
    have hdT0 : 0 ≤ T.dF yb.1 z.1 := ENNReal.toReal_nonneg
    have ht := hdtri yb.1 z.1 y'
    have hTz := hdT yb.1 z.1
    have hdB : dB T yb z = T.dF yb.1 z.1 := rfl
    have e1 : 0 ≤ (7 / 8 * δ - 2 * ρ) * T.dF yb.1 z.1 := mul_nonneg (by linarith) hdT0
    have e2 : 0 ≤ ρ * (T.dF yb.1 z.1 - d yb.1 z.1) := mul_nonneg hρ (by linarith)
    have e3 : 0 ≤ ρ * (d yb.1 z.1 + d z.1 y' - d yb.1 y') := mul_nonneg hρ (by linarith)
    have hexp : Real.exp (-(7 / 8 * δ * T.dF yb.1 z.1)) * Real.exp (-(ρ * d z.1 y')) ≤
        Real.exp (-(ρ * d yb.1 y')) * Real.exp (-(ρ * dB T yb z)) := by
      rw [← Real.exp_add, ← Real.exp_add, hdB]
      exact Real.exp_le_exp.2 (by nlinarith)
    calc Real.exp (-(7 / 8 * δ * T.dF yb.1 z.1)) * (K0 * Real.exp (-(ρ * d z.1 y')))
        = K0 * (Real.exp (-(7 / 8 * δ * T.dF yb.1 z.1)) * Real.exp (-(ρ * d z.1 y'))) := by ring
      _ ≤ K0 * (Real.exp (-(ρ * d yb.1 y')) * Real.exp (-(ρ * dB T yb z))) := mul_le_mul_of_nonneg_left hexp hK00
      _ = _ := by ring
  have hS : ∑ z : Bp T, Real.exp (-(7 / 8 * δ * T.dF yb.1 z.1)) * nrmB T w z ≤
      K0 * Real.exp (-(ρ * d yb.1 y')) * c := by
    calc _ ≤ ∑ z : Bp T, K0 * Real.exp (-(ρ * d yb.1 y')) * Real.exp (-(ρ * dB T yb z)) :=
          Finset.sum_le_sum fun z _ => (mul_le_mul_of_nonneg_left (hnw z) (Real.exp_pos _).le).trans (hterm z)
      _ = K0 * Real.exp (-(ρ * d yb.1 y')) * ∑ z : Bp T, Real.exp (-(ρ * dB T yb z)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsum yb) (mul_nonneg hK00 (Real.exp_pos _).le)
  have hsc' : T.toDomSeq.sc yb.1 = T.toDomSeq.sc z'' := SmallFieldBlocks.sc_bc _ z''
  have hΛs : 0 ≤ Λ ^ (2 * T.toDomSeq.sc yb.1) := by positivity
  refine h1.trans ((hP yb).trans ((mul_le_mul_of_nonneg_left hS (mul_nonneg hBl hΛs)).trans (le_of_eq ?_)))
  rw [hsc', hK0]
  ring

end WalkFamilies
end CoreLean

end
