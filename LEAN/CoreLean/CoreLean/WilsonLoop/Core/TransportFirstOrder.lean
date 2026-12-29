module

public import CoreLean.CubeGaugeArith
public import CoreLean.NearDataSecond
public import CoreLean.RelativeAverageTrivial
public import CoreLean.WilsonLoop.Core.AverageOrderMoved
public import CoreLean.WilsonLoop.Core.GaugeFixingThirdOrder

/-!
# The first order of the transports of a block near the trivial field

For a field `V` within `ε` of `1` on a block and a form `B`, the first order in `t` of the transports `(e^{itB}V)(y, x)V(y, x)^{-1}` differs from the first order at the trivial
field, the mean over the paths of the sums of `B` along them, by at most a multiple of `ε‖B‖`; the multiple depends on the side of the block only (Core, the step (4) of the
proof of `lem:box-shells-action`).

* `exists_hasDerivAt_transport_quot`: one transport.
* `exists_hasDerivAt_siteMean`: the mean over the block of the logarithms, the exponent of the site factor of `eq:block-mean-factor`.
-/

@[expose] public section

open Finset Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RelativeAverage AxialReference BlockPaths LatticePaths BlockHolonomies RetainedSmallField

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The transports of a block at the field `e^{iB}e^{iX}`, as a function of the pair `(X, B)`. -/
def pairTransport {n : ℕ} [NeZero n] (y : Site n) (h : ℕ) (x : Pts h) (p : Form1 N n × Form1 N n) : Mat :=
  (trans (moveC (moveC (oneC (N := N)) p.1) p.2) y h x : GLN)

section

variable [NeZero N] {n : ℕ} [NeZero n] {y : Site n} {h : ℕ} (hn : 4 * h + 2 ≤ n)
include hn

theorem pairTransport_analyticAt_and_norm_le {p : Form1 N n × Form1 N n} (hp : ‖p‖ < blockTransportRadius h / 8) (x : Pts h) :
    AnalyticAt ℂ (pairTransport y h x) p ∧ ‖pairTransport y h x p‖ ≤ 4 := by
  have ha := blockTransportRadius_pos h
  have ha1 := blockTransportRadius_le h
  have h1 : ‖p.1‖ ≤ blockTransportRadius h / 8 := (norm_fst_le p).trans hp.le
  have h2 : ‖p.2‖ ≤ blockTransportRadius h := (norm_snd_le p).trans (hp.le.trans (by linarith only [ha]))
  have hV : ∀ σ w, Bm y h w → Bm y h (w + unit n σ) → ‖(moveC (oneC (N := N)) p.1 σ w : Mat) - 1‖ ≤ blockTransportRadius h / 4 := fun σ w _ _ => by
    have h3 : ‖p.1 σ w‖ ≤ blockTransportRadius h / 8 := ((norm_le_pi_norm (p.1 σ) w).trans (norm_le_pi_norm p.1 σ)).trans h1
    have h4 := norm_expU_I_smul_sub_one_le_two_mul (B := p.1 σ w) (by linarith only [h3, ha, ha1])
    have h5 : (moveC (oneC (N := N)) p.1 σ w : Mat) = (expU (Complex.I • p.1 σ w) : GLN) := by simp [moveC, oneC]
    rw [h5]
    linarith only [h3, h4]
  obtain ⟨hg, hb⟩ := goodAt_norm_trans_moveC_le hn ha.le ha1 (exp_mul_blockTransportRadius_lt le_rfl) hV h2
  refine ⟨trans_analyticAt (fun p : Form1 N n × Form1 N n => moveC (moveC (oneC (N := N)) p.1) p.2) (fun μ z => ?_) y h x (hg.1 x)
    ((hg.2 x).trans (by norm_num)), hb x⟩
  have e1 : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => ((moveC (oneC (N := N)) p.1 μ z : GLN) : Mat)) p :=
    (moveC_analyticAt (oneC (N := N)) p.1 μ z).comp_of_eq analyticAt_fst rfl
  have e2 : AnalyticAt ℂ (fun p : Form1 N n × Form1 N n => ((moveC (oneC (N := N)) p.2 μ z : GLN) : Mat)) p :=
    (moveC_analyticAt (oneC (N := N)) p.2 μ z).comp_of_eq analyticAt_snd rfl
  refine (e2.fun_mul e1).congr (Filter.Eventually.of_forall fun q => ?_)
  simp [moveC, oneC]

/-- **The first order of one transport near the trivial field.** -/
theorem hasDerivAt_transport_quot {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ blockTransportRadius h / 256) {V : Config N n}
    (hV : ∀ σ w, Bm y h w → Bm y h (w + unit n σ) → ‖(V σ w : Mat) - 1‖ ≤ ε) (B : Form1 N n) (x : Pts h) :
    ∃ D : Mat, HasDerivAt (fun t : ℝ => ((trans (moveC V (t • B)) y h x * (trans V y h x)⁻¹ : GLN) : Mat)) (Complex.I • D) 0 ∧
      ‖D - ((nG h x : ℂ))⁻¹ • ∑ i, bsG (N := N) y h x i B‖ ≤ 25000 / blockTransportRadius h ^ 2 * ε * ‖B‖ ∧
      ‖D‖ ≤ 128 / blockTransportRadius h * ‖B‖ := by
  classical
  obtain ⟨a, ha⟩ : ∃ a, a = blockTransportRadius h := ⟨_, rfl⟩
  have ha0 : 0 < a := ha ▸ blockTransportRadius_pos h
  have ha1 : a ≤ 1 := ha ▸ blockTransportRadius_le h
  rw [← ha] at hε ⊢
  -- the field as an exponential on the block
  obtain ⟨X, hX⟩ : ∃ X : Form1 N n, X = fun σ w => if Bm y h w ∧ Bm y h (w + unit n σ) then (1 / Complex.I : ℂ) • LogM (V σ w : Mat) else 0 := ⟨_, rfl⟩
  have hXn : ‖X‖ ≤ 2 * ε := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun σ => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun w => ?_
    rw [hX]
    dsimp only
    split_ifs with hw
    · have h1 := hV σ w hw.1 hw.2
      rw [norm_smul_logM]
      exact (RegularAverages.norm_LogM_le (h1.trans (by linarith only [hε, ha1]))).trans (by linarith only [h1])
    · rw [norm_zero]; positivity
  have hVX : ∀ σ w, Bm y h w → Bm y h (w + unit n σ) → V σ w = moveC (oneC (N := N)) X σ w := fun σ w h1 h2 => by
    have h3 := hV σ w h1 h2
    have h4 : X σ w = (1 / Complex.I : ℂ) • LogM (V σ w : Mat) := by rw [hX]; exact ite_eq_left ⟨h1, h2⟩
    rw [moveC, h4, expU_I_smul_logM (lt_of_le_of_lt h3 (by linarith only [hε, ha1]))]
    simp [oneC]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Form1 N n × Form1 N n → Mat, Ψ = pairTransport y h x := ⟨_, rfl⟩
  have e1 : ∀ t : ℝ, (trans (moveC V (t • B)) y h x : Mat) = Ψ (X, t • B) := fun t => by
    rw [hΨ, pairTransport]
    refine congrArg _ (trans_local hn (fun σ w h1 h2 => ?_) x)
    simp only [moveC]
    rw [hVX σ w h1 h2]
    simp only [moveC]
  have e2 : (trans V y h x : Mat) = Ψ (X, 0) := by
    have := e1 0
    rwa [zero_smul, moveC_zero] at this
  -- the function of the pair
  have hR : 0 < a / 8 := by positivity
  have han : AnalyticOnNhd ℂ Ψ (ball 0 (a / 8)) := fun p hp => by
    rw [hΨ]; exact (pairTransport_analyticAt_and_norm_le hn (by rw [← ha]; exact mem_ball_zero_iff.1 hp) x).1
  have hbd : ∀ p ∈ ball (0 : Form1 N n × Form1 N n) (a / 8), ‖Ψ p‖ ≤ 4 := fun p hp => by
    rw [hΨ]; exact (pairTransport_analyticAt_and_norm_le hn (by rw [← ha]; exact mem_ball_zero_iff.1 hp) x).2
  have hpn : ‖(X, (0 : Form1 N n))‖ ≤ 2 * ε := by rw [Prod.norm_mk, norm_zero]; exact max_le hXn (by positivity)
  have hp2 : ‖(X, (0 : Form1 N n))‖ ≤ a / 8 / 4 := hpn.trans (by linarith only [hε, ha0])
  have hpb : (X, (0 : Form1 N n)) ∈ ball (0 : Form1 N n × Form1 N n) (a / 8) := mem_ball_zero_iff.2 (hp2.trans_lt (by linarith only [ha0]))
  have hΨ0 : Ψ 0 = 1 := by
    rw [hΨ, pairTransport]
    simp only [Prod.fst_zero, Prod.snd_zero, moveC_zero, trans_oneC, Units.val_one]
  obtain ⟨D₁, hD₁⟩ : ∃ D₁ : Mat, D₁ = fderiv ℂ Ψ (X, 0) (0, B) := ⟨_, rfl⟩
  have hB2 : ‖((0 : Form1 N n), B)‖ ≤ ‖B‖ := by rw [Prod.norm_mk, norm_zero]; exact max_le (norm_nonneg _) le_rfl
  have hD₁n : ‖D₁‖ ≤ 64 / a * ‖B‖ := by
    have h1 := CauchyBanach.norm_fderiv_le hR han.differentiableOn hbd (X := (X, 0)) (hp2.trans (by linarith only [ha0]))
    rw [hD₁]
    refine ((fderiv ℂ Ψ (X, 0)).le_of_opNorm_le_of_le h1 hB2).trans (le_of_eq ?_)
    field_simp
    ring
  have hD₂ : ‖D₁ - fderiv ℂ Ψ 0 (0, B)‖ ≤ 4096 / a ^ 2 * ε * ‖B‖ := by
    have h1 := CauchyBanach.norm_sub_le_of_ball (F := fderiv ℂ Ψ) (R := a / 8 / 2) (M := 2 * 4 / (a / 8)) (by positivity)
      ((han.fderiv.differentiableOn).mono (ball_subset_ball (by linarith only [ha0])))
      (fun p hp => CauchyBanach.norm_fderiv_le hR han.differentiableOn hbd (mem_ball_zero_iff.1 hp).le)
      (A := 0) (A' := (X, 0)) (by rw [norm_zero]; positivity) (hp2.trans (by linarith only [ha0]))
    rw [sub_zero] at h1
    rw [hD₁, ← sub_apply]
    refine ((fderiv ℂ Ψ (X, 0) - fderiv ℂ Ψ 0).le_of_opNorm_le_of_le (h1.trans (mul_le_mul_of_nonneg_left hpn (by positivity))) hB2).trans (le_of_eq ?_)
    field_simp
    ring
  have hD₃ : fderiv ℂ Ψ 0 (0, B) = Complex.I • ((nG h x : ℂ))⁻¹ • ∑ i, bsG (N := N) y h x i B := by
    have h1 : HasFDerivAt (fun B : Form1 N n => Ψ (0, B)) ((fderiv ℂ Ψ 0).comp (ContinuousLinearMap.inr ℂ (Form1 N n) (Form1 N n))) 0 :=
      HasFDerivAt.comp (f := fun B : Form1 N n => ((0 : Form1 N n), B)) (0 : Form1 N n) (han 0 (mem_ball_self hR)).differentiableAt.hasFDerivAt
        (ContinuousLinearMap.inr ℂ (Form1 N n) (Form1 N n)).hasFDerivAt
    have h2 : (fun B : Form1 N n => Ψ (0, B)) = fun B => ((trans (moveC (oneC (N := N)) B) y h x : GLN) : Mat) := by
      funext B; rw [hΨ, pairTransport]; simp only [AverageHolo.moveC_zero]
    rw [h2] at h1
    have h3 := congrArg (fun T : Form1 N n →L[ℂ] Mat => T B) (h1.unique (hasFDerivAt_trans_one (N := N) y h x))
    simpa using h3
  -- the transport of the field itself
  obtain ⟨T, hT⟩ : ∃ T : GLN, T = trans V y h x := ⟨_, rfl⟩
  have hT1 : ‖(T : Mat) - 1‖ ≤ 128 / a * ε := by
    have h1 := CauchyBanach.norm_sub_le_of_ball hR han.differentiableOn hbd (A := 0) (A' := (X, 0)) (by rw [norm_zero]; positivity)
      (hp2.trans (by linarith only [ha0]))
    rw [hΨ0, ← e2, ← hT, sub_zero] at h1
    refine (h1.trans (mul_le_mul_of_nonneg_left hpn (by positivity))).trans (le_of_eq ?_)
    field_simp
    ring
  have hT2 : 128 / a * ε ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha0]
    linarith only [hε]
  obtain ⟨-, hT3, hT4⟩ := CoreLean.CubeGaugeArith.norm_inv_sub_one_le (T : Mat) (hT1.trans hT2)
  rw [Ring.inverse_unit] at hT3 hT4
  refine ⟨((1 / Complex.I : ℂ) • D₁) * ((T⁻¹ : GLN) : Mat), ?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun t : ℝ => Ψ (X, t • B)) D₁ 0 := by
      have h2 : HasDerivAt (fun t : ℝ => (X, t • B)) ((0 : Form1 N n), B) 0 :=
        (hasDerivAt_const (0 : ℝ) X).prodMk (by simpa using (hasDerivAt_id (0 : ℝ)).smul_const B)
      have h3 := ((han _ hpb).differentiableAt.hasFDerivAt.restrictScalars ℝ)
      rw [hD₁]
      exact HasFDerivAt.comp_hasDerivAt (l := Ψ) (f := fun t : ℝ => (X, t • B)) (0 : ℝ) (by rw [zero_smul]; exact h3) h2
    have h4 := h1.mul_const ((T⁻¹ : GLN) : Mat)
    refine (h4.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    · rw [smul_mul_assoc, smul_smul, mul_one_div_cancel Complex.I_ne_zero, one_smul]
    · dsimp only
      rw [Units.val_mul, e1, hT]
  · obtain ⟨M, hM⟩ : ∃ M : Mat, M = ((nG h x : ℂ))⁻¹ • ∑ i, bsG (N := N) y h x i B := ⟨_, rfl⟩
    rw [← hM] at hD₃ ⊢
    have h1 : ((1 / Complex.I : ℂ) • D₁) * ((T⁻¹ : GLN) : Mat) - M =
        (1 / Complex.I : ℂ) • (D₁ * (((T⁻¹ : GLN) : Mat) - 1)) + (1 / Complex.I : ℂ) • (D₁ - fderiv ℂ Ψ 0 (0, B)) := by
      rw [hD₃, smul_sub, smul_smul, one_div_mul_cancel Complex.I_ne_zero, one_smul, mul_sub, mul_one, smul_sub, smul_mul_assoc]
      abel
    have hI : ‖(1 / Complex.I : ℂ)‖ = 1 := by simp
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, hI, one_mul, one_mul]
    have h2 : ‖D₁ * (((T⁻¹ : GLN) : Mat) - 1)‖ ≤ 64 / a * ‖B‖ * (2 * (128 / a * ε)) :=
      (norm_mul_le _ _).trans (mul_le_mul hD₁n (hT4.trans (mul_le_mul_of_nonneg_left hT1 zero_le_two)) (norm_nonneg _) (by positivity))
    have h3 : 0 ≤ ‖B‖ * ε / a ^ 2 := by positivity
    have h4 : 64 / a * ‖B‖ * (2 * (128 / a * ε)) = 16384 * (‖B‖ * ε / a ^ 2) := by field_simp; ring
    have h5 : 4096 / a ^ 2 * ε * ‖B‖ = 4096 * (‖B‖ * ε / a ^ 2) := by ring
    have h6 : 25000 / a ^ 2 * ε * ‖B‖ = 25000 * (‖B‖ * ε / a ^ 2) := by ring
    linarith only [h2, h3, h4, h5, h6, hD₂]
  · refine (norm_mul_le _ _).trans ?_
    rw [norm_smul]
    have hI : ‖(1 / Complex.I : ℂ)‖ = 1 := by simp
    rw [hI, one_mul]
    refine (mul_le_mul hD₁n hT3 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    ring

/-- **The first order of the exponent of the site factor near the trivial field** (Core, `eq:block-mean-factor` and the step (4) of the proof of `lem:box-shells-action`): the
mean over a block of the logarithms of `(e^{itB}V)(y, x)V(y, x)^{-1}`. -/
theorem hasDerivAt_siteMean {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ blockTransportRadius h / 256) {V : Config N n}
    (hV : ∀ σ w, Bm y h w → Bm y h (w + unit n σ) → ‖(V σ w : Mat) - 1‖ ≤ ε) (B : Form1 N n) :
    ∃ D : Mat, HasDerivAt (fun t : ℝ => sExp V (t • B) y h) (Complex.I • D) 0 ∧
      ‖D - siteL (N := N) y h B‖ ≤ 25000 / blockTransportRadius h ^ 2 * ε * ‖B‖ ∧ ‖D‖ ≤ 128 / blockTransportRadius h * ‖B‖ := by
  classical
  choose D hD hDs hDn using hasDerivAt_transport_quot hn h0 hε hV B
  have hc : ∀ (F : Pts h → Mat) (C : ℝ), (∀ x, ‖F x‖ ≤ C) → ‖(((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • ∑ x, F x‖ ≤ C := fun F C hF => by
    have hk : (0 : ℝ) < ((2 * h + 1 : ℕ) : ℝ) ^ 4 := by positivity
    rw [norm_smul, norm_inv, norm_pow, Complex.norm_natCast, inv_mul_le_iff₀ hk]
    refine (norm_sum_le_of_le _ fun x _ => hF x).trans (le_of_eq ?_)
    rw [sum_const, card_univ, BlockPaths.card_pts, nsmul_eq_mul]
    push_cast
    ring
  refine ⟨(((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • ∑ x, D x, ?_, ?_, hc D _ hDn⟩
  · have h1 : ∀ x : Pts h, HasDerivAt (fun t : ℝ => LogM ((trans (moveC V (t • B)) y h x * (trans V y h x)⁻¹ : GLN) : Mat)) (Complex.I • D x) 0 := fun x => by
      have h2 : ((trans (moveC V ((0 : ℝ) • B)) y h x * (trans V y h x)⁻¹ : GLN) : Mat) = 1 := by
        rw [zero_smul, moveC_zero, mul_inv_cancel, Units.val_one]
      have h3 : HasFDerivAt (LogM : Mat → Mat) (1 : Mat →L[ℂ] Mat) 1 := hasFDerivAt_LogM_one
      exact HasFDerivAt.comp_hasDerivAt (l := (LogM : Mat → Mat)) (l' := (1 : Mat →L[ℂ] Mat).restrictScalars ℝ) (0 : ℝ)
        (by rw [h2]; exact h3.restrictScalars ℝ) (hD x)
    have h4 := (HasDerivAt.fun_sum fun x (_ : x ∈ (univ : Finset (Pts h))) => h1 x).const_smul (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹
    refine h4.congr_deriv ?_
    rw [← smul_sum, smul_comm]
  · have h1 : siteL (N := N) y h B = (((2 * h + 1 : ℕ) : ℂ) ^ 4)⁻¹ • ∑ x, ((nG h x : ℂ))⁻¹ • ∑ i, bsG (N := N) y h x i B := by
      simp [siteL]
    rw [h1, ← smul_sub, ← sum_sub_distrib]
    exact hc _ _ fun x => hDs x

end

end CoreLean.WilsonLoop
