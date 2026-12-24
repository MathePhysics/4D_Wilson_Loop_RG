module

public import CoreLean.NC4b

@[expose] public section

/-! # `lem:near-cancellation`, Step 4 (part 3): the expansion of `N`

Proof of `lem:near-cancellation`, Step 4: "Let `g_c(σ, τ) ≔ 𝗋(σL_n, Y₀ + τΔ(c), σL_n + Y₀)` [...] so that
`N(c) = g_c(1, 0) + ∂_τg_c(1, 0) + ∫₀¹(1 − τ)∂²_τg_c(1, τ) dτ`. [...] `φ(σ) ≔ g_c(σ, 0)` [...] its Taylor coefficients
`φ_k` [...] satisfy `‖φ_k‖ ≤ C‖Y₀‖(32‖L_n‖)^k`; so `g_c(1, 0) = φ₁ + φ₂ + O(‖Y₀‖‖L_n‖³)`. In the same way
`ψ(σ) ≔ D_Y𝗋(σL_n, Y₀, σL_n + Y₀)[ℓ(c)]` has the Taylor coefficients `ψ₀` [...] `ψ₁` [...] and a remainder of at most
`C‖ℓ(c)‖‖L_n‖²`. Finally `‖D_Y𝗋[Δ − ℓ]‖ ≤ C(1 + |n|₁)hα|n|₁²h^{2+β}α` and `‖∂²_τg_c‖ ≤ C‖Δ(c)‖²`."

With `Φ(L, w) = 𝗋(L, Y₀ + w, L + Y₀)`, `R(L) ≔ Φ(L, 0)` (the core's `φ`) and `G(L, v) ≔ D_wΦ(L, 0)[v]` (the core's
`D_Y𝗋`, `Gd`, linear in `v`), for `‖Y₀‖ ≤ 1/1024`, `‖L‖ ≤ 1/128`, `‖Δ‖ ≤ 1/2048` and every `ℓ`:
`Φ(L, Δ) = DR(0)[L] + ½D²R(0)[L, L] + G(0, ℓ) + D_LG(0, ℓ)[L] + ρ` with
`‖ρ‖ ≤ 2^19‖Δ‖² + 48‖Y₀‖(64‖L‖)³ + 52‖ℓ‖(64‖L‖)² + 1536(‖L‖ + ‖Y₀‖)‖Δ − ℓ‖` (`phi_expansion`): Taylor's formula with the
Cauchy remainder (`taylor_remainder`) in `w` to the order two (`Φ` bounded by `¼`, `Phi_crude`), in `L` for `R` to the
order three (`R(0) = 0`, `‖R‖ ≤ 24‖Y₀‖` for `‖L‖ ≤ 1/64`, `Phi_zero_bound`), and in `L` for `G(·, ℓ)` to the order two
(`‖G(L, v)‖ ≤ 1536(‖L‖ + ‖Y₀‖)‖v‖`, `Gd_bound`, from the Lipschitz bound `Phi_lip`); `G(L, Δ) = G(L, ℓ) + G(L, Δ − ℓ)`.
`G(·, v)` is holomorphic (`Gd_analyticOnNhd`: it is `DΦ(L, 0)[(0, v)]`, `AnalyticAt.fderiv`).
* `Rf`, `Gd`, `Phi_w_analytic`, `Rf_analytic`, `Gd_eq`, `Gd_analyticOnNhd`, `Gd_bound`, `phi_expansion`. -/

open Metric Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `R(L) = Φ(L, 0) = 𝗋(L, Y₀, L + Y₀)`. -/
def Rf (Y₀ : Mat) (L : Mat) : Mat := Phi Y₀ L 0

/-- `G(L, v) = D_wΦ(L, 0)[v]`. -/
def Gd (Y₀ L v : Mat) : Mat := fderiv ℂ (fun w => Phi Y₀ L w) 0 v

theorem Phi_w_analytic {Y₀ L : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) (hL : ‖L‖ < 1 / 32) :
    AnalyticOnNhd ℂ (fun w => Phi Y₀ L w) (ball 0 (1 / 32)) := fun w hw => by
  rw [Metric.mem_ball, dist_zero_right] at hw
  exact AnalyticAt.comp (g := fun p : Mat × Mat => Phi Y₀ p.1 p.2) (f := fun w : Mat => ((L, w) : Mat × Mat))
    (Phi_analyticAt hY hL hw) (analyticAt_const.prod analyticAt_id)

theorem Rf_analytic {Y₀ : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) : AnalyticOnNhd ℂ (Rf Y₀) (ball 0 (1 / 32)) := fun L hL => by
  rw [Metric.mem_ball, dist_zero_right] at hL
  exact AnalyticAt.comp (g := fun p : Mat × Mat => Phi Y₀ p.1 p.2) (f := fun L : Mat => ((L, 0) : Mat × Mat))
    (Phi_analyticAt hY hL (by simp)) (analyticAt_id.prod analyticAt_const)

/-- `G(L, v) = DΦ(L, 0)[(0, v)]`. -/
theorem Gd_eq {Y₀ L : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) (hL : ‖L‖ < 1 / 32) (v : Mat) :
    Gd Y₀ L v = fderiv ℂ (fun p : Mat × Mat => Phi Y₀ p.1 p.2) (L, 0) (0, v) := by
  have hΦ := (Phi_analyticAt hY hL (by simp : ‖(0 : Mat)‖ < 1 / 32)).differentiableAt.hasFDerivAt
  have hin : HasFDerivAt (fun w : Mat => ((L, w) : Mat × Mat))
      ((0 : Mat →L[ℂ] Mat).prod (ContinuousLinearMap.id ℂ Mat)) 0 :=
    (hasFDerivAt_const L 0).prodMk (hasFDerivAt_id 0)
  have hc : HasFDerivAt (fun w => Phi Y₀ L w)
      ((fderiv ℂ (fun p : Mat × Mat => Phi Y₀ p.1 p.2) (L, 0)).comp
        ((0 : Mat →L[ℂ] Mat).prod (ContinuousLinearMap.id ℂ Mat))) 0 := hΦ.comp (0 : Mat) hin
  unfold Gd
  rw [hc.fderiv]
  simp

/-- **`G(·, v)` is holomorphic**. -/
theorem Gd_analyticOnNhd {Y₀ : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) (v : Mat) :
    AnalyticOnNhd ℂ (fun L => Gd Y₀ L v) (ball 0 (1 / 32)) := fun L hL => by
  rw [Metric.mem_ball, dist_zero_right] at hL
  have hA := (Phi_analyticAt hY hL (by simp : ‖(0 : Mat)‖ < 1 / 32)).fderiv
  have h1 : AnalyticAt ℂ (fun L' : Mat => fderiv ℂ (fun p : Mat × Mat => Phi Y₀ p.1 p.2) (L', 0)) L :=
    AnalyticAt.comp (g := fderiv ℂ (fun p : Mat × Mat => Phi Y₀ p.1 p.2)) (f := fun L' : Mat => ((L', 0) : Mat × Mat))
      hA (analyticAt_id.prod analyticAt_const)
  have h2' := AnalyticAt.comp (f := fun L' : Mat => fderiv ℂ (fun p : Mat × Mat => Phi Y₀ p.1 p.2) (L', 0)) (x := L)
    ((ContinuousLinearMap.apply ℂ Mat ((0 : Mat), v)).analyticAt
      (fderiv ℂ (fun p : Mat × Mat => Phi Y₀ p.1 p.2) (L, 0))) h1
  have h2 : AnalyticAt ℂ (fun L' : Mat => fderiv ℂ (fun p : Mat × Mat => Phi Y₀ p.1 p.2) (L', 0) (0, v)) L := h2'
  have hev : (fun L' : Mat => fderiv ℂ (fun p : Mat × Mat => Phi Y₀ p.1 p.2) (L', 0) (0, v)) =ᶠ[𝓝 L]
      fun L' => Gd Y₀ L' v := by
    have hopen : IsOpen (ball (0 : Mat) (1 / 32)) := isOpen_ball
    filter_upwards [hopen.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right])] with L' hL'
    rw [Metric.mem_ball, dist_zero_right] at hL'
    exact (Gd_eq hY hL' v).symm
  exact h2.congr hev

/-- **`‖G(L, v)‖ ≤ 1536(‖L‖ + ‖Y₀‖)‖v‖`**. -/
theorem Gd_bound {Y₀ L : Mat} (hY : ‖Y₀‖ ≤ 1 / 1024) (hL : ‖L‖ ≤ 1 / 64) (v : Mat) :
    ‖Gd Y₀ L v‖ ≤ 1536 * (‖L‖ + ‖Y₀‖) * ‖v‖ := by
  have hA := Phi_w_analytic hY (lt_of_le_of_lt hL (by norm_num))
  have hd := (hA 0 (by simp)).differentiableAt.hasFDerivAt
  have hC : 0 ≤ 1536 * (‖L‖ + ‖Y₀‖) := by positivity
  have hlip : ∀ᶠ w in 𝓝 (0 : Mat), ‖Phi Y₀ L w - Phi Y₀ L 0‖ ≤ 1536 * (‖L‖ + ‖Y₀‖) * ‖w - 0‖ := by
    filter_upwards [(isOpen_ball (x := (0 : Mat)) (ε := 1 / 1024)).mem_nhds (by simp)] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact Phi_lip hY hL (by simp) hw.le
  have hn := hd.le_of_lip' hC hlip
  exact ((fderiv ℂ (fun w => Phi Y₀ L w) 0).le_opNorm v).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))

/-- **The expansion of `Φ`** (see the module documentation). -/
theorem phi_expansion {Y₀ L Δ : Mat} (ℓ : Mat) (hY : ‖Y₀‖ ≤ 1 / 1024) (hL : ‖L‖ ≤ 1 / 128) (hΔ : ‖Δ‖ ≤ 1 / 2048) :
    ‖Phi Y₀ L Δ - (fderiv ℂ (Rf Y₀) 0 L + (2 : ℂ)⁻¹ • iteratedFDeriv ℂ 2 (Rf Y₀) 0 ![L, L] + Gd Y₀ 0 ℓ +
        fderiv ℂ (fun L' => Gd Y₀ L' ℓ) 0 L)‖ ≤
      2 ^ 19 * ‖Δ‖ ^ 2 + 48 * ‖Y₀‖ * (64 * ‖L‖) ^ 3 + 52 * ‖ℓ‖ * (64 * ‖L‖) ^ 2 +
        1536 * (‖L‖ + ‖Y₀‖) * ‖Δ - ℓ‖ := by
  have hL64 : ‖L‖ ≤ 1 / 64 := hL.trans (by norm_num)
  -- the expansion in `w` to the order two
  have hTa := taylor_remainder (f := fun w => Phi Y₀ L w) (ρ := 1 / 1024) (ρ₂ := 1 / 32) (M := 1 / 4) (by norm_num)
    (by norm_num) (Phi_w_analytic hY (lt_of_le_of_lt hL (by norm_num)))
    (fun w hw => Phi_crude hY hL64 hw) 2 (x := Δ) (by linarith only [hΔ])
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply] at hTa
  -- the expansion of `R` in `L` to the order three
  have hR0 : Rf Y₀ 0 = 0 := by
    have := Phi_zero_bound hY (L := 0) (by simp)
    rw [norm_zero, mul_zero, zero_mul] at this
    exact norm_le_zero_iff.1 this
  have hTd := taylor_remainder (f := Rf Y₀) (ρ := 1 / 64) (ρ₂ := 1 / 32) (M := 24 * ‖Y₀‖) (by norm_num) (by norm_num)
    (Rf_analytic hY) (fun L' hL' => by
      have := Phi_zero_bound hY hL'
      have hm : 1536 * ‖L'‖ * ‖Y₀‖ ≤ 1536 * (1 / 64) * ‖Y₀‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL' (by norm_num)) (norm_nonneg _)
      unfold Rf; linarith only [this, hm]) 3 (x := L) (by linarith only [hL])
  have hLL : (fun _ : Fin 2 => L) = ![L, L] := by funext i; fin_cases i <;> rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat, inv_one, one_smul, iteratedFDeriv_zero_apply,
    iteratedFDeriv_one_apply, hR0, hLL] at hTd
  -- the expansion of `G(·, ℓ)` in `L` to the order two
  have hTf := taylor_remainder (f := fun L' => Gd Y₀ L' ℓ) (ρ := 1 / 64) (ρ₂ := 1 / 32) (M := 26 * ‖ℓ‖)
    (by norm_num) (by norm_num) (Gd_analyticOnNhd hY ℓ) (fun L' hL' => by
      have := Gd_bound hY hL' ℓ
      have hm : 1536 * (‖L'‖ + ‖Y₀‖) * ‖ℓ‖ ≤ 26 * ‖ℓ‖ := by
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        linarith only [hL', hY]
      exact this.trans hm) 2 (x := L) (by linarith only [hL])
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul, iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply] at hTf
  -- `G(L, Δ) = G(L, ℓ) + G(L, Δ − ℓ)`
  have hlin : Gd Y₀ L Δ = Gd Y₀ L ℓ + Gd Y₀ L (Δ - ℓ) := by
    unfold Gd; rw [← map_add, add_sub_cancel]
  have hGb := Gd_bound hY hL64 (Δ - ℓ)
  -- the assembly
  obtain ⟨a, ha⟩ : ∃ a, a = Phi Y₀ L Δ - (Phi Y₀ L 0 + Gd Y₀ L Δ) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Rf Y₀ L - (fderiv ℂ (Rf Y₀) 0 L + (2 : ℂ)⁻¹ • iteratedFDeriv ℂ 2 (Rf Y₀) 0 ![L, L]) :=
    ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, f = Gd Y₀ L ℓ - (Gd Y₀ 0 ℓ + fderiv ℂ (fun L' => Gd Y₀ L' ℓ) 0 L) := ⟨_, rfl⟩
  have e : Phi Y₀ L Δ - (fderiv ℂ (Rf Y₀) 0 L + (2 : ℂ)⁻¹ • iteratedFDeriv ℂ 2 (Rf Y₀) 0 ![L, L] + Gd Y₀ 0 ℓ +
      fderiv ℂ (fun L' => Gd Y₀ L' ℓ) 0 L) = a + d + f + Gd Y₀ L (Δ - ℓ) := by
    rw [ha, hd, hf, hlin]
    simp only [Rf]
    abel
  rw [e]
  have t1 := norm_add_le (a + d + f) (Gd Y₀ L (Δ - ℓ))
  have t2 := norm_add_le (a + d) f
  have t3 := norm_add_le a d
  have hTa' : ‖a‖ ≤ 2 ^ 19 * ‖Δ‖ ^ 2 := by
    rw [ha]
    refine hTa.trans_eq ?_
    ring
  have hTd' : ‖d‖ ≤ 48 * ‖Y₀‖ * (64 * ‖L‖) ^ 3 := by
    rw [hd]
    refine hTd.trans_eq ?_
    ring
  have hTf' : ‖f‖ ≤ 52 * ‖ℓ‖ * (64 * ‖L‖) ^ 2 := by
    rw [hf]
    refine hTf.trans_eq ?_
    ring
  linarith only [t1, t2, t3, hTa', hTd', hTf', hGb]

end RetainedNear
end CoreLean

end
