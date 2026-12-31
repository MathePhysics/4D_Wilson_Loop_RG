module

public import CoreLean.WilsonLoop.Core.OperationCouplings

/-!
# Powers of the depth against the couplings

Core, the text after `lem:label-data-complex`: the depth `N` of an operation is at most a multiple of `log log ĝ_n^{-2}`, so that `K^{N+1}` is at most a power of `log ĝ_n^{-2}`, which the thresholds and the radii of the order `n` compensate.

* `forSmall_pow_depth_mul_le`: `A K^{N+1} ĝ_n (log ĝ_n^{-2})^p ≤ τ`.
* `forSmall_operationDepthPower`: `K^N A (ε_n + ρ_{0,n}) ≤ τ` for an operation.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- **A power of the depth against the coupling** (Core, the text after `lem:label-data-complex`): for small couplings `A K^{N+1} ĝ_n (log ĝ_n^{-2})^p ≤ τ`, and `1 ≤ log ĝ_n^{-2}`. -/
theorem forSmall_pow_depth_mul_le (D : ThresholdData) {L : ℕ} (hL : 1 < L) {K : ℝ} (hK : 1 ≤ K) (p : ℝ) {A τ : ℝ} (hA : 0 < A) (hτ : 0 < τ) :
    ForSmall D fun s C ↦ C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d → 1 ≤ logInv (s.ĝ n) ∧ A * K ^ (d + 1) * s.ĝ n * logInv (s.ĝ n) ^ p ≤ τ := by
  let a : AdmissibleConstants := { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants
  obtain ⟨u, -, hu⟩ := a.exists_eventually_pow_depth_succ_le hL hK
  refine forSmall_of_eventually D ?_
  filter_upwards [hu, a.eventually_forall_log_ref ((eventually_ge_atTop (1 : ℝ)).and (eventually_radius_le (u * 2 + p) (div_pos hτ hA)))] with γ hpow hall S ĝ hs hg hSL n hn N₀ d hd
  obtain ⟨hx, hsmall⟩ := hall hs hg n hn
  have h' : (S.stepNumbers ĝ).IsDepth D S.toCubeSystem n (S.depthStart n) (S.depth a ĝ n) :=
    ParameterSystem.isDepth_stepNumbers (a := a) (N₀ := N₀) hd.1.1 (one_pos.trans_le hx)
  obtain ⟨h₀, j, hj, he⟩ := hd
  obtain ⟨h₁, k, hk, heq⟩ := h'
  have hdN : d = S.depth a ĝ n := by rw [he, heq, h₀.unique h₁, hj.unique hk]
  obtain ⟨x, hxe⟩ : ∃ x : ℝ, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  have hpow' : K ^ (d + 1) ≤ (x ^ u) ^ 2 := by
    rw [hdN, hxe]
    exact hpow hs hg hSL n hn
  rw [← hxe] at hx hsmall
  have hx₀ : 0 < x := one_pos.trans_le hx
  have hg₀ : 0 < ĝ n := hs.ref_pos hn
  rw [ParameterSystem.stepNumbers_ĝ, logInv_eq_log_zpow, ← hxe]
  refine ⟨hx, ?_⟩
  have hexp : ĝ n = Real.exp (-(1 / 2) * x) := by
    rw [hxe]
    simpa only [logInv_eq_log_zpow] using eq_exp_logInv hg₀
  have hxp : 0 ≤ x ^ p := Real.rpow_nonneg hx₀.le p
  calc A * K ^ (d + 1) * ĝ n * x ^ p ≤ A * (x ^ u) ^ 2 * ĝ n * x ^ p :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow' hA.le) hg₀.le) hxp
    _ = A * (Real.exp (-(1 / 2) * x) * x ^ (u * 2 + p)) := by
      rw [← hexp, Real.rpow_add hx₀, Real.rpow_mul hx₀.le, Real.rpow_two]
      ring
    _ ≤ τ := (le_div_iff₀' hA).1 hsmall

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **A power of the depth against the threshold and the radius of the order `n`** (Core, `lem:label-data-complex`, the hypothesis `b_0 ≤ c_⋄`): for an operation with a treated component, `Kc^N A (ε_n + ρ_{0,n}) ≤ τ` for small couplings. -/
theorem forSmall_operationDepthPower (B : OperationBase G) {Kc A τ : OperationConstants G B → ℝ} (hKc : ∀ K, 1 ≤ Kc K) (hA : ∀ K, 0 < A K) (hτ : ∀ K, 0 < τ K) : ForSmallOperations B fun {K _ _ _ _ a _ n} S ↦
    S.ξ.treated.Nonempty → Kc K ^ (S.op n).depth * (A K * (a.ε n + S.Φ.ρ.ρ₀ n)) ≤ τ K := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ _ ↦ ?_⟩⟩
  have hL : 1 < B.L := (by norm_num : 1 < 28).trans_le B.hL
  have hA₀ := T.A₀_pos
  have hC₀ := T.Cα₀_pos
  have hAK := hA K
  have hKK := hKc K
  refine (forSmall_pow_depth_mul_le T (L := B.L) hL hKK T.q₀ (A := A K * (T.A₀ + T.Cα₀)) (mul_pos hAK (add_pos hA₀ hC₀)) (hτ K)).imp fun γ₀ ⟨g₁, g₂, H⟩ ↦ ⟨g₁, g₂, fun γ hγ hγ' {a C} h₀ n S _ _ _ hne ↦ ?_⟩
  obtain ⟨X, hX⟩ := hne
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hact := (S.A.h𝒳 X hX).isActive
  have hlog : 0 < logInv (a.ĝ n) := by
    have hg₁ : a.ĝ n < 1 := ((h₀.ĝ_le n hn).trans hγ').trans_lt g₂
    have h : Real.log (a.ĝ n) < 0 := Real.log_neg (h₀.ĝ_pos n hn) hg₁
    rw [logInv_eq]
    linarith only [h]
  obtain ⟨N₀, d, hd⟩ : ∃ N₀ d, a.IsDepth T C n N₀ d := hact.isDepthStart.exists_isDepth (s := a) (by rw [S.hCL]; exact hL) hlog T
  have hdep : (S.op n).depth = d := S.hop.depth n hn N₀ d (S.hs.symm ▸ hd)
  obtain ⟨hx, hsm⟩ := H γ hγ hγ' h₀ S.hCL n hn N₀ d hd
  obtain ⟨x, hxe⟩ : ∃ x : ℝ, x = logInv (a.ĝ n) := ⟨_, rfl⟩
  rw [← hxe] at hx hsm
  have hg₀ : 0 < a.ĝ n := h₀.ĝ_pos n hn
  have hε : a.ε n ≤ T.A₀ * a.ĝ n * x ^ T.q₀ := by
    rw [h₀.ε_eq n hn, ← hxe]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx (by linarith only [h₂])) (mul_pos hA₀ hg₀).le
  have hρ : S.Φ.ρ.ρ₀ n ≤ T.Cα₀ * a.ĝ n * x ^ T.q₀ := by
    have h : S.Φ.ρ.ρ₀ n = a.α₀ (min n C.k) / f := by rw [S.hρ]; rfl
    have hα : a.α₀ n = T.Cα₀ * a.ĝ n * x ^ T.q₀ := by rw [h₀.α₀_eq n hn, ← hxe]
    rw [h, min_eq_left hn, hα]
    exact div_le_self (mul_nonneg (mul_pos hC₀ hg₀).le (Real.rpow_nonneg (one_pos.trans_le hx).le _)) hf
  have hKd : 0 ≤ Kc K ^ d := pow_nonneg (one_pos.trans_le hKK).le d
  have hsum : a.ε n + S.Φ.ρ.ρ₀ n ≤ (T.A₀ + T.Cα₀) * a.ĝ n * x ^ T.q₀ := by linarith only [hε, hρ]
  have hbase : 0 ≤ A K * ((T.A₀ + T.Cα₀) * a.ĝ n * x ^ T.q₀) :=
    mul_nonneg hAK.le (mul_nonneg (mul_pos (add_pos hA₀ hC₀) hg₀).le (Real.rpow_nonneg (one_pos.trans_le hx).le _))
  rw [hdep]
  calc Kc K ^ d * (A K * (a.ε n + S.Φ.ρ.ρ₀ n)) ≤ Kc K ^ d * (A K * ((T.A₀ + T.Cα₀) * a.ĝ n * x ^ T.q₀)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hAK.le) hKd
    _ ≤ Kc K ^ (d + 1) * (A K * ((T.A₀ + T.Cα₀) * a.ĝ n * x ^ T.q₀)) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hKK (Nat.le_succ d)) hbase
    _ = A K * (T.A₀ + T.Cα₀) * Kc K ^ (d + 1) * a.ĝ n * x ^ T.q₀ := by ring
    _ ≤ τ K := hsm

end CoreLean.WilsonLoop

end
