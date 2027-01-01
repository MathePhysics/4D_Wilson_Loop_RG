module

public import CoreLean.WilsonLoop.Core.DepthPower
public import CoreLean.WilsonLoop.Core.OperationTestsSmall

/-!
# The sizes of the data of a component at small couplings

Core, `lem:operation-tests`, `lem:label-data-real`, `def:admissible`: for small couplings the size of the fields of a component is small, and the bound of the coordinates of the stages, times the depth of the operation, is small against `ε_j`, since `p₁ < p₀` and the depth is smaller than every power of the logarithm.

* `forSmall_labelDataSize`: the size of the fields of a component without the plaquettes.
* `forSmall_depth_mul_threshold`: **`A(N + 1)δ'_j ≤ τε_j` for `j ≤ n`**.
-/

@[expose] public section

open Filter Set
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- The depth of the operation at the numbers of a system is that of the system (Core, the remark after `def:admissible`). -/
private theorem depth_eq_of_isDepth {D : ThresholdData} {a : AdmissibleConstants} (ha : a = { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants) {S : ParameterSystem} {ĝ : ℕ → ℝ} {n N₀ d : ℕ} (hx : 0 < Real.log (ĝ n ^ (-2 : ℤ))) (hd : (S.stepNumbers ĝ).IsDepth D S.toCubeSystem n N₀ d) :
    d = S.depth a ĝ n := by
  subst ha
  have h' : (S.stepNumbers ĝ).IsDepth D S.toCubeSystem n (S.depthStart n) (S.depth { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants ĝ n) :=
    ParameterSystem.isDepth_stepNumbers (a := { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants) (N₀ := N₀) hd.1.1 hx
  obtain ⟨h₀, j, hj, he⟩ := hd
  obtain ⟨h₁, k, hk, heq⟩ := h'
  rw [he, heq, h₀.unique h₁, hj.unique hk]

/-- **The size of the fields of a component is small at small couplings** (Core, the proof of `lem:operation-tests`, with `lem:label-data-real`), for the admissible numbers: for the block size `M`, the constant `a_⋆`, a rate `δ > 0`, and a bound `c > 0`, the thresholds `δ'_j`, `j ≤ n`, and the size `labelDataSize` without the term of the plaquettes are at most `c`. -/
theorem forSmall_labelDataSize (T : ThresholdData) {L : ℕ} (hL : 1 < L) (M : ℕ) {δ c : ℝ} (hδ : 0 < δ) (hc : 0 < c) (aStar : ℝ) :
    ForSmall T fun s C ↦ C.L = L → C.M = M → ∀ P : ROperationParams, P.aStar = aStar → ∀ n ≤ C.k, P.oldOrder n < n → ∀ N₀ d, s.IsDepth T C n N₀ d → P.depth = d → (∀ i ≤ n, P.δ' i = s.δ' T i) →
      (∀ j ≤ n, P.δ' j ≤ c) ∧ Label.labelDataSize C P n δ 0 ≤ c := by
  obtain ⟨a, ha⟩ : ∃ a : AdmissibleConstants, a = { T with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants := ⟨_, rfl⟩
  obtain ⟨γ₀, hγ₀, H⟩ := a.exists_labelDataSize_le hL M hδ hc aStar 0
  refine forSmall_of_eventually T ?_
  rw [← ha]
  filter_upwards [Ioc_mem_nhdsGT hγ₀, a.eventually_forall_log_ref (eventually_gt_atTop (0 : ℝ))] with γ hγ hlog S ĝ hs hg hSL hSM P hPa n hn hold N₀ d hd hPd hδ'
  have h := H hs hSL hSM (hg.trans hγ.2) P hPa n hn hold (hPd.trans (depth_eq_of_isDepth ha (hlog hs hg n hn) hd)) fun i hi ↦ by
    rw [hδ' i hi, ha, StepNumbers.δ', logInv_eq_log_zpow]
    rfl
  rwa [zero_mul] at h

/-- **The bound of the coordinates times the depth is small against `ε_j`** (Core, `def:admissible`, `lem:cascade-factor`(ii)): for `A > 0` and `τ > 0` the thresholds satisfy `A(N(n) + 1)δ'_j ≤ τε_j` for `j ≤ n` at small couplings, since `δ'_j/ε_j` is a multiple of the power `p₁ - p₀ < 0` of the logarithm. -/
theorem forSmall_depth_mul_threshold (T : ThresholdData) {L : ℕ} (hL : 1 < L) {A τ : ℝ} (hA : 0 < A) (hτ : 0 < τ) :
    ForSmall T fun s C ↦ C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth T C n N₀ d → ∀ j ≤ n, 0 < s.δ' T j ∧ A * ((d : ℝ) + 1) * s.δ' T j ≤ τ * s.ε j := by
  obtain ⟨a, ha⟩ : ∃ a : AdmissibleConstants, a = { T with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants := ⟨_, rfl⟩
  have hA₀ : 0 < T.A₀ := T.A₀_pos
  have hA₁ : 0 < T.A₁ := T.A₁_pos
  have hp : 0 < T.p₀ - T.p₁ := by linarith only [T.p₁_lt]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * A * T.A₁ / (τ * T.A₀) := ⟨_, rfl⟩
  have hc₀ : 0 < c := by rw [hc]; positivity
  refine forSmall_of_eventually T ?_
  rw [← ha]
  filter_upwards [a.eventually_mul_depth_le_rpow hL c hp, a.eventually_forall_log_ref ((eventually_gt_atTop (0 : ℝ)).and ((tendsto_rpow_atTop hp).eventually_ge_atTop c))] with γ hdep hlog S ĝ hs hg hSL n hn N₀ d hd j hj
  obtain ⟨hx₀, hxc⟩ := hlog hs hg n hn
  have hjk : j ≤ S.k := hj.trans hn
  obtain ⟨hy₀, -⟩ := hlog hs hg j hjk
  have hdn := hdep hs hg hSL n hn
  rw [← depth_eq_of_isDepth ha hx₀ hd] at hdn
  have hxy : Real.log (ĝ n ^ (-2 : ℤ)) ≤ Real.log (ĝ j ^ (-2 : ℤ)) := hs.log_ref_anti hj hn
  have hg₀ : 0 < ĝ j := hs.ref_pos hjk
  have hε : (S.stepNumbers ĝ).ε j = T.A₀ * ĝ j * Real.log (ĝ j ^ (-2 : ℤ)) ^ T.p₀ := by
    have h := hs.ε_eq j hjk
    rw [ha] at h
    exact h
  have hδ : (S.stepNumbers ĝ).δ' T j = T.A₁ * ĝ j * Real.log (ĝ j ^ (-2 : ℤ)) ^ T.p₁ := by
    rw [StepNumbers.δ', logInv_eq_log_zpow]
    rfl
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.log (ĝ j ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hx] at hx₀ hxc hdn hxy
  rw [← hy] at hy₀ hxy hε hδ
  have hpow : x ^ (T.p₀ - T.p₁) ≤ y ^ (T.p₀ - T.p₁) := Real.rpow_le_rpow hx₀.le hxy hp.le
  have h₁ : c * ((d : ℝ) + 1) ≤ 2 * y ^ (T.p₀ - T.p₁) := by linarith only [hdn, hxc, hpow]
  have h₂ : A * T.A₁ * ((d : ℝ) + 1) ≤ τ * T.A₀ * y ^ (T.p₀ - T.p₁) := by
    have e : A * T.A₁ * ((d : ℝ) + 1) = τ * T.A₀ / 2 * (c * ((d : ℝ) + 1)) := by
      rw [hc]
      field_simp
    rw [e]
    have h := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ τ * T.A₀ / 2)
    linarith only [h]
  have hyp : 0 < y ^ T.p₁ := Real.rpow_pos_of_pos hy₀ _
  have hsplit : y ^ T.p₀ = y ^ (T.p₀ - T.p₁) * y ^ T.p₁ := by rw [← Real.rpow_add hy₀, sub_add_cancel]
  rw [hε, hδ, hsplit]
  refine ⟨by positivity, ?_⟩
  calc A * ((d : ℝ) + 1) * (T.A₁ * ĝ j * y ^ T.p₁) = A * T.A₁ * ((d : ℝ) + 1) * (ĝ j * y ^ T.p₁) := by ring
    _ ≤ τ * T.A₀ * y ^ (T.p₀ - T.p₁) * (ĝ j * y ^ T.p₁) := mul_le_mul_of_nonneg_right h₂ (by positivity)
    _ = τ * (T.A₀ * ĝ j * (y ^ (T.p₀ - T.p₁) * y ^ T.p₁)) := by ring

end CoreLean.WilsonLoop

end
