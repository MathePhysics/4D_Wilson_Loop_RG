module

public import CoreLean.WilsonLoop.Core.OperationSeedConditions

/-!
# The seed conditions at the mass exponent of local terms

Core (`BALABAN_CORE.tex`), `lem:operation-seeds`, the conditions `eq:seed-conditions`.
The cost exponent is `4r + 2` as in `Run.HasLocalTerms`. The depth is `CreditData.stepsToTreatment`, which equals the depth of the operation
whenever a small and old component exists.
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

open PolymerGrid (kappa2 D7 c7)
open CubeGrid (SeedConditions seedEpsilon)

/-- The decay in the reserve absorbs the depth, the size of the body and any prescribed
power of the coupling (Core, `lem:operation-seeds`, the last estimate). -/
private theorem eventually_operationSeedEpsilon_two {r p CS cstar k m δ : ℝ} (hr : 0 ≤ r)
    (hp : 4 * r + 2 < p) (hCS : 0 ≤ CS) (hc : 0 < cstar) (hk : 0 ≤ k)
    (hm : 0 ≤ m) (hδ : 0 < δ) (C₁₄ A : ℝ) (M L : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ c d R : ℕ, c ≤ 103 → (d : ℝ) ≤ A * (1 + Real.log x) →
      (R : ℝ) ≤ L * x ^ r →
      seedEpsilon (operationSeedSize c R) (operationSeedTau c d M CS C₁₄ cstar (4 * r + 2) p x) k ≤
        δ * Real.exp (-(1 / 2) * x * m) := by
  let B : ℝ := 2 ^ 9 * 516 ^ 8
  let T := Real.log B + 2 * C₁₄ * (M : ℝ) ^ 5 + 2 + 2 * k - Real.log δ
  let U := (516 * (L : ℝ)) ^ 4
  let e := 4 * r + 2
  have hd : 0 < p - e := sub_pos.2 hp
  have ho : (fun x : ℝ ↦ (|T| + (k + 1) * U + m / 2 + 4 * CS * A) +
      4 * CS * A * Real.log x) =o[atTop] fun x ↦ x ^ (p - e) :=
    (Asymptotics.isLittleO_const_left.2 (Or.inr
      (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hd)))).add
        ((isLittleO_log_rpow_atTop hd).const_mul_left _)
  filter_upwards [ho.bound (div_pos hc (by norm_num : (0 : ℝ) < 4)), eventually_ge_atTop 1]
    with x hx hx1 c d R hw hdepth hR
  have hx0 := one_pos.trans_le hx1
  have he : 1 ≤ e := one_le_two.trans (le_add_of_nonneg_left (by positivity))
  have hx' : x ≤ x ^ e := by simpa using Real.rpow_le_rpow_of_exponent_le hx1 he
  have hw' : 104 + 4 * (c : ℝ) ≤ 516 := by linarith only [show (c : ℝ) ≤ 103 by exact_mod_cast hw]
  have hN : operationSeedSize c R ≤ U * x ^ e := by
    calc
      _ ≤ (516 * (L * x ^ r)) ^ 4 := by unfold operationSeedSize; gcongr
      _ = U * x ^ (4 * r) := by
        rw [← mul_assoc, mul_pow, mul_comm (4 : ℝ) r, Real.rpow_mul hx0.le]
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1
        (le_add_of_nonneg_right zero_le_two)) (by unfold U; positivity)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  have hcost := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (Real.rpow_nonneg hx0.le e)
  rw [mul_assoc (cstar / 4), ← Real.rpow_add hx0, sub_add_cancel] at hcost
  have ht := (le_abs_self T).trans (le_mul_of_one_le_right (abs_nonneg T) (hx1.trans hx'))
  have hsize := mul_le_mul_of_nonneg_left hN (show 0 ≤ k + 1 by positivity)
  have hpow := mul_le_mul_of_nonneg_left hx' (show 0 ≤ m / 2 by positivity)
  have hd' := mul_le_mul_of_nonneg_left hdepth (show 0 ≤ 4 * CS * x ^ e by positivity)
  let z := 4 * CS * x ^ e * d + 2 * C₁₄ * (M : ℝ) ^ 5 + 2 - cstar / 4 * x ^ p
  let N := operationSeedSize c R
  calc
    _ = (2 ^ 9 * (104 + 4 * (c : ℝ)) ^ 8) * Real.exp (z + k * (N + 2) + N) := by
      rw [Real.exp_add, Real.exp_add]
      unfold seedEpsilon operationSeedTau
      change 2 ^ 9 * (_ * Real.exp z * Real.exp (k * (N + 2))) * Real.exp N = _
      ring
    _ ≤ B * Real.exp (z + k * (N + 2) + N) := by unfold B; gcongr
    _ ≤ _ := by
      rw [← Real.exp_log (show 0 < B by unfold B; positivity), ← Real.exp_log hδ,
        ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      unfold z N
      unfold T at ht hcost
      linear_combination hcost + ht + hsize + hpow + hd'

/-- **The conditions for the exponentiation of an operation** (Core, `lem:operation-seeds`).
For each power of the reference coupling the bound holds uniformly in the order.
The choice of the bound on the assigned terms is independent of that power. -/
theorem exists_forSmall_operationSeedConditions_two (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    (M : ℕ) {CS cstar κ : ℝ} (hCS : 0 ≤ CS) (hc : 0 < cstar) (hκ : 0 ≤ κ)
    (C₁₄ : ℝ) (hp : 18 * D.r + 2 < 2 * D.p₁) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ m : ℝ, 0 ≤ m → ForSmall D fun s C => C.L = L → C.M = M →
      ∀ op : ℕ → ROperationParams, (∀ j ≤ C.k, ∀ N₀ N, s.IsDepth D C j N₀ N → (op j).depth = N) →
      ∀ n ≤ C.k, ∀ c : ℕ, c ≤ 103 → ∀ α : ℝ, 0 ≤ α → α ≤ α₀ →
        let N := operationSeedSize c (C.R n)
        let τ := operationSeedTau c (CreditData.stepsToTreatment C op n) C.M CS C₁₄ cstar
          (4 * D.r + 2) (2 * D.p₁ - 14 * D.r) (logInv (s.ĝ n))
        SeedConditions N τ (2 * α) (κ + kappa2 + 1) (κ + (kappa2 + kappaC + 2 ^ 9 + 1) + 1) ∧
          seedEpsilon N τ (κ + kappa2 + 1) ≤ s.ĝ n ^ m := by
  let k := κ + kappa2 + 1
  let W := 6 * Real.exp (3 * k + 2 ^ 9) * D7
  have hk : 0 ≤ k := by unfold k; linarith only [hκ, PolymerGrid.kappa2_nonneg]
  have hW : 0 < W := mul_pos (by positivity) PolymerGrid.D7_pos
  let δ := min (1 / 18) (c7 * Real.exp (-3 * (k - 1)))
  have hδ : 0 < δ := lt_min (by norm_num) (mul_pos PolymerGrid.c7_pos (Real.exp_pos _))
  refine ⟨min (1 / 2) (1 / 18 / W), by positivity, fun m hm ↦ ?_⟩
  obtain ⟨a, ha⟩ : ∃ a, a = { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants := ⟨_, rfl⟩
  have hr : 0 ≤ D.r := zero_le_two.trans D.two_le_r
  have hsmall := eventually_operationSeedEpsilon_two hr (p := 2 * D.p₁ - 14 * D.r)
    (by linarith only [hp]) hCS hc hk hm hδ C₁₄ (a.depthLogCoeff L) M L
  refine forSmall_of_eventually D ?_
  rw [← ha]
  filter_upwards [a.eventually_depth_le_log hL, a.eventually_forall_log_ref (eventually_ge_atTop 1),
    a.eventually_forall_log_ref hsmall] with γ hdepth hone hsmall' S ĝ h hg hSL hM op hop n hn c hw α hα hα'
  have hx := hone h hg n hn
  have hd : (CreditData.stepsToTreatment S.toCubeSystem op n : ℝ) ≤
      a.depthLogCoeff L * (1 + Real.log (Real.log (ĝ n ^ (-2 : ℤ)))) := by
    refine (Nat.cast_le.2 ?_).trans (hdepth h hg hSL n hn)
    unfold CreditData.stepsToTreatment
    split_ifs with hs
    · obtain ⟨N₀, hN₀⟩ := hs
      have H := ParameterSystem.isDepth_stepNumbers (a := a) hN₀ (one_pos.trans_le hx) (ĝ := ĝ)
      have heq := hop n hn (S.depthStart n) (S.depth a ĝ n) (by rw [ha] at H ⊢; exact H)
      rw [heq]
      exact le_max_left _ _
    · have heR : Nat.log S.L (S.R (n - 1)) = S.eR (n - 1) := Nat.log_pow S.one_lt_L _
      exact (heR.trans_le (Nat.le_succ _)).trans (le_max_right _ _)
  have hR := h.R_le_mul_log_rpow hn (Real.one_le_rpow hx (zero_le_two.trans a.two_le_r))
  change S.L = L at hSL
  rw [hSL, ha] at hR
  have hε := hsmall' h hg n hn c _ (S.R n) hw hd hR
  dsimp only
  rw [hM, logInv_eq_log_zpow]
  have he : Real.exp (-(1 / 2) * Real.log (ĝ n ^ (-2 : ℤ)) * m) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (zero_le_one.trans hx)) hm
  have hεδ := hε.trans (mul_le_of_le_one_right hδ.le he)
  refine ⟨⟨by linarith only [hκ], by linarith only, by positivity, ?_, ?_,
    hεδ.trans (min_le_right _ _)⟩, ?_⟩
  · linarith only [hα'.trans (min_le_left _ _)]
  · have h1 := hεδ.trans (min_le_left _ _)
    rw [seedEpsilon, mul_assoc (2 ^ 9)] at h1
    have h2 := (le_div_iff₀ hW).1 (hα'.trans (min_le_right _ _))
    unfold W at h2
    unfold k at h1 h2
    change operationSeedTau c _ _ _ _ _ _ _ (Real.log (ĝ n ^ (-2 : ℤ))) * _ * _ + _ ≤ _
    linarith only [h1, h2]
  · change _ ≤ ĝ n ^ m
    rw [Real.rpow_def_of_pos (h.ref_pos hn)]
    have hlog : -(1 / 2) * Real.log (ĝ n ^ (-2 : ℤ)) = Real.log (ĝ n) := by
      rw [← logInv_eq_log_zpow, logInv_eq]
      ring
    rw [hlog] at hε
    exact hε.trans (mul_le_of_le_one_left (Real.exp_pos _).le
      ((min_le_left _ _).trans (by norm_num : (1 : ℝ) / 18 ≤ 1)))

/-- The extra cost of counting the step marks through the order of the operation,
in `lem:operation-seeds`(iii). The chain has exponent `4r + 1` and the mass has
exponent `4r + 2`. -/
theorem forSmall_seedChainCost (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    {CM C₁₄ : ℝ} (hCM : 0 ≤ CM) (hC : 0 ≤ C₁₄) :
    ForSmall D fun s C => C.L = L →
    ∀ op : ℕ → ROperationParams, (∀ j ≤ C.k, ∀ N₀ N, s.IsDepth D C j N₀ N → (op j).depth = N) →
    ∀ j ≤ C.k, (op j).IsActive C j →
      let x := logInv (s.ĝ j)
      CM * ((op j).depth + 1) * x ^ (4 * D.r + 2) +
        100 ^ 4 * ∑ i ∈ Finset.Ico ((op j).oldOrder j) j, logInv (s.ĝ i) ^ (4 * D.r + 1) ≤
      4 * (CM / 2 + 100 ^ 4 * 2 ^ (4 * D.r + 1) / 4) * x ^ (4 * D.r + 2) *
        CreditData.stepsToTreatment C op j + 2 * C₁₄ * (C.M : ℝ) ^ 5 + 2 := by
  obtain ⟨a, ha⟩ : ∃ a, a = { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants := ⟨_, rfl⟩
  let e := 4 * D.r + 1
  have he : 0 ≤ e := by unfold e; linarith only [D.two_le_r]
  refine forSmall_of_eventually D ?_
  rw [← ha]
  filter_upwards [a.eventually_log_ref_le_two_mul hL, a.eventually_forall_log_ref (eventually_ge_atTop 1)]
    with γ htwo hone S ĝ h hg hSL op hop j hj hact
  have hx := hone h hg j hj
  have hdep : (op j).depth = S.depth a ĝ j := hop j hj _ _ (by
    have h1 := ParameterSystem.isDepth_stepNumbers (a := a) hact.isDepthStart (one_pos.trans_le hx)
    rw [ha] at h1 ⊢
    exact h1)
  have ht := htwo h hg hSL j hj
  rw [← hdep] at ht
  let x := Real.log (ĝ j ^ (-2 : ℤ))
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  have hx' : x ^ e ≤ x ^ (4 * D.r + 2) :=
    Real.rpow_le_rpow_of_exponent_le hx (by unfold e; linarith only)
  have hs : ∑ i ∈ Finset.Ico ((op j).oldOrder j) j, Real.log (ĝ i ^ (-2 : ℤ)) ^ e ≤
      ((op j).depth : ℝ) * (2 ^ e * x ^ (4 * D.r + 2)) := by
    refine (Finset.sum_le_card_nsmul _ _ (2 ^ e * x ^ (4 * D.r + 2)) fun i hi ↦ ?_).trans ?_
    · obtain ⟨h1, h2⟩ := Finset.mem_Ico.1 hi
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hx' (by positivity : 0 ≤ (2 : ℝ) ^ e))
      rw [← Real.mul_rpow zero_le_two hx0]
      exact Real.rpow_le_rpow (zero_le_one.trans (hone h hg i (h2.le.trans hj))) (ht i h2.le h1) he
    · rw [nsmul_eq_mul, Nat.card_Ico]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by unfold OperationParams.oldOrder; omega))
        (by positivity)
  have hd := Nat.one_le_cast (α := ℝ) |>.2 (op j).one_le_depth
  have hd' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hCM)
    (Real.rpow_nonneg hx0 (4 * D.r + 2))
  have hm : 0 ≤ 2 * C₁₄ * (S.toCubeSystem.M : ℝ) ^ 5 := by positivity
  simp only [logInv_eq_log_zpow, CreditData.stepsToTreatment, ite_eq_left (show ∃ N₀, S.toCubeSystem.IsDepthStart j N₀ from ⟨_, hact.isDepthStart⟩)]
  unfold e x at hs
  unfold x at hd'
  change CM * ((op j).depth + 1) * Real.log (ĝ j ^ (-2 : ℤ)) ^ (4 * D.r + 2) +
    100 ^ 4 * ∑ i ∈ Finset.Ico ((op j).oldOrder j) j, Real.log (ĝ i ^ (-2 : ℤ)) ^ (4 * D.r + 1) ≤
    _ * Real.log (ĝ j ^ (-2 : ℤ)) ^ (4 * D.r + 2) * _ + _ + 2
  have h2 : (0 : ℝ) ≤ 2 := zero_le_two
  linear_combination hd' + 100 ^ 4 * hs + hm + h2

end CoreLean.WilsonLoop

end
