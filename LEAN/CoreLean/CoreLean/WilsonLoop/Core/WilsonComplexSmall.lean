module

public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound
public import CoreLean.WilsonLoop.Core.RareStepsDepth
public import CoreLean.WilsonLoop.Core.WilsonComplexBound

/-!
# The conditions of the local Wilson part at small couplings — `prop:wilson-local-complex`

The steps of the proof of `prop:wilson-local-complex` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) have conditions of smallness on `r_⋄ = ĝ_n^{1/2}`, on the
size `b₀` of the complex moves, and on the thresholds, and its terms are absorbed in `η_c` by
inequalities between these numbers.  The Core has them "for `γ` small".  Here they are one
structure, which holds at every order of every admissible system with small couplings.

## Main definitions

* `CoreLean.WilsonLoop.IsWilsonComplexSmall`: the conditions.

## Main statements

* `CoreLean.WilsonLoop.AdmissibleConstants.exists_isWilsonComplexSmall`: they hold for small `γ`.
* `CoreLean.WilsonLoop.AdmissibleConstants.eventually_mul_depth_succ_le_inv_sq_mul_ε`:
  `(N + 1)b ≤ g_n⁻²ε_h` at small couplings, for every number `b`.

## References

* Core, `prop:wilson-local-complex`, `lem:label-data-complex`, `lem:label-data-real`,
  `eq:box-general-smallness`, `def:admissible`.
-/

@[expose] public section

open Filter

open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The conditions "for `γ` small" of `prop:wilson-local-complex`** (Core), for the order `n`, the
rate `δ`, the numbers `C₂₄`, `K_⋄`, one number `c` for the bounds `c₁₀`, `c_X`, `c_⋄` of the steps,
the bound `β` of the decrements of the coupling, the coupling `g = g_n`, the threshold `εh = ε_h` of
the old order `h = n - N` and the radius `rd = r_⋄`. -/
structure IsWilsonComplexSmall (C : CubeSystem) (P : ROperationParams) (n : ℕ)
    (δ C₂₄ Kc c β g εh rd : ℝ) : Prop where
  /-- The first inequality of `eq:box-general-smallness`. -/
  boxGeneral_fst : (C.M : ℝ) ^ 16 * rd ≤ 5 * c
  /-- The second inequality of `eq:box-general-smallness`. -/
  boxGeneral_snd : (C.M : ℝ) ^ 5 * C.R n * rd ≤ 5 * c
  /-- The size `t_X` of the real fields, for the bound `r_⋄` of the plaquettes. -/
  size_le : Label.labelDataSize C P n δ rd ≤ c
  /-- The size `t_X` is at most of the order of `r_⋄`. -/
  size_le_mul : Label.labelDataSize C P n δ rd ≤ ((C.M : ℝ) ^ 7 + 3) * rd
  /-- The size `b₀` of the complex moves. -/
  move_le : labelMoveSize C P.toOperationParams Kc C₂₄ rd ≤ c
  /-- The threshold of the test near the old region. -/
  threshold_le : εh ≤ c
  /-- The thresholds of the operation increase with the order. -/
  δ'_le : ∀ j, P.oldOrder n ≤ j → j ≤ n → P.δ' j ≤ P.δ' n
  /-- The fields of the component are in the half of the polydisc. -/
  δ'_le_half : P.δ' n ≤ rd / 2
  /-- `ω_⋄ρ_c ≤ ϑ_cL^{-N}`: the rows of the fields `B_j` are smaller than those of the box. -/
  move_δ'_le : labelMoveSize C P.toOperationParams Kc C₂₄ (P.δ' n) ≤
    rd * ((C.L : ℝ) ^ P.depth)⁻¹
  /-- The change of the coupling is less than `g_n⁻²ε_h`. -/
  decrement_le : (P.depth + 1) * β ≤ (g ^ 2)⁻¹ * εh
  /-- `R_{h+1} ≤ LR_n`. -/
  R_le : C.R (P.oldOrder n + 1) ≤ C.L * C.R n

/-- **The size `t_X` is at most of the order of `r_⋄`** (Core, `lem:label-data-real`), where the
sum of the thresholds and the exponential are. -/
theorem Label.labelDataSize_le_mul {C : CubeSystem} {P : ROperationParams} {n : ℕ} {δ t : ℝ}
    (hd : ∀ j, P.oldOrder n ≤ j → j ≤ n → P.δ' j ≤ P.δ' n) (hN : P.depth * P.δ' n ≤ t)
    (he : P.aStar * Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1)))) ≤ t) :
    Label.labelDataSize C P n δ t ≤ ((C.M : ℝ) ^ 7 + 3) * t := by
  have hd₀ := (P.δ'_pos n).le
  have h₁ : P.δ' n ≤ t :=
    (le_mul_of_one_le_left hd₀ (by exact_mod_cast P.one_le_depth)).trans hN
  have h₂ : ∑ j ∈ Finset.Ico (P.oldOrder n) n, P.δ' j ≤ t := by
    refine (Finset.sum_le_card_nsmul _ _ (P.δ' n) fun j hj ↦
      hd j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2.le).trans (le_trans ?_ hN)
    rw [Nat.card_Ico, nsmul_eq_mul, OperationParams.oldOrder]
    gcongr
    omega
  rw [Label.labelDataSize]
  linarith

namespace AdmissibleConstants

/-- A power of the logarithm is less than the root of the coupling. -/
private theorem eventually_rpow_mul_sqrt_le (s : ℝ) {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), A * Real.log (t ^ (-2 : ℤ)) ^ s * √t ≤ c := by
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, (tendsto_couplingThreshold (A ^ 2) (s * 2)).eventually
    (ge_mem_nhds (pow_pos hc 2))] with t ht h
  have hx := Real.log_zpow_neg_two_pos ht.1 ht.2
  refine (sq_le_sq₀ (by positivity) hc.le).1 (le_trans (le_of_eq ?_) h)
  rw [couplingThreshold, mul_pow, mul_pow, Real.sq_sqrt ht.1.le, ← Real.rpow_natCast (_ ^ s),
    ← Real.rpow_mul hx.le]
  push_cast
  ring

/-- **The threshold of the old order is not much less than the last coupling** (Core,
`def:admissible`(ii), `lem:component-sizes`): for every number `b` the bound `(N + 1)b ≤ g_n⁻²ε_h`
holds at small couplings. -/
theorem eventually_mul_depth_succ_le_inv_sq_mul_ε (a : AdmissibleConstants) {L : ℕ} (hL : 1 < L)
    (b : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ n ≤ S.k, n - S.depth a ĝ n < n →
        (S.depth a ĝ n + 1) * b ≤ (S.coupling n ^ 2)⁻¹ * S.ε (n - S.depth a ĝ n) := by
  have hA₀ := a.A₀_pos
  filter_upwards [a.eventually_mul_depth_le_rpow hL 1 one_pos,
    a.eventually_forall_log_ref (eventually_ge_atTop 1),
    a.eventually_forall_ref ((eventually_rpow_mul_sqrt_le (2 + |a.p₀|)
      (A := 6 * |b| * 3 ^ |a.p₀| / a.A₀) (by positivity) one_pos).and
        (Ioo_mem_nhdsGT zero_lt_one))] with γ hN hx ht S ĝ h hg hSL n hn hold
  have hN := hN h hg hSL n hn
  have hx := hx h hg n hn
  obtain ⟨ht, ht₀, ht₁⟩ := ht h hg n hn
  rw [one_mul, Real.rpow_one] at hN
  obtain ⟨m, hm⟩ : ∃ m, m = n - S.depth a ĝ n := ⟨_, rfl⟩
  obtain ⟨x, hx'⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  rw [← hm] at hold ⊢
  rw [← hx'] at hN hx ht
  have hx₀ : 0 < x := by linarith
  have hmk := (hold.le.trans hn)
  have hgm := h.ref_pos hmk
  have hN₀ : (0 : ℝ) < (n - m : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hold
  have hNm : ((n - m : ℕ) : ℝ) ≤ S.depth a ĝ n := by
    exact_mod_cast (by omega : n - m ≤ S.depth a ĝ n)
  -- the logarithm of the old order
  obtain ⟨y, hy⟩ : ∃ y, y = Real.log (ĝ m ^ (-2 : ℤ)) := ⟨_, rfl⟩
  have hlog := h.log_ref_le_add hold hn
  have hxy := h.log_ref_anti hold.le hn
  rw [← hx', ← hy] at hlog hxy
  have hy₀ : 0 < y := by linarith
  have hy₃ : y ≤ 3 * x := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 2 * (n - m : ℕ))
    linarith
  -- the couplings: `ĝ_n² ≤ 2x ĝ_h²`
  have hsq : (ĝ n) ^ 2 ≤ 2 * x * ĝ m ^ 2 := by
    have h₁ : Real.log (ĝ m ^ (-2 : ℤ)) ≤ Real.log (ĝ n ^ (-2 : ℤ) * (2 * (n - m : ℕ))) := by
      rw [Real.log_mul (by positivity) (by positivity), ← hy, ← hx']
      exact hlog
    have h₂ := (Real.log_le_log_iff (by positivity) (by positivity)).1 h₁
    rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat, inv_mul_eq_div, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul] at h₂
    refine h₂.trans ?_
    gcongr
    linarith
  have hgg : ĝ n ≤ 2 * x * ĝ m := by
    refine (sq_le_sq₀ ht₀.le (by positivity)).1 (hsq.trans ?_)
    have : 2 * x ≤ (2 * x) ^ 2 := by nlinarith
    rw [mul_pow]
    gcongr
  have hpow : 1 ≤ 3 ^ |a.p₀| * x ^ |a.p₀| * y ^ a.p₀ := by
    rw [← Real.mul_rpow (by norm_num) hx₀.le]
    have h₁ : y ^ (-a.p₀) ≤ (3 * x) ^ |a.p₀| :=
      (Real.rpow_le_rpow_of_exponent_le (hx.trans hxy) (neg_le_abs _)).trans
        (Real.rpow_le_rpow hy₀.le hy₃ (abs_nonneg _))
    calc (1 : ℝ) = y ^ (-a.p₀) * y ^ a.p₀ := by
          rw [← Real.rpow_add hy₀, neg_add_cancel, Real.rpow_zero]
      _ ≤ _ := by gcongr
  -- the last coupling
  have hc := h.coupling_pos hn
  have hc₂ : S.coupling n ^ 2 ≤ 3 / 2 * ĝ n ^ 2 := by
    refine (pow_le_pow_left₀ hc.le (h.coupling_le_ref n hn) 2).trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have ht' : 6 * |b| * 3 ^ |a.p₀| * x ^ (2 + |a.p₀|) * ĝ n ≤ a.A₀ := by
    have h₁ : ĝ n ≤ √(ĝ n) := (Real.le_sqrt ht₀.le ht₀.le).2 (by nlinarith)
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_iff₀ hA₀, one_mul] at ht
    refine le_trans ?_ ht
    gcongr
  rw [Real.rpow_add hx₀, Real.rpow_ofNat] at ht'
  rw [h.ε_eq m hmk, couplingThreshold, ← hy, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  calc (S.depth a ĝ n + 1) * b * S.coupling n ^ 2 ≤
        (S.depth a ĝ n + 1) * |b| * S.coupling n ^ 2 := by
        have := mul_le_mul_of_nonneg_left (le_abs_self b)
          (by positivity : (0 : ℝ) ≤ S.depth a ĝ n + 1)
        gcongr
    _ ≤ (x + x) * |b| * (3 / 2 * ĝ n ^ 2) := by gcongr
    _ = 3 * |b| * x * ĝ n * ĝ n := by ring
    _ ≤ 3 * |b| * x * ĝ n * (2 * x * ĝ m) * (3 ^ |a.p₀| * x ^ |a.p₀| * y ^ a.p₀) := by
        refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hpow)
        gcongr
    _ = 6 * |b| * 3 ^ |a.p₀| * (x ^ 2 * x ^ |a.p₀|) * ĝ n * (ĝ m * y ^ a.p₀) := by ring
    _ ≤ a.A₀ * (ĝ m * y ^ a.p₀) := by gcongr
    _ = _ := by ring

/-- **The conditions of `prop:wilson-local-complex` hold for `γ` small** (Core): the constants `a`
of `def:admissible`, `L`, `M`, `a_⋆`, the numbers of the steps and the bound `b` of the decrements
are chosen before `γ₀`.  There is no condition on the exponents `p₀`, `p₁`, `q₁`. -/
theorem exists_isWilsonComplexSmall (a : AdmissibleConstants) {L : ℕ} (hL : 1 < L) (M : ℕ)
    {δ C₂₄ Kc c : ℝ} (hδ : 0 < δ) (hC₂₄ : 0 ≤ C₂₄) (hKc : 1 ≤ Kc) (hc : 0 < c) (aStar b : ℝ) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, P.aStar = aStar → ∀ n ≤ S.k,
      P.oldOrder n < n → P.depth = S.depth a ĝ n →
      (∀ j, P.oldOrder n ≤ j → j ≤ n → P.δ' j = a.opThreshold ĝ j) → ∀ β ≤ b,
      IsWilsonComplexSmall S.toCubeSystem P n δ C₂₄ Kc c β (S.coupling n) (S.ε (P.oldOrder n))
        √(ĝ n) := by
  have hr := a.two_le_r
  have hA₁ := a.A₁_pos
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast hL.le
  have hKL : 1 ≤ Kc * L := one_le_mul_of_one_le_of_one_le hKc hL₁
  obtain ⟨s, -, hpow⟩ := a.exists_eventually_pow_depth_succ_le hL hKL
  obtain ⟨B, hB⟩ : ∃ B, B = 1 + C₂₄ * (M : ℝ) ^ 7 := ⟨_, rfl⟩
  have hB₀ : 0 ≤ B := by rw [hB]; positivity
  have hthr : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 1 ∧ t ≤ Real.exp (-a.p₁) ∧
      couplingThreshold a.A₀ a.p₀ t ≤ c := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, Ioo_mem_nhdsGT (Real.exp_pos (-a.p₁)),
      (tendsto_couplingThreshold a.A₀ a.p₀).eventually (ge_mem_nhds hc)] with t h h₁ h₂
      using ⟨h, h₁.2.le, h₂⟩
  have hsqrt := (((eventually_rpow_mul_sqrt_le 0 (A := (M : ℝ) ^ 16) (by positivity)
      (by positivity : 0 < 5 * c)).and (eventually_rpow_mul_sqrt_le a.r (A := (M : ℝ) ^ 5 * L)
      (by positivity) (by positivity : 0 < 5 * c))).and
    ((eventually_rpow_mul_sqrt_le 0 (A := (M : ℝ) ^ 7 + 3) (by positivity) hc).and
      (eventually_rpow_mul_sqrt_le (s * 2) hB₀ hc))).and
    (((eventually_rpow_mul_sqrt_le a.p₁ hA₁.le one_half_pos).and
      (eventually_rpow_mul_sqrt_le (1 + a.p₁) hA₁.le one_pos)).and
      (eventually_rpow_mul_sqrt_le (s * 2 + a.p₁) (mul_nonneg hB₀ hA₁.le) one_pos))
  have hexp := eventually_mul_exp_le_couplingThreshold aStar 0 one_pos hδ (one_lt_two.trans_le hr)
  obtain ⟨γ₀, hγ₀, hR, hN, hK, hb, hx, ht⟩ := (eventually_mem_nhdsWithin.and
    ((a.eventually_R_oldOrder_succ_le_mul hL).and ((a.eventually_mul_depth_le_rpow hL 1 one_pos).and
      (hpow.and ((a.eventually_mul_depth_succ_le_inv_sq_mul_ε hL b).and
        ((a.eventually_forall_log_ref (eventually_ge_atTop 1)).and
          (a.eventually_forall_ref (hthr.and (hsqrt.and hexp))))))))).exists
  refine ⟨γ₀, hγ₀, fun S ĝ hS hSL hSM hg P hPa n hn hold hdep hd β hβ ↦ ?_⟩
  obtain ⟨⟨⟨ht₀, ht₁⟩, htₚ, -⟩, ⟨⟨⟨h16, h5⟩, hsX, hmv⟩, ⟨hdh, hdN⟩, hmd⟩, he⟩ := ht hS hg n hn
  have hthrh := (ht hS hg _ (hold.le.trans hn)).1.2.2
  have hx := hx hS hg n hn
  have hN := hN hS hg hSL n hn
  have hK := hK hS hg hSL n hn
  have hR := hR hS hg hSL n hn (by rwa [← hdep])
  have hb := hb hS hg hSL n hn (by rwa [← hdep])
  rw [one_mul, Real.rpow_one, ← hdep] at hN
  rw [← hdep] at hK hR hb
  have hRn := hS.R_le_mul_log_rpow hn (Real.one_le_rpow hx (by linarith))
  rw [hSL] at hRn
  obtain ⟨x, hx'⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) := ⟨_, rfl⟩
  simp only [← hx'] at hx hN hK hRn h16 h5 hsX hmv hdh hdN hmd he
  obtain ⟨t, ht⟩ : ∃ t, t = √(ĝ n) := ⟨_, rfl⟩
  have ht₀' : 0 < t := ht ▸ Real.sqrt_pos.2 ht₀
  have htt : ĝ n = t * t := by rw [ht, Real.mul_self_sqrt ht₀.le]
  rw [← ht] at h16 h5 hsX hmv hdh hdN hmd ⊢
  have hx₀ : 0 < x := by linarith
  have hLN : (0 : ℝ) < L ^ P.depth := by positivity
  rw [Real.rpow_zero, mul_one] at h16 hsX
  -- the threshold of the order `n`, and the powers of `K_⋄`
  have hdn : P.δ' n = a.A₁ * x ^ a.p₁ * t * t := by
    rw [hd n (P.oldOrder_le n) le_rfl, opThreshold, couplingThreshold, ← hx', htt]
    ring
  have hdj (j) (hj : P.oldOrder n ≤ j) (hjn : j ≤ n) : P.δ' j ≤ P.δ' n := by
    rw [hd j hj hjn, hd n (P.oldOrder_le n) le_rfl]
    exact couplingThreshold_le_couplingThreshold hA₁.le (hS.ref_pos (hjn.trans hn))
      (hS.ref_mono hjn hn) ht₁ htₚ
  have hK' : Kc ^ (P.depth + 1) * L ^ (P.depth + 1) ≤ x ^ (s * 2) := by
    rw [← mul_pow]
    refine hK.trans_eq ?_
    rw [← Real.rpow_mul_natCast hx₀.le, Nat.cast_ofNat]
  have hK₁ : Kc ^ (P.depth + 1) ≤ x ^ (s * 2) :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hL₁)).trans hK'
  have hsize : Label.labelDataSize S.toCubeSystem P n δ t ≤ ((M : ℝ) ^ 7 + 3) * t := by
    rw [← hSM]
    refine Label.labelDataSize_le_mul hdj ?_ ?_
    · calc _ ≤ x * P.δ' n := mul_le_mul_of_nonneg_right hN (P.δ'_pos n).le
        _ = a.A₁ * x ^ (1 + a.p₁) * t * t := by
            rw [hdn, Real.rpow_add hx₀, Real.rpow_one]
            ring
        _ ≤ 1 * t := mul_le_mul_of_nonneg_right hdN ht₀'.le
        _ = t := one_mul t
    · have hlow : x ^ a.r ≤ (S.R (P.oldOrder n + 1) : ℝ) :=
        (Real.rpow_le_rpow hx₀.le (hx' ▸ hS.log_ref_anti hold hn) (by linarith)).trans
          (hS.log_rpow_le_R ((Nat.succ_le_of_lt hold).trans hn))
      have hLM : (1 : ℝ) ≤ S.L * (S.M : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.2 (mul_ne_zero S.L_pos.ne' (pow_pos S.L_pos _).ne')
      have h := he _ (hlow.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hLM))
      rw [couplingThreshold, Real.rpow_zero, one_mul, mul_one, ← hPa] at h
      refine h.trans (htt.trans_le (mul_le_of_le_one_left ht₀'.le ?_))
      exact ht ▸ Real.sqrt_le_one.2 ht₁.le
  constructor
  · rwa [hSM]
  · rw [hSM]
    refine le_trans ?_ h5
    rw [mul_assoc _ (L : ℝ)]
    gcongr
  · exact hsize.trans hsX
  · rwa [hSM]
  · rw [labelMoveSize, hSM, ← hB, ← mul_assoc, mul_comm _ B]
    refine le_trans ?_ hmv
    gcongr
  · rw [hS.ε_eq _ (hold.le.trans hn)]
    exact hthrh
  · exact hdj
  · rw [hdn]
    calc _ ≤ 1 / 2 * t := by gcongr
      _ = _ := by ring
  · rw [labelMoveSize, hSM, hSL, ← hB, hdn, ← div_eq_mul_inv, le_div_iff₀ hLN]
    calc _ = Kc ^ (P.depth + 1) * L ^ P.depth * (B * (a.A₁ * x ^ a.p₁ * t * t)) := by ring
      _ ≤ x ^ (s * 2) * (B * (a.A₁ * x ^ a.p₁ * t * t)) := by
          gcongr
          exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ (Nat.le_succ _))
            (by positivity)).trans hK'
      _ = B * a.A₁ * x ^ (s * 2 + a.p₁) * t * t := by
          rw [Real.rpow_add hx₀]
          ring
      _ ≤ 1 * t := by gcongr
      _ = t := one_mul t
  · refine (mul_le_mul_of_nonneg_left hβ (by positivity)).trans ?_
    exact_mod_cast hb
  · exact hR

end AdmissibleConstants

end CoreLean.WilsonLoop
