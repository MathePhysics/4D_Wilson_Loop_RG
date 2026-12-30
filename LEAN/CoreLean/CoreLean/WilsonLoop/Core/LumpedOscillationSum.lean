module

public import CoreLean.WilsonLoop.Core.AdmissibleSystemOfNumbers
public import CoreLean.WilsonLoop.Core.AdmissibleDepthBound
public import CoreLean.WilsonLoop.Core.UntreatedRegular
public import CoreLean.WilsonLoop.Core.TreatedCoupling
public import CoreLean.WilsonLoop.Core.CubeRadii
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpScaleSum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.Schwarz

/-!
# Summing the changes of attached terms

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`, part (6). The short domains are grouped by the
shallowest layer of their reading set. The large domains are summed in the
scale of their index.
-/

@[expose] public section

open Finset Filter
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Metric

namespace LumpedOscillation

/-- The five powers from the layer count and the square root from the
comparison of couplings are summable against the sixteen powers of decay. -/
theorem weighted_layer_decay {L h n l : ℕ} (hL : 2 ≤ L) (hh : h < n) (hl : l ≤ h) :
    Real.sqrt ((n - l : ℕ) : ℝ) * (L : ℝ) ^ (5 * (h - l)) * oldLayerDecay L h l ≤
      Real.sqrt ((n - h : ℕ) : ℝ) * (L : ℝ) ^ 32 * (1 / 2) ^ (h - l) := by
  let d := h - l
  have h₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (by omega)
  have h₂ : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have h₀ := one_pos.trans_le h₁
  have hpow : (n - l : ℕ) ≤ (n - h) * (L ^ d) ^ 2 := by
    have ht : d + 1 ≤ (L ^ d) ^ 2 := (Nat.lt_two_pow_self (n := d)).trans_le
      ((Nat.pow_le_pow_left hL _).trans (Nat.le_self_pow (by decide) _))
    calc
      _ = (n - h) + d := by unfold d; omega
      _ ≤ (n - h) * (d + 1) := by
        rw [Nat.mul_add, Nat.mul_one]
        have := Nat.le_mul_of_pos_left d (Nat.sub_pos_of_lt hh)
        omega
      _ ≤ _ := Nat.mul_le_mul_left _ ht
  have hs := Real.sqrt_le_sqrt (show ((n - l : ℕ) : ℝ) ≤
    ((n - h : ℕ) : ℝ) * ((L : ℝ) ^ d) ^ 2 by exact_mod_cast hpow)
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)] at hs
  have hd : (L : ℝ) ^ d * (L : ℝ) ^ (5 * d) * oldLayerDecay L h l ≤
      (L : ℝ) ^ 32 * (1 / 2) ^ d := by
    rw [oldLayerDecay, one_div, inv_pow, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ (L : ℝ) ^ d * (L : ℝ) ^ (5 * d) * (L : ℝ) ^ d := by gcongr
      _ ≤ _ := by
        rw [← pow_add, ← pow_add, ← pow_add]
        apply pow_le_pow_right₀ h₁
        unfold d
        omega
  rw [mul_assoc, mul_assoc (Real.sqrt _)]
  refine (mul_le_mul_of_nonneg_right hs
    (mul_nonneg (by positivity) (oldLayerDecay_nonneg ..))).trans ?_
  rw [mul_assoc, ← mul_assoc ((L : ℝ) ^ d)]
  exact mul_le_mul_of_nonneg_left hd (Real.sqrt_nonneg _)

/-- Sum over an arbitrary finite set of attached terms. For a boundary term
the bound of the difference from the centre is twice the absolute bound.
For a relic it is the oscillation on the family. -/
theorem sum_attached_change_le {L h n : ℕ} (hL : 2 ≤ L) (hh : h < n)
    {ι : Type*} (S : Finset ι) (layer : ι → ℕ) (v : ι → ℂ → ℂ) (Z B : ι → ℝ)
    {A b : ℝ} (hA : 0 ≤ A) (hb : 0 ≤ b) (hl : ∀ i ∈ S, layer i ≤ h)
    (hZ : ∀ i ∈ S, 1 < Z i)
    (ha : ∀ i ∈ S, AnalyticOnNhd ℂ (v i) (ball 0 (Z i)))
    (hv : ∀ i ∈ S, ∀ z ∈ ball (0 : ℂ) (Z i), ‖v i z - v i 0‖ ≤ B i)
    (hr : ∀ i ∈ S, (Z i)⁻¹ ≤ b * Real.sqrt ((n - layer i : ℕ) : ℝ) * oldLayerDecay L h (layer i))
    (hc : ∀ l ≤ h, ∑ i ∈ S with layer i = l, B i ≤ A * (L : ℝ) ^ (5 * (h - l))) :
    ‖(∑ i ∈ S, v i 1) - ∑ i ∈ S, v i 0‖ ≤
      2 * A * b * Real.sqrt ((n - h : ℕ) : ℝ) * (L : ℝ) ^ 32 := by
  have hm : ∀ i ∈ S, layer i ∈ range (h + 1) := fun i hi ↦ mem_range.2 (Nat.lt_succ_of_le (hl i hi))
  have h1 (i) (hi : i ∈ S) : (1 : ℂ) ∈ ball 0 (Z i) := by
    simpa [mem_ball_zero_iff] using hZ i hi
  have hdisc (i) (hi : i ∈ S) : ‖v i 1 - v i 0‖ ≤ B i / Z i := by
    simpa using Complex.norm_sub_le_div_mul_norm_sub_of_mapsTo_ball_of_mem_closedBall
      (ha i hi).differentiableOn (hv i hi) (ball_subset_closedBall (h1 i hi)) (hv i hi _ (h1 i hi))
  rw [← sum_sub_distrib, ← sum_fiberwise_of_maps_to hm]
  let K := A * b * Real.sqrt ((n - h : ℕ) : ℝ) * (L : ℝ) ^ 32
  refine (norm_sum_le ..).trans (le_trans (b := ∑ l ∈ range (h + 1), K * (1 / 2) ^ (h - l))
    (sum_le_sum fun l hl' ↦ ?_) ?_)
  · have hl₀ := Nat.le_of_lt_succ (mem_range.1 hl')
    let r := b * Real.sqrt ((n - l : ℕ) : ℝ) * oldLayerDecay L h l
    have hr₀ : 0 ≤ r := mul_nonneg (by positivity) (oldLayerDecay_nonneg ..)
    refine (norm_sum_le ..).trans (le_trans (b := ∑ i ∈ S with layer i = l, B i * r)
      (sum_le_sum fun i hi ↦ ?_) ?_)
    · obtain ⟨hi', he⟩ := mem_filter.1 hi
      have hB := (norm_nonneg _).trans (hv i hi' _ (h1 i hi'))
      have hri := hr i hi'
      rw [he] at hri
      exact (hdisc i hi').trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hri hB)
    rw [← sum_mul]
    refine (mul_le_mul_of_nonneg_right (hc _ hl₀) hr₀).trans ?_
    have hd := mul_le_mul_of_nonneg_left (weighted_layer_decay hL hh hl₀) (mul_nonneg hA hb)
    unfold K r
    linarith only [hd]
  · have he := sum_range_reflect (fun j ↦ (1 / 2 : ℝ) ^ j) (h + 1)
    rw [Nat.add_sub_cancel] at he
    rw [← mul_sum, he]
    refine (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by unfold K; positivity)).trans_eq ?_
    unfold K
    ring

/-- The large domains below the old order. Bernoulli's inequality turns the
exponential in the geometric scale into a geometric series. -/
theorem sum_far_decay_le {L n h : ℕ} (hL : 2 ≤ L) (hh : h ≤ n) {R : ℝ} (hR : 0 ≤ R)
    (hq : (L : ℝ) ^ 4 * Real.exp (-(R / 2 * (L - 1 : ℝ))) ≤ 1 / 2) :
    ∑ j ∈ range (h + 1), (L : ℝ) ^ (4 * (n - j)) *
      Real.exp (-(R / 2 * (L : ℝ) ^ (h - j))) ≤
      2 * (L : ℝ) ^ (4 * (n - h)) * Real.exp (-(R / 2)) := by
  let K := (L : ℝ) ^ (4 * (n - h)) * Real.exp (-(R / 2))
  refine le_trans (b := ∑ j ∈ range (h + 1), K * (1 / 2) ^ (h - j))
    (sum_le_sum fun j hj ↦ ?_) ?_
  · have hj' := mem_range.1 hj
    rw [show 4 * (n - j) = 4 * (n - h) + 4 * (h - j) by omega, pow_add,
      pow_mul (L : ℝ) 4 (h - j), mul_assoc]
    have h2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    unfold K
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left
      ((Real.pow_mul_exp_neg_mul_pow_le (by positivity) (by positivity)
        (by linarith only [h2] : -1 ≤ (L : ℝ)) (h - j)).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hq _) (Real.exp_nonneg _)
  · have he := sum_range_reflect (fun j ↦ (1 / 2 : ℝ) ^ j) (h + 1)
    rw [Nat.add_sub_cancel] at he
    rw [← mul_sum, he]
    refine (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by unfold K; positivity)).trans_eq ?_
    unfold K
    ring

/-- The factor after summing the shallowest layers tends to zero. The
power in the first summand after paying for the depth is `3r - p₀ - q₀`.
The bound is uniform in the order and in the lattice. -/
theorem forSmall_chain_change (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    (hp : 3 * D.r < D.p₀ + D.q₀) {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      let x := logInv (s.ĝ n)
      K * (x ^ (D.q₁ - D.q₀) * ((L : ℝ) ^ d)⁻¹ + s.ĝ n ^ (1 / 4 : ℝ)) *
        Real.sqrt d * x ^ (10 * D.r) ≤ ε := by
  let a := { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants
  have h₁ : ∀ᶠ x : ℝ in atTop, K * x ^ (3 * D.r - (D.p₀ + D.q₀)) ≤ ε / 2 := by
    have h := (tendsto_rpow_neg_atTop (sub_pos.2 hp)).const_mul K
    rw [mul_zero, neg_sub] at h
    exact h.eventually_le_const (half_pos hε)
  have h₂ : ∀ᶠ x : ℝ in atTop, K * (x ^ (10 * D.r + 1) * Real.exp (-(1 / 8) * x)) ≤ ε / 2 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 * D.r + 1)
      (1 / 8) (by norm_num)).const_mul K
    rw [mul_zero] at h
    exact h.eventually_le_const (half_pos hε)
  refine forSmall_of_eventually D ?_
  filter_upwards [a.eventually_mul_depth_le_rpow hL 1 one_pos,
    a.eventually_forall_log_ref ((eventually_ge_atTop 1).and (h₁.and h₂))]
    with γ hdepth hall S ĝ hs hg hSL n hn N₀ d hd
  obtain ⟨hx, h₁, h₂⟩ := hall hs hg n hn
  have he : d = S.depth a ĝ n := by
    have h' : (S.stepNumbers ĝ).IsDepth D S.toCubeSystem n (S.depthStart n) (S.depth a ĝ n) :=
      ParameterSystem.isDepth_stepNumbers (a := a) (N₀ := N₀) hd.1.1 (one_pos.trans_le hx)
    obtain ⟨h₀, j, hj, rfl⟩ := hd
    obtain ⟨h₁, k, hk, heq⟩ := h'
    rw [heq, h₀.unique h₁, hj.unique hk]
  have hL' : (1 : ℝ) < L := Nat.one_lt_cast.2 hL
  let x := Real.log (ĝ n ^ (-2 : ℤ))
  have hx₀ : 0 < x := one_pos.trans_le hx
  have hsq : Real.sqrt d ≤ x := by
    have h := hdepth hs hg hSL n hn
    rw [one_mul, Real.rpow_one, ← he] at h
    exact Real.sqrt_le_iff.2 ⟨hx₀.le, h.trans (by rw [sq]; exact le_mul_of_one_le_left hx₀.le hx)⟩
  have hpow : ((L : ℝ) ^ d)⁻¹ ≤ x ^ (-D.ν) := by
    obtain ⟨_, j, hj, hmax⟩ := hd
    have h : ((S.L : ℝ) ^ j)⁻¹ ≤ logInv (ĝ n) ^ (-D.ν) := hj.1
    rw [hSL, logInv_eq_log_zpow] at h
    exact (inv_anti₀ (by positivity) (pow_le_pow_right₀ hL'.le (by omega : j ≤ d))).trans h
  have heq : ĝ n ^ (1 / 4 : ℝ) = Real.exp (-(1 / 8) * x) := by
    have ht := eq_exp_logInv (hs.ref_pos hn)
    rw [logInv_eq_log_zpow] at ht
    conv_lhs => rw [ht, ← Real.exp_mul]
    unfold x
    ring_nf
  dsimp only [ParameterSystem.stepNumbers]
  rw [logInv_eq_log_zpow, heq]
  have hm : x ^ (D.q₁ - D.q₀) * x ^ (-D.ν) * x * x ^ (10 * D.r) =
      x ^ (3 * D.r - (D.p₀ + D.q₀)) := by
    rw [← Real.rpow_add hx₀, ← Real.rpow_add_one hx₀.ne', ← Real.rpow_add hx₀]
    congr 1
    unfold ThresholdData.ν
    ring
  calc
    _ ≤ K * (x ^ (D.q₁ - D.q₀) * x ^ (-D.ν) + Real.exp (-(1 / 8) * x)) *
        x * x ^ (10 * D.r) := by gcongr
    _ = K * x ^ (3 * D.r - (D.p₀ + D.q₀)) +
        K * (x ^ (10 * D.r + 1) * Real.exp (-(1 / 8) * x)) := by
      rw [← hm, Real.rpow_add_one hx₀.ne']
      ring
    _ ≤ _ := (add_le_add h₁ h₂).trans_eq (add_halves _)

/-- Both tails of the domain sum in `lem:lumped-oscillation`(6) are uniformly
small. The terms above `h` use the scale count `d` and the terms below use the
geometric decay of `sum_far_decay_le`. -/
theorem forSmall_far_change (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      let h := n - d
      K * (104 * C.R n : ℝ) ^ 4 *
        ((∑ j ∈ range (h + 1), (L : ℝ) ^ (4 * (n - j)) *
          Real.exp (-((C.R h : ℝ) / 2 * (L : ℝ) ^ (h - j)))) +
          d * (L : ℝ) ^ (4 * d) * Real.exp (-(4 * (C.R n : ℝ)))) ≤ ε := by
  let a := { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants
  let p := a.r + |a.depthExponent|
  let B := (2 : ℝ) ^ a.r * L ^ 3
  let A := K * (104 * L : ℝ) ^ 4 * 3 * B ^ 4
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have h₁ := eventually_radius_le (4 * a.r + 4 * p + 1)
    (div_pos hε (by positivity : 0 < A + 1))
  have h₂ := eventually_radius_le 0 (div_pos one_half_pos
    (by positivity : 0 < (L : ℝ) ^ 4 + 1))
  refine forSmall_of_eventually D ?_
  filter_upwards [a.eventually_mul_depth_le_rpow hL 1 one_pos, a.eventually_pow_depth_le hL,
    a.eventually_forall_log_ref ((eventually_ge_atTop 1).and (h₁.and h₂))]
    with γ hdepth hpow hall S ĝ hs hg hSL n hn N₀ d hd
  intro h
  obtain ⟨hx,hfirst,hsecond⟩ := hall hs hg n hn
  let x := Real.log (ĝ n ^ (-2 : ℤ))
  have hx₀ : 0 < x := one_pos.trans_le hx
  have he : d = S.depth a ĝ n := by
    have h' : (S.stepNumbers ĝ).IsDepth D S.toCubeSystem n (S.depthStart n) (S.depth a ĝ n) :=
      ParameterSystem.isDepth_stepNumbers (a := a) (N₀ := N₀) hd.1.1 hx₀
    obtain ⟨h₀, j, hj, rfl⟩ := hd
    obtain ⟨h₁, k, hk, heq⟩ := h'
    rw [heq, h₀.unique h₁, hj.unique hk]
  have hd' := hdepth hs hg hSL n hn
  rw [one_mul, Real.rpow_one, ← he] at hd'
  have hpow' := hpow hs hg hSL n hn
  rw [← he] at hpow'
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₁ := one_le_two.trans hL'
  have hr := a.two_le_r
  have hxR : x ≤ S.R n := (Real.self_le_rpow_of_one_le hx
    (one_le_two.trans hr)).trans (hs.log_rpow_le_R hn)
  have hR := hs.R_le_mul_log_rpow hn (Real.one_le_rpow hx (zero_le_two.trans hr))
  rw [hSL] at hR
  have hhn : h ≤ n := Nat.sub_le ..
  have hRh : x ≤ S.R h := hxR.trans (Nat.cast_le.2 (S.R_anti hhn hn))
  have hq : (L : ℝ) ^ 4 * Real.exp (-((S.R h : ℝ) / 2 * (L - 1 : ℝ))) ≤ 1 / 2 := by
    rw [Real.rpow_zero, mul_one, le_div_iff₀' (by positivity)] at hsecond
    refine le_trans (b := ((L : ℝ) ^ 4 + 1) * Real.exp (-(1 / 2) * x)) ?_ hsecond
    have hr' := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ L - (1 : ℝ) by linarith only [hL'])
      (by positivity : 0 ≤ (S.R h : ℝ) / 2)
    gcongr
    · exact le_add_of_nonneg_right zero_le_one
    · linarith only [hr',hRh]
  have hsum := sum_far_decay_le hL hhn (by positivity) hq
  have hage : n - h ≤ d := by unfold h; omega
  have hpow₁ : (L : ℝ) ^ (4 * (n - h)) ≤ (B * x ^ p) ^ 4 := by
    rw [mul_comm 4, pow_mul]
    exact pow_le_pow_left₀ (by positivity) ((pow_le_pow_right₀ hL₁ hage).trans hpow') _
  have hpow₂ : (L : ℝ) ^ (4 * d) ≤ (B * x ^ p) ^ 4 := by
    rw [mul_comm 4, pow_mul]
    exact pow_le_pow_left₀ (by positivity) hpow' _
  have ht : 2 * (L : ℝ) ^ (4 * (n - h)) * Real.exp (-(S.R h / 2 : ℝ)) +
      d * (L : ℝ) ^ (4 * d) * Real.exp (-(4 * (S.R n : ℝ))) ≤
      3 * x * (B * x ^ p) ^ 4 * Real.exp (-(1 / 2) * x) := by
    rw [show 3 * x = 2 * x + x by ring, add_mul, add_mul]
    have h2 : 2 ≤ 2 * x := le_mul_of_one_le_right zero_le_two hx
    have h3 : -(4 * (S.R n : ℝ)) ≤ -(1 / 2) * x := by linarith only [hxR,hx₀]
    have h4 : -(S.R h / 2 : ℝ) ≤ -(1 / 2) * x := by linarith only [hRh]
    gcongr
  refine le_trans (b := K * (104 * (L * x ^ a.r) : ℝ) ^ 4 *
    (3 * x * (B * x ^ p) ^ 4 * Real.exp (-(1 / 2) * x))) ?_ ?_
  · exact mul_le_mul (by gcongr) ((add_le_add_left hsum _).trans ht)
      (by positivity) (by positivity)
  · rw [le_div_iff₀' (by positivity)] at hfirst
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (a := A) zero_le_one) (by positivity)) hfirst)
    rw [Real.rpow_add_one hx₀.ne', Real.rpow_add hx₀ (4 * a.r) (4 * p),
      mul_comm 4 a.r, mul_comm 4 p,
      Real.rpow_mul hx₀.le a.r, Real.rpow_mul hx₀.le p, Real.rpow_ofNat, Real.rpow_ofNat]
    unfold A x
    ring

end LumpedOscillation

end CoreLean.WilsonLoop

end
