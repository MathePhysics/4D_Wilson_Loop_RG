module

public import CoreLean.WilsonLoop.Core.LumpedOscillationTransport
public import CoreLean.WilsonLoop.Core.RotatedPair
public import CoreLean.WilsonLoop.Core.StageCascadeStep

/-!
# Rotation radii in a treated component

Core, the remark after `lem:component-rotation`. Each scale costs a factor two
for the rotation and at most two for the comparison of the couplings.
The old layer decay pays both factors below the old order.
-/

@[expose] public section

noncomputable section

open Filter

namespace CoreLean.WilsonLoop.ComponentRotation

private theorem coupling_at_layer {D : ThresholdData} {C : CubeSystem} {s : StepNumbers}
    (hs : s.IsAdmissible D C) {i n : ℕ} (hi : i ≤ n) (hn : n ≤ C.k) :
    s.ĝ n ≤ 2 ^ (n - i) * s.ĝ i := by
  induction n, hi using Nat.le_induction with
  | base => simp
  | succ n hi ih =>
    have h := hs.ĝ_growth n (n + 1) (Nat.lt_succ_self _) hn
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left, Real.sqrt_one, mul_one] at h
    have hb : 1 + D.β₀ ≤ 2 :=
      le_trans (by linarith only [D.β₀_le] : 1 + D.β₀ ≤ Real.sqrt 2)
        (Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩)
    rw [Nat.succ_sub hi, pow_succ', mul_assoc]
    exact h.trans (mul_le_mul hb (ih (by omega)) (hs.ĝ_pos _ (by omega)).le zero_le_two)

/-- Simultaneous comparison of the coupling and the margin. The radius
may use the coupling at the preceding order. -/
private theorem layer_transfer {D : ThresholdData} {C : CubeSystem} {s : StepNumbers}
    (hs : s.IsAdmissible D C) {L n d i j l m : ℕ} (hL : 1 < L)
    (hn : n ≤ C.k) (hj : j ≤ n) (hi : i ≤ j) (hl : l ≤ i)
    (hm : m ≤ i) (hm' : i ≤ m + 1) {b a : ℝ} (hb : 0 ≤ b) (_ha : 0 ≤ a)
    (h : 32 * 4 ^ d * b ≤ a * s.ĝ n) :
    b * oldLayerDecay L (n - d) l ≤ a * s.ĝ m * 2⁻¹ ^ (j - i) := by
  have hg := hs.ĝ_pos n hn
  have hg' := hs.ĝ_pos m (by omega)
  have hdec := oldLayerDecay_nonneg L (n - d) l
  have hpow : (2 : ℝ) ^ (j - i) * 2 ^ (n - m) * oldLayerDecay L (n - d) l ≤
      32 * 4 ^ d := by
    rw [← pow_add]
    calc
      _ ≤ (2 : ℝ) ^ (1 + 2 * d + 2 * (n - d - i)) * oldLayerDecay L (n - d) l :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) hdec
      _ = 2 * 4 ^ d * (4 ^ (n - d - i) * oldLayerDecay L (n - d) l) := by
        rw [pow_add, pow_add, pow_one, pow_mul, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num,
          mul_assoc (2 * 4 ^ d)]
      _ ≤ _ := (mul_le_mul_of_nonneg_left (four_pow_mul_oldLayerDecay_le hL hl (n - d))
        (by positivity : (0 : ℝ) ≤ 2 * 4 ^ d)).trans_eq (by ring)
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hg
  calc
    _ ≤ b * oldLayerDecay L (n - d) l * 2 ^ (j - i) * (2 ^ (n - m) * s.ĝ m) :=
      mul_le_mul_of_nonneg_left (coupling_at_layer hs (by omega) hn) (by positivity)
    _ = (2 ^ (j - i) * 2 ^ (n - m) * oldLayerDecay L (n - d) l) * b * s.ĝ m := by ring
    _ ≤ a * s.ĝ n * s.ĝ m :=
      mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hpow hb).trans h) hg'.le
    _ = _ := by ring

private theorem forSmall_depth_product (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    (p : ℝ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ForSmall D fun s C => C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      1 ≤ logInv (s.ĝ n) ∧
      A * 4 ^ d * s.ĝ n * logInv (s.ĝ n) ^ p ≤ ε := by
  let a := { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants
  obtain ⟨u, _, hu⟩ := a.exists_eventually_pow_depth_succ_le hL (by norm_num : (1 : ℝ) ≤ 4)
  refine forSmall_of_eventually D ?_
  filter_upwards [hu, a.eventually_forall_log_ref ((eventually_ge_atTop 1).and
    (eventually_radius_le (u * 2 + p) (div_pos hε hA)))] with γ hpow hall S ĝ hs hg hSL n hn N₀ d hd
  obtain ⟨hx, hsmall⟩ := hall hs hg n hn
  have h' : (S.stepNumbers ĝ).IsDepth D S.toCubeSystem n (S.depthStart n) (S.depth a ĝ n) :=
    ParameterSystem.isDepth_stepNumbers (a := a) (N₀ := N₀) hd.1.1 (one_pos.trans_le hx)
  obtain ⟨h₀,j,hj,he⟩ := hd
  obtain ⟨h₁,k,hk,heq⟩ := h'
  have hd : d = S.depth a ĝ n := by rw [he, heq, h₀.unique h₁, hj.unique hk]
  let x := Real.log (ĝ n ^ (-2 : ℤ))
  have hx₀ : 0 < x := one_pos.trans_le hx
  have hg₀ := hs.ref_pos hn
  have h₄ : (4 : ℝ) ^ d ≤ (x ^ u) ^ 2 := by
    rw [hd]
    exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (Nat.le_succ _)).trans
      (hpow hs hg hSL n hn)
  rw [ParameterSystem.stepNumbers_ĝ, logInv_eq_log_zpow]
  refine ⟨hx, ?_⟩
  have he : ĝ n = Real.exp (-(1 / 2) * x) := by
    simpa only [logInv_eq_log_zpow] using eq_exp_logInv hg₀
  calc
    _ ≤ A * (x ^ u) ^ 2 * ĝ n * x ^ p := by change A * _ * _ * x ^ p ≤ _; gcongr
    _ = A * (Real.exp (-(1 / 2) * x) * x ^ (u * 2 + p)) := by
      rw [← he, Real.rpow_add hx₀, Real.rpow_mul hx₀.le, Real.rpow_two]; ring
    _ ≤ _ := (le_div_iff₀' hA).1 hsmall

/-- The room in `eq:component-rotation-room` for every old layer, with
`l = 0` allowed for `i = 1`. Outside the inner region take `l = i ≥ n - d`. -/
theorem forSmall_component_rotation (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    (hp : 0 < D.p₀) (hq : 0 ≤ D.q₀) (hq' : D.q₁ = D.q₀)
    {cθ K B : ℝ} (hc : 0 < cθ) (hK : 0 ≤ K) (hB : 0 ≤ B) (p : ℝ) :
    ForSmall D fun s C => C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      ∀ E : ℝ, E ≤ B * s.ĝ n * logInv (s.ĝ n) ^ p →
      ∀ i j l : ℕ, 1 ≤ i → i ≤ j → j ≤ n → l ≤ i →
        K * oldLayerDecay L (n - d) l * E ≤
          7 / 8 * s.turnRadius C.k cθ i * 2⁻¹ ^ (j - i) := by
  have hA := D.A₀_pos
  let A := 32 * K * B * D.A₀
  have hA' : 0 ≤ A := by unfold A; positivity
  obtain ⟨γ₀,h₀,h₁,H⟩ := (forSmall_depth_product D hL (p + D.p₀)
    (show 0 < A + 1 by positivity) (show 0 < 7 / 8 * cθ by positivity)).and
      (forSmall_basic D hp hq hq' one_pos 0)
  refine ⟨γ₀,h₀,h₁,?_⟩
  intro γ hγ hγ' s C hs hCL n hn N₀ d hd E he i j l hi hij hj hl
  obtain ⟨hnum,hpos,_,hmono,_⟩ := H γ hγ hγ' hs
  obtain ⟨hx, hsm⟩ := hnum hCL n hn N₀ d hd
  let x := logInv (s.ĝ n)
  let b := K * (B * s.ĝ n * x ^ p)
  have hx₀ : 0 < x := one_pos.trans_le hx
  have hg := hs.ĝ_pos n hn
  have hb : 0 ≤ b := by unfold b; positivity
  have he₀ := (hpos n hn).2.2.1
  have hm : i - 1 ≤ C.k := by omega
  have hei := (hpos _ hm).2.2.1
  have ht : 32 * 4 ^ d * (b * s.ε n) ≤ 7 / 8 * cθ * s.ĝ n := by
    calc
      _ = A * 4 ^ d * s.ĝ n * x ^ (p + D.p₀) * s.ĝ n := by
        rw [Real.rpow_add hx₀, show s.ε n = D.A₀ * s.ĝ n * x ^ D.p₀ from hs.ε_eq n hn]
        unfold A b
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (show A ≤ A + 1 by linarith) (by positivity)) hg.le) (by positivity)).trans hsm) hg.le
  have hdec := oldLayerDecay_nonneg L (n - d) l
  rw [StepNumbers.turnRadius, min_eq_left hm, ← mul_div_assoc, div_mul_eq_mul_div,
    le_div_iff₀ hei]
  calc
    _ ≤ K * oldLayerDecay L (n - d) l * (B * s.ĝ n * x ^ p) * s.ε (i - 1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hei.le
    _ = b * s.ε (i - 1) * oldLayerDecay L (n - d) l := by unfold b; ring
    _ ≤ b * s.ε n * oldLayerDecay L (n - d) l := by
      gcongr; exact hmono _ _ (by omega) hn
    _ ≤ 7 / 8 * cθ * s.ĝ (i - 1) * 2⁻¹ ^ (j - i) :=
      layer_transfer hs hL hn hj hij hl (by omega) (by omega) (by positivity) (by positivity) ht
    _ ≤ _ := by
      rw [mul_assoc (7 / 8 : ℝ)]
      gcongr
      exact hs.ĝ_le_g _ hm

private theorem forSmall_anchor_tail (D : ThresholdData) {δ : ℝ} (hδ : 0 < δ) (p : ℕ) :
    ForSmall D fun s C => ∀ n ≤ C.k, 0 < n → ∀ d : ℕ, 1 ≤ d →
      Real.exp (-(δ * C.R (n - d + 1))) ≤ s.ĝ n ^ p := by
  let a := { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants
  refine forSmall_of_eventually D ?_
  filter_upwards [a.eventually_forall_log_ref ((eventually_ge_atTop 1).and
    (eventually_ge_atTop ((p : ℝ) / 2 / δ)))] with γ hall S ĝ hs hg n hn hz d hd
  obtain ⟨hx,hp⟩ := hall hs hg n hn
  let x := Real.log (ĝ n ^ (-2 : ℤ))
  have hx₀ : 0 < x := one_pos.trans_le hx
  have hR : x ^ 2 ≤ (S.R (n - d + 1) : ℝ) := by
    rw [← Real.rpow_two]
    exact (Real.rpow_le_rpow_of_exponent_le hx a.two_le_r).trans
      ((hs.log_rpow_le_R hn).trans (Nat.cast_le.2 (S.R_anti (by omega) hn)))
  have hm : (p : ℝ) / 2 * x ≤ δ * (S.R (n - d + 1) : ℝ) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hR hδ.le)
    rw [sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀' hδ).1 hp) hx₀.le
  have he : ĝ n = Real.exp (-(1 / 2) * x) := by
    simpa only [logInv_eq_log_zpow] using eq_exp_logInv (hs.ref_pos hn)
  rw [ParameterSystem.stepNumbers_ĝ, he, ← Real.exp_nat_mul]
  exact Real.exp_le_exp.2 (by linarith only [hm])

/-- The anchor radius of `eq:anchor-rotation` and the fraction of the radii
used by the twist. The exponent `p` of the remaining room is arbitrary. -/
theorem forSmall_anchor_rotation (D : ThresholdData) {L : ℕ} (hL : 1 < L)
    (hq : 0 ≤ D.q₀) (hq' : D.q₁ = D.q₀) {f c B δ : ℝ}
    (hf : 0 < f) (hc : 0 < c) (hB : 0 ≤ B) (hδ : 0 < δ) (p : ℕ) :
    ForSmall D fun s C => C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d →
      ∀ m j : ℕ, m ≤ j → j ≤ n → ∀ R : EvaluationRadii,
      R.ρ₀ m = s.α₀ m / f → R.ρ₁ m = s.α₁ m / f → R.ρ₂ m = c * R.ρ₀ m →
      ∀ ν : ℝ, ν ≤ B * Real.exp (-(δ * C.R (n - d + 1))) * oldLayerDecay L (n - d) m →
        8 * ν ≤ 7 / 8 * (C.anchorConst * R.ρ₂ m) * 2⁻¹ ^ (j - m) ∧
        R.rotationMargin m (8 * ν) ≤ s.ĝ n ^ p := by
  let a := ((L : ℝ) ^ 2 * 2 ^ 14 * 2 ^ 7)⁻¹
  let T : ℝ := 2 * 2 ^ 14 * 2 ^ 7
  let τ := min (7 / 8 * a * c * D.Cα₀ / f) (D.Cα₁ / f / T)
  have ha : 0 < a := by unfold a; positivity
  have hT : 0 < T := by unfold T; positivity
  have h₀ := D.Cα₀_pos
  have h₁ := D.Cα₁_pos
  have ht : 0 < τ := by unfold τ; positivity
  obtain ⟨γ₀,hγ₀,hγ₁,H⟩ := (forSmall_depth_product D hL 0
    (show 0 < 32 * (8 * B) + 1 by positivity) ht).and (forSmall_anchor_tail D hδ (p + 2))
  refine ⟨γ₀,hγ₀,hγ₁,?_⟩
  intro γ hγ hγ' s C hs hCL n hn N₀ d hd m j hm hj R hr₀ hr₁ hr₂ ν hν
  obtain ⟨hnum,hsmall⟩ := H γ hγ hγ' hs
  obtain ⟨hx, hu⟩ := hnum hCL n hn N₀ d hd
  have hn' := hd.1.1.1
  have hn'' := hd.1.1.2.1
  have hd' : 1 ≤ d := by obtain ⟨_,_,_,rfl⟩ := hd; omega
  have htail := hsmall n hn (by omega) d hd'
  have hg := hs.ĝ_pos n hn
  have hg₁ : s.ĝ n ≤ 1 := (hs.ĝ_le n hn).trans (hγ'.trans hγ₁.le)
  have hmn := hm.trans hj
  have hgm := hs.ĝ_pos m (hmn.trans hn)
  have hxm := hx.trans (hs.logInv_le hmn hn)
  rw [Real.rpow_zero, mul_one] at hu
  let b := 8 * B * Real.exp (-(δ * C.R (n - d + 1)))
  have hb : 0 ≤ b := by unfold b; positivity
  have hsize : 32 * 4 ^ d * b ≤ τ * s.ĝ n ^ p * s.ĝ n := by
    calc
      _ ≤ 32 * 4 ^ d * (8 * B * s.ĝ n ^ (p + 2)) := by unfold b; gcongr
      _ = (32 * (8 * B) * 4 ^ d * s.ĝ n) * s.ĝ n ^ p * s.ĝ n := by rw [pow_add]; ring
      _ ≤ _ := by
        have h' : 32 * (8 * B) * 4 ^ d * s.ĝ n ≤ τ := by
          refine le_trans ?_ hu
          gcongr; linarith
        gcongr
  have hdec := oldLayerDecay_nonneg L (n - d) m
  have hv : 8 * ν ≤ τ * s.ĝ n ^ p * s.ĝ m * 2⁻¹ ^ (j - m) := by
    refine (mul_le_mul_of_nonneg_left hν (by norm_num : (0 : ℝ) ≤ 8)).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact layer_transfer hs hL hn hj hm le_rfl le_rfl (by omega) hb (by positivity) hsize
  have hρ : C.anchorConst = a := by rw [CubeSystem.anchorConst, hCL]
  constructor
  · rw [hr₂,hr₀,hρ,show s.α₀ m = D.Cα₀ * s.ĝ m * logInv (s.ĝ m) ^ D.q₀ from
      hs.α₀_eq _ (hmn.trans hn)]
    refine hv.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    calc
      _ ≤ 7 / 8 * a * c * D.Cα₀ / f * s.ĝ m := mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right ht.le (pow_le_one₀ hg.le hg₁)).trans (min_le_left _ _)) hgm.le
      _ = 7 / 8 * (a * (c * (D.Cα₀ * s.ĝ m * 1 / f))) := by ring
      _ ≤ _ := by gcongr; exact Real.one_le_rpow hxm hq
  · rw [EvaluationRadii.rotationMargin, div_le_iff₀ (R.ρ₁_pos m), hr₁,
      show s.α₁ m = D.Cα₁ * s.ĝ m * logInv (s.ĝ m) ^ D.q₁ from hs.α₁_eq _ (hmn.trans hn)]
    have hν' := hv.trans (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)))
    calc
      _ ≤ T * (τ * s.ĝ n ^ p * s.ĝ m) := mul_le_mul_of_nonneg_left hν' hT.le
      _ = s.ĝ n ^ p * ((T * τ) * s.ĝ m) := by ring
      _ ≤ s.ĝ n ^ p * (D.Cα₁ / f * s.ĝ m) := by
        gcongr
        exact (le_div_iff₀' hT).1 (min_le_right _ _)
      _ = s.ĝ n ^ p * (D.Cα₁ * s.ĝ m * 1 / f) := by ring
      _ ≤ _ := by gcongr; exact Real.one_le_rpow hxm (hq'.symm ▸ hq)

end CoreLean.WilsonLoop.ComponentRotation

end
