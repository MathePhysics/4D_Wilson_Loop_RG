module

public import CoreLean.WilsonLoop.Core.StepArgNums
public import CoreLean.WilsonLoop.Core.StepBoundaryNums
public import CoreLean.WilsonLoop.Core.StepTurnRadii

@[expose] public section

/-!
# Statements for All Systems of Parameters with a Small Coupling

* `ForSmall D P`: the statement `P` holds for every admissible system of parameters with the numbers `D` and a small `γ`; the bound of `γ` depends on `D` and on the numbers in `P`, and not on the cube
  system. Finitely many such statements hold together (`ForSmall.and`). The theorems `exists_gamma_…` are statements of this form.
* `forSmall_basic`: the numbers of a system are positive and small, the thresholds `ε_j` increase, `ε_{j+1} ≤ 2ε_j`, and the numbers `R_j` are large.
* `forSmall_field`: the bound of the boundary fields with the decay over the collar is smaller than their radii.
* `sum_layer_weights_le`, `mul_sq_le_of_double`: the sums of the thresholds over the scales with the weights of the layers.
-/

open Set Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The statement `P` holds for every admissible system of parameters with a small `γ`.** -/
def ForSmall (D : ThresholdData) (P : StepNumbers → CubeSystem → Prop) : Prop :=
  ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → P s C

theorem ForSmall.and {D : ThresholdData} {P Q : StepNumbers → CubeSystem → Prop} (h : ForSmall D P) (h' : ForSmall D Q) : ForSmall D fun s C => P s C ∧ Q s C := by
  obtain ⟨γ₁, h0, h1, H⟩ := h
  obtain ⟨γ₂, h0', -, H'⟩ := h'
  exact ⟨min γ₁ γ₂, lt_min h0 h0', (min_le_left _ _).trans_lt h1, fun γ hγ h5 _ _ hs => ⟨H γ hγ (h5.trans (min_le_left _ _)) hs, H' γ hγ (h5.trans (min_le_right _ _)) hs⟩⟩

theorem ForSmall.mono {D : ThresholdData} {P Q : StepNumbers → CubeSystem → Prop} (h : ForSmall D P) (hPQ : ∀ s C, P s C → Q s C) : ForSmall D Q := by
  obtain ⟨γ₁, h0, h1, H⟩ := h
  exact ⟨γ₁, h0, h1, fun γ hγ h5 _ _ hs => hPQ _ _ (H γ hγ h5 hs)⟩

/-- **The numbers of a system with a small coupling**: they are positive and at most `τ`, the thresholds `ε_j` increase and at most double, and `R_j ≥ R`. -/
theorem forSmall_basic (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₀ : 0 ≤ D.q₀) (hq₁ : D.q₁ = D.q₀) {τ : ℝ} (hτ : 0 < τ) (R : ℕ) : ForSmall D fun s C =>
    (∀ j ≤ C.k, 0 < s.ĝ j ∧ 0 < s.g j ∧ 0 < s.ε j ∧ 0 < s.ϑ j ∧ 0 < s.α₀ j ∧ 0 < s.α₁ j) ∧
    (∀ j ≤ C.k, s.ĝ j ≤ τ ∧ s.ε j ≤ τ ∧ s.ϑ j ≤ τ ∧ s.α₀ j ≤ τ ∧ s.α₁ j ≤ τ) ∧
    (∀ i j, i ≤ j → j ≤ C.k → s.ε i ≤ s.ε j) ∧ (∀ j < C.k, s.ε (j + 1) ≤ 2 * s.ε j) ∧ ∀ j ≤ C.k, R ≤ C.R j := by
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  have hC₀ := D.Cα₀_pos
  have hC₁ := D.Cα₁_pos
  have e1 : ∀ {c p : ℝ}, 0 < c → ∀ᶠ ℓ : ℝ in atTop, c * (Real.exp (-(1 / 2) * ℓ) * ℓ ^ p) ≤ τ := fun {c p} hc => by
    filter_upwards [eventually_radius_le p (div_pos hτ hc)] with ℓ h
    exact (le_div_iff₀' hc).1 h
  obtain ⟨γ₁, hγ₁, hγ₁1, H⟩ := exists_gamma_of_eventually ((((e1 (p := D.p₀) hA₀).and (e1 (p := D.p₀) hA₁)).and ((e1 (p := D.q₀) hC₀).and (e1 (p := D.q₀) hC₁))).and
    ((e1 (p := 0) one_pos).and ((eventually_ge_atTop (1 : ℝ)).and (eventually_ge_atTop (R : ℝ)))))
  refine ⟨min γ₁ (Real.exp (-D.p₀)), lt_min hγ₁ (Real.exp_pos _), (min_le_left _ _).trans_lt hγ₁1, fun γ hγ h5 s C hs => ?_⟩
  have hγ1 : γ < 1 := (h5.trans (min_le_left _ _)).trans_lt hγ₁1
  have hγp : γ ≤ Real.exp (-D.p₀) := h5.trans (min_le_right _ _)
  have hg : ∀ j ≤ C.k, 0 < s.ĝ j := hs.ĝ_pos
  have key : ∀ j ≤ C.k, _ := fun j hj => H (s.ĝ j) (hg j hj) ((hs.ĝ_le j hj).trans (h5.trans (min_le_left _ _)))
  have hℓ : ∀ j ≤ C.k, 1 ≤ logInv (s.ĝ j) := fun j hj => (key j hj).2.2.1
  have hε : ∀ j ≤ C.k, s.ε j = D.A₀ * s.ĝ j * logInv (s.ĝ j) ^ D.p₀ := hs.ε_eq
  have hϑ : ∀ j ≤ C.k, s.ϑ j = D.A₁ * s.ĝ j * logInv (s.ĝ j) ^ D.p₀ := fun j hj => by
    have h1 : s.ϑ j = D.A₁ / D.A₀ * s.ε j := hs.ϑ_eq j hj
    rw [h1, hε j hj]; field_simp
  have hα₀ : ∀ j ≤ C.k, s.α₀ j = D.Cα₀ * s.ĝ j * logInv (s.ĝ j) ^ D.q₀ := hs.α₀_eq
  have hα₁ : ∀ j ≤ C.k, s.α₁ j = D.Cα₁ * s.ĝ j * logInv (s.ĝ j) ^ D.q₀ := hq₁ ▸ hs.α₁_eq
  have hx : ∀ j ≤ C.k, Real.exp (-(1 / 2) * logInv (s.ĝ j)) = s.ĝ j := fun j hj => (eq_exp_logInv (hg j hj)).symm
  have hr : ∀ (p : ℝ), ∀ j ≤ C.k, 0 < logInv (s.ĝ j) ^ p := fun p j hj => Real.rpow_pos_of_pos (zero_lt_one.trans_le (hℓ j hj)) p
  refine ⟨fun j hj => ⟨hg j hj, (hg j hj).trans_le (hs.ĝ_le_g j hj), ?_, ?_, ?_, ?_⟩, fun j hj => ⟨?_, ?_, ?_, ?_, ?_⟩, fun i j hij hj => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [hε j hj]; exact mul_pos (mul_pos hA₀ (hg j hj)) (hr _ j hj)
  · rw [hϑ j hj]; exact mul_pos (mul_pos hA₁ (hg j hj)) (hr _ j hj)
  · rw [hα₀ j hj]; exact mul_pos (mul_pos hC₀ (hg j hj)) (hr _ j hj)
  · rw [hα₁ j hj]; exact mul_pos (mul_pos hC₁ (hg j hj)) (hr _ j hj)
  · have h := (key j hj).2.1
    rwa [hx j hj, Real.rpow_zero, mul_one, one_mul] at h
  · have h := (key j hj).1.1.1
    rwa [hx j hj, ← mul_assoc, ← hε j hj] at h
  · have h := (key j hj).1.1.2
    rwa [hx j hj, ← mul_assoc, ← hϑ j hj] at h
  · have h := (key j hj).1.2.1
    rwa [hx j hj, ← mul_assoc, ← hα₀ j hj] at h
  · have h := (key j hj).1.2.2
    rwa [hx j hj, ← mul_assoc, ← hα₁ j hj] at h
  · rw [hε i (hij.trans hj), hε j hj]
    exact hs.radius_mono hγ1 hA₀.le hp₀.le hγp hij hj
  · have h1 : s.ĝ (j + 1) ≤ 2 * s.ĝ j := by
      have h2 := hs.ĝ_growth j (j + 1) (Nat.lt_succ_self j) hj
      have h3 : (((j + 1 : ℕ) : ℝ) - j) = 1 := by push_cast; ring
      rw [h3, Real.sqrt_one, mul_one] at h2
      have h4 : (1 + D.β₀) ≤ 2 := by
        have h5 := D.β₀_le
        have h6 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
        linarith only [h5, h6]
      exact h2.trans (mul_le_mul_of_nonneg_right h4 (hg j hj.le).le)
    have h2 : logInv (s.ĝ (j + 1)) ≤ logInv (s.ĝ j) := by
      rw [logInv_eq, logInv_eq]
      have h3 := Real.log_le_log (hg j hj.le) (hs.ĝ_mono j hj)
      linarith only [h3]
    have h3 := Real.rpow_le_rpow (zero_le_one.trans (hℓ (j + 1) hj)) h2 hp₀.le
    rw [hε (j + 1) hj, hε j hj.le, show 2 * (D.A₀ * s.ĝ j * logInv (s.ĝ j) ^ D.p₀) = D.A₀ * (2 * s.ĝ j) * logInv (s.ĝ j) ^ D.p₀ by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hA₀.le) h3 (hr _ _ hj).le (mul_pos hA₀ (mul_pos two_pos (hg j hj.le))).le
  · have h1 : logInv (s.ĝ j) ^ D.r ≤ (C.R j : ℝ) := by
      rw [CubeSystem.R, Nat.cast_pow]; exact (hs.R_least j hj).1
    have h2 : logInv (s.ĝ j) ≤ logInv (s.ĝ j) ^ D.r := by
      have h3 := Real.rpow_le_rpow_of_exponent_le (hℓ j hj) ((by norm_num : (1 : ℝ) ≤ 2).trans D.two_le_r)
      rwa [Real.rpow_one] at h3
    exact_mod_cast ((key j hj).2.2.2.trans h2).trans h1

/-- **The bound of the boundary fields with the decay over the collar** is smaller than a half of their radii `𝔡_i`. -/
theorem forSmall_field (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₀ : 0 ≤ D.q₀) (hq₁ : D.q₁ = D.q₀) {K δ ch : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) (hch : 0 < ch) : ForSmall D fun s C =>
    ∀ i, 1 ≤ i → i ≤ C.k → K * Real.exp (-(δ * (C.M₂ * C.R i))) < s.bdFieldRadius C.k ch i / 2 := by
  obtain ⟨τ, hτ, hτ1, hτK⟩ : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 ∧ 2 * K * τ < ch :=
    ⟨min 1 (ch / (2 * K + 1) / 2), lt_min one_pos (by positivity), min_le_left _ _, by
      have h1 : 0 < 2 * K + 1 := by positivity
      have h2 : 2 * K * min 1 (ch / (2 * K + 1) / 2) ≤ (2 * K + 1) * (ch / (2 * K + 1) / 2) := mul_le_mul (by linarith only []) (min_le_right _ _) (by positivity) h1.le
      have h3 : (2 * K + 1) * (ch / (2 * K + 1) / 2) = ch / 2 := by field_simp
      linarith only [h2, h3, hch]⟩
  obtain ⟨γ₁, hγ₁, hγ₁1, H₁⟩ := forSmall_basic D hp₀ hq₀ hq₁ hτ 1
  obtain ⟨γ₂, hγ₂, -, H₂⟩ := exists_gamma_of_eventually ((eventually_ge_atTop (2 : ℝ)).and (eventually_ge_atTop (8 / δ)))
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, (min_le_left _ _).trans_lt hγ₁1, fun γ hγ h5 s C hs i h1 hi => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  obtain ⟨hpos, hle, -⟩ := H₁ γ hγ (h5.trans (min_le_left _ _)) hs
  obtain ⟨g1, g2, g3, -⟩ := hpos n (Nat.le_of_succ_le hi)
  obtain ⟨l1, l2, -⟩ := hle n (Nat.le_of_succ_le hi)
  obtain ⟨k1, k2⟩ := H₂ (s.ĝ (n + 1)) (hs.ĝ_pos _ hi) ((hs.ĝ_le _ hi).trans (h5.trans (min_le_right _ _)))
  have hc := (hs.exp_collar_le hδ hi k1 k2).2
  have e : Real.exp (-1 * logInv (s.ĝ n)) = s.ĝ n ^ 2 := by
    conv_rhs => rw [eq_exp_logInv g1, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  rw [e] at hc
  have hM : Real.exp (-(δ * (C.M₂ * C.R (n + 1)))) ≤ Real.exp (-(δ * C.R (n + 1))) := by
    refine Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left ?_ hδ.le))
    have h2 : (1 : ℝ) ≤ C.M₂ := by exact_mod_cast Nat.pos_of_ne_zero (pow_ne_zero _ C.L_pos.ne')
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) h2
  have hR : s.bdFieldRadius C.k ch (n + 1) = ch * s.g n ^ 2 / s.ε n := by
    rw [StepNumbers.bdFieldRadius, Nat.add_sub_cancel, min_eq_left (Nat.le_of_succ_le hi)]
  have hgg : s.ĝ n ^ 2 ≤ s.g n ^ 2 := pow_le_pow_left₀ g1.le (hs.ĝ_le_g n (Nat.le_of_succ_le hi)) 2
  have hg1 : s.ĝ n ^ 2 ≤ 1 := pow_le_one₀ g1.le (l1.trans hτ1)
  have hg2 : 0 < s.ĝ n ^ 2 := pow_pos g1 2
  rw [hR]
  calc K * Real.exp (-(δ * (C.M₂ * C.R (n + 1)))) ≤ K * (1 * s.ĝ n ^ 2) := mul_le_mul_of_nonneg_left ((hM.trans hc).trans (mul_le_mul_of_nonneg_right hg1 hg2.le)) hK
    _ < ch * s.g n ^ 2 / s.ε n / 2 := by
      rw [one_mul, div_div, lt_div_iff₀ (by positivity)]
      calc K * s.ĝ n ^ 2 * (s.ε n * 2) = (2 * K * s.ε n) * s.ĝ n ^ 2 := by ring
        _ ≤ (2 * K * τ) * s.ĝ n ^ 2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l2 (by positivity)) hg2.le
        _ < ch * s.ĝ n ^ 2 := mul_lt_mul_of_pos_right hτK hg2
        _ ≤ ch * s.g n ^ 2 := mul_le_mul_of_nonneg_left hgg hch.le

open Finset in
/-- **The bounds of the background in the layers are multiples of the thresholds**: a sequence which at most doubles from one scale to the next, summed with the weights `Λ^{-(i-l-1)}`, `Λ ≥ 4`. -/
theorem sum_layer_weights_le {ε : ℕ → ℝ} {k : ℕ} (h0 : ∀ j ≤ k, 0 ≤ ε j) (h2 : ∀ j < k, ε (j + 1) ≤ 2 * ε j) {Λ : ℝ} (hΛ : 4 ≤ Λ) {l m : ℕ} (hlm : l ≤ m) (hm : m ≤ k) :
    ∑ i ∈ Ico l m, (Λ ^ (i - l - 1))⁻¹ * ε i ≤ 8 * ε l := by
  have hg : ∀ d, l + d ≤ k → ε (l + d) ≤ 2 ^ d * ε l := fun d => by
    induction d with
    | zero => intro _; rw [pow_zero, one_mul, add_zero]
    | succ d ih =>
      intro hd
      have h3 := h2 (l + d) hd
      have h4 := ih (Nat.le_of_succ_le hd)
      rw [pow_succ', mul_assoc]
      exact h3.trans (mul_le_mul_of_nonneg_left h4 zero_le_two)
  have hl0 := h0 l (hlm.trans hm)
  have ht : ∀ d, l + d ≤ k → (Λ ^ (d - 1))⁻¹ * ε (l + d) ≤ (1 / 2) ^ d * (4 * ε l) := fun d hd => by
    have hw : (Λ ^ (d - 1))⁻¹ * 2 ^ d ≤ (1 / 2) ^ d * 4 := by
      rcases d with _ | d
      · norm_num
      · rw [Nat.add_sub_cancel]
        have h5 : (Λ ^ d)⁻¹ ≤ ((4 : ℝ) ^ d)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hΛ d)
        refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans (le_of_eq ?_)
        rw [show (4 : ℝ) ^ d = 2 ^ d * 2 ^ d by rw [← mul_pow]; norm_num, one_div, inv_pow, pow_succ]
        field_simp
        norm_num
    calc (Λ ^ (d - 1))⁻¹ * ε (l + d) ≤ (Λ ^ (d - 1))⁻¹ * (2 ^ d * ε l) := mul_le_mul_of_nonneg_left (hg d hd) (by positivity)
      _ = (Λ ^ (d - 1))⁻¹ * 2 ^ d * ε l := (mul_assoc _ _ _).symm
      _ ≤ (1 / 2) ^ d * 4 * ε l := mul_le_mul_of_nonneg_right hw hl0
      _ = _ := mul_assoc _ _ _
  rw [sum_Ico_eq_sum_range]
  calc ∑ d ∈ range (m - l), (Λ ^ (l + d - l - 1))⁻¹ * ε (l + d) ≤ ∑ d ∈ range (m - l), (1 / 2 : ℝ) ^ d * (4 * ε l) := sum_le_sum fun d hd => by
        rw [Nat.add_sub_cancel_left]
        exact ht d (by have := mem_range.1 hd; omega)
    _ = (∑ d ∈ range (m - l), (1 / 2 : ℝ) ^ d) * (4 * ε l) := (sum_mul _ _ _).symm
    _ ≤ 2 * (4 * ε l) := mul_le_mul_of_nonneg_right (sum_geometric_two_le _) (by positivity)
    _ = 8 * ε l := by ring

/-- A sequence which at most doubles from one scale to the next decreases after the multiplication by `L^{-2i}`. -/
theorem mul_sq_le_of_double {ε : ℕ → ℝ} {k : ℕ} (h2 : ∀ j < k, ε (j + 1) ≤ 2 * ε j) {q : ℕ → ℝ} (hq0 : ∀ j, 0 ≤ q j) (hq : ∀ j, 2 * q (j + 1) ≤ q j) (h0 : ∀ j ≤ k, 0 ≤ ε j) {l i : ℕ} (hli : l ≤ i)
    (hi : i ≤ k) : ε i * q i ≤ ε l * q l := by
  induction i, hli using Nat.le_induction with
  | base => exact le_rfl
  | succ i hli ih =>
    refine le_trans ?_ (ih (Nat.le_of_succ_le hi))
    calc ε (i + 1) * q (i + 1) ≤ 2 * ε i * q (i + 1) := mul_le_mul_of_nonneg_right (h2 i hi) (hq0 _)
      _ = ε i * (2 * q (i + 1)) := by ring
      _ ≤ ε i * q i := mul_le_mul_of_nonneg_left (hq i) (h0 i (Nat.le_of_succ_le hi))

end CoreLean.WilsonLoop

end
