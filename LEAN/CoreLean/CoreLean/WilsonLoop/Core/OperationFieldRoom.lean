module

public import CoreLean.WilsonLoop.Core.OperationFieldDecay
public import CoreLean.WilsonLoop.Core.OperationFields
public import CoreLean.WilsonLoop.Core.OperationSizes

@[expose] public section

/-!
# The decay from the treated components beats the room of the boundary fields of all layers

Core, `lem:chain-boundary-fields`(iii), `eq:boundary-field-bound`: a boundary field of the scale `i ≤ n` has the room `𝔡_i 2^{-(n-i)}` in an operation of the order `n`. The radii `𝔡_i` grow at most by the factor `6` in one scale, and the distance of a bond of `𝖲_i` from the treated components grows by a multiple of the block size.

* `forSmall_fieldRadius_growth`: the growth of the radii.
* `forSmall_fieldRadius_small`: the radii are small.
* `forSmall_fieldRoom`: the decay beats the room.
-/

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The radii `𝔡_i` grow at most by the factor `6` in one scale**: the couplings at most double, and the thresholds `ε_i` increase. -/
theorem forSmall_fieldRadius_growth (D : ThresholdData) (hp₀ : 0 < D.p₀) (hq₀ : 0 ≤ D.q₀) (hq₁ : D.q₁ = D.q₀) {ch : ℝ} (hch : 0 < ch) : ForSmall D fun s C ↦
    ∀ i, 1 ≤ i → i + 1 ≤ C.k → s.bdFieldRadius C.k ch (i + 1) ≤ 6 * s.bdFieldRadius C.k ch i := by
  obtain ⟨γ₁, hγ₁, hγ₁1, H⟩ := forSmall_basic D hp₀ hq₀ hq₁ one_pos 1
  refine ⟨γ₁, hγ₁, hγ₁1, fun γ hγ hγ' {s C} hs i hi hik ↦ ?_⟩
  obtain ⟨hpos, -, hmono, -, -⟩ := H γ hγ hγ' hs
  obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
  have e₁ : min (l + 1 + 1 - 1) C.k = l + 1 := by omega
  have e₂ : min (l + 1 - 1) C.k = l := by omega
  rw [StepNumbers.bdFieldRadius, StepNumbers.bdFieldRadius, e₁, e₂]
  obtain ⟨hx, hg, hε, -⟩ := hpos l (by omega)
  obtain ⟨hx', hg', hε', -⟩ := hpos (l + 1) (by omega)
  have h₁ : s.ĝ (l + 1) ≤ 2 * s.ĝ l := by
    have h := hs.ĝ_growth l (l + 1) (Nat.lt_succ_self l) (by omega)
    have h₃ : (((l + 1 : ℕ) : ℝ) - l) = 1 := by push_cast; ring
    rw [h₃, Real.sqrt_one, mul_one] at h
    have h₄ : (1 + D.β₀) ≤ 2 := by
      have h₅ := D.β₀_le
      have h₆ : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      linarith only [h₅, h₆]
    exact h.trans (mul_le_mul_of_nonneg_right h₄ hx.le)
  have h₂ : s.g (l + 1) ^ 2 ≤ 6 * s.g l ^ 2 := by
    have k₁ : s.g (l + 1) ^ 2 ≤ (Real.sqrt (3 / 2) * s.ĝ (l + 1)) ^ 2 := pow_le_pow_left₀ hg'.le (hs.g_le_ĝ (l + 1) (by omega)) 2
    have k₂ : s.ĝ (l + 1) ^ 2 ≤ (2 * s.ĝ l) ^ 2 := pow_le_pow_left₀ hx'.le h₁ 2
    have k₃ : s.ĝ l ^ 2 ≤ s.g l ^ 2 := pow_le_pow_left₀ hx.le (hs.ĝ_le_g l (by omega)) 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at k₁
    linarith only [k₁, k₂, k₃]
  calc ch * s.g (l + 1) ^ 2 / s.ε (l + 1) ≤ ch * (6 * s.g l ^ 2) / s.ε l :=
        div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left h₂ hch.le) hε (hmono l (l + 1) l.le_succ (by omega))
    _ = 6 * (ch * s.g l ^ 2 / s.ε l) := by ring

/-- **The radii `𝔡_i` are small for small couplings** (Core, `eq:boundary-field-bound`): they are at most a multiple of the coupling. -/
theorem forSmall_fieldRadius_small (B : OperationBase G) {τ : ℝ} (hτ : 0 < τ) : ForSmallOperations B fun {_ _ _ _ _ _ _ _} S ↦ ∀ i, S.Φ.c.boundaryFieldRadius i ≤ τ := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  have hch : 0 < K.ch := K.hcθ.2.1
  have hA : 0 < T.A₀ := T.A₀_pos
  have hτ' : 0 < min (Real.exp (-(1 / 2))) (τ * T.A₀ / (2 * K.ch)) := lt_min (Real.exp_pos _) (by positivity)
  obtain ⟨γ₁, hγ₁, hγ₁1, H⟩ := forSmall_basic T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ hτ' 1
  refine ⟨γ₁, hγ₁, hγ₁1, fun γ hγ hγ' {a C} ha n S _ _ _ i ↦ ?_⟩
  obtain ⟨hpos, hle, -⟩ := H γ hγ hγ' ha
  obtain ⟨l, hl⟩ : ∃ l, l = min (i - 1) C.k := ⟨_, rfl⟩
  have hlk : l ≤ C.k := hl.trans_le (min_le_right _ _)
  obtain ⟨hx, hg, hε, -⟩ := hpos l hlk
  have hx₁ : a.ĝ l ≤ min (Real.exp (-(1 / 2))) (τ * T.A₀ / (2 * K.ch)) := (hle l hlk).1
  have hlog : 1 ≤ logInv (a.ĝ l) := by
    have h : Real.exp (-(1 / 2) * logInv (a.ĝ l)) ≤ Real.exp (-(1 / 2)) := (eq_exp_logInv hx).symm.trans_le (hx₁.trans (min_le_left _ _))
    have h' : -(1 / 2) * logInv (a.ĝ l) ≤ -(1 / 2) := Real.exp_le_exp.1 h
    linarith only [h']
  have hε₁ : T.A₀ * a.ĝ l ≤ a.ε l := by
    rw [ha.ε_eq l hlk]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hlog (by linarith only [h₁]))
  have hg₂ : a.g l ^ 2 ≤ 2 * a.ĝ l ^ 2 := by
    have h : a.g l ^ 2 ≤ (Real.sqrt (3 / 2) * a.ĝ l) ^ 2 := pow_le_pow_left₀ hg.le (ha.g_le_ĝ l hlk) 2
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at h
    linarith only [h, sq_nonneg (a.ĝ l)]
  have hx₂ : a.ĝ l * (2 * K.ch) ≤ τ * T.A₀ := (le_div_iff₀ (by positivity)).1 (hx₁.trans (min_le_right _ _))
  rw [(S.hturn i).2, StepNumbers.bdFieldRadius, ← hl, div_le_iff₀ hε]
  calc K.ch * a.g l ^ 2 ≤ K.ch * (2 * a.ĝ l ^ 2) := mul_le_mul_of_nonneg_left hg₂ hch.le
    _ = a.ĝ l * (2 * K.ch) * a.ĝ l := by ring
    _ ≤ τ * T.A₀ * a.ĝ l := mul_le_mul_of_nonneg_right hx₂ hx.le
    _ = τ * (T.A₀ * a.ĝ l) := by ring
    _ ≤ τ * a.ε l := mul_le_mul_of_nonneg_left hε₁ hτ.le

/-- **The decay from the treated components beats the room of the boundary fields** (Core, `lem:chain-boundary-fields`(iii), `eq:boundary-field-bound`), in the distance of `Label.Formation.le_siteDist_region_of_mem_boundaryBonds`, with any given constant and rate, if the block size is large against the rate. -/
theorem forSmall_fieldRoom (B : OperationBase G) {C₀ δ : OperationConstants G B → ℝ} {κ : ℝ} (hC₀ : ∀ K, 0 ≤ C₀ K) (hδ : ∀ K, 0 < δ K) (hκ : 0 < κ) : ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦ Real.log 12 / (26 * δ K) ≤ K.e →
    ∀ m, m + 1 ≤ n → C₀ K * Real.exp (-(δ K * ((C.M * C.R n : ℝ) - 2 + 26 * (C.M * ((n - m - 2 : ℕ) : ℝ))))) ≤ κ * (S.Φ.c.boundaryFieldRadius (m + 1) * 2⁻¹ ^ (n - (m + 1))) := by
  have hgrowth : ForSmallOperations B fun {_ _ _ _ _ _ C _} S ↦ ∀ i, 1 ≤ i → i + 1 ≤ C.k → S.Φ.c.boundaryFieldRadius (i + 1) ≤ 6 * S.Φ.c.boundaryFieldRadius i := by
    refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
    obtain ⟨γ₁, hγ₁, hγ₁1, H⟩ := forSmall_fieldRadius_growth T (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ (ch := K.ch) K.hcθ.2.1
    refine ⟨γ₁, hγ₁, hγ₁1, fun γ hγ hγ' {a C} ha n S _ _ _ i hi hik ↦ ?_⟩
    rw [(S.hturn i).2, (S.hturn (i + 1)).2]
    exact H γ hγ hγ' ha i hi hik
  have hC₁ (K : OperationConstants G B) : 0 ≤ C₀ K * Real.exp (2 * δ K) * 12 / (8 * κ) := div_nonneg (mul_nonneg (mul_nonneg (hC₀ K) (Real.exp_pos _).le) (by norm_num)) (by positivity)
  refine (hgrowth.and (forSmall_fieldDecay B hC₁ hδ)).mono ?_
  intro K T f c ϖ a C n S ⟨hgr, hdec⟩ hMe m hmn
  have hδK : 0 < δ K := hδ K
  have hC₀K : 0 ≤ C₀ K := hC₀ K
  have hnk : n ≤ C.k := S.ℓ.ord_le
  have hLp : 0 < C.L := C.L_pos
  -- the block size
  have hM₂ : (C.M₂ : ℝ) ≤ C.M := by exact_mod_cast Nat.pow_le_pow_right hLp (by have := C.eM₂_add_two_le; omega)
  have hMϱ : Real.log 12 ≤ 26 * δ K * C.M := by
    have h₁ : (K.e : ℝ) ≤ C.M := by
      rw [← S.hCe]
      exact_mod_cast (Nat.lt_pow_self (n := C.eM) ((by norm_num : 1 < 28).trans_le S.A.hL)).le
    have h₂ : Real.log 12 ≤ (K.e : ℝ) * (26 * δ K) := (div_le_iff₀ (by positivity)).1 hMe
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 26 * δ K)]
  -- the radii
  have hrad (p : ℕ) (hp : m + 1 + p ≤ n) : S.Φ.c.boundaryFieldRadius (m + 1 + p) ≤ 6 ^ p * S.Φ.c.boundaryFieldRadius (m + 1) := by
    induction p with
    | zero => rw [pow_zero, one_mul, add_zero]
    | succ p ih =>
      calc S.Φ.c.boundaryFieldRadius (m + 1 + p + 1) ≤ 6 * S.Φ.c.boundaryFieldRadius (m + 1 + p) := hgr (m + 1 + p) (by omega) (by omega)
        _ ≤ 6 * (6 ^ p * S.Φ.c.boundaryFieldRadius (m + 1)) := mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)
        _ = 6 ^ (p + 1) * S.Φ.c.boundaryFieldRadius (m + 1) := by ring
  obtain ⟨p, hp⟩ : ∃ p, p = n - (m + 1) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = n - m - 2 := ⟨_, rfl⟩
  have hpn : m + 1 + p = n := by omega
  have hR := hrad p hpn.le
  rw [hpn] at hR
  have hn := hdec n (by omega) hnk
  rw [← hp, ← hq]
  have hexp : Real.exp (-(δ K * ((C.M * C.R n : ℝ) - 2 + 26 * (C.M * (q : ℝ))))) ≤ Real.exp (2 * δ K) * Real.exp (-(δ K * (C.M₂ * C.R n))) * (1 / 12) ^ q := by
    have h₁ : ((1 : ℝ) / 12) ^ q = Real.exp (-(q * Real.log 12)) := by
      rw [← mul_neg, Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num), one_div]
    rw [h₁, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h₂ : δ K * (C.M₂ * C.R n) ≤ δ K * (C.M * C.R n) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM₂ (Nat.cast_nonneg _)) hδK.le
    have h₃ : q * Real.log 12 ≤ q * (26 * δ K * C.M) := mul_le_mul_of_nonneg_left hMϱ (Nat.cast_nonneg q)
    linarith only [h₂, h₃]
  have hn' : C₀ K * Real.exp (2 * δ K) * 12 * Real.exp (-(δ K * (C.M₂ * C.R n))) ≤ κ * S.Φ.c.boundaryFieldRadius n := by
    have e : C₀ K * Real.exp (2 * δ K) * 12 / (8 * κ) * Real.exp (-(δ K * (C.M₂ * C.R n))) = C₀ K * Real.exp (2 * δ K) * 12 * Real.exp (-(δ K * (C.M₂ * C.R n))) / (8 * κ) := by ring
    rw [e, div_le_iff₀ (by positivity)] at hn
    linarith only [hn]
  have hpq : ((1 : ℝ) / 12) ^ q ≤ 12 * (1 / 12) ^ p := by
    have h : ((1 : ℝ) / 12) ^ (q + 1) ≤ (1 / 12) ^ p := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    rw [pow_succ] at h
    linarith only [h]
  have hpw : ((1 : ℝ) / 12) ^ p * 6 ^ p = 2⁻¹ ^ p := by
    rw [← mul_pow]
    norm_num
  have h12 : (0 : ℝ) ≤ (1 / 12) ^ p := by positivity
  calc C₀ K * Real.exp (-(δ K * ((C.M * C.R n : ℝ) - 2 + 26 * (C.M * (q : ℝ))))) ≤ C₀ K * (Real.exp (2 * δ K) * Real.exp (-(δ K * (C.M₂ * C.R n))) * (1 / 12) ^ q) := mul_le_mul_of_nonneg_left hexp hC₀K
    _ ≤ C₀ K * (Real.exp (2 * δ K) * Real.exp (-(δ K * (C.M₂ * C.R n))) * (12 * (1 / 12) ^ p)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpq (by positivity)) hC₀K
    _ = C₀ K * Real.exp (2 * δ K) * 12 * Real.exp (-(δ K * (C.M₂ * C.R n))) * (1 / 12) ^ p := by ring
    _ ≤ κ * S.Φ.c.boundaryFieldRadius n * (1 / 12) ^ p := mul_le_mul_of_nonneg_right hn' h12
    _ ≤ κ * (6 ^ p * S.Φ.c.boundaryFieldRadius (m + 1)) * (1 / 12) ^ p := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hκ.le) h12
    _ = κ * (S.Φ.c.boundaryFieldRadius (m + 1) * ((1 / 12) ^ p * 6 ^ p)) := by ring
    _ = κ * (S.Φ.c.boundaryFieldRadius (m + 1) * 2⁻¹ ^ p) := by rw [hpw]

end CoreLean.WilsonLoop

end
