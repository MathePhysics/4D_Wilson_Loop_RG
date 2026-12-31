module

public import CoreLean.WilsonLoop.Core.ComponentRotationNumbers
public import CoreLean.WilsonLoop.Core.OperationFamily
public import CoreLean.WilsonLoop.Core.StepFactorBoundSmall

/-!
# The couplings over the depth of an operation

Core, `def:admissible`, `lem:cascade-factor`, `eq:component-rotation-room`: the thresholds, the radii of the pairs, and the radii of the rotations in the layers of a treated component.

* `forSmall_oldThresholds`: `ε_n ≤ τα_{0,i}` for the layers `n - N ≤ i ≤ n`.
* `forSmall_turnRadius`: `α_{0,l} ≤ τθ_i` for the rotation radius `θ_i` of the layer `l`.
* `forSmall_operationCouplings`: these bounds and that of the rotations in the component, for an operation.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The threshold of the order `n` against the radii of the old layers** (Core, `lem:cascade-factor`): over the depth `N` the thresholds change at most by the factor `log ĝ_i^{-2}`, and `p₀ + 1 < q₀`. -/
theorem forSmall_oldThresholds (D : ThresholdData) {L : ℕ} (hL : 4 ≤ L) (hp : 0 ≤ D.p₀) (hpq : D.p₀ + 1 < D.q₀) {τ : ℝ} (hτ : 0 < τ) :
    ForSmall D fun s C ↦ C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d → d + 1 ≤ n → ∀ i, n - d ≤ i → i ≤ n → s.ε n ≤ τ * s.α₀ i := by
  have hA₀ := D.A₀_pos
  have hC₀ := D.Cα₀_pos
  obtain ⟨γΦ, hγΦ, H⟩ := cascade_factor L hL D.r D.p₀ D.q₁ hp
  have hev : ∀ᶠ x : ℝ in atTop, D.A₀ / D.Cα₀ * x ^ (-(D.q₀ - D.p₀ - 1)) ≤ τ := by
    have h := (tendsto_rpow_neg_atTop (show 0 < D.q₀ - D.p₀ - 1 by linarith only [hpq])).const_mul (D.A₀ / D.Cα₀)
    rw [mul_zero] at h
    exact h.eventually_le_const hτ
  obtain ⟨γ₁, hγ₁, hγ₁', H'⟩ := exists_gamma_of_eventually (hev.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨min γ₁ γΦ, lt_min hγ₁ hγΦ, (min_le_left _ _).trans_lt hγ₁', fun γ hγ hγ' {s C} hs hCL n hn N₀ d hd hdn i hi hin ↦ ?_⟩
  obtain ⟨-, h₁, h₂⟩ := H { D with γ := γ, γ_pos := hγ } rfl rfl rfl (hγ'.trans (min_le_right _ _)) C hCL s hs
  have hik : i ≤ C.k := hin.trans hn
  have hĝ := hs.ĝ_pos i hik
  obtain ⟨x, hx⟩ : ∃ x, x = logInv (s.ĝ i) := ⟨_, rfl⟩
  obtain ⟨h₃, h₄⟩ : D.A₀ / D.Cα₀ * x ^ (-(D.q₀ - D.p₀ - 1)) ≤ τ ∧ 1 ≤ x := hx ▸ H' (s.ĝ i) hĝ ((hs.ĝ_le i hik).trans (hγ'.trans (min_le_left _ _)))
  have hx₀ : 0 < x := one_pos.trans_le h₄
  have hε : s.ε i = D.A₀ * s.ĝ i * x ^ D.p₀ := hx ▸ hs.ε_eq i hik
  have hα : s.α₀ i = D.Cα₀ * s.ĝ i * x ^ D.q₀ := hx ▸ hs.α₀_eq i hik
  have hε₀ : 0 ≤ s.ε i := by rw [hε]; positivity
  -- the thresholds over the depth
  have h₅ : s.ε n ≤ x * s.ε i := by
    rcases hin.lt_or_eq with h | h
    · have k₁ := (h₁ s.ε (by simp) i n h hn).2
      have k₂ := (h₂ n N₀ d hn hd hdn i hi hin).2.2
      rw [← hx] at k₂
      have hβ : 0 ≤ 1 + D.β₀ := by linarith only [D.β₀_pos]
      have hsq : Real.sqrt ((n : ℝ) - i) ≤ Real.sqrt d := Real.sqrt_le_sqrt (by
        have k : (n : ℝ) ≤ i + d := by exact_mod_cast (by omega : n ≤ i + d)
        linarith only [k])
      exact k₁.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hsq hβ).trans k₂) hε₀)
    · subst h
      exact le_mul_of_one_le_left hε₀ h₄
  refine h₅.trans ?_
  have e : x * s.ε i = D.A₀ / D.Cα₀ * x ^ (-(D.q₀ - D.p₀ - 1)) * s.α₀ i := by
    have e₁ : x ^ (-(D.q₀ - D.p₀ - 1)) * x ^ D.q₀ = x * x ^ D.p₀ := by
      rw [← Real.rpow_add hx₀, show -(D.q₀ - D.p₀ - 1) + D.q₀ = 1 + D.p₀ by ring, Real.rpow_add hx₀, Real.rpow_one]
    calc x * s.ε i = D.A₀ * s.ĝ i * (x * x ^ D.p₀) := by rw [hε]; ring
      _ = D.A₀ / D.Cα₀ * x ^ (-(D.q₀ - D.p₀ - 1)) * s.α₀ i := by
        rw [← e₁, hα]
        field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_right h₃ (by rw [hα]; positivity)

/-- **The radii of the pairs increase with the layer, and the threshold of a layer is small against its radius** (Core, `lem:factor-field`(i)). -/
theorem forSmall_layerRadii (D : ThresholdData) (hq : 0 ≤ D.q₀) (hpq : D.p₀ < D.q₀) {τ : ℝ} (hτ : 0 < τ) : ForSmall D fun s C ↦ (∀ i j, i ≤ j → j ≤ C.k → s.α₀ i ≤ s.α₀ j) ∧ ∀ i ≤ C.k, s.ε i ≤ τ * s.α₀ i := by
  have hA₀ := D.A₀_pos
  have hC₀ := D.Cα₀_pos
  have hev : ∀ᶠ x : ℝ in atTop, D.A₀ / D.Cα₀ * x ^ (-(D.q₀ - D.p₀)) ≤ τ := by
    have h := (tendsto_rpow_neg_atTop (show 0 < D.q₀ - D.p₀ by linarith only [hpq])).const_mul (D.A₀ / D.Cα₀)
    rw [mul_zero] at h
    exact h.eventually_le_const hτ
  obtain ⟨γ₁, hγ₁, hγ₁', H⟩ := exists_gamma_of_eventually (hev.and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨min γ₁ (Real.exp (-D.q₀)), lt_min hγ₁ (Real.exp_pos _), (min_le_left _ _).trans_lt hγ₁', fun γ hγ hγ' {s C} hs ↦ ⟨fun i j hij hj ↦ ?_, fun i hi ↦ ?_⟩⟩
  · rw [hs.α₀_eq i (hij.trans hj), hs.α₀_eq j hj]
    exact hs.radius_mono (D := { D with γ := γ, γ_pos := hγ }) ((hγ'.trans (min_le_left _ _)).trans_lt hγ₁') hC₀.le hq (hγ'.trans (min_le_right _ _)) hij hj
  · have hĝ := hs.ĝ_pos i hi
    obtain ⟨h₁, h₂⟩ := H (s.ĝ i) hĝ ((hs.ĝ_le i hi).trans (hγ'.trans (min_le_left _ _)))
    have hx₀ : 0 < logInv (s.ĝ i) := one_pos.trans_le h₂
    have hε : s.ε i = D.A₀ * s.ĝ i * logInv (s.ĝ i) ^ D.p₀ := hs.ε_eq i hi
    have hα : s.α₀ i = D.Cα₀ * s.ĝ i * logInv (s.ĝ i) ^ D.q₀ := hs.α₀_eq i hi
    have e₁ : logInv (s.ĝ i) ^ (-(D.q₀ - D.p₀)) * logInv (s.ĝ i) ^ D.q₀ = logInv (s.ĝ i) ^ D.p₀ := by
      rw [← Real.rpow_add hx₀, show -(D.q₀ - D.p₀) + D.q₀ = D.p₀ by ring]
    have e : s.ε i = D.A₀ / D.Cα₀ * logInv (s.ĝ i) ^ (-(D.q₀ - D.p₀)) * s.α₀ i := by
      rw [hε, ← e₁, hα]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h₁ (by rw [hα]; positivity)

/-- **The radii of the pairs against those of the rotations** (Core, `eq:rotation-radius`): `θ_i = c_θg_{i-1}/ε_{i-1}` is a negative power of the logarithm, and `α_{0,l}` is smaller than every power of it. -/
theorem forSmall_turnRadius (D : ThresholdData) (hq : 0 ≤ D.q₀) {cθ τ : ℝ} (hcθ : 0 < cθ) (hτ : 0 < τ) : ForSmall D fun s C ↦ ∀ l ≤ C.k, s.α₀ l ≤ τ * s.turnRadius C.k cθ (max 1 l) := by
  have hA₀ := D.A₀_pos
  have hC₀ := D.Cα₀_pos
  obtain ⟨γ₁, hγ₁, hγ₁', H⟩ := exists_gamma_of_eventually ((eventually_radius_le (D.q₀ + D.p₀) (show 0 < τ * cθ / (2 * D.Cα₀ * D.A₀) by positivity)).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨γ₁, hγ₁, hγ₁', fun γ hγ hγ' {s C} hs l hl ↦ ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, j = max 1 l - 1 := ⟨_, rfl⟩
  have hjl : j ≤ l := by omega
  have hjk : j ≤ C.k := hjl.trans hl
  have hĝ := hs.ĝ_pos j hjk
  obtain ⟨x, hx⟩ : ∃ x, x = logInv (s.ĝ j) := ⟨_, rfl⟩
  obtain ⟨h₁, h₂⟩ := hx ▸ H (s.ĝ j) hĝ ((hs.ĝ_le j hjk).trans hγ')
  have hx₀ : 0 < x := one_pos.trans_le h₂
  have e : s.ĝ j = Real.exp (-(1 / 2) * x) := by
    rw [hx, logInv_eq, show -(1 / 2) * (-(2 * Real.log (s.ĝ j))) = Real.log (s.ĝ j) by ring, Real.exp_log hĝ]
  rw [← e] at h₁
  -- the radius of the layer `l`
  have hgl : s.ĝ l ≤ 2 * s.ĝ j := by
    rcases hjl.lt_or_eq with h | h
    · have k := hs.ĝ_growth j l h hl
      have k₁ : ((l : ℝ) - j) = 1 := by
        have : l = j + 1 := by omega
        rw [this]
        push_cast
        ring
      rw [k₁, Real.sqrt_one, mul_one] at k
      refine k.trans (mul_le_mul_of_nonneg_right ?_ hĝ.le)
      have k₂ : D.β₀ ≤ Real.sqrt 2 - 1 := D.β₀_le
      have k₃ : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      change 1 + D.β₀ ≤ 2
      linarith only [k₂, k₃]
    · rw [← h]
      linarith only [hĝ]
  have hxl : logInv (s.ĝ l) ≤ x := hx ▸ hs.logInv_le hjl hl
  have hxl₀ : 0 ≤ logInv (s.ĝ l) := zero_le_one.trans (H (s.ĝ l) (hs.ĝ_pos l hl) ((hs.ĝ_le l hl).trans hγ')).2
  have hα : s.α₀ l ≤ D.Cα₀ * (2 * s.ĝ j) * x ^ D.q₀ := by
    rw [hs.α₀_eq l hl]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hgl hC₀.le) (Real.rpow_le_rpow hxl₀ hxl hq) (Real.rpow_nonneg hxl₀ _) (by positivity)
  -- the radius of the rotation
  have hε : s.ε j = D.A₀ * s.ĝ j * x ^ D.p₀ := hx ▸ hs.ε_eq j hjk
  have ht : cθ / (D.A₀ * x ^ D.p₀) ≤ s.turnRadius C.k cθ (max 1 l) := by
    rw [StepNumbers.turnRadius, ← hj, min_eq_left hjk, hε, div_le_div_iff₀ (by positivity) (by positivity)]
    calc cθ * (D.A₀ * s.ĝ j * x ^ D.p₀) = cθ * s.ĝ j * (D.A₀ * x ^ D.p₀) := by ring
      _ ≤ cθ * s.g j * (D.A₀ * x ^ D.p₀) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs.ĝ_le_g j hjk) hcθ.le) (by positivity)
  refine hα.trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht hτ.le))
  rw [le_div_iff₀ (by positivity), Real.rpow_add hx₀] at h₁
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  calc D.Cα₀ * (2 * s.ĝ j) * x ^ D.q₀ * (D.A₀ * x ^ D.p₀) = s.ĝ j * (x ^ D.q₀ * x ^ D.p₀) * (2 * D.Cα₀ * D.A₀) := by ring
    _ ≤ τ * cθ := h₁

/-- The depth at an order exists if the number `N₀` does (Core, `def:admissible`). -/
theorem CubeSystem.IsDepthStart.exists_isDepth {C : CubeSystem} {n N₀ : ℕ} (h : C.IsDepthStart n N₀) (hL : 1 < C.L) {s : StepNumbers} (hx : 0 < logInv (s.ĝ n)) (D : ThresholdData) : ∃ N₀ d, s.IsDepth D C n N₀ d := by
  classical
  have h₁ : ∃ N, 2 ≤ N ∧ N ≤ n + 1 ∧ C.L ^ (N - 1) = C.R (n + 1 - N) := ⟨N₀, h⟩
  have h₂ : ∃ e : ℕ, ((C.L : ℝ) ^ e)⁻¹ ≤ logInv (s.ĝ n) ^ (-D.ν) := by
    have hp : 0 < logInv (s.ĝ n) ^ (-D.ν) := Real.rpow_pos_of_pos hx _
    obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (logInv (s.ĝ n) ^ (-D.ν))⁻¹ (show (1 : ℝ) < C.L by exact_mod_cast hL)
    exact ⟨e, inv_le_of_inv_le₀ hp he.le⟩
  exact ⟨Nat.find h₁, _, ⟨Nat.find_spec h₁, fun _ hm ↦ Nat.find_min' h₁ hm⟩, Nat.find h₂, ⟨Nat.find_spec h₂, fun _ hm ↦ Nat.find_min' h₂ hm⟩, rfl⟩

/-- **The unit of the old order is small against that of the order `n`** (Core, `def:r-operation`): `(2/L)^N` is smaller than every number which is chosen before the couplings, as `L^{-N} ≤ (log ĝ_n^{-2})^{-ν}` and `L ≥ 4`. -/
theorem forSmall_depth_le (D : ThresholdData) {L : ℕ} (hL : 4 ≤ L) (hν : 0 < D.ν) {τ : ℝ} (hτ : 0 < τ) :
    ForSmall D fun s C ↦ C.L = L → ∀ n ≤ C.k, ∀ N₀ d, s.IsDepth D C n N₀ d → (2 / (L : ℝ)) ^ d ≤ τ := by
  obtain ⟨γ₁, hγ₁, hγ₁', H⟩ := exists_gamma_of_eventually (eventually_neg_power_le (q := -D.ν) (by linarith only [hν]) (show 0 < τ ^ 2 by positivity))
  refine ⟨γ₁, hγ₁, hγ₁', fun γ hγ hγ' {s C} hs hCL n hn N₀ d hd ↦ ?_⟩
  obtain ⟨-, N', hN', rfl⟩ := hd
  have hL₀ : (4 : ℝ) ≤ L := by exact_mod_cast hL
  have hL₁ : (0 : ℝ) < L := by linarith only [hL₀]
  have h₁ : ((L : ℝ) ^ N')⁻¹ ≤ τ ^ 2 := by
    have h : ((C.L : ℝ) ^ N')⁻¹ ≤ logInv (s.ĝ n) ^ (-D.ν) := hN'.1
    rw [hCL] at h
    exact h.trans (H (s.ĝ n) (hs.ĝ_pos n hn) ((hs.ĝ_le n hn).trans hγ'))
  have h₂ : 2 / (L : ℝ) ≤ 1 := (div_le_one hL₁).2 (by linarith only [hL₀])
  refine (pow_le_pow_of_le_one (by positivity) h₂ (le_max_right _ N')).trans ?_
  refine (sq_le_sq₀ (by positivity) hτ.le).1 (le_trans ?_ h₁)
  rw [← pow_mul, mul_comm N' 2, pow_mul, ← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) hL₁]
  calc (2 : ℝ) ^ 2 * L = 4 * L := by norm_num
    _ ≤ L * L := mul_le_mul_of_nonneg_right hL₀ hL₁.le
    _ = 1 * (L : ℝ) ^ 2 := by ring

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The numbers of the layers of an operation** (Core, `lem:cascade-factor`, `eq:component-rotation-room`): for every number `τ` which is chosen before the couplings, `ε_n ≤ τρ_{0,i}` and `ρ_{0,n} ≤ τθ_i2^{-(n-i)}` in the layers `h ≤ i ≤ n` of a treated component,
and `ρ_{0,l} ≤ τθ_{max(1,l)}` and `ε_l ≤ τρ_{0,l}` in every layer `l ≤ n`, in which `ρ_{0,l}` increases. -/
theorem forSmall_operationCouplings (B : OperationBase G) {τ : OperationConstants G B → ℝ} (hτ : ∀ K, 0 < τ K) : ForSmallOperations B fun {K _ _ _ _ a _ n} S ↦
    (S.ξ.treated.Nonempty → ∀ i, (S.op n).oldOrder n ≤ i → i ≤ n → a.ε n ≤ τ K * S.Φ.ρ.ρ₀ i ∧ S.Φ.ρ.ρ₀ n ≤ τ K * (S.Φ.c.rotationRadius i * 2⁻¹ ^ (n - i))) ∧ (∀ l ≤ n, S.Φ.ρ.ρ₀ l ≤ τ K * S.Φ.c.rotationRadius (max 1 l) ∧ a.ε l ≤ τ K * S.Φ.ρ.ρ₀ l) ∧ ∀ i j, i ≤ j → j ≤ n → S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ j := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  have hf₀ : 0 < f := one_pos.trans_le hf
  have hL : 4 ≤ B.L := (by norm_num : 4 ≤ 28).trans B.hL
  have hcθ : 0 < K.cθ := K.hcθ.1
  have hτK := hτ K
  have hC := T.Cα₀_pos
  refine (((forSmall_oldThresholds T hL (by linarith only [h₁]) (by linarith only [h₂]) (div_pos hτK hf₀)).and
    (ComponentRotation.forSmall_component_rotation T (L := B.L) (by omega) (by linarith only [h₁]) (by linarith only [h₁, h₂]) h₃ (cθ := K.cθ) (K := 1 / (τ K * f)) (B := T.Cα₀) hcθ (by positivity) hC.le T.q₀)).and
    ((forSmall_turnRadius T (by linarith only [h₁, h₂]) hcθ (mul_pos hτK hf₀)).and
      ((forSmall_layerRadii T (by linarith only [h₁, h₂]) (by linarith only [h₂]) (div_pos hτK hf₀)).and (forSmall_coupling_le T (by linarith only [h₁]))))).imp fun γ₀ ⟨g₁, g₂, H⟩ ↦ ⟨g₁, g₂, fun γ hγ hγ' {a C} h₀ n S _ _ _ ↦ ?_⟩
  obtain ⟨⟨H₁, H₂⟩, H₃, ⟨H₅, H₆⟩, H₄⟩ := H γ hγ hγ' h₀
  have hn : n ≤ C.k := S.t.1.label.ord_le
  have hρ (i : ℕ) (hi : i ≤ n) : S.Φ.ρ.ρ₀ i = a.α₀ i / f := by
    rw [S.hρ]
    change a.α₀ (min i C.k) / f = a.α₀ i / f
    rw [min_eq_left (hi.trans hn)]
  refine ⟨fun hne i hi hin ↦ ?_, fun l hl ↦ ⟨?_, ?_⟩, fun i j hij hj ↦ ?_⟩
  · obtain ⟨X, hX⟩ := hne
    have hact := (S.A.h𝒳 X hX).isActive
    have hx : 0 < logInv (a.ĝ n) := one_pos.trans_le (H₄ n hn).2
    obtain ⟨N₀, d, hd⟩ := hact.isDepthStart.exists_isDepth (D := T) (by rw [S.hCL]; omega) hx
    have hdep : (S.op n).depth = d := S.hop.depth n hn N₀ d (S.hs.symm ▸ hd)
    have hdn := hact.depth_lt
    have hold : (S.op n).oldOrder n = n - d := by
      rw [← hdep]
      rfl
    rw [hold] at hi
    constructor
    · refine (H₁ S.hCL n hn N₀ d hd (by omega) i hi hin).trans (le_of_eq ?_)
      rw [hρ i hin]
      ring
    · have hα : a.α₀ n ≤ T.Cα₀ * a.ĝ n * logInv (a.ĝ n) ^ T.q₀ := (h₀.α₀_eq n hn).le
      have k := H₂ S.hCL n hn N₀ d hd (a.α₀ n) hα i n i (by omega) hin le_rfl le_rfl
      have hdec : oldLayerDecay B.L (n - d) i = 1 := by
        rw [oldLayerDecay, show n - d - i - 2 = 0 by omega, mul_zero, pow_zero, inv_one]
      have hθ : 0 ≤ a.turnRadius C.k K.cθ i * 2⁻¹ ^ (n - i) := by
        have k₁ : 0 ≤ 1 / (τ K * f) * oldLayerDecay B.L (n - d) i * a.α₀ n := by
          rw [hdec, h₀.α₀_eq n hn]
          have k₂ := h₀.ĝ_pos n hn
          have k₃ : 0 ≤ logInv (a.ĝ n) ^ T.q₀ := Real.rpow_nonneg hx.le _
          have k₄ : (0 : ℝ) < T.Cα₀ := hC
          exact mul_nonneg (by positivity) (mul_nonneg (mul_nonneg k₄.le k₂.le) k₃)
        linarith only [k₁.trans k]
      rw [hdec, mul_one, one_div_mul_eq_div, div_le_iff₀ (mul_pos hτK hf₀)] at k
      rw [hρ n le_rfl, (S.hturn _).1, div_le_iff₀ hf₀]
      refine k.trans ?_
      calc 7 / 8 * a.turnRadius C.k K.cθ i * 2⁻¹ ^ (n - i) * (τ K * f) = 7 / 8 * (a.turnRadius C.k K.cθ i * 2⁻¹ ^ (n - i) * (τ K * f)) := by ring
        _ ≤ 1 * (a.turnRadius C.k K.cθ i * 2⁻¹ ^ (n - i) * (τ K * f)) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hθ (mul_pos hτK hf₀).le)
        _ = τ K * (a.turnRadius C.k K.cθ i * 2⁻¹ ^ (n - i)) * f := by ring
  · rw [hρ l hl, (S.hturn _).1, div_le_iff₀ hf₀]
    refine (H₃ l (hl.trans hn)).trans (le_of_eq ?_)
    ring
  · refine (H₆ l (hl.trans hn)).trans (le_of_eq ?_)
    rw [hρ l hl]
    ring
  · rw [hρ i (hij.trans hj), hρ j hj]
    exact div_le_div_of_nonneg_right (H₅ i j hij (hj.trans hn)) hf₀.le

/-- **The unit of the old order of an operation is small** (Core, `def:r-operation`): `2^N a_h/a_n` is at most every number which is chosen before the couplings. -/
theorem forSmall_operationDepth (B : OperationBase G) {τ : OperationConstants G B → ℝ} (hτ : ∀ K, 0 < τ K) : ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦
    S.ξ.treated.Nonempty → C.spacing ((S.op n).oldOrder n) / C.spacing n * 2 ^ (n - (S.op n).oldOrder n) ≤ τ K := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  have hL : 4 ≤ B.L := (by norm_num : 4 ≤ 28).trans B.hL
  have hν : 0 < T.ν := by
    have h := T.two_le_r
    have h' : (2 : ℝ) ≤ T.r := by exact_mod_cast h
    change 0 < T.p₀ + T.q₁ + 7 * T.r + 1
    linarith only [h₁, h₂, h₃, h']
  refine ((forSmall_depth_le T hL hν (hτ K)).and (forSmall_coupling_le T (by linarith only [h₁]))).mono fun a C h n S _ _ _ hne ↦ ?_
  have hn : n ≤ C.k := S.t.1.label.ord_le
  obtain ⟨X, hX⟩ := hne
  have hact := (S.A.h𝒳 X hX).isActive
  have hx : 0 < logInv (a.ĝ n) := one_pos.trans_le (h.2 n hn).2
  obtain ⟨N₀, d, hd⟩ := hact.isDepthStart.exists_isDepth (D := T) (by rw [S.hCL]; omega) hx
  have hdep : (S.op n).depth = d := S.hop.depth n hn N₀ d (S.hs.symm ▸ hd)
  have hdn := hact.depth_lt
  have hold : (S.op n).oldOrder n = n - d := by
    rw [← hdep]
    rfl
  have hL₁ : (0 : ℝ) < B.L := by exact_mod_cast (show 0 < 4 by norm_num).trans_le hL
  refine le_trans (le_of_eq ?_) (h.1 S.hCL n hn N₀ d hd)
  rw [C.spacing_div_spacing_eq_inv_pow ((S.op n).oldOrder_le n), hold, show n - (n - d) = d by omega, S.hCL, div_pow, inv_mul_eq_div]

end CoreLean.WilsonLoop

end
