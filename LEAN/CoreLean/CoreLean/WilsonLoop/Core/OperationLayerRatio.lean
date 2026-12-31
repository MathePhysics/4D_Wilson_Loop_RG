module

public import CoreLean.WilsonLoop.Core.OperationCouplings
public import CoreLean.WilsonLoop.Core.SourceNumbers

/-!
# The radius of the order against the radii of the layers of the box

Core, `def:treated-components`, `eq:component-rotation-room`: the layers of the box of a treated component lie at least `N₀` orders below `n`, and `L^{N₀-1} = R_{n-N₀+1}` is large.

* `forSmall_layerRatio`: `(a_i/a_n)ρ_{0,n} ≤ τ2^{-(n-i)}ρ_{0,i}` for the layers `i ≤ n - N₀`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The radius of the order against the radii of the layers of the box** (Core, `def:treated-components`): `(a_i/a_n)ρ_{0,n} ≤ τ2^{-(n-i)}ρ_{0,i}` for `i ≤ n - N₀`, as `ρ_{0,n} ≤ 2^{n-i}ρ_{0,i}` and `(4/L)^{2N₀} ≤ L^{-N₀} ≤ R^{-1}`. -/
theorem forSmall_layerRatio (B : OperationBase G) {τ : OperationConstants G B → ℝ} (hτ : ∀ K, 0 < τ K) : ForSmallOperations B fun {K _ _ _ _ _ C n} S ↦
    S.ξ.treated.Nonempty → ∀ i ≤ (S.op n).toOperationParams.baseOrder C n, C.spacing i / C.spacing n * S.Φ.ρ.ρ₀ n ≤ τ K * (2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i) := by
  refine (forSmall_boxes B fun K ↦ (τ K ^ 2)⁻¹).mono ?_
  intro K T f c ϖ a C n S hR hne i hi
  obtain ⟨X, hX⟩ := hne
  have hact := (S.A.h𝒳 X hX).isActive
  obtain ⟨h₂, hlt, hRe⟩ := hact.isStartDepth
  have hdn := hact.depth_lt
  obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ, N₀ = (S.op n).toOperationParams.startDepth C n := ⟨_, rfl⟩
  rw [← hN₀] at h₂ hlt hRe
  have hi' : i ≤ n - N₀ := by
    rw [hN₀]
    exact hi
  have hle : N₀ ≤ n - i := by omega
  have hin : i ≤ n := by omega
  have hL : (28 : ℝ) ≤ C.L := by exact_mod_cast S.A.hL
  have hL₀ : (0 : ℝ) < C.L := by linarith only [hL]
  have hτK : 0 < τ K := hτ K
  -- the power of the start depth
  have hRn : (τ K ^ 2)⁻¹ ≤ (C.L : ℝ) ^ (N₀ - 1) := by
    have h := hR (n - N₀ + 1) (by omega)
    have h' : ((C.L ^ (N₀ - 1) : ℕ) : ℝ) = C.R (n - N₀ + 1) := congrArg Nat.cast hRe
    rw [← h', Nat.cast_pow] at h
    exact h
  have hq₁ : 4 / (C.L : ℝ) ≤ 1 := (div_le_one hL₀).2 (by linarith only [hL])
  have hq₀ : 0 ≤ 4 / (C.L : ℝ) := by positivity
  have hpow : (4 / (C.L : ℝ)) ^ N₀ ≤ τ K := by
    refine (sq_le_sq₀ (by positivity) hτK.le).1 ?_
    have h₁ : (4 / (C.L : ℝ)) ^ 2 ≤ (C.L : ℝ)⁻¹ := by
      rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) hL₀]
      calc (4 : ℝ) ^ 2 * C.L = 16 * C.L := by norm_num
        _ ≤ C.L * C.L := mul_le_mul_of_nonneg_right (by linarith only [hL]) hL₀.le
        _ = 1 * (C.L : ℝ) ^ 2 := by ring
    calc ((4 / (C.L : ℝ)) ^ N₀) ^ 2 = ((4 / (C.L : ℝ)) ^ 2) ^ N₀ := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ ((C.L : ℝ)⁻¹) ^ N₀ := pow_le_pow_left₀ (by positivity) h₁ N₀
      _ ≤ ((C.L : ℝ)⁻¹) ^ (N₀ - 1) := pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by linarith only [hL])) (Nat.sub_le N₀ 1)
      _ = ((C.L : ℝ) ^ (N₀ - 1))⁻¹ := inv_pow _ _
      _ ≤ τ K ^ 2 := inv_le_of_inv_le₀ (by positivity) hRn
  have hpow' : (4 / (C.L : ℝ)) ^ (n - i) ≤ τ K := (pow_le_pow_of_le_one hq₀ hq₁ hle).trans hpow
  -- the growth of the radii
  have hρi : 0 ≤ S.Φ.ρ.ρ₀ i := S.hΦ.valid.ρ₀_nonneg i
  have hgrow : S.Φ.ρ.ρ₀ n ≤ 2 ^ (n - i) * S.Φ.ρ.ρ₀ i := by
    have h := S.hΦ.valid.growth₀ i n (by omega)
    have h' : 0 ≤ (2 : ℝ) ^ (n - i) * S.Φ.ρ.ρ₀ i := by positivity
    linarith only [h, h']
  rw [C.spacing_div_spacing_eq_inv_pow hin]
  calc ((C.L : ℝ) ^ (n - i))⁻¹ * S.Φ.ρ.ρ₀ n ≤ ((C.L : ℝ) ^ (n - i))⁻¹ * (2 ^ (n - i) * S.Φ.ρ.ρ₀ i) := mul_le_mul_of_nonneg_left hgrow (by positivity)
    _ = (4 / (C.L : ℝ)) ^ (n - i) * (2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i) := by
      have h : (4 : ℝ) ^ (n - i) * 2⁻¹ ^ (n - i) = 2 ^ (n - i) := by
        rw [← mul_pow]
        norm_num
      rw [div_pow, ← h]
      ring
    _ ≤ τ K * (2⁻¹ ^ (n - i) * S.Φ.ρ.ρ₀ i) := mul_le_mul_of_nonneg_right hpow' (by positivity)

/-- **The radii do not decrease with the layer** (Core, `def:radii`, `prop:parameters`): `ρ_{0,i} ≤ ρ_{0,j}` for `i ≤ j`, for small couplings, since `ĝ_i ≤ ĝ_j` and `x(log x⁻²)^{q₀}` increases for small `x`. -/
theorem forSmall_radiusMono (B : OperationBase G) : ForSmallOperations B fun {_ _ _ _ _ _ _ _} S ↦ ∀ i j, i ≤ j → S.Φ.ρ.ρ₀ i ≤ S.Φ.ρ.ρ₀ j := by
  refine ⟨0, 1, fun _ ↦ 1, one_pos, fun _ ↦ one_pos, fun K _ _ _ ↦ ⟨1, 1, 1, le_rfl, one_pos, one_pos, fun T f c ϖ hf _ _ _ h₁ h₂ h₃ ↦ ?_⟩⟩
  have hf₀ : 0 < f := one_pos.trans_le hf
  have hq : 0 ≤ T.q₀ := by linarith only [h₁, h₂]
  have hs : ForSmall T fun a C ↦ ∀ i j, i ≤ j → j ≤ C.k → a.α₀ i ≤ a.α₀ j := by
    refine ⟨min (1 / 2) (Real.exp (-T.q₀)), lt_min (by norm_num) (Real.exp_pos _), (min_le_left _ _).trans_lt (by norm_num), fun γ hγ h {a C} ha i j hij hj ↦ ?_⟩
    have e (l : ℕ) (hl : l ≤ C.k) : a.α₀ l = T.Cα₀ * a.ĝ l * logInv (a.ĝ l) ^ T.q₀ := ha.α₀_eq l hl
    rw [e i (hij.trans hj), e j hj]
    exact ha.radius_mono ((h.trans (min_le_left _ _)).trans_lt (by norm_num)) T.Cα₀_pos.le hq (h.trans (min_le_right _ _)) hij hj
  refine hs.mono fun a C h n S _ _ _ i j hij ↦ ?_
  rw [S.hρ]
  exact div_le_div_of_nonneg_right (h (min i C.k) (min j C.k) (min_le_min_right _ hij) (min_le_right _ _)) hf₀.le

end CoreLean.WilsonLoop

end
