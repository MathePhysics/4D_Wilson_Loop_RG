module

public import CoreLean.WilsonLoop.Core.BoxTestSmall
public import CoreLean.WilsonLoop.Core.StageTestAction

/-!
# The error of the chain of the stages at small couplings

The error `η` of the chain `U, U^{(0)}, …, U^{(k)}` (`Label.IsSmallOld.action_le_component`, Core, `eq:operation-chain`) is a power of `log ĝ_n⁻²` times `e^{-δ₂MR_n/8}`, and hence smaller than every power of `ĝ_n`.

* `AdmissibleConstants.exists_chainError_le`: `η ≤ θ(log ĝ_n⁻²)^q ĝ_n²` for every `q` and small couplings.
-/

@[expose] public section

open CoreLean.WilsonLoop.Label.IsSmallOld
open scoped Topology

namespace CoreLean.WilsonLoop.AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ}

/-- **The error of the chain at small couplings** (Core, `prop:operation-failures`, step (b) of the proof): `η ≤ θ(log ĝ_n⁻²)^q ĝ_n²`, for every real `q` and every `θ > 0`. -/
theorem exists_chainError_le (hp₀ : 0 ≤ a.p₀) (hp₁ : 0 ≤ a.p₁) (hq₁ : 0 ≤ a.q₁) (hL : 1 < L) (M : ℕ) {K₀ Cs ε δ δ₂ θ : ℝ} (hK₀ : 0 ≤ K₀) (hCs : 0 ≤ Cs) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hδ₂ : 0 < δ₂) (hθ : 0 < θ) (q : ℝ) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M → ĝ S.k ≤ γ₀ → ∀ P : ROperationParams, ∀ n ≤ S.k,
      P.oldOrder n < n → P.depth = S.depth a ĝ n → P.δ' n = a.opThreshold ĝ n → ∀ k ≤ P.depth, chainError S.toCubeSystem K₀ Cs ε δ δ₂ P.depth (P.oldOrder n) n k ≤ θ * Real.log (ĝ n ^ (-2 : ℤ)) ^ q * ĝ n ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ x, x = K₀ * ε * (2 * (Cs * ε)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ x, x = K₀ * ε * (2 * δ) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ x, x = Real.exp (δ₂ / 2) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hu0 : 0 < u := by rw [hu]; positivity
  obtain ⟨D, hD⟩ : ∃ x : ℝ, x = A * (12 * 100 ^ 4 * L ^ 4) + B * (6 * 100 ^ 4 * L ^ 12 * (16 * u + 1)) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  obtain ⟨γ₁, hγ₁, H⟩ := a.exists_boxTestNumbers hp₀ hp₁ hq₁ hL M 2 (c := δ₂ / 8) (by positivity) (θ := (θ / (D + 1)) ^ 2) (by positivity)
  obtain ⟨γ₂, hγ₂, hx, H₂⟩ := (eventually_mem_nhdsWithin.and ((a.eventually_forall_log_ref (Filter.eventually_ge_atTop 1)).and (a.eventually_forall_ref ((tendsto_couplingThreshold 1 (-(2 * q))).eventually (ge_mem_nhds one_pos))))).exists
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  rintro S ĝ hadm rfl rfl hγ P n hn hold hN hδ' k hk
  obtain ⟨hg, hg'⟩ := le_min_iff.1 hγ
  obtain ⟨X, hX1, hXg, -, hT, -, -, -, -, -, hE, -⟩ := H hadm rfl rfl hg P n hn hold hN hδ'
  have hg0 := hadm.ref_pos hn
  have hR : (S.R n : ℝ) ≤ S.R (P.oldOrder n + 1) := by exact_mod_cast S.toCubeSystem.R_anti hold hn
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.L_pos
  obtain ⟨E, hEdef⟩ : ∃ x, x = Real.exp (-(δ₂ / 8 * (S.M * S.R n))) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hEdef]; positivity
  rw [← hEdef] at hE
  obtain ⟨y, hy⟩ : ∃ x : ℝ, x = S.L * S.M * S.R (P.oldOrder n + 1) := ⟨_, rfl⟩
  rw [← hy] at hT
  have hy0 : 0 ≤ y := by rw [hy]; positivity
  have hMR : (S.M * S.R n : ℝ) ≤ y := by
    rw [hy, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hR (by positivity)).trans (le_mul_of_one_le_left (by positivity) hL1)
  have hLMR : (S.L * S.M * S.R n : ℝ) ≤ y := by rw [hy]; exact mul_le_mul_of_nonneg_left hR (by positivity)
  -- the exponentials
  have e₁ : Real.exp (-(δ₂ / 2 * (S.M * S.R n / 4 : ℝ))) = E := by rw [hEdef]; ring_nf
  have e₂ : Real.exp (-(δ₂ / 2 / 2 * (y - 2))) ≤ u * E := by
    rw [hu, hEdef, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h₁ := mul_le_mul_of_nonneg_left hMR (by positivity : 0 ≤ δ₂ / 8)
    have h₂ : 0 ≤ δ₂ / 8 * y := by positivity
    linarith only [h₁, h₂]
  -- the weights
  have hkT : k * y ^ 4 ≤ X := (mul_comm _ _).trans_le ((mul_le_mul_of_nonneg_left (by exact_mod_cast hk) (by positivity)).trans hT)
  have hfar : S.toCubeSystem.farWeight δ₂ P.depth (P.oldOrder n) n ≤ 12 * 100 ^ 4 * S.L ^ 4 * (X * E) := by
    rw [CubeSystem.farWeight, e₁, ← hy]
    refine le_of_eq_of_le (by ring : _ = 12 * 100 ^ 4 * (S.L : ℝ) ^ 4 * (y ^ 4 * P.depth * E)) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hT hE0.le) (by positivity)
  have hnear : S.toCubeSystem.nearWeight δ₂ (P.oldOrder n) n ≤ 6 * 100 ^ 4 * S.L ^ 12 * (16 * u + 1) * (y ^ 4 * E) := by
    rw [CubeSystem.nearWeight, e₁, ← hy]
    have h₁ := mul_le_mul_of_nonneg_left e₂ (by positivity : 0 ≤ 16 * 100 ^ 4 * (S.L : ℝ) ^ 8 * y ^ 4)
    have h₂ : (S.L : ℝ) ^ 8 * (100 * (S.L * S.M * S.R n)) ^ 4 * E ≤ S.L ^ 8 * (100 * y) ^ 4 * E := by gcongr
    refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ 6 * (S.L : ℝ) ^ 4)).trans_eq ?_
    ring
  have hsum : chainError S.toCubeSystem K₀ Cs ε δ δ₂ P.depth (P.oldOrder n) n k ≤ D * (X * E) := by
    rw [chainError, ← hA, ← hB, hD, add_mul]
    refine add_le_add ((mul_le_mul_of_nonneg_left hfar hA0).trans_eq (by ring)) ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hnear hB0) (Nat.cast_nonneg k)).trans ?_
    refine le_of_eq_of_le (by ring : _ = B * (6 * 100 ^ 4 * S.L ^ 12 * (16 * u + 1)) * (k * y ^ 4 * E)) ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkT hE0.le) (by positivity)
  -- `(X ĝ)² ≤ (ĝ X²) ĝ`, and `ĝ ≤ (log ĝ⁻²)^{2q}`
  have hx1 : 1 ≤ Real.log (ĝ n ^ (-2 : ℤ)) := hx hadm hg' n hn
  have hx0 : 0 < Real.log (ĝ n ^ (-2 : ℤ)) := one_pos.trans_le hx1
  obtain ⟨s, hs⟩ : ∃ x, x = Real.log (ĝ n ^ (-2 : ℤ)) ^ q := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hgs : ĝ n ≤ s ^ 2 := by
    have h := H₂ hadm hg' n hn
    rw [couplingThreshold, one_mul, Real.rpow_neg hx0.le, ← div_eq_mul_inv, div_le_one (by positivity), mul_comm 2 q, Real.rpow_mul hx0.le, ← hs] at h
    exact_mod_cast h
  have hX0 : 0 ≤ X := zero_le_one.trans hX1
  have hXs : X * ĝ n ≤ θ / (D + 1) * s := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (X * ĝ n) ^ 2 = ĝ n * X ^ 2 * ĝ n := by ring
      _ ≤ (θ / (D + 1)) ^ 2 * s ^ 2 := mul_le_mul hXg hgs hg0.le (by positivity)
      _ = _ := by ring
  rw [← hs]
  calc _ ≤ D * (X * E) := hsum
    _ ≤ D * (X * ĝ n ^ 3) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hE hX0) hD0
    _ = D * (X * ĝ n) * ĝ n ^ 2 := by ring
    _ ≤ D * (θ / (D + 1) * s) * ĝ n ^ 2 := by gcongr
    _ ≤ θ * s * ĝ n ^ 2 := by
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ hs0.le
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith only [hθ]

end CoreLean.WilsonLoop.AdmissibleConstants
