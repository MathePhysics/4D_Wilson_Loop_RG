module

public import CoreLean.WilsonLoop.Core.StepCounts
public import CoreLean.WilsonLoop.Core.StepOldNums

@[expose] public section

/-!
# The terms which a step collects, as terms of the new boundary family

Core (`BALABAN_CORE.tex`), `lem:collected-terms` and the proof of `thm:step-density`: the `𝐑`-terms of the scales `j` with `j + D_j = n + 1` are collected at the domains of the scale `n + 1`. The
sum of their constants is at most `½E^c_0ĝ_{n+1}^{κ₀-4}`, which is small for small `γ`.

* `sum_collectBound_le`: the sum over the scales of a step.
* `exists_gamma_collected`: **the constants of the collected terms are small for small `γ`.**
-/

open Finset Filter

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

/-- **The bound of the terms of the scale `i + 1` which the step `n + 1` collects** at a domain. -/
noncomputable def collectBound (C : CubeSystem) (c : CollectionRadii) (κ : ℝ) (ϱ : ℕ → ℝ) {n : ℕ} (hk : n < C.k) (X : Finset (C.pi (n + 1) hk).Idx) (i : Fin n) : ℝ :=
  if ((i : ℕ) + 1) + c.depth C (i + 1) = n + 1 then collectedConst C κ (c.depth C) ϱ (i + 1) * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X)) else 0

/-- The sum over the scales `i + 1 ≤ n` which are collected at `n + 1` is the sum over the index set of the collected scales. -/
theorem sum_collectBound_le {C : CubeSystem} {c : CollectionRadii} {κ : ℝ} {ϱ : ℕ → ℝ} {n : ℕ} (hk : n < C.k) (X : Finset (C.pi (n + 1) hk).Idx) :
    ∑ i, collectBound C c κ ϱ hk X i = (∑ i : CollectIdx (c.depth C) (n + 1), collectedConst C κ (c.depth C) ϱ i.1) * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X)) := by
  have h1 : ∑ i : CollectIdx (c.depth C) (n + 1), collectedConst C κ (c.depth C) ϱ i.1 =
      ∑ j ∈ range n, if (j + 1) + c.depth C (j + 1) = n + 1 then collectedConst C κ (c.depth C) ϱ (j + 1) else 0 := by
    rw [Finset.sum_coe_sort ((range (n + 1)).filter fun j => 1 ≤ j ∧ j + c.depth C j = n + 1) (fun j => collectedConst C κ (c.depth C) ϱ j), sum_filter, sum_range_succ',
      ite_eq_right (fun h => absurd h.1 (by omega)), add_zero]
    exact sum_congr rfl fun j _ => by simp only [Nat.le_add_left, true_and]
  rw [h1, sum_mul, ← Fin.sum_univ_eq_sum_range (fun j => (if (j + 1) + c.depth C (j + 1) = n + 1 then collectedConst C κ (c.depth C) ϱ (j + 1) else 0) * _)]
  exact sum_congr rfl fun i _ => by unfold collectBound; rw [ite_mul, zero_mul]

/-- **The constants of the collected terms are small for small `γ`**: they bound the terms collected at each domain, and their sum is at most `β_Ce^{-(23/20)κd}`. -/
theorem exists_gamma_collected (D : ThresholdData) (hq₀ : 0 ≤ D.q₀) (hq₁ : 0 ≤ D.q₁) {L : ℕ} (hL : 28 ≤ L) {f cρ κ κ₀ KD βC : ℝ} (hf : 0 < f) (hcρ : 0 < cρ) (hκ₀ : 4 < κ₀)
    (hκ : 2 * (2 ^ 9 * (6 * Real.log 2 + 1)) + 1 ≤ 17 / 20 * κ) (hβC : 0 < βC) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ γ₅ < 1 ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L →
      ∀ {c : CollectionRadii} {ϱ : ℕ → ℝ}, (∀ i ≤ C.k, c.ρ₀ i = s.α₀ i / f) → (∀ i ≤ C.k, c.ρ₁ i = s.α₁ i / f) → (∀ i ≤ C.k, c.ρ₂ i = cρ * c.ρ₀ i) →
        c.depthConstant { D with γ := γ, γ_pos := hγ } C f cρ ≤ KD → ∀ {n : ℕ} (hk : n < C.k), (∀ i ≤ n, 0 ≤ ϱ i ∧ ϱ i ≤ s.ĝ i ^ κ₀) →
        (∀ X i, 0 ≤ collectBound C c κ ϱ hk X i) ∧
        (∀ X, IsConn X → ∀ i : Fin n, ∀ hD : ((i : ℕ) + 1) + c.depth C (i + 1) = n + 1, IsCollectedBound C (Nat.succ_le_of_lt (i.2.trans hk)) hD hk X (ϱ (i + 1)) κ (collectBound C c κ ϱ hk X i)) ∧
        ∀ X, ∑ i, collectBound C c κ ϱ hk X i ≤ βC * Real.exp (-(23 / 20 * κ * (C.pi (n + 1) hk).linSize X)) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2 ^ 11 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := hA ▸ mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (add_nonneg (pow_nonneg zero_le_two _) zero_le_one)) (Real.exp_pos _).le
  have hE0 : 0 ≤ A * KD ^ 4 := mul_nonneg hA0 (Even.pow_nonneg (by decide) _)
  have hE1 : 0 < A * KD ^ 4 + 1 := by linarith only [hE0]
  have hz : 0 < 2 * βC / (A * KD ^ 4 + 1) := div_pos (mul_pos two_pos hβC) hE1
  have hp : 0 < κ₀ - 4 := sub_pos.2 hκ₀
  refine ⟨min (Real.exp (-(D.r / Real.log L))) (min (Real.exp (-(1 / 2))) ((2 * βC / (A * KD ^ 4 + 1)) ^ (κ₀ - 4)⁻¹)), lt_min (Real.exp_pos _) (lt_min (Real.exp_pos _) (Real.rpow_pos_of_pos hz _)),
    (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (Real.exp_lt_one_iff.2 (by norm_num))), fun γ hγ hγ5 {s C} hs hCL {c ϱ} hρ₀ hρ₁ hρ₂ hKD {n} hk hϱ => ?_⟩
  subst hCL
  have g1 : γ ≤ Real.exp (-(D.r / Real.log C.L)) := hγ5.trans (min_le_left _ _)
  have g2 : γ ≤ Real.exp (-(1 / 2)) := hγ5.trans ((min_le_right _ _).trans (min_le_left _ _))
  have g3 : γ ≤ (2 * βC / (A * KD ^ 4 + 1)) ^ (κ₀ - 4)⁻¹ := hγ5.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hγ1 : γ < 1 := g2.trans_lt (Real.exp_lt_one_iff.2 (by norm_num))
  have hγr : 2 * D.r / Real.log C.L ≤ logInv γ := by
    have h1 := Real.log_le_log hγ g1
    rw [Real.log_exp] at h1
    rw [logInv_eq, mul_div_assoc]
    linarith only [h1]
  have hg0 : ∀ j ≤ C.k, 0 ≤ s.ĝ j ^ κ₀ := fun j hj => Real.rpow_nonneg (hs.ĝ_pos j hj).le _
  -- the growth of the radii
  have hα : ∀ (Cα q : ℝ), 0 < Cα → 0 ≤ q → ∀ i g, i < g → g ≤ C.k → Cα * s.ĝ g * logInv (s.ĝ g) ^ q / f ≤
      (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * (Cα * s.ĝ i * logInv (s.ĝ i) ^ q / f) := fun Cα q hCα hq i g hig hg => by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hs.radius_le hγ1 hCα.le hq hig hg) hf.le
  have r0 : ∀ i g, i < g → g ≤ C.k → c.ρ₀ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * c.ρ₀ i := fun i g hig hg => by
    rw [hρ₀ g hg, hρ₀ i (hig.le.trans hg), hs.α₀_eq g hg, hs.α₀_eq i (hig.le.trans hg)]
    exact hα D.Cα₀ D.q₀ D.Cα₀_pos hq₀ i g hig hg
  have r1 : ∀ i g, i < g → g ≤ C.k → c.ρ₁ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * c.ρ₁ i := fun i g hig hg => by
    rw [hρ₁ g hg, hρ₁ i (hig.le.trans hg), hs.α₁_eq g hg, hs.α₁_eq i (hig.le.trans hg)]
    exact hα D.Cα₁ D.q₁ D.Cα₁_pos hq₁ i g hig hg
  have r2 : ∀ i g, i < g → g ≤ C.k → c.ρ₂ g ≤ (1 + D.β₀) * Real.sqrt ((g : ℝ) - i) * c.ρ₂ i := fun i g hig hg => by
    rw [hρ₂ g hg, hρ₂ i (hig.le.trans hg)]
    exact (mul_le_mul_of_nonneg_left (r0 i g hig hg) hcρ.le).trans_eq (by ring)
  -- the constants of the scales
  have hc0 : ∀ i ≤ n, 0 ≤ collectedConst C κ (c.depth C) ϱ i := fun i hi =>
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (add_nonneg (pow_nonneg zero_le_two _) zero_le_one)) (Real.exp_pos _).le)
      (pow_nonneg (Nat.cast_nonneg _) _)) (hϱ i hi).1
  refine ⟨fun X i => ?_, fun X hX i hD => ?_, fun X => ?_⟩
  · unfold collectBound
    split_ifs
    · exact mul_nonneg (hc0 _ (Nat.succ_le_of_lt i.2)) (Real.exp_pos _).le
    · exact le_rfl
  · unfold collectBound
    rw [ite_eq_left hD]
    exact isCollectedBound_const hL hκ (hϱ _ (Nat.succ_le_of_lt i.2)).1 (CollectionRadii.one_le_depth _) (Nat.succ_le_of_lt (i.2.trans hk)) hD hk hX
  · have hK0 : 0 ≤ c.depthConstant { D with γ := γ, γ_pos := hγ } C f cρ := (Nat.cast_nonneg _).trans (CollectionRadii.L_le_depthConstant f cρ)
    have hE' : 2 ^ 11 * (2 ^ (6 * 2 ^ 10) + 1) * Real.exp (24 * κ) * c.depthConstant { D with γ := γ, γ_pos := hγ } C f cρ ^ 4 ≤ A * KD ^ 4 := by
      rw [← hA]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK0 hKD 4) hA0
    have h1 := sum_collectedConst_le (R := c) hs hγr g2 hq₀ hq₁ hf hcρ r0 r1 r2 (m := n + 1) hk (fun j hj => hρ₀ j (hj.trans hk)) (fun j hj => hρ₁ j (hj.trans hk)) (fun j hj => hρ₂ j (hj.trans hk))
      (κ := κ) (κ₀ := κ₀) (E₀c := A * KD ^ 4) hκ₀.le hE' (ϱ := fun j => if j ≤ n then ϱ j else 0) (fun j hj => by
        split_ifs with h
        · exact (hϱ j h).2
        · exact hg0 j (hj.trans hk))
    have h2 : ∑ i : CollectIdx (c.depth C) (n + 1), collectedConst C κ (c.depth C) ϱ i.1 =
        ∑ i : CollectIdx (c.depth C) (n + 1), collectedConst C κ (c.depth C) (fun j => if j ≤ n then ϱ j else 0) i.1 := sum_congr rfl fun i _ => by
      unfold collectedConst
      exact congrArg _ (ite_eq_left (Nat.lt_succ_iff.1 i.spec.1)).symm
    have h3 : s.ĝ (n + 1) ^ (κ₀ - 4) ≤ 2 * βC / (A * KD ^ 4 + 1) :=
      (Real.rpow_le_rpow (hs.ĝ_pos _ hk).le ((hs.ĝ_le _ hk).trans g3) hp.le).trans_eq (Real.rpow_inv_rpow hz.le hp.ne')
    have h4 : A * KD ^ 4 * s.ĝ (n + 1) ^ (κ₀ - 4) ≤ 2 * βC :=
      (mul_le_mul (by linarith only : A * KD ^ 4 ≤ A * KD ^ 4 + 1) h3 (Real.rpow_nonneg (hs.ĝ_pos _ hk).le _) hE1.le).trans_eq (mul_div_cancel₀ _ hE1.ne')
    rw [sum_collectBound_le, h2]
    exact mul_le_mul_of_nonneg_right (h1.trans (by linarith only [h4])) (Real.exp_pos _).le

end CoreLean.WilsonLoop

end
