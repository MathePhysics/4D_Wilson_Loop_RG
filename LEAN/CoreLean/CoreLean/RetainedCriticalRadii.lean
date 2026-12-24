module

public import CoreLean.TacticBase
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-! The two radii and the uniform linear estimate for the critical
configuration, independent of the sequence and its reference field. -/

namespace CoreLean.WalkLocal

/-- The converse radius and the smaller forward radius obey the bounds
for the first fixed point and its real representative. -/
structure CriticalRadii (B C K q C₅ r t a₄ β η a ρ a₅ : ℝ) : Prop where
  a_pos : 0 < a
  rho_pos : 0 < ρ
  a5_pos : 0 < a₅
  a5_le : a₅ ≤ a
  converse_ball : a ≤ r / 4
  converse_lift : (2 + 2 * q * B) * a ≤ a₄
  converse_ray : 2 * a < ρ
  chart : 3 * ρ ≤ t
  linearising_ball : ρ ≤ r
  converse_move : 2 * a + C₅ * (2 * a)^2 ≤ η
  estimates : ∀ α b : ℝ, 0 ≤ α → α ≤ a₅ → 0 ≤ b → b ≤ a₅ →
    B * b ≤ a₄ ∧
    C * (K * α + (B * b)^2) < a₄ ∧
    C * (K * α + (B * b)^2) + B * b < min ρ r ∧
    C * (K * α + b) < min β (min t (r / 4)) ∧
    C * K * (α + b) ≤ min a η

theorem critical_radii_choose {B C K q C₅ r t a₄ β η : ℝ}
    (hB : 1 ≤ B) (hC : 1 ≤ C) (hK : 1 ≤ K) (hq : 0 ≤ q) (hC₅ : 0 ≤ C₅)
    (hr : 0 < r) (ht : 0 < t) (ha₄ : 0 < a₄) (hβ : 0 < β) (hη : 0 < η) :
    ∃ a ρ a₅ : ℝ, CriticalRadii B C K q C₅ r t a₄ β η a ρ a₅ := by
  let ρ := min (r / 2) (t / 4)
  have hρ : 0 < ρ := lt_min (by positivity) (by positivity)
  have hρr : ρ ≤ r := (min_le_left _ _).trans (by linarith)
  have hρt : 3 * ρ ≤ t := by
    have h : ρ ≤ t / 4 := min_le_right _ _
    linarith only [h, ht]
  let a := min (min (ρ / 4) (r / 4)) (min (a₄ / (2 + 2 * q * B))
    (min (1 / (1 + 4 * C₅)) (η / 3)))
  have his : 0 < 2 + 2 * q * B := by positivity
  have ha : 0 < a := by unfold a; positivity
  have haρ : a ≤ ρ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have har : a ≤ r / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have haL := (le_div_iff₀ his).1 ((min_le_right _ _).trans (min_le_left _ _) : a ≤ a₄ / (2 + 2 * q * B))
  have haP : a ≤ 1 / (1 + 4 * C₅) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haη : a ≤ η / 3 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have haMove : 2 * a + C₅ * (2 * a)^2 ≤ η := by
    have hP := (le_div_iff₀ (by positivity : 0 < 1 + 4 * C₅)).1 haP
    have hQ : 4 * C₅ * a ≤ 1 := by linarith only [hP, ha.le]
    have hm := mul_le_mul_of_nonneg_right hQ ha.le
    nlinarith only [hm, haη]
  let D := min (min a₄ (min ρ r)) (min (min β (min t (r / 4))) (min a η))
  have hD : 0 < D := by unfold D; positivity
  let a₅ := min a (min (1 / B^2) (D / (4 * (C * K + B))))
  have ha₅ : 0 < a₅ := by unfold a₅; positivity
  have ha₅a : a₅ ≤ a := min_le_left _ _
  have ha₅B : a₅ ≤ 1 / B^2 := (min_le_right _ _).trans (min_le_left _ _)
  have ha₅D : a₅ ≤ D / (4 * (C * K + B)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a, ρ, a₅, ⟨ha, hρ, ha₅, ha₅a, har, by linarith only [haL],
    by linarith only [haρ,hρ], hρt, hρr, haMove, ?_⟩⟩
  intro α b hα hα₅ hb hb₅
  let s := α + b
  have hs : 0 ≤ s := add_nonneg hα hb
  have hs₅ : s ≤ 2 * a₅ := by dsimp only [s]; linarith only [hα₅,hb₅]
  have hKαb : K * α + b ≤ K * s := by
    unfold s
    rw [mul_add]
    exact add_le_add_right (le_mul_of_one_le_left hb hK) _
  have hBook : (B * b)^2 ≤ b := by
    have hb2 := (le_div_iff₀ (by positivity : 0 < B^2)).1 (hb₅.trans ha₅B)
    have h := mul_le_mul_of_nonneg_right hb2 hb
    nlinarith only [h]
  have hFix : C * (K * α + (B * b)^2) ≤ C * K * s := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((add_le_add_right hBook _).trans hKαb) (by positivity)
  have hSol : C * (K * α + b) ≤ C * K * s :=
    (mul_le_mul_of_nonneg_left hKαb (by positivity)).trans_eq (by ring)
  have hBbs : B * b ≤ B * s := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hα) (by positivity)
  have hCK : C * K * s ≤ (C * K + B) * s :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hs
  have hTiny : (C * K + B) * s < D := by
    have he := (le_div_iff₀ (by positivity : 0 < 4 * (C * K + B))).1 ha₅D
    have htiny := mul_le_mul_of_nonneg_left hs₅ (by positivity : 0 ≤ C * K + B)
    linarith only [he, htiny, hD]
  have hDa₄ : D ≤ a₄ := (min_le_left _ _).trans (min_le_left _ _)
  have hDρ : D ≤ min ρ r := (min_le_left _ _).trans (min_le_right _ _)
  have hDSol : D ≤ min β (min t (r / 4)) := (min_le_right _ _).trans (min_le_left _ _)
  have hDa : D ≤ min a η := (min_le_right _ _).trans (min_le_right _ _)
  have hBnb : B * b ≤ (C * K + B) * s :=
    hBbs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hs)
  exact ⟨(hBnb.trans (hTiny.le.trans hDa₄)),
    (hFix.trans hCK).trans_lt (hTiny.trans_le hDa₄),
    (add_le_add hFix hBbs).trans_lt (by rw [← add_mul]; exact hTiny.trans_le hDρ),
    (hSol.trans hCK).trans_lt (hTiny.trans_le hDSol),
    hCK.trans (hTiny.le.trans hDa)⟩


/-- The common plaquette, variation and second-difference budget. -/
structure CriticalMoveConditions (L N : ℕ) (cb CJ cCurve α ρ : ℝ) : Prop where
  reference : Real.sqrt N * α ≤ 1 / 512
  move : ρ ≤ 1 / 512
  current : α + 10 * ρ ≤ cb
  current_small : (1 + CJ) * (α + 10 * ρ) ≤ 1 / (48 * Real.sqrt N)
  field_small : ρ ≤ min 1 (1 / (48 * Real.sqrt N))
  absorb : 4 * (512 * N : ℝ) * ρ ≤ 1
  stationary : (L : ℝ)^2 * (α + 10 * ρ) ≤ cCurve

theorem critical_move_budget_choose (L N : ℕ) (hL : 0 < L) (hN : 0 < N)
    {cb CJ cCurve : ℝ} (hcb : 0 < cb) (hCJ : 0 ≤ CJ) (hcCurve : 0 < cCurve) :
    ∃ η : ℝ, 0 < η ∧
      ∀ α ρ : ℝ, α ≤ η → ρ ≤ η → CriticalMoveConditions L N cb CJ cCurve α ρ := by
  let n := Real.sqrt N
  let p := 1 / (48 * n)
  have hn : 0 < n := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hp : 0 < p := by unfold p; positivity
  let η := min (1 / (512 * (n + 1))) (min (cb / 11)
    (min (p / (11 * (1 + CJ))) (min (1 / (4 * (512 * N : ℝ)))
      (cCurve / (11 * (L : ℝ)^2)))))
  have hLp : 0 < (L : ℝ) := by exact_mod_cast hL
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hη : 0 < η := by unfold η; positivity
  refine ⟨η, hη, ?_⟩
  intro α ρ hα hρ
  have hη₁ : η ≤ 1 / (512 * (n + 1)) := min_le_left _ _
  have hη₂ : η ≤ cb / 11 := (min_le_right _ _).trans (min_le_left _ _)
  have hη₃ : η ≤ p / (11 * (1 + CJ)) := (min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _))
  have hη₄ : η ≤ 1 / (4 * (512 * N : ℝ)) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hη₅ : η ≤ cCurve / (11 * (L : ℝ)^2) := (min_le_right _ _).trans
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hArg : α + 10 * ρ ≤ 11 * η := by linarith only [hα, hρ]
  have hηn := (le_div_iff₀ (by positivity : 0 < 512 * (n + 1))).1 hη₁
  have hηn' : n * η ≤ 1 / 512 := by nlinarith only [hηn, hη.le]
  have hη512 : η ≤ 1 / 512 := by
    nlinarith only [hηn, mul_nonneg hn.le hη.le]
  have hηp := (le_div_iff₀ (by positivity : 0 < 11 * (1 + CJ))).1 hη₃
  have hηp' : η ≤ p := by nlinarith only [hηp, hη.le, mul_nonneg hη.le hCJ]
  have hLr : 0 < (L : ℝ) := by exact_mod_cast hL
  refine ⟨(mul_le_mul_of_nonneg_left hα hn.le).trans hηn', hρ.trans hη512, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hArg, hη₂]
  · have h := mul_le_mul_of_nonneg_left hArg (by positivity : 0 ≤ 1 + CJ)
    change _ ≤ p
    linarith only [h, hηp]
  · exact le_min (hρ.trans (hη512.trans (by norm_num))) (hρ.trans hηp')
  · have h := (le_div_iff₀ (by positivity : 0 < 4 * (512 * N : ℝ))).1 (hρ.trans hη₄)
    simpa only [mul_comm] using h
  · have h := mul_le_mul_of_nonneg_left hArg (sq_nonneg (L : ℝ))
    have h' := (le_div_iff₀ (by positivity : 0 < 11 * (L : ℝ)^2)).1 hη₅
    linarith only [h, h']

end CoreLean.WalkLocal