module

public import CoreLean.TacticBase
public import Mathlib.Algebra.Order.Star.Real

@[expose] public section

/-! # `prop:near-pairs`, the arithmetic of the plaquettes and the current of `(iii)`

The errors of the interpolation in `τ` (step 7, `near_step7`) and of the moved field (step 8, `near_step8`) are
quadratic in the weighted sum `S₀` of `B(0)` and linear in the weighted sum `S_D` of `B'' − τB(0)`; with
`X = B₆S₀ + QS₀²`, `Q ⩽ Q_m`, `S₀, S_D ⩽ 1` and `X + B₆S_D ⩽ 1`, the sum of the errors is at most
`C_E(S₀² + S_D)`, `C_E = 10⁴N(1 + B₆ + Q_m)²`, in the units `(a₀/a_j)²` of the plaquettes and `a_j^{−3}` of the current.
* `cur_term_le`, `iii_plaq_arith`, `iii_current_arith`. -/

noncomputable section

namespace CoreLean
namespace RetainedSmallField

/-- `a_j³·512N((X/a_j + a₀X/a_j²)X/a_j² + (X/a_j)³) ⩽ 1536NX²` for `a₀ ⩽ a_j` and `0 ⩽ X ⩽ 1`. -/
theorem cur_term_le {a aj X N : ℝ} (ha : 0 ≤ a) (haj : a ≤ aj) (haj0 : 0 < aj) (hX0 : 0 ≤ X) (hX1 : X ≤ 1)
    (hN : 0 ≤ N) :
    aj ^ 3 * (512 * N * ((X / aj + a * (X / aj ^ 2)) * (X / aj ^ 2) + (X / aj) ^ 3)) ≤ 1536 * N * X ^ 2 := by
  have e : aj ^ 3 * (512 * N * ((X / aj + a * (X / aj ^ 2)) * (X / aj ^ 2) + (X / aj) ^ 3)) =
      512 * N * (X ^ 2 + (a / aj) * X ^ 2 + X ^ 3) := by
    field_simp
  rw [e]
  have h1 : a / aj ≤ 1 := (div_le_one₀ haj0).2 haj
  have h2 : (a / aj) * X ^ 2 ≤ X ^ 2 := mul_le_of_le_one_left (sq_nonneg _) h1
  have h3 : X ^ 3 ≤ X ^ 2 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (sq_nonneg _) hX1
  have h4 : X ^ 2 + (a / aj) * X ^ 2 + X ^ 3 ≤ 3 * X ^ 2 := by linarith only [h2, h3]
  calc 512 * N * (X ^ 2 + (a / aj) * X ^ 2 + X ^ 3) ≤ 512 * N * (3 * X ^ 2) :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 1536 * N * X ^ 2 := by ring

/-- The bounds of the size of `X = B₆S₀ + QS₀²` and of `X + B₆S_D`. -/
theorem iii_X_bounds {B₆ Qv Qm S0 SD : ℝ} (hB : 0 ≤ B₆) (hQ0 : 0 ≤ Qv) (hQ : Qv ≤ Qm) (hS0 : 0 ≤ S0)
    (hS1 : S0 ≤ 1) (hSD0 : 0 ≤ SD) (hSD1 : SD ≤ 1) :
    (B₆ * S0 + Qv * S0 ^ 2) ^ 2 ≤ (B₆ + Qm) ^ 2 * S0 ^ 2 ∧
    ((B₆ * S0 + Qv * S0 ^ 2) + B₆ * SD) ^ 2 ≤ 2 * ((B₆ + Qm) ^ 2 * S0 ^ 2) + 2 * (B₆ ^ 2 * SD) := by
  have hS2 : S0 ^ 2 ≤ S0 := by rw [sq]; exact mul_le_of_le_one_left hS0 hS1
  have hX0 : 0 ≤ B₆ * S0 + Qv * S0 ^ 2 := by positivity
  have hX : B₆ * S0 + Qv * S0 ^ 2 ≤ (B₆ + Qm) * S0 := by
    have : Qv * S0 ^ 2 ≤ Qm * S0 := mul_le_mul hQ hS2 (sq_nonneg _) (hQ0.trans hQ)
    linarith only [this]
  have hXsq : (B₆ * S0 + Qv * S0 ^ 2) ^ 2 ≤ (B₆ + Qm) ^ 2 * S0 ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hX0 hX 2
  refine ⟨hXsq, ?_⟩
  have hSD2 : SD ^ 2 ≤ SD := by rw [sq]; exact mul_le_of_le_one_left hSD0 hSD1
  have h1 : ((B₆ * S0 + Qv * S0 ^ 2) + B₆ * SD) ^ 2 ≤ 2 * (B₆ * S0 + Qv * S0 ^ 2) ^ 2 + 2 * (B₆ * SD) ^ 2 := by
    nlinarith only [sq_nonneg ((B₆ * S0 + Qv * S0 ^ 2) - B₆ * SD)]
  have h2 : (B₆ * SD) ^ 2 ≤ B₆ ^ 2 * SD := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_left hSD2 (sq_nonneg _)
  linarith only [h1, h2, hXsq]

/-- **The plaquettes of `(iii)`**: steps 7 and 8 after the bound `P₁(a₀/a_j)²` of `e^{ia₀𝓗(B(0))}`. -/
theorem iii_plaq_arith {a aj B₆ Qv Qm S0 SD N P₁ p0 p1 p2 : ℝ} (hB : 0 ≤ B₆)
    (hQ0 : 0 ≤ Qv) (hQ : Qv ≤ Qm) (hS0 : 0 ≤ S0) (hS1 : S0 ≤ 1) (hSD0 : 0 ≤ SD) (hSD1 : SD ≤ 1) (hN : 1 ≤ N)
    (hp0 : p0 ≤ P₁ * (a / aj) ^ 2)
    (hp1 : p1 ≤ p0 + 2 * (2 * (a / aj) ^ 2 * (Qv * S0 ^ 2) + (4 * a * (B₆ * S0 + Qv * S0 ^ 2) / aj) ^ 2))
    (hp2 : p2 ≤ p1 + 2 * (a / aj) ^ 2 * (B₆ * SD) + (4 * a * ((B₆ * S0 + Qv * S0 ^ 2) + B₆ * SD) / aj) ^ 2 +
      (4 * a * (B₆ * S0 + Qv * S0 ^ 2) / aj) ^ 2) :
    p2 ≤ (P₁ + 10000 * N * (1 + B₆ + Qm) ^ 2 * (S0 ^ 2 + SD)) * (a / aj) ^ 2 := by
  obtain ⟨hX1, hX2⟩ := iii_X_bounds hB hQ0 hQ hS0 hS1 hSD0 hSD1
  set r := (a / aj) ^ 2 with hr
  have hr0 : 0 ≤ r := sq_nonneg _
  set X := B₆ * S0 + Qv * S0 ^ 2 with hXd
  have e1 : (4 * a * X / aj) ^ 2 = 16 * X ^ 2 * r := by rw [hr]; ring
  have e2 : (4 * a * (X + B₆ * SD) / aj) ^ 2 = 16 * (X + B₆ * SD) ^ 2 * r := by rw [hr]; ring
  rw [e1] at hp1
  rw [e1, e2] at hp2
  set u := B₆ + Qm with hu
  have hu0 : 0 ≤ u := by linarith only [hB, hQ0, hQ]
  -- the sum of the errors
  have hE : 4 * (Qv * S0 ^ 2) + 32 * X ^ 2 + 2 * (B₆ * SD) + 16 * (X + B₆ * SD) ^ 2 + 16 * X ^ 2 ≤
      10000 * N * (1 + u) ^ 2 * (S0 ^ 2 + SD) := by
    have h1 : Qv * S0 ^ 2 ≤ u * S0 ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hB, hQ]) (sq_nonneg _)
    have h2 : B₆ * SD ≤ u * SD := mul_le_mul_of_nonneg_right (by linarith only [hQ0, hQ]) hSD0
    have h3 : B₆ ^ 2 * SD ≤ u ^ 2 * SD := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB (by linarith only [hQ0, hQ]) 2) hSD0
    have hsum : 4 * (Qv * S0 ^ 2) + 32 * X ^ 2 + 2 * (B₆ * SD) + 16 * (X + B₆ * SD) ^ 2 + 16 * X ^ 2 ≤
        100 * (1 + u) ^ 2 * (S0 ^ 2 + SD) := by
      have hu1 : u ≤ (1 + u) ^ 2 := by nlinarith only [hu0]
      have hu2 : u ^ 2 ≤ (1 + u) ^ 2 := by nlinarith only [hu0]
      have k1 : u * S0 ^ 2 ≤ (1 + u) ^ 2 * S0 ^ 2 := mul_le_mul_of_nonneg_right hu1 (sq_nonneg _)
      have k2 : u ^ 2 * S0 ^ 2 ≤ (1 + u) ^ 2 * S0 ^ 2 := mul_le_mul_of_nonneg_right hu2 (sq_nonneg _)
      have k3 : u * SD ≤ (1 + u) ^ 2 * SD := mul_le_mul_of_nonneg_right hu1 hSD0
      have k4 : u ^ 2 * SD ≤ (1 + u) ^ 2 * SD := mul_le_mul_of_nonneg_right hu2 hSD0
      have hl : 100 * (1 + u) ^ 2 * (S0 ^ 2 + SD) = 100 * ((1 + u) ^ 2 * S0 ^ 2) + 100 * ((1 + u) ^ 2 * SD) := by
        ring
      rw [hl]
      have z1 : 0 ≤ (1 + u) ^ 2 * S0 ^ 2 := by positivity
      have z2 : 0 ≤ (1 + u) ^ 2 * SD := by positivity
      linarith only [h1, h2, h3, hX1, hX2, k1, k2, k3, k4, z1, z2]
    have hpos : 0 ≤ (1 + u) ^ 2 * (S0 ^ 2 + SD) := by positivity
    have : 100 * (1 + u) ^ 2 * (S0 ^ 2 + SD) ≤ 10000 * N * (1 + u) ^ 2 * (S0 ^ 2 + SD) := by
      have e : 10000 * N * (1 + u) ^ 2 * (S0 ^ 2 + SD) = (100 * N) * (100 * ((1 + u) ^ 2 * (S0 ^ 2 + SD))) := by
        ring
      rw [e]
      have : 100 * ((1 + u) ^ 2 * (S0 ^ 2 + SD)) ≤ (100 * N) * (100 * ((1 + u) ^ 2 * (S0 ^ 2 + SD))) :=
        le_mul_of_one_le_left (by positivity) (by linarith only [hN])
      linarith only [this]
    linarith only [hsum, this]
  have hEr := mul_le_mul_of_nonneg_right hE hr0
  have e3 : (P₁ + 10000 * N * (1 + u) ^ 2 * (S0 ^ 2 + SD)) * r =
      P₁ * r + 10000 * N * (1 + u) ^ 2 * (S0 ^ 2 + SD) * r := by ring
  rw [show 1 + B₆ + Qm = 1 + u by rw [hu]; ring, e3]
  have e4 : (4 * (Qv * S0 ^ 2) + 32 * X ^ 2 + 2 * (B₆ * SD) + 16 * (X + B₆ * SD) ^ 2 + 16 * X ^ 2) * r =
      2 * (2 * r * (Qv * S0 ^ 2) + 16 * X ^ 2 * r) + 2 * r * (B₆ * SD) + 16 * (X + B₆ * SD) ^ 2 * r +
        16 * X ^ 2 * r := by ring
  rw [e4] at hEr
  linarith only [hp0, hp1, hp2, hEr]

/-- **The current of `(iii)`**: steps 7 and 8 after the bound `P₁` of `a_j³‖J(e^{ia₀𝓗(B(0))})‖`. -/
theorem iii_current_arith {a aj B₆ Qv Qm S0 SD N P₁ j0 j1 j2 : ℝ} (ha : 0 ≤ a) (haj : a ≤ aj) (haj0 : 0 < aj)
    (hB : 0 ≤ B₆) (hQ0 : 0 ≤ Qv) (hQ : Qv ≤ Qm) (hS0 : 0 ≤ S0) (hS1 : S0 ≤ 1) (hSD0 : 0 ≤ SD) (hSD1 : SD ≤ 1)
    (hN : 1 ≤ N) (hX : (B₆ * S0 + Qv * S0 ^ 2) + B₆ * SD ≤ 1) (hj0 : j0 ≤ P₁)
    (hj1 : j1 ≤ j0 + 2 * (Qv * S0 ^ 2 + aj ^ 3 * (512 * N * ((((B₆ * S0 + Qv * S0 ^ 2) / aj +
      a * ((B₆ * S0 + Qv * S0 ^ 2) / aj ^ 2)) * ((B₆ * S0 + Qv * S0 ^ 2) / aj ^ 2) +
        ((B₆ * S0 + Qv * S0 ^ 2) / aj) ^ 3)))))
    (hj2 : j2 ≤ j1 + B₆ * SD + 2 * (aj ^ 3 * (512 * N * (((((B₆ * S0 + Qv * S0 ^ 2) + B₆ * SD) / aj +
      a * (((B₆ * S0 + Qv * S0 ^ 2) + B₆ * SD) / aj ^ 2)) * (((B₆ * S0 + Qv * S0 ^ 2) + B₆ * SD) / aj ^ 2) +
        (((B₆ * S0 + Qv * S0 ^ 2) + B₆ * SD) / aj) ^ 3))))) :
    j2 ≤ P₁ + 10000 * N * (1 + B₆ + Qm) ^ 2 * (S0 ^ 2 + SD) := by
  obtain ⟨hX1, hX2⟩ := iii_X_bounds hB hQ0 hQ hS0 hS1 hSD0 hSD1
  set X := B₆ * S0 + Qv * S0 ^ 2 with hXd
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ X + B₆ * SD := by positivity
  have hXle : X ≤ 1 := by linarith only [hX, hB, hSD0, mul_nonneg hB hSD0]
  have hN0 : 0 ≤ N := by linarith only [hN]
  have c1 := cur_term_le ha haj haj0 hX0 hXle hN0
  have c2 := cur_term_le ha haj haj0 hY0 hX hN0
  set u := B₆ + Qm with hu
  have hu0 : 0 ≤ u := by linarith only [hB, hQ0, hQ]
  have h1 : Qv * S0 ^ 2 ≤ u * S0 ^ 2 := mul_le_mul_of_nonneg_right (by linarith only [hB, hQ]) (sq_nonneg _)
  have h2 : B₆ * SD ≤ u * SD := mul_le_mul_of_nonneg_right (by linarith only [hQ0, hQ]) hSD0
  have h3 : B₆ ^ 2 * SD ≤ u ^ 2 * SD := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB (by linarith only [hQ0, hQ]) 2) hSD0
  have hu1 : u ≤ (1 + u) ^ 2 := by nlinarith only [hu0]
  have hu2 : u ^ 2 ≤ (1 + u) ^ 2 := by nlinarith only [hu0]
  have k1 : u * S0 ^ 2 ≤ (1 + u) ^ 2 * S0 ^ 2 := mul_le_mul_of_nonneg_right hu1 (sq_nonneg _)
  have k2 : u ^ 2 * S0 ^ 2 ≤ (1 + u) ^ 2 * S0 ^ 2 := mul_le_mul_of_nonneg_right hu2 (sq_nonneg _)
  have k3 : u * SD ≤ (1 + u) ^ 2 * SD := mul_le_mul_of_nonneg_right hu1 hSD0
  have k4 : u ^ 2 * SD ≤ (1 + u) ^ 2 * SD := mul_le_mul_of_nonneg_right hu2 hSD0
  -- `N`-weighted terms
  have m1 : 1536 * N * X ^ 2 ≤ 1536 * N * ((1 + u) ^ 2 * S0 ^ 2) :=
    mul_le_mul_of_nonneg_left (hX1.trans k2) (by positivity)
  have m2 : 1536 * N * (X + B₆ * SD) ^ 2 ≤ 1536 * N * (2 * ((1 + u) ^ 2 * S0 ^ 2) + 2 * ((1 + u) ^ 2 * SD)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hX2, k2, h3, k4]) (by positivity)
  have n1 : (1 + u) ^ 2 * S0 ^ 2 ≤ N * ((1 + u) ^ 2 * S0 ^ 2) := le_mul_of_one_le_left (by positivity) hN
  have n2 : (1 + u) ^ 2 * SD ≤ N * ((1 + u) ^ 2 * SD) := le_mul_of_one_le_left (by positivity) hN
  have e : 10000 * N * (1 + u) ^ 2 * (S0 ^ 2 + SD) = 10000 * (N * ((1 + u) ^ 2 * S0 ^ 2)) +
      10000 * (N * ((1 + u) ^ 2 * SD)) := by ring
  rw [show 1 + B₆ + Qm = 1 + u by rw [hu]; ring, e]
  have e1 : 1536 * N * ((1 + u) ^ 2 * S0 ^ 2) = 1536 * (N * ((1 + u) ^ 2 * S0 ^ 2)) := by ring
  have e2 : 1536 * N * (2 * ((1 + u) ^ 2 * S0 ^ 2) + 2 * ((1 + u) ^ 2 * SD)) =
      3072 * (N * ((1 + u) ^ 2 * S0 ^ 2)) + 3072 * (N * ((1 + u) ^ 2 * SD)) := by ring
  rw [e1] at m1
  rw [e2] at m2
  have z1 : 0 ≤ N * ((1 + u) ^ 2 * S0 ^ 2) := by positivity
  have z2 : 0 ≤ N * ((1 + u) ^ 2 * SD) := by positivity
  linarith only [hj0, hj1, hj2, c1, c2, m1, m2, h1, k1, n1, h2, k3, n2, z1, z2]

end RetainedSmallField
end CoreLean

end
