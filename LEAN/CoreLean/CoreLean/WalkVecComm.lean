/-
The products of two differences in `lem:vector-commutator` of BALABAN_CORE.tex: the differences `D_{U,μ}`, `D^*_{U,μ}` of
`def:differences` are the shifts with transports of `WalkCommutators` (`fwShift`, `bwShift`), and the commutator of a
real function `h` with a product of two differences is bounded at a site by the first form of the commutator
(`comm_DD_first`): "`|h - (h^{𝒟₂})^{𝒟₁}| ≤ 2a₀m_h` and `a₀𝒟₁𝒟₂u = T₁𝒟₂u - 𝒟₂u`, so that the first term is at most
`6m_h sup‖𝒟₂u‖`, and the commutator at a site `x` of the domain is at most `8m_h sup‖𝒟u‖ + m_h(Ma_j)⁻¹‖u(x)‖`".

* (the shifts of the differences are `sFw`, `sBw` of `WalkCommutators`, with `Dfw_eq`, `Dbw_eq`);
* `norm_D_le`: `‖(𝒟w)(x)‖ ≤ a⁻¹(2‖w(σx)‖ + ‖w(x)‖)` when the transports at most double the norms;
* `comm_DD_bound`.
-/
module

public import CoreLean.WalkCommutators

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkCommutators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {X : Type*}

/-- **A difference at a site**: `‖(𝒟w)(x)‖ ≤ a⁻¹(2‖w(σx)‖ + ‖w(x)‖)` when the transport at `x` at most doubles the
norms. -/
lemma norm_D_le (S : Shift N X) {a : ℝ} (ha : 0 < a) (w : X → Mat) (x : X)
    (hW : ∀ Z : Mat, ‖Ad (S.W x) Z‖ ≤ 2 * ‖Z‖) :
    ‖S.D (a : ℂ) w x‖ ≤ a⁻¹ * (2 * ‖w (S.σ x)‖ + ‖w x‖) := by
  have e : S.D (a : ℂ) w x = (a : ℂ)⁻¹ • (Ad (S.W x) (w (S.σ x)) - w x) := rfl
  rw [e, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add (hW _) le_rfl)) (by positivity)

lemma norm_mulF (φ : X → ℂ) (w : X → Mat) (x : X) : ‖mulF φ w x‖ = ‖φ x‖ * ‖w x‖ := by
  have e : mulF φ w x = φ x • w x := rfl
  rw [e, norm_smul]

/-- **The commutator with a product of two differences at a site**: with `|h - (h^{𝒟₂})^{𝒟₁}| ≤ 2am`, the first
differences of `h` (shifted or not) at most `m`, the second difference at most `m₂`, and a sup `Σ` of `‖𝒟₂u‖` at
`x` and `σ₁x` and of `‖𝒟₁u‖` at `x`, `‖([h, 𝒟₁𝒟₂]u)(x)‖ ≤ 8mΣ + m₂‖u(x)‖`. -/
theorem comm_DD_bound (S₁ S₂ : Shift N X) {a : ℝ} (ha : 0 < a) (h : X → ℂ) (u : X → Mat) (x : X)
    {m m₂ Sg : ℝ} (hm : 0 ≤ m)
    (hW₁ : ∀ Z : Mat, ‖Ad (S₁.W x) Z‖ ≤ 2 * ‖Z‖)
    (h12 : ‖(h - shF S₁.σ (shF S₂.σ h)) x‖ ≤ 2 * a * m)
    (hd1 : ‖dF (a : ℂ) S₁.σ (shF S₂.σ h) x‖ ≤ m) (hd2 : ‖shF S₁.σ (dF (a : ℂ) S₂.σ h) x‖ ≤ m)
    (hdd : ‖dF (a : ℂ) S₁.σ (dF (a : ℂ) S₂.σ h) x‖ ≤ m₂)
    (hS2x : ‖S₂.D (a : ℂ) u x‖ ≤ Sg) (hS2σ : ‖S₂.D (a : ℂ) u (S₁.σ x)‖ ≤ Sg) (hS1x : ‖S₁.D (a : ℂ) u x‖ ≤ Sg) :
    ‖(mulF h (S₁.D (a : ℂ) (S₂.D (a : ℂ) u)) - S₁.D (a : ℂ) (S₂.D (a : ℂ) (mulF h u))) x‖ ≤
      8 * m * Sg + m₂ * ‖u x‖ := by
  rw [comm_DD_first]
  simp only [Pi.sub_apply]
  have hSg : 0 ≤ Sg := (norm_nonneg _).trans hS2x
  have hDD : ‖S₁.D (a : ℂ) (S₂.D (a : ℂ) u) x‖ ≤ a⁻¹ * (3 * Sg) :=
    (norm_D_le S₁ ha _ x hW₁).trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have t1 : ‖mulF (h - shF S₁.σ (shF S₂.σ h)) (S₁.D (a : ℂ) (S₂.D (a : ℂ) u)) x‖ ≤ 6 * m * Sg := by
    rw [norm_mulF]
    calc ‖(h - shF S₁.σ (shF S₂.σ h)) x‖ * ‖S₁.D (a : ℂ) (S₂.D (a : ℂ) u) x‖
        ≤ (2 * a * m) * (a⁻¹ * (3 * Sg)) := mul_le_mul h12 hDD (norm_nonneg _) (by positivity)
      _ = 6 * m * Sg := by field_simp; ring
  have t2 : ‖mulF (dF (a : ℂ) S₁.σ (shF S₂.σ h)) (S₂.D (a : ℂ) u) x‖ ≤ m * Sg := by
    rw [norm_mulF]; exact mul_le_mul hd1 hS2x (norm_nonneg _) hm
  have t3 : ‖mulF (shF S₁.σ (dF (a : ℂ) S₂.σ h)) (S₁.D (a : ℂ) u) x‖ ≤ m * Sg := by
    rw [norm_mulF]; exact mul_le_mul hd2 hS1x (norm_nonneg _) hm
  have t4 : ‖mulF (dF (a : ℂ) S₁.σ (dF (a : ℂ) S₂.σ h)) u x‖ ≤ m₂ * ‖u x‖ := by
    rw [norm_mulF]; exact mul_le_mul_of_nonneg_right hdd (norm_nonneg _)
  calc _ ≤ ‖mulF (h - shF S₁.σ (shF S₂.σ h)) (S₁.D (a : ℂ) (S₂.D (a : ℂ) u)) x‖ +
        ‖mulF (dF (a : ℂ) S₁.σ (shF S₂.σ h)) (S₂.D (a : ℂ) u) x‖ +
        ‖mulF (shF S₁.σ (dF (a : ℂ) S₂.σ h)) (S₁.D (a : ℂ) u) x‖ +
        ‖mulF (dF (a : ℂ) S₁.σ (dF (a : ℂ) S₂.σ h)) u x‖ := by
          refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl)
    _ ≤ 6 * m * Sg + m * Sg + m * Sg + m₂ * ‖u x‖ := by gcongr
    _ = 8 * m * Sg + m₂ * ‖u x‖ := by ring

end WalkCommutators
end CoreLean

end
