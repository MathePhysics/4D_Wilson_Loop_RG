module

public import CoreLean.WilsonLoop.Core.StepPolymerNums

@[expose] public section

/-!
# The radii of the arguments against the uncut walks and the admissibility

Core (`BALABAN_CORE.tex`), the proof of `thm:step-density`, "The conditions which hold for small `γ`": every condition on the radii `α` (the pairs), `n'` (the forms), and `γ₀` (the
second entries) is linear in them, so all of them hold if `(1 + R)(α + n' + γ₀)` is at most a constant, where `R` is the radius of the parameters of the walks.

* `uncutCst`, `uncutBd_le`: the bound of the potentials of the uncut walks is a constant times `(α + n' + γ₀)t²e^{-κd}`.
* `exists_radii_nums`: **the conditions of `MinimiserConstants.exists_uncutFamily` and of `exists_stepAdm` on the radii.**
-/

open Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

/-- The constant of the potentials of the uncut walks: `B` is the constant of the activities. -/
def uncutCst (L c c' C₀ C₂ C₃ B : ℝ) : ℝ := (6 * C₃ * L + 2 * L ^ 3 / c' + 2 * C₀ / c + 4 * C₀ + 4 * C₂ * L / c) * |B|

/-- **The bound of the potentials of the uncut walks** (`MinimiserConstants.exists_uncutFamily`). -/
theorem uncutBd_le {L c c' C₀ C₂ C₃ α n' γ₀ a b₁ b₂ e₁ t e : ℝ} (hL : 1 ≤ L) (hc : 0 < c) (hc' : 0 < c') (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hα : 0 ≤ α)
    (hn : 0 ≤ n') (hγ : 0 ≤ γ₀) (he : 0 ≤ e) :
    a * ((3 * (C₃ * (2 * L * n')) + (2 / (c' / (L ^ 3 * α + n' + γ₀)) + (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) + 2 / (c / (C₂ * (2 * L * n'))))) * b₁ * b₂ * e₁ * t) * t * e ≤
      uncutCst L c c' C₀ C₂ C₃ (a * b₁ * b₂ * e₁) * (α + n' + γ₀) * t ^ 2 * e := by
  obtain ⟨u, hu⟩ : ∃ u, u = 3 * (C₃ * (2 * L * n')) + (2 / (c' / (L ^ 3 * α + n' + γ₀)) + (2 / (c / (C₀ * α)) + 4 * (C₀ * α)) + 2 / (c / (C₂ * (2 * L * n')))) := ⟨_, rfl⟩
  have h1 := uncut_bracket_le hL hc hc' hC₀ hC₂ hC₃ hα hn hγ
  have h0 : 0 ≤ u := by
    have hL0 : 0 ≤ L := zero_le_one.trans hL
    rw [hu]
    positivity
  rw [← hu] at h1 ⊢
  calc a * (u * b₁ * b₂ * e₁ * t) * t * e = u * (a * b₁ * b₂ * e₁) * (t ^ 2 * e) := by ring
    _ ≤ u * |a * b₁ * b₂ * e₁| * (t ^ 2 * e) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self _) h0) (mul_nonneg (sq_nonneg t) he)
    _ ≤ (6 * C₃ * L + 2 * L ^ 3 / c' + 2 * C₀ / c + 4 * C₀ + 4 * C₂ * L / c) * (α + n' + γ₀) * |a * b₁ * b₂ * e₁| * (t ^ 2 * e) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (mul_nonneg (sq_nonneg t) he)
    _ = _ := by unfold uncutCst; ring

/-- A multiple of a small number is small. -/
private theorem eventually_mul_lt (Q : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ s in 𝓝 (0 : ℝ), Q * s < b :=
  ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (mul_zero Q)).eventually_lt_const hb

/-- **The conditions on the radii of the arguments.** `W` is the factor `(2R_W + 20)L·L^{m_w} + 2L^{m₁}` of the uncut walks, and `W'` the one of the admissibility. -/
theorem exists_radii_nums {L W W' c₀ C₀ C₁ C₂ C₃ c c' c5 c5' B2 B2' cG γ b₁ : ℝ} (hL : 1 ≤ L) (hW : 0 ≤ W) (hW' : 0 ≤ W') (hc₀ : 0 < c₀) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hC₃ : 0 ≤ C₃) (hc : 0 < c) (hc' : 0 < c') (hc5 : 0 < c5) (hc5' : 0 < c5') (hB2 : 0 ≤ B2) (hB2' : 0 ≤ B2') (hcG : 0 < cG) (hγ : 0 < γ) (hb₁ : 0 < b₁) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ {α n' γ₀ R : ℝ}, 0 ≤ α → 0 ≤ n' → 0 ≤ γ₀ → 0 ≤ R → (1 + R) * (α + n' + γ₀) ≤ s₀ →
      -- the uncut walks
      (α ≤ c₀ ∧ W * (L ^ 3 * (C₁ * α)) ≤ c5 ∧ 2 * L ^ 2 * B2 * W * (L ^ 3 * (C₁ * α)) ≤ cG / 2 ∧ 64 * L ^ 6 * (C₁ * α) ≤ γ ∧ C₁ * α ≤ b₁ ∧ C₀ * α < c) ∧
      (2 * L * n' ≤ c₀ ∧ C₂ * (2 * L * n') < c ∧ L ^ 3 * α + n' + γ₀ < c' ∧ C₃ * (2 * L * n') ≤ 1) ∧
      -- the admissibility
      (W' * α ≤ c5' ∧ 2 * L ^ 2 * B2' * W' * α + L ^ 2 * (1 + R) * n' < cG ∧ 16 * L ^ 3 * (1 + R) * γ₀ < γ) := by
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL
  obtain ⟨s₁, hs₁, H⟩ := Metric.eventually_nhds_iff.1 ((eventually_mul_lt 1 hc₀).and ((eventually_mul_lt (W * (L ^ 3 * C₁)) hc5).and
    ((eventually_mul_lt (2 * L ^ 2 * B2 * W * (L ^ 3 * C₁)) (half_pos hcG)).and ((eventually_mul_lt (64 * L ^ 6 * C₁) hγ).and ((eventually_mul_lt C₁ hb₁).and
    ((eventually_mul_lt C₀ hc).and ((eventually_mul_lt (2 * L) hc₀).and ((eventually_mul_lt (C₂ * (2 * L)) hc).and ((eventually_mul_lt (L ^ 3) hc').and
    ((eventually_mul_lt (C₃ * (2 * L)) one_pos).and ((eventually_mul_lt W' hc5').and ((eventually_mul_lt (2 * L ^ 2 * B2' * W' + L ^ 2) hcG).and
      (eventually_mul_lt (16 * L ^ 3) hγ)))))))))))))
  refine ⟨s₁ / 2, half_pos hs₁, fun {α n' γ₀ R} hα hn hγ₀ hR hs => ?_⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (1 + R) * (α + n' + γ₀) := ⟨_, rfl⟩
  have hsum : 0 ≤ α + n' + γ₀ := add_nonneg (add_nonneg hα hn) hγ₀
  have e1 : α + n' + γ₀ ≤ u := by rw [hu]; exact le_mul_of_one_le_left hsum (by linarith only [hR])
  have hu0 : 0 ≤ u := hsum.trans e1
  have e2 : α ≤ u := by linarith only [e1, hn, hγ₀]
  have e3 : n' ≤ u := by linarith only [e1, hα, hγ₀]
  have e4 : (1 + R) * n' ≤ u := by rw [hu]; exact mul_le_mul_of_nonneg_left (by linarith only [hα, hγ₀]) (by linarith only [hR])
  have e5 : (1 + R) * γ₀ ≤ u := by rw [hu]; exact mul_le_mul_of_nonneg_left (by linarith only [hα, hn]) (by linarith only [hR])
  have mk : ∀ {Q x b : ℝ}, 0 ≤ Q → x ≤ u → Q * u < b → Q * x < b := fun hQ hx h => (mul_le_mul_of_nonneg_left hx hQ).trans_lt h
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩ := H (y := u) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hu0]
    rw [← hu] at hs
    linarith only [hs, hs₁])
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, mk hC₀ e2 k6⟩, ⟨(mk (by positivity) e3 k7).le, ?_, ?_, ?_⟩, (mk hW' e2 k11).le, ?_, ?_⟩
  · linarith only [k1, e2]
  · exact (le_of_eq (by ring)).trans (mk (by positivity) e2 k2).le
  · exact (le_of_eq (by ring)).trans (mk (by positivity) e2 k3).le
  · exact (le_of_eq (by ring)).trans (mk (by positivity) e2 k4).le
  · exact (mk hC₁ e2 k5).le
  · exact (le_of_eq (by ring)).trans_lt (mk (Q := C₂ * (2 * L)) (by positivity) e3 k8)
  · refine lt_of_le_of_lt ?_ (mk (Q := L ^ 3) (by positivity) e1 k9)
    linarith only [le_mul_of_one_le_left (add_nonneg hn hγ₀) hL3]
  · exact (le_of_eq (by ring)).trans (mk (Q := C₃ * (2 * L)) (by positivity) e3 k10).le
  · refine lt_of_le_of_lt ?_ k12
    linarith only [mul_le_mul_of_nonneg_left e2 (show 0 ≤ 2 * L ^ 2 * B2' * W' by positivity), mul_le_mul_of_nonneg_left e4 (sq_nonneg L)]
  · exact (le_of_eq (by ring)).trans_lt (mk (Q := 16 * L ^ 3) (by positivity) e5 k13)

end CoreLean.WilsonLoop

end
