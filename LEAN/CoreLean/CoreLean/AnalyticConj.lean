module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# The conjugate of an analytic map

For antilinear continuous maps `σ_V : V → V` and `σ_F : F → F` (conjugations), and a map `f` analytic at `σ_Vx`, the
map `y ↦ σ_F(f(σ_Vy))` is analytic at `x`: its power series has the terms
`p̄_n(v₁, …, v_n) = σ_F(p_n(σ_Vv₁, …, σ_Vv_n))`, which are complex multilinear because the two conjugations cancel
(`conjML`), with `‖p̄_n‖ ≤ ‖σ_F‖‖p_n‖‖σ_V‖ⁿ`. This is the holomorphy of `q ↦ \overline{𝒦(\bar q)}` in the proof of
`lem:real-walk-families`(ii) (BALABAN_CORE.tex, l. 9762).
-/

open scoped NNReal ENNReal

noncomputable section

namespace CoreLean

namespace AnalyticConj

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- **The conjugated multilinear map** `σ_F ∘ q ∘ (σ_V, …, σ_V)`. -/
def conjML {n : ℕ} (σV : V →L⋆[ℂ] V) (σF : F →L⋆[ℂ] F)
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => V) F) : ContinuousMultilinearMap ℂ (fun _ : Fin n => V) F :=
  MultilinearMap.mkContinuous
    { toFun := fun v => σF (q fun i => σV (v i))
      map_update_add' := fun v i x y => by
        have h : ∀ z : V, (fun j => σV (Function.update v i z j)) = Function.update (fun j => σV (v j)) i (σV z) :=
          fun z => funext fun j => by
            by_cases hj : j = i
            · subst hj; simp
            · simp [Function.update_of_ne hj]
        simp only [h, map_add, q.map_update_add]
      map_update_smul' := fun v i c x => by
        have h : ∀ z : V, (fun j => σV (Function.update v i z j)) = Function.update (fun j => σV (v j)) i (σV z) :=
          fun z => funext fun j => by
            by_cases hj : j = i
            · subst hj; simp
            · simp [Function.update_of_ne hj]
        simp only [h, map_smulₛₗ, q.map_update_smul]
        simp }
    (‖σF‖ * ‖q‖ * ‖σV‖ ^ n) fun v => by
      simp only [MultilinearMap.coe_mk]
      calc ‖σF (q fun i => σV (v i))‖ ≤ ‖σF‖ * ‖q fun i => σV (v i)‖ := σF.le_opNorm _
        _ ≤ ‖σF‖ * (‖q‖ * ∏ i, ‖σV (v i)‖) :=
            mul_le_mul_of_nonneg_left (q.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖σF‖ * (‖q‖ * ∏ i, (‖σV‖ * ‖v i‖)) := by
            gcongr with i
            exact σV.le_opNorm _
        _ = ‖σF‖ * ‖q‖ * ‖σV‖ ^ n * ∏ i, ‖v i‖ := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring

lemma conjML_apply {n : ℕ} (σV : V →L⋆[ℂ] V) (σF : F →L⋆[ℂ] F)
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => V) F) (v : Fin n → V) :
    conjML σV σF q v = σF (q fun i => σV (v i)) := rfl

lemma norm_conjML_le {n : ℕ} (σV : V →L⋆[ℂ] V) (σF : F →L⋆[ℂ] F)
    (q : ContinuousMultilinearMap ℂ (fun _ : Fin n => V) F) : ‖conjML σV σF q‖ ≤ ‖σF‖ * ‖q‖ * ‖σV‖ ^ n :=
  MultilinearMap.mkContinuous_norm_le _ (by positivity) _

/-- **The conjugate of an analytic map is analytic**: if `f` is analytic at `σ_Vx`, then `y ↦ σ_F(f(σ_Vy))` is
analytic at `x`. -/
theorem analyticAt_conj (σV : V →L⋆[ℂ] V) (σF : F →L⋆[ℂ] F) {f : V → F} {x : V}
    (hf : AnalyticAt ℂ f (σV x)) : AnalyticAt ℂ (fun y => σF (f (σV y))) x := by
  obtain ⟨p, r, hp⟩ := hf
  -- a finite radius `ρ < r` and the factor `c = max(‖σ_V‖, 1)`
  obtain ⟨ρ, hρ0, hρr⟩ : ∃ ρ : ℝ≥0, 0 < ρ ∧ (ρ : ℝ≥0∞) < r := by
    obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
    exact ⟨ρ, by exact_mod_cast hρ0, hρr⟩
  set c : ℝ≥0 := max ‖σV‖₊ 1
  have hc1 : 1 ≤ c := le_max_right _ _
  have hc0 : 0 < c := lt_of_lt_of_le one_pos hc1
  have hσc : ‖σV‖₊ ≤ c := le_max_left _ _
  set r' : ℝ≥0 := ρ / c
  have hr'c : r' * c = ρ := div_mul_cancel₀ ρ hc0.ne'
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius (hρr.trans_le hp.r_le)
  refine ⟨fun n => conjML σV σF (p n), r', ?_⟩
  refine
    { r_le := ?_
      r_pos := by simp only [ENNReal.coe_pos]; exact div_pos hρ0 hc0
      hasSum := ?_ }
  · -- the radius: `‖p̄_n‖r'ⁿ ≤ ‖σ_F‖‖p_n‖(‖σ_V‖r')ⁿ ≤ ‖σ_F‖‖p_n‖ρⁿ ≤ ‖σ_F‖C`
    refine FormalMultilinearSeries.le_radius_of_bound _ (‖σF‖ * C) fun n => ?_
    have hσr : ‖σV‖ * (r' : ℝ) ≤ ρ := by
      have : (‖σV‖₊ : ℝ) * r' ≤ c * r' := mul_le_mul_of_nonneg_right (by exact_mod_cast hσc) r'.2
      calc ‖σV‖ * (r' : ℝ) = (‖σV‖₊ : ℝ) * r' := rfl
        _ ≤ c * r' := this
        _ = ρ := by rw [mul_comm]; exact_mod_cast hr'c
    calc ‖conjML σV σF (p n)‖ * (r' : ℝ) ^ n ≤ ‖σF‖ * ‖p n‖ * ‖σV‖ ^ n * (r' : ℝ) ^ n :=
          mul_le_mul_of_nonneg_right (norm_conjML_le σV σF (p n)) (by positivity)
      _ = ‖σF‖ * (‖p n‖ * (‖σV‖ * (r' : ℝ)) ^ n) := by rw [mul_pow]; ring
      _ ≤ ‖σF‖ * (‖p n‖ * (ρ : ℝ) ^ n) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hσr n) (norm_nonneg _)) (norm_nonneg _)
      _ ≤ ‖σF‖ * C := mul_le_mul_of_nonneg_left (hC n) (norm_nonneg _)
  · -- the sums: `σ_Vy` lies in the ball of the radius `ρ < r`, and `σ_F` commutes with the sum
    intro y hy
    have hy' : ‖y‖₊ < r' := by
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] at hy
      exact_mod_cast hy
    have hσy : σV y ∈ Metric.eball (0 : V) r := by
      have h1 : ‖σV y‖₊ ≤ ‖σV‖₊ * ‖y‖₊ := σV.le_opNNNorm y
      have h2 : ‖σV‖₊ * ‖y‖₊ ≤ c * ‖y‖₊ := mul_le_mul_of_nonneg_right hσc (by positivity)
      have h3 : c * ‖y‖₊ < c * r' := mul_lt_mul_of_pos_left hy' hc0
      have h4 : ‖σV y‖₊ < ρ := by
        calc ‖σV y‖₊ ≤ c * ‖y‖₊ := h1.trans h2
          _ < c * r' := h3
          _ = ρ := by rw [mul_comm]; exact hr'c
      rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
      exact lt_of_lt_of_le (by exact_mod_cast h4) hρr.le
    have hs := σF.hasSum (hp.hasSum hσy)
    rw [← map_add] at hs
    exact hs

end AnalyticConj

end CoreLean
