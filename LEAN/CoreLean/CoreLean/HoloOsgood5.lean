module

public import CoreLean.HoloOsgood4

@[expose] public section

/-! # Holomorphic maps of several variables are analytic, V: the power series and the theorem

The formal multilinear series `p_k ≔ Σ_{|α| = k} monoMap α • a_α` (`pSeries`) has the diagonal
`p_k(y, …, y) = Σ_{|α|=k} y^α a_α` (`pSeries_diag`) and `‖p_k‖ ≤ (k+1)ⁿ M R^{−k}` (`norm_pSeries_le`, there being at most
`(k+1)ⁿ` multi-indices of degree `k`), so that its radius is at least `R`; regrouping the multiple series of
`cauchy_series` by degrees (`Finset.Nat.sigmaAntidiagonalTupleEquivTuple`, `HasSum.sigma`) gives
`HasFPowerSeriesOnBall f p c R` (`hasFPowerSeriesOnBall_pSeries`). For an open set `U ⊂ ℂⁿ` and `f` complex differentiable
on `U`, every point has a closed polydisc in `U` on which `f` is bounded, hence `f` is analytic on `U`
(`analyticOnNhd_of_differentiableOn_pi`).
* `pSeries`, `pSeries_diag`, `norm_pSeries_le`, `hasFPowerSeriesOnBall_pSeries`, `analyticOnNhd_of_differentiableOn_pi`. -/

open Complex Set MeasureTheory Metric Filter
open scoped Real NNReal ENNReal

noncomputable section

namespace CoreLean
namespace HoloOsgood

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

lemma idxList_length_of_mem {n k : ℕ} {α : Fin n → ℕ} (h : α ∈ Finset.Nat.antidiagonalTuple n k) :
    (idxList α).length = k := by
  rw [idxList_length]; exact Finset.Nat.mem_antidiagonalTuple.1 h

/-- **The power series** (see the module documentation). -/
def pSeries {n : ℕ} (f : (Fin n → ℂ) → E) (c : Fin n → ℂ) (R : ℝ) : FormalMultilinearSeries ℂ (Fin n → ℂ) E :=
  fun k => ∑ α ∈ (Finset.Nat.antidiagonalTuple n k).attach,
    (monoMap α.1 k (idxList_length_of_mem α.2)).smulRight (coeff f c R α.1)

lemma pSeries_diag {n : ℕ} (f : (Fin n → ℂ) → E) (c : Fin n → ℂ) (R : ℝ) (k : ℕ) (y : Fin n → ℂ) :
    pSeries f c R k (fun _ => y) = ∑ α ∈ Finset.Nat.antidiagonalTuple n k, (∏ i, y i ^ α i) • coeff f c R α := by
  unfold pSeries
  rw [ContinuousMultilinearMap.sum_apply]
  simp only [ContinuousMultilinearMap.smulRight_apply, monoMap_diag]
  exact Finset.sum_attach (Finset.Nat.antidiagonalTuple n k) fun α => (∏ i, y i ^ α i) • coeff f c R α

lemma card_antidiagonalTuple_le (n k : ℕ) : ((Finset.Nat.antidiagonalTuple n k).card : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ n := by
  have hsub : Finset.Nat.antidiagonalTuple n k ⊆ Fintype.piFinset fun _ : Fin n => Finset.range (k + 1) := by
    intro α hα
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have := Finset.Nat.mem_antidiagonalTuple.1 hα
    rw [← this]
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (α j)) (Finset.mem_univ i)
  have h := Finset.card_le_card hsub
  rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ, Fintype.card_fin] at h
  exact_mod_cast h

lemma norm_pSeries_le {n : ℕ} (f : (Fin n → ℂ) → E) (c : Fin n → ℂ) {R M : ℝ} (hR : 0 < R) (hM0 : 0 ≤ M)
    (hM : ∀ ζ ∈ closedPoly c (fun _ => R), ‖f ζ‖ ≤ M) (k : ℕ) :
    ‖pSeries f c R k‖ ≤ ((k + 1 : ℕ) : ℝ) ^ n * (M * R⁻¹ ^ k) := by
  unfold pSeries
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ α ∈ (Finset.Nat.antidiagonalTuple n k).attach,
      ‖(monoMap α.1 k (idxList_length_of_mem α.2)).smulRight (coeff f c R α.1)‖ ≤ M * R⁻¹ ^ k := fun α _ => by
    rw [ContinuousMultilinearMap.norm_smulRight]
    have h1 := norm_monoMap_le α.1 k (idxList_length_of_mem α.2)
    have h2 := norm_coeff_le f c hR hM0 hM α.1
    rw [Finset.Nat.mem_antidiagonalTuple.1 α.2] at h2
    calc _ ≤ 1 * (M * R⁻¹ ^ k) := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
      _ = M * R⁻¹ ^ k := one_mul _
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (card_antidiagonalTuple_le n k) (by positivity)

/-- **The power series of a holomorphic map on the polydisc** (see the module documentation). -/
theorem hasFPowerSeriesOnBall_pSeries {n : ℕ} (f : (Fin n → ℂ) → E) (c : Fin n → ℂ) {R M : ℝ} (hR : 0 < R)
    (hM0 : 0 ≤ M) (hd : DifferentiableOn ℂ f (closedPoly c (fun _ => R)))
    (hM : ∀ ζ ∈ closedPoly c (fun _ => R), ‖f ζ‖ ≤ M) :
    HasFPowerSeriesOnBall f (pSeries f c R) c (ENNReal.ofReal R) := by
  refine ⟨?_, by simpa using hR, fun {y} hy => ?_⟩
  · -- the radius
    refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
    have hrR : (r : ℝ) < R := by
      have := (ENNReal.coe_lt_ofReal).1 hr
      exact this
    have hq : ‖(r : ℝ) / R‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_lt_one hR]; exact hrR
    refine (pSeries f c R).le_radius_of_summable ?_
    have hs1 := summable_pow_mul_geometric_of_norm_lt_one n hq
    have hs2 := summable_geometric_of_lt_one (by positivity : 0 ≤ (r : ℝ) / R) (by
      rw [div_lt_one hR]; exact hrR)
    refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
      (((hs1.add hs2).mul_left (2 ^ n * M)))
    have hk := norm_pSeries_le f c hR hM0 hM k
    have hpow : ((k + 1 : ℕ) : ℝ) ^ n ≤ 2 ^ n * ((k : ℝ) ^ n + 1) := by
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hm : ((k + 1 : ℕ) : ℝ) ≤ 2 * max (k : ℝ) 1 := by
        push_cast
        have h1 := le_max_left (k : ℝ) 1
        have h2 := le_max_right (k : ℝ) 1
        linarith
      have hmx : (max (k : ℝ) 1) ^ n ≤ (k : ℝ) ^ n + 1 := by
        rcases le_total (k : ℝ) 1 with h | h
        · rw [max_eq_right h, one_pow]; have := pow_nonneg hk0 n; linarith
        · rw [max_eq_left h]; linarith
      calc ((k + 1 : ℕ) : ℝ) ^ n ≤ (2 * max (k : ℝ) 1) ^ n := pow_le_pow_left₀ (by positivity) hm n
        _ = 2 ^ n * (max (k : ℝ) 1) ^ n := mul_pow _ _ _
        _ ≤ 2 ^ n * ((k : ℝ) ^ n + 1) := mul_le_mul_of_nonneg_left hmx (by positivity)
    have hrk : M * R⁻¹ ^ k * (r : ℝ) ^ k = M * ((r : ℝ) / R) ^ k := by rw [div_pow, inv_pow]; ring
    calc ‖pSeries f c R k‖ * (r : ℝ) ^ k ≤ ((k + 1 : ℕ) : ℝ) ^ n * (M * R⁻¹ ^ k) * (r : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hk (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) ^ n * (M * ((r : ℝ) / R) ^ k) := by rw [mul_assoc, hrk]
      _ ≤ 2 ^ n * ((k : ℝ) ^ n + 1) * (M * ((r : ℝ) / R) ^ k) :=
          mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = 2 ^ n * M * ((k : ℝ) ^ n * ((r : ℝ) / R) ^ k + ((r : ℝ) / R) ^ k) := by ring
  · -- the sum
    have hy' : ‖y‖ < R := by
      have h1 : edist y 0 < ENNReal.ofReal R := hy
      rw [edist_lt_ofReal, dist_zero_right] at h1
      exact h1
    have hz : c + y ∈ openPoly c (fun _ => R) := fun i => by
      simp only [Pi.add_apply, add_sub_cancel_left]
      exact (norm_le_pi_norm y i).trans_lt hy'
    have hS := cauchy_series f c hR hM0 hd hM (c + y) hz
    simp only [Pi.add_apply, add_sub_cancel_left] at hS
    rw [← (Finset.Nat.sigmaAntidiagonalTupleEquivTuple n).hasSum_iff] at hS
    refine hS.sigma fun k => ?_
    rw [pSeries_diag]
    have := hasSum_fintype (fun α : Finset.Nat.antidiagonalTuple n k => (∏ i, y i ^ (α : Fin n → ℕ) i) •
      coeff f c R α)
    rw [Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple n k)
      (fun α => (∏ i, y i ^ α i) • coeff f c R α)] at this
    exact this

/-- **A map complex differentiable on an open subset of `ℂⁿ` is analytic there.** -/
theorem analyticOnNhd_of_differentiableOn_pi {n : ℕ} {f : (Fin n → ℂ) → E} {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := fun x hx => by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  set R := ε / 2 with hRdef
  have hR : 0 < R := by positivity
  have hsub : closedPoly x (fun _ => R) ⊆ U := fun ζ hζ => by
    refine hball ?_
    rw [mem_ball, dist_eq_norm]
    refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hR.le).2 fun i => ?_) (by linarith)
    simpa using hζ i
  have hcl : closedPoly x (fun _ => R) = closedBall x R := by
    ext ζ
    rw [mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg hR.le]
    rfl
  obtain ⟨M, hM⟩ := (hcl ▸ isCompact_closedBall x R :).exists_bound_of_continuousOn
    ((hf.mono hsub).continuousOn)
  exact ⟨pSeries f x R, ENNReal.ofReal R, hasFPowerSeriesOnBall_pSeries f x hR (le_max_right M 0) (hf.mono hsub)
    fun ζ hζ => (hM ζ hζ).trans (le_max_left _ _)⟩

/-- **A map complex differentiable on an open subset of a finite-dimensional complex normed space is analytic
there** (`analyticOnNhd_of_differentiableOn_pi` through the coordinates of a basis). -/
theorem analyticOnNhd_of_differentiableOn {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {f : V → E} {U : Set V} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) : AnalyticOnNhd ℂ f U := fun x hx => by
  set e : V ≃L[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
    (Module.finBasis ℂ V).equivFun.toContinuousLinearEquiv with he
  have hU' : IsOpen (e.symm ⁻¹' U) := hU.preimage e.symm.continuous
  have hg : DifferentiableOn ℂ (f ∘ e.symm) (e.symm ⁻¹' U) :=
    hf.comp e.symm.differentiable.differentiableOn fun y hy => hy
  have hx' : e x ∈ e.symm ⁻¹' U := by simpa using hx
  have ha := analyticOnNhd_of_differentiableOn_pi hU' hg (e x) hx'
  have he' : AnalyticAt ℂ (fun v => (e : V →L[ℂ] (Fin (Module.finrank ℂ V) → ℂ)) v) x :=
    (e : V →L[ℂ] (Fin (Module.finrank ℂ V) → ℂ)).analyticAt x
  have h2 : AnalyticAt ℂ ((f ∘ e.symm) ∘ e) x := ha.comp he'
  simpa [Function.comp_def] using h2

/-- **A map complex differentiable near a point of a finite-dimensional complex normed space is analytic there.** -/
theorem analyticAt_of_eventually_differentiableAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [FiniteDimensional ℂ V] {f : V → E} {x : V} (h : ∀ᶠ y in nhds x, DifferentiableAt ℂ f y) : AnalyticAt ℂ f x := by
  obtain ⟨s, hs, hd⟩ := Filter.eventually_iff_exists_mem.1 h
  obtain ⟨U, hUs, hU, hxU⟩ := _root_.mem_nhds_iff.1 hs
  exact analyticOnNhd_of_differentiableOn hU (fun y hy => (hd y (hUs hy)).differentiableWithinAt) x hxU

end HoloOsgood
end CoreLean
