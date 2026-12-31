module

public import CoreLean.WilsonLoop.Core.CellCancellationSetting

/-!
# The first derivative of a sum of cell functions, and the far cells

Two bounds for the setting of the Supplement's `lem:cell-cancellation` in which the first derivative
is summed over the ends of the bonds which carry `δB`:

* the bound of `D𝔚(B'')[δB]` without cancellation, as in Core, `lem:jet-cancellation`;
* Step 1 of the proof of `lem:cell-cancellation`: the cells at an `ℓ^∞`-distance of at least `R / 2`
  from `Q₂` contribute the factor `ϑ + e^{-δR/8}`.

## Main definitions

* `RetainedNear.dataEnds q R`: the ends of the bonds of `ℤ⁴` whose first end is in `Q₂`.

## Main statements

* `RetainedNear.CellHyp.norm_fderiv_Wsum_le`: `|D𝔚(B'')[δB]| ≤ 2¹² (C_Φ / r) Φ⁰ R⁴ h α'`.
* `RetainedNear.CellHyp.norm_sum_far_le`: Step 1.

## Implementation notes

`CellHyp.norm_fderiv_Wsum_le` is upstream's `CoreLean.RetainedNear.D1_bound` without the kernel (c)
of `NCHyp`, which the hypotheses (a′)–(c′) do not provide.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `lem:cell-cancellation`, Step 1.
* Core (`BALABAN_CORE.tex`), `lem:jet-cancellation`.
-/

public section

open Metric Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedNear

open VanishingMoments

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*}

/-! ### The ends of the bonds which carry `δB` -/

open scoped Classical in
/-- The ends of the bonds `⟨y, y + e_μ⟩` of `ℤ⁴` with `y ∈ Q₂`. -/
def dataEnds (q : P) (R : ℝ) : Finset P := (univ ×ˢ boxQR q R ×ˢ univ).image endPt

theorem mem_dataEnds {q e : P} {R : ℝ} :
    e ∈ dataEnds q R ↔
      ∃ (y : Z4) (μ : Fin 4), lpt y ∈ cube q R ∧ (e = lpt y ∨ e = lpt (y + ev μ)) := by
  classical
  simp only [dataEnds, mem_image, mem_product, mem_univ, true_and, and_true, Prod.exists, mem_boxQR,
    endPt]
  constructor
  · rintro ⟨μ, y, s, hy, rfl⟩
    exact ⟨y, μ, hy, by cases s <;> simp⟩
  · rintro ⟨y, μ, hy, rfl | rfl⟩
    exacts [⟨μ, y, false, hy, by simp⟩, ⟨μ, y, true, hy, by simp⟩]

theorem card_dataEnds_le (q : P) {R : ℝ} (hR : 2 ≤ R) : (#(dataEnds q R) : ℝ) ≤ 2 ^ 12 * R ^ 4 := by
  classical
  have hcard : (#(dataEnds q R) : ℝ) ≤ 8 * #(boxQR q R) := by
    have h := card_image_le (s := univ ×ˢ boxQR q R ×ˢ univ) (f := endPt)
    rw [card_product, card_product, card_univ, card_univ, Fintype.card_fin, Fintype.card_bool] at h
    exact_mod_cast h.trans_eq (by ring)
  calc (#(dataEnds q R) : ℝ) ≤ 8 * (2 * R + 1) ^ 4 :=
        hcard.trans (by gcongr; exact card_boxQR q (by linarith))
    _ ≤ 8 * (3 * R) ^ 4 := by gcongr; linarith
    _ ≤ 2 ^ 12 * R ^ 4 := by
        rw [mul_pow, ← mul_assoc]
        gcongr
        norm_num

/-- The ends are within the `ℓ^∞`-distance `1` of a point of `Q₂`. -/
theorem exists_dist_le_of_mem_dataEnds {e : P} (he : e ∈ dataEnds q R) :
    ∃ z ∈ cube q R, dist e z ≤ 1 := by
  obtain ⟨y, μ, hy, rfl | rfl⟩ := mem_dataEnds.1 he
  · exact ⟨_, hy, by simp⟩
  · exact ⟨_, hy, by rw [dist_comm, dist_lpt_add_ev]⟩

theorem mem_cube_of_mem_dataEnds (hR : 1 ≤ R) {e : P} (he : e ∈ dataEnds q R) :
    e ∈ cube q (4 * R) := fun i ↦ by
  obtain ⟨z, hz, hez⟩ := exists_dist_le_of_mem_dataEnds he
  linarith [abs_sub_le (e i) (z i) (q i), hz i, abs_sub_le_dist e z i]

/-- The distance `D` of a set from the support of `δB` is attained at one of the ends. -/
theorem CellData.exists_infDist {Γ : NCGraph q R Ed} {h α α' β : ℝ} {B δB : V hG Ed}
    (hd : CellData Γ h α α' β B δB) (hδB : δB ≠ 0) (X : Set P) :
    ∃ e ∈ dataEnds q R, ∀ c, δB c ≠ 0 →
      infDist e X ≤ infDist (Γ.src c) X ∧ infDist e X ≤ infDist (Γ.tgt c) X := by
  have key (c : Ed) (hc : δB c ≠ 0) : Γ.src c ∈ dataEnds q R ∧ Γ.tgt c ∈ dataEnds q R := by
    obtain ⟨b, rfl⟩ : ∃ b, Γ.bond b = c := by
      by_contra! hb
      exact hc (hd.dataVariation.out c hb)
    have hb : lpt b.1.1 ∈ cube q R := by
      by_contra hb
      exact hc (hd.eq_zero b hb)
    rw [Γ.src_bond, Γ.tgt_bond]
    exact ⟨mem_dataEnds.2 ⟨_, b.1.2, hb, .inl rfl⟩, mem_dataEnds.2 ⟨_, _, hb, .inr rfl⟩⟩
  obtain ⟨c₀, hc₀⟩ := Function.ne_iff.1 hδB
  obtain ⟨e, he, hmin⟩ := exists_min_image (dataEnds q R) (infDist · X) ⟨_, (key c₀ hc₀).1⟩
  exact ⟨e, he, fun c hc ↦ ⟨hmin _ (key c hc).1, hmin _ (key c hc).2⟩⟩

/-! ### The change of the first derivative -/

/-- `|DW(B)[δB] - DW(0)[δB]| ≤ Φ (C_Φ / r)² e^{-δD} ‖B‖ ‖δB‖` for `‖B‖ ≤ r`, by the bound (b) of the
second derivative, if `X` is at a distance of at least `D` from the support of `δB`. -/
theorem HasNearBound.norm_fderiv_sub_fderiv_zero_le [Fintype Ed] {Γ : NCGraph q R Ed}
    {δ r CΦ Φ D : ℝ} {X : Set P} {W : V hG Ed → ℂ} (h : HasNearBound Γ δ r CΦ X Φ W) (hr : 0 < r)
    (hW : AnalyticOnNhd ℂ W (ball 0 (2 * r))) (hΦ : 0 ≤ Φ) {B δB : V hG Ed}
    (hB : ‖B‖ ≤ r)
    (hD : ∀ c, δB c ≠ 0 → D ≤ infDist (Γ.src c) X ∧ D ≤ infDist (Γ.tgt c) X) :
    ‖fderiv ℂ W B δB - fderiv ℂ W 0 δB‖ ≤
      Φ * (CΦ / r) ^ 2 * Real.exp (-δ * D) * ‖δB‖ * ‖B‖ := by
  have hsub : closedBall (0 : V hG Ed) r ⊆ ball 0 (2 * r) := closedBall_subset_ball (by linarith)
  have hdiff (x) (hx : x ∈ closedBall (0 : V hG Ed) r) : DifferentiableAt ℂ (fderiv ℂ W) x :=
    (hW.fderiv x (hsub hx)).differentiableAt
  have hbound (x) (hx : x ∈ closedBall (0 : V hG Ed) r) :
      ‖fderiv ℂ (fun x ↦ fderiv ℂ W x δB) x‖ ≤ Φ * (CΦ / r) ^ 2 * Real.exp (-δ * D) * ‖δB‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hv := h 2 (by norm_num) (by norm_num) x (mem_closedBall_zero_iff.1 hx) ![v, δB] 1 D
      (by simpa using hD)
    rw [iteratedFDeriv_two_apply, Fin.prod_univ_two] at hv
    rw [fderiv_clm_apply (hdiff x hx) (differentiableAt_const _)]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hv
  simpa using (convex_closedBall (0 : V hG Ed) r).norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (hdiff x hx).clm_apply (differentiableAt_const _)) hbound
    (mem_closedBall_self hr.le) (mem_closedBall_zero_iff.2 hB)

/-! ### The sums over the sets and the ends -/

namespace CellHyp

variable {ι : Type*} [Fintype ι] [Fintype Ed] {Γ : NCGraph q R Ed} {h δ r CΦ Φ0 ϑ α α' β : ℝ}
  {M : ℕ} {cells : ι → Z4} {Xs : ι → Set P} {Wf : ι → V hG Ed → ℂ} {Φx : ι → ℝ}

/-- The numbers `Φ⁰_X` without the powers of the diameters. -/
private theorem le_mul_pow (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx) (X : ι) (t : ℝ) :
    Φx X * Real.exp t ≤ Φx X * (2 + diam (Xs X)) ^ 16 * Real.exp t := by
  have := H.nonneg X
  have : 1 ≤ (2 + diam (Xs X)) ^ 16 := one_le_pow₀ (by linarith [diam_nonneg (s := Xs X)])
  gcongr
  exact le_mul_of_one_le_right ‹_› this

/-- The first sum of (b′) over the ends. -/
theorem sum_dataEnds_le (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx) (hR : 2 ≤ R)
    (hΦ0 : 0 ≤ Φ0) :
    ∑ X, Φx X * ∑ e ∈ dataEnds q R, Real.exp (-δ * infDist e (Xs X) / 64) ≤
      2 ^ 12 * R ^ 4 * Φ0 := by
  simp only [mul_sum]
  rw [sum_comm]
  calc _ ≤ ∑ _e ∈ dataEnds q R, Φ0 := sum_le_sum fun e he ↦
        (sum_le_sum fun X _ ↦ H.le_mul_pow X _).trans
          (H.sum_le e (mem_cube_of_mem_dataEnds (by linarith) he))
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_dataEnds_le q hR) hΦ0

/-- The sums of (b′) over the ends, with the factor `1 + ε` at the sets of diameter at least `R / 4`
and `ε` at the others. -/
theorem sum_dataEnds_weighted_le (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx) (hR : 2 ≤ R)
    (hΦ0 : 0 ≤ Φ0) (hϑ : 0 ≤ ϑ) {ε : ℝ} (hε : 0 ≤ ε) :
    ∑ X, Φx X * (((if R / 4 ≤ diam (Xs X) then 1 else 0) + ε) *
      ∑ e ∈ dataEnds q R, Real.exp (-δ * infDist e (Xs X) / 64)) ≤
        2 ^ 12 * R ^ 4 * ((ϑ + ε) * Φ0) := by
  simp only [mul_sum]
  rw [sum_comm]
  calc _ ≤ ∑ _e ∈ dataEnds q R, (ϑ + ε) * Φ0 := by
        refine sum_le_sum fun e he ↦ ?_
        have he' := mem_cube_of_mem_dataEnds (by linarith) he
        have h₁ := (sum_le_sum fun X (_ : X ∈ ({X | R / 4 ≤ diam (Xs X)} : Finset ι)) ↦
          H.le_mul_pow X (-δ * infDist e (Xs X) / 64)).trans (H.sum_large_le e he')
        have h₂ := (sum_le_sum fun X (_ : X ∈ (univ : Finset ι)) ↦
          H.le_mul_pow X (-δ * infDist e (Xs X) / 64)).trans (H.sum_le e he')
        calc _ = (∑ X with R / 4 ≤ diam (Xs X), Φx X * Real.exp (-δ * infDist e (Xs X) / 64)) +
              ε * ∑ X, Φx X * Real.exp (-δ * infDist e (Xs X) / 64) := by
              rw [sum_filter, mul_sum, ← sum_add_distrib]
              exact sum_congr rfl fun X _ ↦ by split_ifs <;> ring
          _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left h₂ hε]
    _ ≤ _ := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (card_dataEnds_le q hR) (by positivity)

/-- **The first derivative without cancellation** (Core, the proof of `lem:jet-cancellation`, with
the hypothesis (b′)): `|D𝔚(B'')[δB]| ≤ 2¹² (C_Φ / r) Φ⁰ R⁴ h α'` for `‖B''‖ ≤ r`. -/
theorem norm_fderiv_Wsum_le (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx)
    (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β) {B δB : V hG Ed} (hd : CellData Γ h α α' β B δB)
    {B'' : V hG Ed} (hB'' : ‖B''‖ ≤ r) :
    ‖fderiv ℂ (Wsum Wf) B'' δB‖ ≤ 2 ^ 12 * (CΦ / r) * Φ0 * R ^ 4 * (h * α') := by
  have hr := hn.r_pos
  have hCr := hn.CΦ_div_nonneg
  have hα' : 0 ≤ h * α' := mul_nonneg hn.h_pos.le hn.α'_pos.le
  have hterm (X) : ‖fderiv ℂ (Wf X) B'' δB‖ ≤ CΦ / r * (h * α') *
      (Φx X * ∑ e ∈ dataEnds q R, Real.exp (-δ * infDist e (Xs X) / 64)) := by
    have hΦ := H.nonneg X
    by_cases hδB : δB = 0
    · rw [hδB, map_zero, norm_zero]
      positivity
    obtain ⟨e, he, hD⟩ := hd.exists_infDist hδB (Xs X)
    have h₁ := H.hasNearBound X 1 le_rfl (by norm_num) B'' hB'' ![δB] 0 _ (by simpa using hD)
    rw [iteratedFDeriv_one_apply] at h₁
    simp only [Matrix.cons_val_fin_one, pow_one, univ_unique, prod_singleton] at h₁
    have h₂ : Real.exp (-δ * infDist e (Xs X)) ≤
        ∑ e ∈ dataEnds q R, Real.exp (-δ * infDist e (Xs X) / 64) :=
      (Real.exp_le_exp.2 (by linarith [mul_nonneg hn.δ_pos.le (infDist_nonneg (x := e)
        (s := Xs X))])).trans (single_le_sum
          (f := fun e ↦ Real.exp (-δ * infDist e (Xs X) / 64)) (fun _ _ ↦ (Real.exp_pos _).le) he)
    calc _ ≤ Φx X * (CΦ / r) * (∑ e ∈ dataEnds q R, Real.exp (-δ * infDist e (Xs X) / 64)) *
          (h * α') := h₁.trans (by gcongr; exact hd.dataVariation.norm_le hα')
      _ = _ := by ring
  rw [H.fderiv_Wsum (mem_ball_zero_iff.2 (by linarith)), _root_.sum_apply]
  calc _ ≤ CΦ / r * (h * α') *
        ∑ X, Φx X * ∑ e ∈ dataEnds q R, Real.exp (-δ * infDist e (Xs X) / 64) := by
        rw [mul_sum]
        exact norm_sum_le_of_le _ fun X _ ↦ hterm X
    _ ≤ CΦ / r * (h * α') * (2 ^ 12 * R ^ 4 * Φ0) := by
        gcongr
        exact H.sum_dataEnds_le (by linarith [hn.four_le_R]) hn.Φ0_pos.le
    _ = _ := by ring

/-- A set of a far cell is at a distance of at least `R / 2 - 1 - diam X` from the ends of the bonds
which carry `δB`. -/
theorem le_infDist_of_not_isNearCell (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx) {X : ι}
    (hk : ¬IsNearCell q R M (cells X)) {e : P} (he : e ∈ dataEnds q R) :
    R / 2 - 1 - diam (Xs X) ≤ infDist e (Xs X) := by
  obtain ⟨z, hz, hez⟩ := exists_dist_le_of_mem_dataEnds he
  obtain ⟨x, hxX, hx⟩ := H.meets X
  obtain ⟨i, hi⟩ : ∃ i, R / 2 ≤ |x i - z i| := by
    by_contra! hi
    exact hk ⟨x, hx, z, hz, hi⟩
  have h₁ := infDist_ge (H.nonempty X) (H.isBounded X) e x
  rw [infDist_zero_of_mem hxX, zero_add] at h₁
  linarith [abs_sub_le_dist x z i, dist_triangle x e z, dist_comm x e]

/-- The decay of the terms of the far cells: `e^{-δ dist(e, X)}` is at most
`2 (𝟏_{diam X ≥ R/4} + e^{-δR/8}) e^{-δ dist(e, X)/64}`. -/
theorem exp_le_of_not_isNearCell (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx) (hδ₀ : 0 < δ)
    (hδ₁ : δ ≤ 1) {X : ι} (hk : ¬IsNearCell q R M (cells X)) {e : P} (he : e ∈ dataEnds q R) :
    Real.exp (-δ * infDist e (Xs X)) ≤
      2 * (((if R / 4 ≤ diam (Xs X) then 1 else 0) + Real.exp (-δ * R / 8)) *
        Real.exp (-δ * infDist e (Xs X) / 64)) := by
  have ht : 0 ≤ δ * infDist e (Xs X) := mul_nonneg hδ₀.le infDist_nonneg
  split_ifs with hX
  · have h₁ : Real.exp (-δ * infDist e (Xs X)) ≤ Real.exp (-δ * infDist e (Xs X) / 64) :=
      Real.exp_le_exp.2 (by linarith)
    have h₂ := mul_pos (Real.exp_pos (-δ * R / 8)) (Real.exp_pos (-δ * infDist e (Xs X) / 64))
    linarith [Real.exp_pos (-δ * infDist e (Xs X) / 64)]
  · have h₁ := mul_le_mul_of_nonneg_left (H.le_infDist_of_not_isNearCell hk he) hδ₀.le
    have h₂ := mul_lt_mul_of_pos_left (not_le.1 hX) hδ₀
    have h₃ := RelativeAverage.exp_half_le_two
    rw [zero_add, ← Real.exp_add]
    calc _ ≤ Real.exp (1 / 2 + (-δ * R / 8 + -δ * infDist e (Xs X) / 64)) :=
          Real.exp_le_exp.2 (by linarith)
      _ ≤ _ := by rw [Real.exp_add]; gcongr

/-- **The far cells** (Supplement, `lem:cell-cancellation`, Step 1): the sum of `D𝔚_□'(B)[δB]` over
the cells `□'` which are not near is at most `2¹³ (C_Φ / r)² Φ⁰ R⁴ h² α α' ε_R`. -/
theorem norm_sum_far_le (H : CellHyp hG Γ δ r CΦ Φ0 ϑ M cells Xs Wf Φx)
    (hn : CellNumbers M R h δ r CΦ Φ0 ϑ α α' β) {B δB : V hG Ed} (hd : CellData Γ h α α' β B δB)
    (hα : h * α ≤ r) (K : Finset Z4) (hK : ∀ k ∈ K, ¬IsNearCell q R M k) :
    ‖∑ k ∈ K, fderiv ℂ (cellSum cells Wf k) B δB‖ ≤
      2 ^ 13 * (CΦ / r) ^ 2 * Φ0 * R ^ 4 * h ^ 2 * α * α' * cellError δ R ϑ := by
  have hr := hn.r_pos
  have hCr := hn.CΦ_div_nonneg
  have hα₀ : 0 ≤ h * α := mul_nonneg hn.h_pos.le hn.α_pos.le
  have hα' : 0 ≤ h * α' := mul_nonneg hn.h_pos.le hn.α'_pos.le
  have hB := hd.data.norm_le hα₀
  -- the bound of one term
  have hterm (X) (hX : cells X ∈ K) : ‖fderiv ℂ (Wf X) B δB - fderiv ℂ (Wf X) 0 δB‖ ≤
      2 * (CΦ / r) ^ 2 * (h * α) * (h * α') * (Φx X *
        (((if R / 4 ≤ diam (Xs X) then 1 else 0) + Real.exp (-δ * R / 8)) *
          ∑ e ∈ dataEnds q R, Real.exp (-δ * infDist e (Xs X) / 64))) := by
    have hΦ := H.nonneg X
    have hw : 0 ≤ (if R / 4 ≤ diam (Xs X) then 1 else 0) + Real.exp (-δ * R / 8) :=
      add_nonneg (by split_ifs <;> norm_num) (Real.exp_pos _).le
    by_cases hδB : δB = 0
    · rw [hδB, map_zero, map_zero, sub_zero, norm_zero]
      positivity
    obtain ⟨e, he, hD⟩ := hd.exists_infDist hδB (Xs X)
    have h₁ := (H.hasNearBound X).norm_fderiv_sub_fderiv_zero_le hr (H.analyticOnNhd X) hΦ
      (hB.trans hα) hD
    have h₂ := H.exp_le_of_not_isNearCell hn.δ_pos hn.δ_le (hK _ hX) he
    have h₃ := single_le_sum (f := fun e ↦ Real.exp (-δ * infDist e (Xs X) / 64))
      (fun _ _ ↦ (Real.exp_pos _).le) he
    calc _ ≤ Φx X * (CΦ / r) ^ 2 * (2 * (((if R / 4 ≤ diam (Xs X) then 1 else 0) +
          Real.exp (-δ * R / 8)) * ∑ e ∈ dataEnds q R, Real.exp (-δ * infDist e (Xs X) / 64))) *
            (h * α') * (h * α) := by
          refine h₁.trans ?_
          gcongr
          · exact h₂.trans (by gcongr)
          · exact hd.dataVariation.norm_le hα'
      _ = _ := by ring
  -- the derivatives at zero vanish for each cell
  have hsum : ∑ k ∈ K, fderiv ℂ (cellSum cells Wf k) B δB =
      ∑ X with cells X ∈ K, (fderiv ℂ (Wf X) B δB - fderiv ℂ (Wf X) 0 δB) := by
    rw [← sum_fiberwise_of_maps_to (g := cells) (t := K) fun X hX ↦ (mem_filter.1 hX).2]
    refine sum_congr rfl fun k hk ↦ ?_
    have h₀ : ∑ X with cells X = k, fderiv ℂ (Wf X) 0 δB = 0 := by
      rw [← _root_.sum_apply, ← H.fderiv_cellSum k (mem_ball_self (by positivity)),
        (H.isGaugeInvariantAt k).fderiv_zero, zero_apply]
    rw [H.fderiv_cellSum k (mem_ball_zero_iff.2 (by linarith)), _root_.sum_apply, filter_filter,
      sum_sub_distrib]
    have hfil : univ.filter (fun X ↦ cells X ∈ K ∧ cells X = k) = univ.filter (cells · = k) :=
      filter_congr fun X _ ↦ ⟨And.right, fun h ↦ ⟨h ▸ hk, h⟩⟩
    rw [hfil, h₀, sub_zero]
  rw [hsum]
  calc _ ≤ ∑ X, 2 * (CΦ / r) ^ 2 * (h * α) * (h * α') * (Φx X *
        (((if R / 4 ≤ diam (Xs X) then 1 else 0) + Real.exp (-δ * R / 8)) *
          ∑ e ∈ dataEnds q R, Real.exp (-δ * infDist e (Xs X) / 64))) := by
        refine (norm_sum_le_of_le _ fun X hX ↦ hterm X (mem_filter.1 hX).2).trans
          (sum_le_univ_sum_of_nonneg fun X ↦ ?_)
        have := H.nonneg X
        have : 0 ≤ (if R / 4 ≤ diam (Xs X) then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        positivity
    _ ≤ 2 * (CΦ / r) ^ 2 * (h * α) * (h * α') *
          (2 ^ 12 * R ^ 4 * (cellError δ R ϑ * Φ0)) := by
        rw [← mul_sum]
        gcongr
        exact H.sum_dataEnds_weighted_le (by linarith [hn.four_le_R]) hn.Φ0_pos.le hn.ϑ_nonneg
          (Real.exp_pos _).le
    _ = _ := by ring

end CellHyp

end CoreLean.RetainedNear

end
