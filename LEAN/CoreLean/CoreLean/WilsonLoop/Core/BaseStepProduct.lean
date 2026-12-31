module

public import CoreLean.WilsonLoop.Core.LinkProductBounds

/-!
# The change of the Hölder bound under multiplication

Core, `lem:link-product`, `eq:link-product`. Vary only the added field on
a complex disc. The bound at the centre then enters with coefficient one.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa Metric RetainedSmallField

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {U : Config N S.size}
  {A B E P : Form1 N S.size} {β k l h : ℝ} {j : ℕ} {x z : Site S.size}
  {γ : List (Bond S.size)}

private theorem holderSchwarz {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : ℂ → F} {a M : ℝ} (ha : 0 < a) (hk : 0 ≤ k) (hs : k < 1 / 256)
    (hf : ∀ t : ℂ, ‖t‖ * k ≤ 1 / 256 → AnalyticAt ℂ f t ∧ a * ‖f t‖ ≤ M) :
    a * ‖f 1‖ ≤ a * ‖f 0‖ + 512 * k * M := by
  have aux (R : ℝ) (hR : 1 < R) (hr : R * k ≤ 1 / 256) :
      a * ‖f 1 - f 0‖ ≤ 2 * M / R := by
    have h (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :=
      hf t ((mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 ht).le hk).trans hr)
    have H := PairOperators.schwarz_difference hR
      (fun t ht ↦ (h t ht).1.differentiableAt.differentiableWithinAt)
      (fun t ht ↦ (le_div_iff₀' ha).2 (h t ht).2)
    exact (mul_le_mul_of_nonneg_left H ha.le).trans_eq (by field_simp)
  suffices a * ‖f 1 - f 0‖ ≤ 512 * k * M by
    linarith only [this, mul_le_mul_of_nonneg_left (norm_le_norm_sub_add (f 1) (f 0)) ha.le]
  rcases hk.eq_or_lt with rfl | h
  · simp only [mul_zero, zero_mul]
    by_contra! hn
    have hm := (mul_nonneg ha.le (norm_nonneg _)).trans (hf 0 (by norm_num)).2
    have H := aux (2 + 2 * M / (a * ‖f 1 - f 0‖))
      (by linarith [div_nonneg (by positivity : 0 ≤ 2 * M) hn.le]) (by norm_num)
    rw [le_div_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ hn.ne'] at H
    linarith
  · exact (aux (1 / 256 / k) ((lt_div_iff₀ h).2 (by simpa using hs))
      (by rw [div_mul_cancel₀ _ h.ne'])).trans_eq (by field_simp; ring)

private theorem holderDisc (hU : IsGField G U)
    (hp : unitNorm U P (S.spacing j) x ≤ 1 / 256)
    (hb : unitNorm U B (S.spacing j) x ≤ 1 / 128)
    (he : unitNorm U E (S.spacing j) x ≤ k)
    {t : ℂ} (ht : ‖t‖ * k ≤ 1 / 256) :
    let F := fun s : ℂ ↦ movedForm (S.spacing 0) (P + s • E) B
    unitNorm U (P + t • E) (S.spacing j) x ≤ 1 / 128 ∧
    (∀ μ, AnalyticAt ℂ (fun s ↦ F s μ x) t) ∧
    ∀ i, AnalyticAt ℂ (fun s ↦ gradU (S.spacing 0 : ℂ) U (F s) i x) t := by
  have ha := S.spacing_monotone (Nat.zero_le j)
  have hj := S.spacing_pos j
  have hn : unitNorm U (P + t • E) (S.spacing j) x ≤ 1 / 128 :=
    by
      have aux {ι : Type} [Fintype ι] (f g : ι → Matrix (Fin N) (Fin N) ℂ) :
          ‖fun i ↦ f i + t • g i‖ ≤ ‖f‖ + ‖t‖ * ‖g‖ := by
        rw [← norm_smul]
        exact norm_add_le f (t • g)
      simp only [unitNorm, gradU_add_smul, Pi.add_apply, Pi.smul_apply]
      have h₁ := aux (fun μ ↦ P μ x) (fun μ ↦ E μ x)
      have h₂ := aux (fun i ↦ gradU (S.spacing 0 : ℂ) U P i x)
        (fun i ↦ gradU (S.spacing 0 : ℂ) U E i x)
      unfold unitNorm at hp he
      linarith only [hp, mul_le_mul_of_nonneg_left he (norm_nonneg t), ht,
        mul_le_mul_of_nonneg_left h₁ hj.le, mul_le_mul_of_nonneg_left h₂ (sq_nonneg (S.spacing j))]
  have aux (μ y) (hy : ∀ A : Form1 N S.size,
      S.spacing j * ‖A μ y‖ ≤ unitNorm U A (S.spacing j) x) :
      AnalyticAt ℂ (fun s : ℂ ↦ movedForm (S.spacing 0) (P + s • E) B μ y) t := by
    refine analyticAt_movedForm (S.spacing_pos 0) (A := fun s : ℂ ↦ P + s • E)
      (𝔄 := fun _ ↦ B) (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
      analyticAt_const ?_
    have small (A : Form1 N S.size) : S.spacing 0 * ‖A μ y‖ ≤ unitNorm U A (S.spacing j) x :=
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans (hy A)
    exact (add_le_add ((small _).trans hn) ((small _).trans hb)).trans_lt
      (by linarith only [Real.log_two_gt_d9])
  have hx := fun μ ↦ aux μ x fun _ ↦ mul_norm_le_unitNorm hj.le _
  refine ⟨hn, hx, fun i ↦ ?_⟩
  have h' := aux i.2 (x + unit _ i.1) fun _ ↦ mul_norm_add_unit_le hU ha _ _
  unfold gradU Dfw Ad
  exact (((analyticAt_const.mul h').mul analyticAt_const).sub (hx i.2)).fun_const_smul

/-- The value and first differences of the logarithm on a line
(`lem:two-moves-comparison`). -/
theorem holderShift_unit (hU : IsGField G U)
    (hp : unitNorm U P (S.spacing j) x ≤ 1 / 256)
    (hb : unitNorm U B (S.spacing j) x ≤ 1 / 128)
    (he : unitNorm U E (S.spacing j) x ≤ k) (hs : k < 1 / 256) :
    unitNorm U (movedForm (S.spacing 0) (P + E) B) (S.spacing j) x ≤
      unitNorm U (movedForm (S.spacing 0) P B) (S.spacing j) x + 32 * k := by
  let F := fun s : ℂ ↦ movedForm (S.spacing 0) (P + s • E) B
  have ha := S.spacing_pos j
  have hk := (unitNorm_nonneg ha.le).trans he
  have h (t : ℂ) (ht : ‖t‖ * k ≤ 1 / 256) : unitNorm U (F t) (S.spacing j) x ≤ 1 / 32 :=
    (unitNorm_movedForm_le_one_add_mul hU (S.spacing_monotone (Nat.zero_le _))
      (by norm_num : (1 : ℝ) / 128 ≤ 1 / 8) (holderDisc hU hp hb he ht).1 hb).trans
        (by linarith only [(holderDisc hU hp hb he ht).1, hb])
  have h₁ := holderSchwarz (f := fun s ↦ fun μ ↦ F s μ x) ha hk hs fun t ht ↦
    ⟨analyticAt_pi_iff.2 (holderDisc hU hp hb he ht).2.1,
      (le_add_of_nonneg_right (by positivity)).trans (h t ht)⟩
  have h₂ := holderSchwarz (f := fun s ↦ fun i ↦ gradU (S.spacing 0 : ℂ) U (F s) i x)
    (sq_pos_of_pos ha) hk hs fun t ht ↦
    ⟨analyticAt_pi_iff.2 (holderDisc hU hp hb he ht).2.2,
      (le_add_of_nonneg_left (by positivity)).trans (h t ht)⟩
  simp only [F, one_smul, zero_smul, add_zero] at h₁ h₂
  unfold unitNorm
  linarith only [h₁, h₂]

/-- The change in the transported gradient on a line (`eq:link-product`).
Only the two unperturbed increments enter the coefficient of the error. -/
theorem holderShift_increment (hU : IsGField G U) (hβ : β ≤ 1)
    (hE : IsLinkBound U (S.spacing j) j β x E k) (hs : k < 1 / 256)
    (hp : ∀ y, d1 x y ≤ d1 x z → unitNorm U P (S.spacing j) y ≤ 1 / 256)
    (hb : ∀ y, d1 x y ≤ d1 x z → unitNorm U B (S.spacing j) y ≤ 1 / 128)
    (hz : d1 x z ≤ S.L ^ j) (hγ : IsShortest x z γ)
    (hi : S.spacing j ^ 2 * gradIncrement U P x z γ +
      S.spacing j ^ 2 * gradIncrement U B x z γ ≤ h * ((d1 x z : ℝ) / S.L ^ j) ^ β) :
    S.spacing j ^ 2 * gradIncrement U (movedForm (S.spacing 0) (P + E) B) x z γ ≤
      S.spacing j ^ 2 * gradIncrement U (movedForm (S.spacing 0) P B) x z γ +
        512 * k * ((1 + 20 * h) * ((d1 x z : ℝ) / S.L ^ j) ^ β) := by
  let F := fun s : ℂ ↦ movedForm (S.spacing 0) (P + s • E) B
  let ω := ((d1 x z : ℝ) / S.L ^ j) ^ β
  have hw : 0 ≤ ω := by unfold ω; positivity
  have ha := S.spacing_pos j
  have hx : d1 x x ≤ S.L ^ j := by simp [d1_self]
  have hk := (unitNorm_nonneg ha.le).trans (hE.1 x hx)
  have hδ : S.spacing 0 * d1 x z / S.spacing j ≤ ω := by
    have h₀ := S.spacing_pos 0
    have hL : (0 : ℝ) < S.L := Nat.cast_pos.2 S.L_pos
    rw [S.spacing_eq_pow_mul j, mul_comm (S.spacing 0), mul_div_mul_right _ _ h₀.ne']
    exact Real.self_le_rpow_of_le_one (by positivity)
      ((div_le_one (by positivity)).2 (by exact_mod_cast hz)) hβ
  have H := holderSchwarz (f := fun t ↦ fun i ↦
    Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U (F t) i z) - gradU (S.spacing 0 : ℂ) U (F t) i x)
    (sq_pos_of_pos ha) hk hs (M := (1 + 20 * h) * ω) fun t ht ↦ by
      have d (y) (hy : d1 x y ≤ d1 x z) := holderDisc hU (hp y hy) (hb y hy) (hE.1 y (hy.trans hz)) ht
      refine ⟨analyticAt_pi_iff.2 fun i ↦
        ((analyticAt_const.mul ((d z le_rfl).2.2 i)).mul analyticAt_const).sub ((d x (by simp [d1_self])).2.2 i), ?_⟩
      refine (sq_mul_gradIncrement_movedForm_le hU (S.spacing_monotone (Nat.zero_le j))
        le_rfl hγ (fun y hy ↦ (d y hy).1) hb).trans ?_
      have hadd : gradIncrement U (P + t • E) x z γ ≤
          gradIncrement U P x z γ + ‖t‖ * gradIncrement U E x z γ := by
        simp only [gradIncrement, gradU_add_smul, Ad_add, Ad_smul, add_sub_add_comm, ← smul_sub]
        rw [← norm_smul]
        exact norm_add_le _ _
      have he := hE.2 z hz γ hγ
      rw [← sq] at he
      change _ ≤ h * ω at hi
      change _ ≤ k * ω at he
      linarith only [hi, hδ, hw, mul_le_mul_of_nonneg_left hadd (sq_nonneg (S.spacing j)),
        mul_le_mul_of_nonneg_left he (norm_nonneg t), mul_le_mul_of_nonneg_right ht hw]
  simpa only [gradIncrement, F, one_smul, zero_smul, add_zero] using H

/-- The increment of one product: the last factor enters with the coefficient one (`eq:link-product`). -/
theorem holderSingle (hU : IsGField G U) (hβ : β ≤ 1)
    (hE : IsLinkBound U (S.spacing j) j β x E k) (hs : k < 1 / 256)
    (hb : ∀ y, d1 x y ≤ d1 x z → unitNorm U B (S.spacing j) y ≤ 1 / 128)
    (hz : d1 x z ≤ S.L ^ j) (hγ : IsShortest x z γ)
    (hi : S.spacing j ^ 2 * gradIncrement U B x z γ ≤ h * ((d1 x z : ℝ) / S.L ^ j) ^ β) :
    S.spacing j ^ 2 * gradIncrement U (movedForm (S.spacing 0) E B) x z γ ≤
      (h + 512 * k * (1 + 20 * h)) * ((d1 x z : ℝ) / S.L ^ j) ^ β := by
  have H := holderShift_increment (P := 0) hU hβ hE hs (by simp) hb hz hγ
    (h := h) (by simpa using hi)
  have ha := S.spacing_monotone (Nat.zero_le j)
  have h₀ := S.spacing_pos 0
  have aux (y) (hy : d1 x y ≤ d1 x z) (i : Fin 4 × Fin 4) :
      gradU (S.spacing 0 : ℂ) U (movedForm (S.spacing 0) 0 B) i y =
        gradU (S.spacing 0 : ℂ) U B i y := by
    have eq (p) (hp : S.spacing j * ‖B i.2 p‖ ≤ unitNorm U B (S.spacing j) y) :
        movedForm (S.spacing 0) 0 B i.2 p = B i.2 p := by
      have small : ‖(S.spacing 0 : ℂ) • B i.2 p‖ < 1 / 4 := by
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
        exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_lt
          ((hp.trans (hb y hy)).trans_lt (by norm_num))
      rw [movedForm_apply, Pi.zero_apply, Pi.zero_apply, smul_zero, psi_zero_left small,
        inv_smul_smul₀ (by exact_mod_cast h₀.ne' : (S.spacing 0 : ℂ) ≠ 0)]
    unfold gradU Dfw
    rw [eq _ (mul_norm_add_unit_le hU ha _ _), eq _ (mul_norm_le_unitNorm (S.spacing_pos j).le _)]
  have e : gradIncrement U (movedForm (S.spacing 0) 0 B) x z γ = gradIncrement U B x z γ := by
    simp only [gradIncrement, aux z le_rfl, aux x (by simp [d1_self])]
  rw [zero_add, e, ← mul_assoc (512 * k)] at H
  rw [add_mul]
  exact H.trans (add_le_add_left hi _)

/-- The increment in the third configuration of `prop:third-configuration`,
with the two logarithms in the order of the links. -/
theorem holderProduct (hU : IsGField G U) (hβ : β ≤ 1)
    (hA : IsLinkBound U (S.spacing j) j β x A k)
    (hE : IsLinkBound U (S.spacing j) j β x E l)
    (hs : k + l ≤ 1 / 65536) (hh : 0 ≤ h)
    (hB : ∀ y, d1 x y ≤ S.L ^ j → unitNorm U B (S.spacing j) y ≤ 1 / 2048)
    (hz : d1 x z ≤ S.L ^ j) (hγ : IsShortest x z γ)
    (hb : S.spacing j ^ 2 * gradIncrement U B x z γ ≤ h * ((d1 x z : ℝ) / S.L ^ j) ^ β) :
    S.spacing j ^ 2 * gradIncrement U
      (movedForm (S.spacing 0) A (movedForm (S.spacing 0) E B)) x z γ ≤
      (h + 32768 * (1 + h) * (k + l)) * ((d1 x z : ℝ) / S.L ^ j) ^ β := by
  have ha := S.spacing_pos j
  have hx : d1 x x ≤ S.L ^ j := by simp [d1_self]
  have hk := (unitNorm_nonneg ha.le).trans (hA.1 x hx)
  have hl := (unitNorm_nonneg ha.le).trans (hE.1 x hx)
  have h₁ := holderSingle hU hβ hE (by linarith only [hk, hs])
    (fun y hy ↦ (hB y (hy.trans hz)).trans (by norm_num)) hz hγ hb
  have h₂ := holderSingle hU hβ hA (by linarith only [hl, hs]) (fun y hy ↦
    (unitNorm_movedForm_le hU (S.spacing_monotone (Nat.zero_le j))
      ((hE.1 y (hy.trans hz)).trans (by linarith only [hk, hs])) ((hB y (hy.trans hz)).trans (by norm_num))).trans
        (by linarith only [hE.1 y (hy.trans hz), hB y (hy.trans hz), hk, hs])) hz hγ h₁
  refine h₂.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have hl' : 512 * l * (1 + 20 * h) ≤ 1 + h := by
    linarith only [hh, mul_le_mul_of_nonneg_right (show l ≤ 1 / 65536 by linarith only [hk, hs])
      (show 0 ≤ 1 + 20 * h by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hl' hk, hk, hl, mul_nonneg hh hk, mul_nonneg hh hl]

end CoreLean.WilsonLoop

end
