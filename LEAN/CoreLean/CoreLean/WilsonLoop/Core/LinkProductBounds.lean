module

public import CoreLean.FT1
public import CoreLean.PairOperators
public import CoreLean.WilsonLoop.Core.CellsOn
public import CoreLean.WilsonLoop.Core.LogMoveField
public import CoreLean.WilsonLoop.Core.ProductForm

/-!
# A product of fields over a reference field

Core, `lem:link-product`, `eq:link-product`. Apply Schwarz's lemma in the two
scalar parameters of the factors. The mixed difference of the logarithm
is then bounded by a multiple of the product of their sizes, also after
taking first differences and their increments.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths LatticeKappa Metric RetainedSmallField

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {U : Config N S.size}
  {A B : Form1 N S.size} {a β k l : ℝ} {j : ℕ} {x z : Site S.size}

/-- The two inequalities of `eq:link-product`, with unit `a` and spacing `a_j`. -/
def IsLinkBound (U : Config N S.size) (a : ℝ) (j : ℕ) (β : ℝ) (x : Site S.size)
    (A : Form1 N S.size) (k : ℝ) : Prop :=
  (∀ z, d1 x z ≤ S.L ^ j → unitNorm U A a z ≤ k) ∧
  ∀ z, d1 x z ≤ S.L ^ j → ∀ γ, IsShortest x z γ →
    a * S.spacing j * gradIncrement U A x z γ ≤ k * ((d1 x z : ℝ) / S.L ^ j) ^ β

private theorem linkSchwarz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {M : ℝ} (hk : 0 ≤ k) (hs : k < 1 / 512)
    (hf : ∀ t : ℂ, ‖t‖ * k ≤ 1 / 512 → AnalyticAt ℂ f t ∧ ‖f t‖ ≤ M) :
    ‖f 1 - f 0‖ ≤ 1024 * k * M := by
  have aux (R : ℝ) (hR : 1 < R) (hr : R * k ≤ 1 / 512) :
      ‖f 1 - f 0‖ ≤ 2 * M / R := by
    have h (t : ℂ) (ht : t ∈ ball (0 : ℂ) R) :=
      hf t ((mul_le_mul_of_nonneg_right (mem_ball_zero_iff.1 ht).le hk).trans hr)
    exact PairOperators.schwarz_difference hR
      (fun t ht ↦ (h t ht).1.differentiableAt.differentiableWithinAt) (fun t ht ↦ (h t ht).2)
  rcases hk.eq_or_lt with h | h
  · subst k
    simp only [mul_zero, zero_mul]
    by_contra! hn
    have hm := (norm_nonneg _).trans (hf 0 (by norm_num)).2
    have H := aux (2 + 2 * M / ‖f 1 - f 0‖)
      (by linarith [div_nonneg (by positivity : 0 ≤ 2 * M) hn.le])
      (by norm_num)
    rw [le_div_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ hn.ne'] at H
    linarith
  · exact (aux (1 / 512 / k) ((lt_div_iff₀ h).2 (by simpa using hs))
      (by rw [div_mul_cancel₀ _ h.ne'])).trans_eq (by field_simp; ring)

/-- Test the product on the two coordinate axes of the bidisc and at their sum. -/
private theorem linkMixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : ℂ × ℂ → E) {M : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hk' : k < 1 / 512) (hl' : l < 1 / 512) (h0 : f (0, 0) = 0)
    (hf : ∀ t u : ℂ, ‖t‖ * k ≤ 1 / 512 → ‖u‖ * l ≤ 1 / 512 →
      AnalyticAt ℂ f (t, u) ∧ ‖f (t, u)‖ ≤ M) :
    ‖f (1, 1)‖ ≤ ‖f (1, 0)‖ + ‖f (0, 1)‖ + 1048576 * k * l * M := by
  have h₁ : ‖(1 : ℂ)‖ * k ≤ 1 / 512 := by simpa using hk'.le
  have h₀ : ‖(0 : ℂ)‖ * k ≤ 1 / 512 := by norm_num
  have H := linkSchwarz (f := fun u ↦ f (1, u) - f (0, u)) (M := 1024 * k * M)
    hl hl' fun u hu ↦ by
      refine ⟨((hf 1 u h₁ hu).1.comp (analyticAt_const.prod analyticAt_id)).sub
        ((hf 0 u h₀ hu).1.comp (analyticAt_const.prod analyticAt_id)), ?_⟩
      exact linkSchwarz (f := fun t ↦ f (t, u)) hk hk' fun t ht ↦
        ⟨(hf t u ht hu).1.comp (f := fun s : ℂ ↦ (s, u)) (analyticAt_id.prod analyticAt_const),
          (hf t u ht hu).2⟩
  rw [h0, sub_zero] at H
  linarith only [H, norm_le_norm_sub_add (f (1, 1)) (f (0, 1)),
    norm_le_norm_sub_add (f (1, 1) - f (0, 1)) (f (1, 0))]

private theorem linkEval {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : Form1 N S.size → E) {M : ℝ} (hk : 0 ≤ k) (hl : 0 ≤ l)
    (hk' : k < 1 / 512) (hl' : l < 1 / 512) (h0 : F 0 = 0)
    (he : ∀ P Q : Form1 N S.size, (∀ μ y, S.spacing 0 * ‖A μ y‖ ≤ k →
      S.spacing 0 * ‖B μ y‖ ≤ l → P μ y = Q μ y) → F P = F Q)
    (hd : ∀ (P : ℂ × ℂ → Form1 N S.size) w, (∀ μ y, S.spacing 0 * ‖A μ y‖ ≤ k →
      S.spacing 0 * ‖B μ y‖ ≤ l → AnalyticAt ℂ (fun v ↦ P v μ y) w) →
      AnalyticAt ℂ (fun v ↦ F (P v)) w)
    (hm : ∀ t u : ℂ, ‖t‖ * k ≤ 1 / 512 → ‖u‖ * l ≤ 1 / 512 →
      ‖F (movedForm (S.spacing 0) (t • A) (u • B))‖ ≤ M) :
    ‖F (movedForm (S.spacing 0) A B)‖ ≤ ‖F A‖ + ‖F B‖ + 1048576 * k * l * M := by
  let P := fun w : ℂ × ℂ ↦ movedForm (S.spacing 0) (w.1 • A) (w.2 • B)
  have h := S.spacing_pos 0
  have hn : (S.spacing 0 : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have h₀ : F (P (0, 0)) = 0 := by
    refine (he _ 0 fun μ y _ _ ↦ ?_).trans h0
    simp [P, movedForm_apply, psi_zero_left]
  have h₁ : F (P (1, 0)) = F A := by
    refine he _ _ fun μ y hy _ ↦ ?_
    have hu : ‖(S.spacing 0 : ℂ) • A μ y‖ < 1 / 4 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h.le]
      exact hy.trans_lt (hk'.trans (by norm_num))
    simp only [P, one_smul, zero_smul, movedForm_apply, Pi.zero_apply, smul_zero,
      psi_zero_right hu, inv_smul_smul₀ hn]
  have h₂ : F (P (0, 1)) = F B := by
    refine he _ _ fun μ y _ hy ↦ ?_
    have hu : ‖(S.spacing 0 : ℂ) • B μ y‖ < 1 / 4 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h.le]
      exact hy.trans_lt (hl'.trans (by norm_num))
    simp only [P, one_smul, zero_smul, movedForm_apply, Pi.zero_apply, smul_zero,
      psi_zero_left hu, inv_smul_smul₀ hn]
  have H := linkMixed (fun w ↦ F (P w)) hk hl hk' hl' h₀ (M := M) fun t u ht hu ↦ by
    refine ⟨hd P _ fun μ y hA hB ↦ ?_, hm t u ht hu⟩
    refine analyticAt_movedForm h (A := fun w : ℂ × ℂ ↦ w.1 • A)
      (𝔄 := fun w : ℂ × ℂ ↦ w.2 • B) (analyticAt_fst.smul analyticAt_const)
      (analyticAt_snd.smul analyticAt_const) ?_
    simp only [Pi.smul_apply, norm_smul]
    linarith only [Real.log_two_gt_d9, ht, hu, mul_le_mul_of_nonneg_left hA (norm_nonneg t),
      mul_le_mul_of_nonneg_left hB (norm_nonneg u)]
  rw [h₁, h₂] at H
  simpa only [P, one_smul] using H

private theorem linkScale {t : ℂ} (hA : unitNorm U A a x ≤ k) (ht : ‖t‖ * k ≤ 1 / 512) :
    unitNorm U (t • A) a x ≤ 1 / 512 := by
  refine le_trans (b := ‖t‖ * unitNorm U A a x) ?_
    ((mul_le_mul_of_nonneg_left hA (norm_nonneg _)).trans ht)
  simp only [unitNorm, Pi.smul_apply, gradU_smul]
  rw [show (fun μ ↦ t • A μ x) = t • (fun μ ↦ A μ x) from rfl,
    show (fun i ↦ t • gradU (S.spacing 0 : ℂ) U A i x) =
      t • (fun i ↦ gradU (S.spacing 0 : ℂ) U A i x) from rfl, norm_smul, norm_smul]
  exact le_of_eq (by ring)

private theorem linkPoint (ha : S.spacing 0 ≤ a) (hA : unitNorm U A a x ≤ k) (μ : Fin 4) :
    S.spacing 0 * ‖A μ x‖ ≤ k :=
  (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
    ((mul_norm_le_unitNorm ((S.spacing_pos 0).le.trans ha) μ).trans hA)

private theorem linkGrad (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hA : unitNorm U A a x ≤ k) (hB : unitNorm U B a x ≤ l) (i : Fin 4 × Fin 4) :
    (∀ P Q : Form1 N S.size, (∀ μ y, S.spacing 0 * ‖A μ y‖ ≤ k →
      S.spacing 0 * ‖B μ y‖ ≤ l → P μ y = Q μ y) →
      gradU (S.spacing 0 : ℂ) U P i x = gradU (S.spacing 0 : ℂ) U Q i x) ∧
    ∀ (P : ℂ × ℂ → Form1 N S.size) w, (∀ μ y, S.spacing 0 * ‖A μ y‖ ≤ k →
      S.spacing 0 * ‖B μ y‖ ≤ l → AnalyticAt ℂ (fun v ↦ P v μ y) w) →
      AnalyticAt ℂ (fun v ↦ gradU (S.spacing 0 : ℂ) U (P v) i x) w := by
  have h {D : Form1 N S.size} {m : ℝ} (hD : unitNorm U D a x ≤ m) :
      S.spacing 0 * ‖D i.2 (x + unit _ i.1)‖ ≤ m :=
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans
      ((mul_norm_add_unit_le hU ha _ _).trans hD)
  constructor
  · intro P Q he
    unfold gradU Dfw
    rw [he _ _ (h hA) (h hB), he _ _ (linkPoint ha hA _) (linkPoint ha hB _)]
  · intro P w hd
    unfold gradU Dfw Ad
    exact (((analyticAt_const.mul (hd _ _ (h hA) (h hB))).mul analyticAt_const).sub
      (hd _ _ (linkPoint ha hA _) (linkPoint ha hB _))).fun_const_smul

private theorem linkUnit (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (hA : unitNorm U A a x ≤ k) (hB : unitNorm U B a x ≤ l)
    (hk : k < 1 / 512) (hl : l < 1 / 512) :
    unitNorm U (movedForm (S.spacing 0) A B) a x ≤ k + l + 1048576 * k * l := by
  have ha' := (S.spacing_pos 0).trans_le ha
  have hk₀ := (unitNorm_nonneg ha'.le).trans hA
  have hl₀ := (unitNorm_nonneg ha'.le).trans hB
  have hm (t u : ℂ) (ht : ‖t‖ * k ≤ 1 / 512) (hu : ‖u‖ * l ≤ 1 / 512) :
      unitNorm U (movedForm (S.spacing 0) (t • A) (u • B)) a x ≤ 1 / 2 :=
    (unitNorm_movedForm_le hU ha (linkScale hA ht) (linkScale hB hu)).trans
      (by linarith only [linkScale hA ht, linkScale hB hu])
  have h₁ := linkEval (A := A) (B := B) (fun P ↦ fun μ ↦ P μ x) hk₀ hl₀ hk hl rfl
    (fun _ _ he ↦ funext fun μ ↦ he μ x (linkPoint ha hA μ) (linkPoint ha hB μ))
    (fun _ _ hd ↦ analyticAt_pi_iff.2 fun μ ↦ hd μ x (linkPoint ha hA μ) (linkPoint ha hB μ))
    (M := 1 / 2 / a) fun t u ht hu ↦ (le_div_iff₀' ha').2
      ((le_add_of_nonneg_right (by positivity)).trans (hm t u ht hu))
  have h₂ := linkEval (A := A) (B := B) (fun P ↦ fun i ↦ gradU (S.spacing 0 : ℂ) U P i x)
    hk₀ hl₀ hk hl (by simp [gradU, Dfw, Ad, ← Pi.zero_def])
    (fun P Q he ↦ funext fun i ↦ (linkGrad hU ha hA hB i).1 P Q he)
    (fun P w hd ↦ analyticAt_pi_iff.2 fun i ↦ (linkGrad hU ha hA hB i).2 P w hd)
    (M := 1 / 2 / a ^ 2) fun t u ht hu ↦ (le_div_iff₀' (sq_pos_of_pos ha')).2
      ((le_add_of_nonneg_left (by positivity)).trans (hm t u ht hu))
  have e (b : ℝ) (hb : 0 < b) : b * (1048576 * k * l * (1 / 2 / b)) = 524288 * k * l := by
    field_simp
    ring
  have H₁ := mul_le_mul_of_nonneg_left h₁ ha'.le
  have H₂ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg a)
  rw [mul_add, e a ha'] at H₁
  rw [mul_add, e _ (sq_pos_of_pos ha')] at H₂
  unfold unitNorm at hA hB ⊢
  linarith only [H₁, H₂, hA, hB]

private theorem linkModulus (ha : S.spacing j ≤ a) (hβ : β ≤ 1) (hz : d1 x z ≤ S.L ^ j) :
    S.spacing 0 * d1 x z / a ≤ ((d1 x z : ℝ) / S.L ^ j) ^ β := by
  have hp := S.spacing_pos j
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.L_pos
  have h₀ := S.spacing_pos 0
  have hd : (d1 x z : ℝ) ≤ (S.L : ℝ) ^ j := by exact_mod_cast hz
  calc
    _ ≤ S.spacing 0 * d1 x z / S.spacing j := by gcongr
    _ = (d1 x z : ℝ) / S.L ^ j := by rw [Scales.spacing_eq_pow_mul j]; field_simp
    _ ≤ _ := by
      rcases Nat.eq_zero_or_pos (d1 x z) with h | h
      · rw [h, Nat.cast_zero, zero_div]; exact Real.rpow_nonneg le_rfl _
      simpa using Real.rpow_le_rpow_of_exponent_ge
        (by positivity : 0 < (d1 x z : ℝ) / S.L ^ j) ((div_le_one (by positivity)).2 hd) hβ

private theorem linkDisc (hU : IsGField G U) (ha : S.spacing j ≤ a)
    (hβ : β ≤ 1) (hA : IsLinkBound U a j β x A k) (hB : IsLinkBound U a j β x B l)
    (hz : d1 x z ≤ S.L ^ j) {γ : List (Bond S.size)} (hγ : IsShortest x z γ)
    {t u : ℂ} (ht : ‖t‖ * k ≤ 1 / 512) (hu : ‖u‖ * l ≤ 1 / 512) :
    a * S.spacing j * gradIncrement U (movedForm (S.spacing 0) (t • A) (u • B)) x z γ ≤
      ((d1 x z : ℝ) / S.L ^ j) ^ β := by
  let ω := ((d1 x z : ℝ) / S.L ^ j) ^ β
  have hω : 0 ≤ ω := by unfold ω; positivity
  have hb := S.spacing_pos j
  have ha' := hb.trans_le ha
  have h {P : Form1 N S.size} {m : ℝ} {s : ℂ} (hP : IsLinkBound U a j β x P m)
      (hs : ‖s‖ * m ≤ 1 / 512) :
      a * S.spacing j * gradIncrement U (s • P) x z γ ≤ 1 / 512 * ω := by
    have e : gradIncrement U (s • P) x z γ = ‖s‖ * gradIncrement U P x z γ := by
      simp only [gradIncrement, gradU_smul, Ad_smul, ← smul_sub]
      rw [← norm_smul]
      rfl
    rw [e, mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (hP.2 z hz γ hγ) (norm_nonneg s)).trans
      (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hs hω)
  have H := sq_mul_gradIncrement_movedForm_le hU
    ((S.spacing_monotone (Nat.zero_le j)).trans ha) (by norm_num : (1 : ℝ) / 512 ≤ 1 / 128)
    hγ (fun p hp ↦ linkScale (hA.1 p (hp.trans hz)) ht)
       (fun p hp ↦ linkScale (hB.1 p (hp.trans hz)) hu)
  apply le_of_mul_le_mul_left _ ha'
  change _ ≤ a * ω
  have hδ := (mul_le_mul_of_nonneg_left (linkModulus ha hβ hz) hb.le).trans
    (mul_le_mul_of_nonneg_right ha hω)
  linarith only [mul_le_mul_of_nonneg_left H hb.le, hδ, mul_nonneg ha'.le hω,
    mul_le_mul_of_nonneg_left (h hA ht) ha'.le, mul_le_mul_of_nonneg_left (h hB hu) ha'.le]

private theorem linkPair (hU : IsGField G U) (ha : S.spacing j ≤ a) (hβ : β ≤ 1)
    (hA : IsLinkBound U a j β x A k) (hB : IsLinkBound U a j β x B l)
    (hk : k < 1 / 512) (hl : l < 1 / 512) :
    IsLinkBound U a j β x (movedForm (S.spacing 0) A B) (k + l + 1048576 * k * l) := by
  have ha₀ := (S.spacing_monotone (Nat.zero_le j)).trans ha
  have ha' := (S.spacing_pos j).trans_le ha
  have h₀ : d1 x x ≤ S.L ^ j := by simp [d1_self]
  have hk₀ := (unitNorm_nonneg ha'.le).trans (hA.1 x h₀)
  have hl₀ := (unitNorm_nonneg ha'.le).trans (hB.1 x h₀)
  refine ⟨fun p hp ↦ linkUnit hU ha₀ (hA.1 p hp) (hB.1 p hp) hk hl, ?_⟩
  intro z hz γ hγ
  have hab := mul_pos ha' (S.spacing_pos j)
  let ω := ((d1 x z : ℝ) / S.L ^ j) ^ β
  have gx := linkGrad hU ha₀ (hA.1 x h₀) (hB.1 x h₀)
  have gz := linkGrad hU ha₀ (hA.1 z hz) (hB.1 z hz)
  have H := linkEval (A := A) (B := B) (fun P ↦ fun i ↦
      Ad (U.hol γ) (gradU (S.spacing 0 : ℂ) U P i z) - gradU (S.spacing 0 : ℂ) U P i x)
    hk₀ hl₀ hk hl (by simp [gradU, Dfw, Ad, ← Pi.zero_def])
    (fun P Q he ↦ funext fun i ↦ by rw [(gz i).1 P Q he, (gx i).1 P Q he])
    (fun P w hd ↦ analyticAt_pi_iff.2 fun i ↦
      ((analyticAt_const.mul ((gz i).2 P w hd)).mul analyticAt_const).sub ((gx i).2 P w hd))
    (M := ω / (a * S.spacing j)) fun _ _ ht hu ↦
      (le_div_iff₀' hab).2 (linkDisc hU ha hβ hA hB hz hγ ht hu)
  refine (mul_le_mul_of_nonneg_left H hab.le).trans ?_
  rw [mul_add, mul_add, mul_left_comm _ (1048576 * k * l), mul_div_cancel₀ _ hab.ne',
    add_mul, add_mul]
  exact add_le_add (add_le_add (hA.2 z hz γ hγ) (hB.2 z hz γ hγ)) le_rfl

theorem IsLinkBound.mono {k' : ℝ} (h : IsLinkBound U a j β x A k) (hk : k ≤ k') :
    IsLinkBound U a j β x A k' :=
  ⟨fun p hp ↦ (h.1 p hp).trans hk, fun p hp γ hγ ↦
    (h.2 p hp γ hγ).trans (by gcongr)⟩

private theorem linkSmall (hk : 0 ≤ k) (hs : k ≤ 1 / 4194304) :
    k + 1048576 * k ^ 2 ≤ 2 * k := by
  linarith only [hk, mul_le_mul_of_nonneg_left hs hk]

/-- Two factors in `lem:link-product`. -/
theorem IsLinkBound.movedForm (hA : IsLinkBound U a j β x A k)
    (hB : IsLinkBound U a j β x B l) (hU : IsGField G U) (ha : S.spacing j ≤ a)
    (hβ : β ≤ 1) (hs : k + l ≤ 1 / 4194304) :
    IsLinkBound U a j β x (movedForm (S.spacing 0) A B) (2 * (k + l)) := by
  have hp := (S.spacing_pos j).trans_le ha
  have h₀ : d1 x x ≤ S.L ^ j := by simp [d1_self]
  have hk := (unitNorm_nonneg hp.le).trans (hA.1 x h₀)
  have hl := (unitNorm_nonneg hp.le).trans (hB.1 x h₀)
  refine (linkPair hU ha hβ hA hB (by linarith) (by linarith)).mono ?_
  linarith only [linkSmall (add_nonneg hk hl) hs, sq_nonneg k, sq_nonneg l, mul_nonneg hk hl]

variable {ι : Type*} {c : ι → Form1 N S.size} {κ : ι → ℝ} {r : List ι}

/-- The logarithm of the product in the indicated order, with the last link first. -/
def linkForm {n : ℕ} (a : ℝ) (c : ι → Form1 N n) (r : List ι) : Form1 N n :=
  r.foldr (fun i B ↦ movedForm a (c i) B) 0


private theorem linkSum (hk : ∀ i ∈ r, 0 ≤ κ i) : 0 ≤ (r.map κ).sum := by
  induction r with
  | nil => simp
  | cons i r ih =>
    rw [List.map_cons, List.sum_cons]
    exact add_nonneg (hk i (by simp)) (ih fun q hq ↦ hk q (List.mem_cons_of_mem _ hq))

/-- The majorant `s + C s²` absorbs the mixed error when a factor is added. -/
private theorem linkInduction (P : Form1 N S.size → ℝ → Prop)
    (h₀ : P 0 0) (hm : ∀ {A k l}, P A k → k ≤ l → P A l)
    (hp : ∀ {A B k l}, P A k → P B l → k < 1 / 512 → l < 1 / 512 →
      P (movedForm (S.spacing 0) A B) (k + l + 1048576 * k * l))
    (hk : ∀ i ∈ r, 0 ≤ κ i) (h : ∀ i ∈ r, P (c i) (κ i)) (hs : (r.map κ).sum ≤ 1 / 4194304) :
    P (linkForm (S.spacing 0) c r) (2 * (r.map κ).sum) := by
  refine hm (k := (r.map κ).sum + 1048576 * (r.map κ).sum ^ 2) ?_ (linkSmall (linkSum hk) hs)
  induction r with
  | nil => simpa [linkForm] using h₀
  | cons i r ih =>
    have hki := hk i (by simp)
    have hkr := fun q hq ↦ hk q (List.mem_cons_of_mem i (l := r) hq)
    have ht := linkSum hkr
    rw [List.map_cons, List.sum_cons] at hs ⊢
    have hr : (r.map κ).sum ≤ 1 / 4194304 := by linarith
    have hb := ih hkr (fun q hq ↦ h q (List.mem_cons_of_mem _ hq)) hr
    have hh := linkSmall ht hr
    refine hm (hp (h i (by simp)) hb (by linarith) (by linarith)) ?_
    linarith only [mul_le_mul_of_nonneg_left hh hki, sq_nonneg (κ i)]

/-- The single-site assertion of `lem:link-product`. -/
theorem unitNorm_linkForm_le (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (h : ∀ i ∈ r, unitNorm U (c i) a x ≤ κ i) (hs : (r.map κ).sum ≤ 1 / 4194304) :
    unitNorm U (linkForm (S.spacing 0) c r) a x ≤ 2 * (r.map κ).sum := by
  exact linkInduction (fun A k ↦ unitNorm U A a x ≤ k) (unitNorm_zero.le)
    (fun h h' ↦ h.trans h') (fun h h' ↦ linkUnit hU ha h h')
    (fun i hi ↦ (unitNorm_nonneg ((S.spacing_pos 0).le.trans ha)).trans (h i hi)) h hs

/-- The finite product in `lem:link-product`. -/
theorem isLinkBound_linkForm (hU : IsGField G U) (ha : S.spacing j ≤ a) (hβ : β ≤ 1)
    (h : ∀ i ∈ r, IsLinkBound U a j β x (c i) (κ i)) (hs : (r.map κ).sum ≤ 1 / 4194304) :
    IsLinkBound U a j β x (linkForm (S.spacing 0) c r) (2 * (r.map κ).sum) := by
  refine linkInduction (IsLinkBound U a j β x) ?_ (fun h h' ↦ h.mono h')
    (fun h h' ↦ linkPair hU ha hβ h h') ?_ h hs
  · exact ⟨fun _ _ ↦ unitNorm_zero.le, fun _ _ _ _ ↦ by simp⟩
  · exact fun i hi ↦ (unitNorm_nonneg ((S.spacing_pos j).le.trans ha)).trans
      ((h i hi).1 x (by simp [d1_self]))

/-- The exponential identity of `lem:link-product` wherever the factors are small. -/
theorem expU_linkForm (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (h : ∀ i ∈ r, unitNorm U (c i) a x ≤ κ i) (hs : (r.map κ).sum ≤ 1 / 4194304) (μ : Fin 4) :
    expU ((Complex.I * (S.spacing 0 : ℂ)) • linkForm (S.spacing 0) c r μ x) =
      (r.map fun i ↦ expU ((Complex.I * (S.spacing 0 : ℂ)) • c i μ x)).prod := by
  induction r with
  | nil =>
    apply Units.ext
    simp [linkForm]
  | cons i r ih =>
    have hp := (S.spacing_pos 0).le.trans ha
    have hi := h i (by simp)
    have hr : ∀ q ∈ r, unitNorm U (c q) a x ≤ κ q :=
      fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    have ht := linkSum (r := r) (κ := κ) fun q hq ↦ (unitNorm_nonneg hp).trans (hr q hq)
    have hk := (unitNorm_nonneg hp).trans hi
    rw [List.map_cons, List.sum_cons] at hs
    have hs' : (r.map κ).sum ≤ 1 / 4194304 := by linarith
    rw [List.map_cons, List.prod_cons, ← ih hr hs']
    exact expU_inv_smul_psi (S.spacing_pos 0)
      ((linkPoint ha hi μ).trans_lt (by linarith))
      ((linkPoint ha (unitNorm_linkForm_le hU ha hr hs') μ).trans_lt (by linarith))

/-- The logarithm takes values in the complexified Lie algebra on the bonds
where the factors do and satisfy the single-site bounds. -/
theorem linkForm_mem_lieC (hG : G.LieInput) (hU : IsGField G U) (ha : S.spacing 0 ≤ a)
    (h : ∀ i ∈ r, unitNorm U (c i) a x ≤ κ i) (hs : (r.map κ).sum ≤ 1 / 4194304)
    (μ : Fin 4) (hc : ∀ i ∈ r, c i μ x ∈ G.lieC) :
    linkForm (S.spacing 0) c r μ x ∈ G.lieC := by
  have hp := (S.spacing_pos 0).le.trans ha
  let V := G.lieCSubmodule hG
  refine (linkInduction (fun P m ↦ unitNorm U P a x ≤ m ∧ P μ x ∈ V)
    ⟨unitNorm_zero.le, V.zero_mem⟩ (fun h h' ↦ ⟨h.1.trans h', h.2⟩) ?_
    (fun i hi ↦ (unitNorm_nonneg hp).trans (h i hi))
    (fun i hi ↦ ⟨h i hi, hc i hi⟩) hs).2
  intro P Q k l hP hQ hk hl
  refine ⟨linkUnit hU ha hP.1 hQ.1 hk hl, V.smul_mem _ (psi_mem_lieC hG
    (V.smul_mem _ hP.2) (V.smul_mem _ hQ.2) ?_ ?_)⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
    exact (linkPoint ha hP.1 μ).trans_lt (hk.trans (by norm_num))
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
    exact (linkPoint ha hQ.1 μ).trans_lt (hl.trans (by norm_num))

end CoreLean.WilsonLoop

end
