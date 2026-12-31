module

public import CoreLean.Linearising
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates

/-!
# Linearising transformations of two runs

## Main definitions

* `twoRunShift` is the correction `e_T` of Supplement `eq:shifted-argument`.
* `twoRunShiftCoeff` and `twoRunRadius` give a quadratic bound and a common radius.

## Main statements

* `Data.twoRun_T_eq_and_fix_eq` transports the fixed point along the moved average.
* `Data.twoRun_T_eq_and_fix_eq_of_norm_le` gives both identities and the bounds on
  the shifted argument and correction on the explicit ball.
* `norm_fderiv_twoRunShift_le` bounds the derivative on the closed half-ball.

## Implementation notes

The two spaces of forms carry their respective scaled supremum norms and share the
space of layer functions. The intended moved average is `firstMovedField`, with
remainder `firstRemainder`. In `TwoRunMovedAverage` the identity is
`levelRemainder_succ_firstAverage`, its quadratic part is `levelC2_succ_firstAverage`,
and `MovedAverageAt.norm_le_sq` bounds the remainder bond by bond. The defect bound
`δ` is explicit. Instantiating it at the parameter operators and estimating the
Hölder norm are separate steps.

## References

* Supplement `lem:two-run-linearising`, `eq:shifted-argument`, `eq:two-run-linearising`,
  `lem:moved-average`(ii)–(iii), `lem:two-run-parameter-operators`.
* Core `prop:linearising-pair`, `prop:linearising`, `eq:linearising-equation`.
-/

@[expose] public section

noncomputable section

open Metric Filter Topology

variable {Xₐ Xᵦ Y : Type*} [NormedAddCommGroup Xₐ] [NormedSpace ℂ Xₐ]
  [NormedAddCommGroup Xᵦ] [NormedSpace ℂ Xᵦ] [NormedAddCommGroup Y] [NormedSpace ℂ Y]

/-- Cauchy's estimate for a holomorphic map of quadratic growth, as used in Supplement
`lem:two-run-linearising`. Smaller circles suffice at the boundary of the half-ball. -/
theorem DifferentiableOn.norm_fderiv_le_of_le_mul_norm_sq {f : Xᵦ → Xₐ} {R C : ℝ}
    (hf : DifferentiableOn ℂ f (ball 0 R)) (hR : 0 < R) (hC : 0 ≤ C)
    (hb : ∀ y ∈ ball (0 : Xᵦ) R, ‖f y‖ ≤ C * ‖y‖ ^ 2) {x : Xᵦ} (hx : ‖x‖ ≤ R / 2) :
    ‖fderiv ℂ f x‖ ≤ 4 * C * ‖x‖ := by
  have bound (d : ℝ) (hd : 0 < d) (hxd : ‖x‖ ≤ d) (hdR : d ≤ R / 2) :
      ‖fderiv ℂ f x‖ ≤ 4 * C * d := by
    have hsub : ball x d ⊆ ball 0 (2 * d) :=
      ball_subset_ball' (by rw [dist_zero_right]; linarith)
    have hR' : ball x d ⊆ ball 0 R := hsub.trans (ball_subset_ball (by linarith))
    calc
      ‖fderiv ℂ f x‖ ≤ C * (2 * d) ^ 2 / d := by
        refine norm_fderiv_le_of_forall_mem_ball_norm_le hd (hf.mono hR') fun y hy ↦ ?_
        exact (hb y (hR' hy)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.mp (hsub hy)).le 2) hC)
      _ = 4 * C * d := by field_simp; ring
  rcases (norm_nonneg x).eq_or_lt with h | h
  · rw [← h]
    have ht : Tendsto (fun d : ℝ ↦ 4 * C * d) (𝓝[>] 0) (𝓝 (4 * C * 0)) :=
      (continuousAt_const.mul continuousAt_id).tendsto.mono_left nhdsWithin_le_nhds
    exact ge_of_tendsto ht (eventually_of_mem (Ioc_mem_nhdsGT (half_pos hR)) fun d hd ↦
      bound d hd.1 (h.symm.le.trans hd.1.le) hd.2)
  · exact bound _ h le_rfl hx

namespace CoreLean.Linearising

variable (A : Data Xₐ Y) (B : Data Xᵦ Y) (Q₁ : Xᵦ →L[ℂ] Xₐ) (Q : Xₐ →L[ℂ] Y)
  (r : Xᵦ → Xₐ)

/-- Quadratic coefficient for `e_T` in Supplement `lem:two-run-linearising`, with defect
bound `δ`, bound `qA` on the layer average and quadratic coefficient `κr` for `r₁`. -/
def twoRunShiftCoeff (qA κr δ : ℝ) : ℝ :=
  2 * B.κ * δ + (1 + A.B * qA) * κr * (1 + B.B) ^ 2

/-- A radius for Supplement `lem:two-run-linearising`. The first minimum controls `Tᴮ`,
the second controls the correction by `q ‖x‖` and puts both arguments of the uniqueness
theorem in the ball of run A. It is uniform for `δ ≤ 1`. -/
def twoRunRadius (ρ q qA κr δ : ℝ) : ℝ :=
  min (min B.a₃ (ρ / (1 + B.B)))
    (min (q / (1 + twoRunShiftCoeff A B qA κr (max 1 δ)))
      (min (A.a₃ / (2 * q)) (A.a₃ / (1 + qA * κr * (1 + B.B) ^ 2 * B.a₃))))

variable {ρ q qA κr δ : ℝ}

/-- The quadratic coefficient in Supplement `lem:two-run-linearising` is nonnegative. -/
theorem twoRunShiftCoeff_nonneg (hQ : 0 ≤ qA) (hr : 0 ≤ κr) (hδ : 0 ≤ δ) :
    0 ≤ twoRunShiftCoeff A B qA κr δ := by
  have := A.B_nonneg
  have := B.κ_nonneg
  unfold twoRunShiftCoeff
  positivity

/-- Positivity of the radius in Supplement `lem:two-run-linearising`. -/
theorem twoRunRadius_pos (hρ : 0 < ρ) (hq : 0 < q) (hA : 0 ≤ qA) (hr : 0 ≤ κr) (δ : ℝ) :
    0 < twoRunRadius A B ρ q qA κr δ := by
  have := A.a₃_pos
  have := B.a₃_pos
  have := B.B_nonneg
  have := twoRunShiftCoeff_nonneg A B hA hr (zero_le_one.trans (le_max_left 1 δ))
  unfold twoRunRadius
  positivity

variable [CompleteSpace Y]

/-- The shift of Supplement `eq:shifted-argument`, with the linear term `Q₁ x` omitted. -/
def twoRunShift (x : Xᵦ) : Xₐ :=
  -((Q₁.comp B.H - A.H) (B.fix x)) + r (B.T x) - A.H (Q (r (B.T x)))

theorem twoRunShift_apply (x : Xᵦ) :
    twoRunShift A B Q₁ Q r x =
      -((Q₁.comp B.H - A.H) (B.fix x)) + r (B.T x) - A.H (Q (r (B.T x))) := rfl

/-- Supplement `eq:two-run-linearising`, given the three domain checks. The identity of
`lem:moved-average`(ii) transports the fixed-point equation from B to A. -/
theorem Data.twoRun_T_eq_and_fix_eq
    (hm : ∀ y, ‖y‖ ≤ ρ → B.C y = A.C (Q₁ y + r y) + Q (r y))
    {x : Xᵦ} (hx : ‖x‖ ≤ B.a₃) (hT : ‖B.T x‖ ≤ ρ)
    (ha : ‖Q₁ x + twoRunShift A B Q₁ Q r x‖ ≤ A.a₃)
    (hd : ‖B.fix x - Q (r (B.T x))‖ ≤ A.a₃) :
    Q₁ (B.T x) + r (B.T x) = A.T (Q₁ x + twoRunShift A B Q₁ Q r x) ∧
      A.fix (Q₁ x + twoRunShift A B Q₁ Q r x) = B.fix x - Q (r (B.T x)) := by
  have he : Q₁ x + twoRunShift A B Q₁ Q r x - A.H (B.fix x - Q (r (B.T x))) =
      Q₁ (B.T x) + r (B.T x) := by
    rw [twoRunShift_apply, sub_apply, ContinuousLinearMap.comp_apply, map_sub, T, map_sub]
    abel
  have hfix : A.fix (Q₁ x + twoRunShift A B Q₁ Q r x) = B.fix x - Q (r (B.T x)) := by
    obtain ⟨hb, e, -⟩ := A.fix_spec ha
    refine A.linearising_unique ha hb hd e ?_
    rw [he, sub_eq_iff_eq_add, ← hm _ hT]
    exact (B.fix_spec hx).2.1
  exact ⟨by rw [← he, ← hfix]; rfl, hfix⟩

/-- The fixed point does not increase the norm, by the Lipschitz estimate of Core
`prop:linearising-pair` and the third inequality of `eq:linearising-constants`. -/
theorem Data.norm_fix_le_norm {x : Xᵦ} (hx : ‖x‖ ≤ B.a₃) : ‖B.fix x‖ ≤ ‖x‖ := by
  have hz : ‖(0 : Xᵦ)‖ ≤ B.a₃ := by simpa using B.a₃_pos.le
  have h0 : B.fix 0 = 0 := norm_le_zero_iff.mp (by simpa using (B.fix_spec hz).2.2)
  have hl := B.fix_lipschitz hx hz
  rw [h0, sub_zero, sub_zero] at hl
  refine hl.trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  calc
    2 * (B.κ' * ((1 + B.B) * B.a₃)) = 2 * B.κ' * (1 + B.B) * B.a₃ := by ring
    _ ≤ 2 * B.κ' * (1 + B.B) ^ 2 * B.a₃ := by
      have := B.κ'_nonneg
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (le_self_pow₀ (le_add_of_nonneg_right B.B_nonneg) two_ne_zero) (by positivity))
        B.a₃_pos.le
    _ ≤ 1 := B.cond₃

/-- A version of the bound in Core `prop:linearising-pair` retaining the dependence on
the lift norm. This gives the factor `(1 + B.B)²` in the two-run estimate. -/
theorem Data.norm_T_le_mul {x : Xᵦ} (hx : ‖x‖ ≤ B.a₃) :
    ‖B.T x‖ ≤ (1 + B.B) * ‖x‖ := by
  rw [T, add_mul, one_mul]
  exact norm_sub_le_of_le le_rfl ((B.norm_H _).trans
    (mul_le_mul_of_nonneg_left (B.norm_fix_le_norm hx) B.B_nonneg))

omit [NormedSpace ℂ Xₐ] in
/-- The quadratic bound of Supplement `lem:moved-average`(iii) after linearising. -/
private theorem norm_twoRun_remainder_le (hκr : 0 ≤ κr)
    (hr : ∀ y, ‖y‖ ≤ ρ → ‖r y‖ ≤ κr * ‖y‖ ^ 2)
    {x : Xᵦ} (hx : ‖x‖ ≤ B.a₃) (hT : ‖B.T x‖ ≤ ρ) :
    ‖r (B.T x)‖ ≤ κr * (1 + B.B) ^ 2 * ‖x‖ ^ 2 := by
  rw [mul_assoc κr, ← mul_pow]
  exact (hr _ hT).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (B.norm_T_le_mul hx) 2) hκr)

/-- Supremum estimate of Supplement `lem:two-run-linearising` for any nonnegative
operator defect bound `δ`. The moved-average identity is unnecessary here. -/
theorem norm_twoRunShift_le (hQ : ‖Q‖ ≤ qA) (hκr : 0 ≤ κr)
    (hr : ∀ y, ‖y‖ ≤ ρ → ‖r y‖ ≤ κr * ‖y‖ ^ 2)
    (hδ : 0 ≤ δ) (hdef : ∀ ν, ‖(Q₁.comp B.H - A.H) ν‖ ≤ δ * ‖ν‖)
    {x : Xᵦ} (hx : ‖x‖ ≤ B.a₃) (hT : ‖B.T x‖ ≤ ρ) :
    ‖twoRunShift A B Q₁ Q r x‖ ≤ twoRunShiftCoeff A B qA κr δ * ‖x‖ ^ 2 := by
  have hD := (hdef (B.fix x)).trans (mul_le_mul_of_nonneg_left (B.fix_spec hx).2.2 hδ)
  have hR := norm_twoRun_remainder_le B r hκr hr hx hT
  have hQR := (Q.le_of_opNorm_le hQ _).trans
    (mul_le_mul_of_nonneg_left hR ((norm_nonneg _).trans hQ))
  have hH := (A.norm_H _).trans (mul_le_mul_of_nonneg_left hQR A.B_nonneg)
  rw [twoRunShift_apply]
  refine (norm_sub_le_of_le (norm_add_le_of_le (le_trans (norm_neg _).le hD) hR) hH).trans_eq ?_
  unfold twoRunShiftCoeff
  ring

/-- Supplement `lem:two-run-linearising` and `eq:two-run-linearising` on an explicit
ball. Here `q` may be any positive upper bound for the first average. -/
theorem Data.twoRun_T_eq_and_fix_eq_of_norm_le (hq : 0 < q) (hQ₁ : ‖Q₁‖ ≤ q) (hQ : ‖Q‖ ≤ qA)
    (hm : ∀ y, ‖y‖ ≤ ρ → B.C y = A.C (Q₁ y + r y) + Q (r y))
    (hκr : 0 ≤ κr) (hr : ∀ y, ‖y‖ ≤ ρ → ‖r y‖ ≤ κr * ‖y‖ ^ 2)
    (hδ : 0 ≤ δ) (hdef : ∀ ν, ‖(Q₁.comp B.H - A.H) ν‖ ≤ δ * ‖ν‖)
    {x : Xᵦ} (hx : ‖x‖ ≤ twoRunRadius A B ρ q qA κr δ) :
    Q₁ (B.T x) + r (B.T x) = A.T (Q₁ x + twoRunShift A B Q₁ Q r x) ∧
      A.fix (Q₁ x + twoRunShift A B Q₁ Q r x) = B.fix x - Q (r (B.T x)) ∧
      ‖twoRunShift A B Q₁ Q r x‖ ≤ twoRunShiftCoeff A B qA κr δ * ‖x‖ ^ 2 ∧
      ‖Q₁ x + twoRunShift A B Q₁ Q r x‖ ≤ 2 * q * ‖x‖ ∧
      ‖Q₁ x + twoRunShift A B Q₁ Q r x‖ ≤ A.a₃ ∧
      ‖B.fix x - Q (r (B.T x))‖ ≤ A.a₃ ∧ ‖B.T x‖ ≤ ρ := by
  simp only [twoRunRadius, le_min_iff] at hx
  obtain ⟨⟨hb, hρ⟩, hq', ha, hd⟩ := hx
  have hB := B.B_nonneg
  have hQA := (norm_nonneg Q).trans hQ
  have hT := (B.norm_T_le_mul hb).trans ((le_div_iff₀' (by positivity)).mp hρ)
  have he := norm_twoRunShift_le A B Q₁ Q r hQ hκr hr hδ hdef hb hT
  have hlin : ‖twoRunShift A B Q₁ Q r x‖ ≤ q * ‖x‖ := by
    have hK := B.κ_nonneg
    have := twoRunShiftCoeff_nonneg A B hQA hκr (hδ.trans (le_max_right 1 δ))
    have hC : twoRunShiftCoeff A B qA κr δ ≤ 1 + twoRunShiftCoeff A B qA κr (max 1 δ) := by
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      unfold twoRunShiftCoeff
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)) le_rfl
    have hq'' := (le_div_iff₀' (by positivity)).mp hq'
    rw [sq, ← mul_assoc] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right hC (norm_nonneg _)).trans hq'') (norm_nonneg _))
  have harg : ‖Q₁ x + twoRunShift A B Q₁ Q r x‖ ≤ 2 * q * ‖x‖ := by
    rw [mul_assoc, two_mul]
    exact norm_add_le_of_le (Q₁.le_of_opNorm_le hQ₁ _) hlin
  have harg' := harg.trans ((le_div_iff₀' (by positivity)).mp ha)
  have hfix : ‖B.fix x - Q (r (B.T x))‖ ≤ A.a₃ := by
    have := B.a₃_pos
    have hR := norm_twoRun_remainder_le B r hκr hr hb hT
    refine le_trans ?_ ((le_div_iff₀' (by positivity)).mp hd)
    rw [add_mul, one_mul]
    refine norm_sub_le_of_le (B.norm_fix_le_norm hb) ((Q.le_of_opNorm_le hQ _).trans ?_)
    calc
      qA * ‖r (B.T x)‖ ≤ qA * (κr * (1 + B.B) ^ 2 * (B.a₃ * ‖x‖)) := by
        rw [sq ‖x‖] at hR
        gcongr
        exact hR.trans (by gcongr)
      _ = _ := by ring
  obtain ⟨hY, hD⟩ := A.twoRun_T_eq_and_fix_eq B Q₁ Q r hm hb hT harg' hfix
  exact ⟨hY, hD, he, harg, harg', hfix, hT⟩

/-- Holomorphy of the correction in Supplement `lem:two-run-linearising`. Only the
remainder of B and the first moved remainder are differentiated. -/
theorem differentiableOn_twoRunShift
    (hstrict : ∀ y, ‖y‖ ≤ B.r₀ → HasStrictFDerivAt B.C (B.C' y) y)
    (hr : DifferentiableOn ℂ r (ball 0 ρ)) :
    DifferentiableOn ℂ (twoRunShift A B Q₁ Q r) (ball 0 (min B.a₃ (ρ / (1 + B.B)))) := by
  intro x hx
  obtain ⟨hb, hρ⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hx)
  have := B.B_nonneg
  have hT : ‖B.T x‖ < ρ :=
    (B.norm_T_le_mul hb.le).trans_lt ((lt_div_iff₀' (by positivity)).mp hρ)
  have hf := (B.hasFDerivAt_fix hstrict hb).differentiableAt
  have ht : DifferentiableAt ℂ B.T x :=
    differentiableAt_id.sub (B.H.differentiableAt.comp x hf)
  have hd := (hr.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hT))).comp x ht
  exact ((((Q₁.comp B.H - A.H).differentiableAt.comp x hf).neg.add hd).sub
    (A.H.differentiableAt.comp x (Q.differentiableAt.comp x hd))).differentiableWithinAt

/-- Derivative estimate of Supplement `lem:two-run-linearising`. The half-radius
condition only needs the first two restrictions defining `twoRunRadius`. -/
theorem norm_fderiv_twoRunShift_le (hρ : 0 < ρ) (hQ : ‖Q‖ ≤ qA) (hκr : 0 ≤ κr)
    (hr : ∀ y, ‖y‖ ≤ ρ → ‖r y‖ ≤ κr * ‖y‖ ^ 2)
    (hδ : 0 ≤ δ) (hdef : ∀ ν, ‖(Q₁.comp B.H - A.H) ν‖ ≤ δ * ‖ν‖)
    (hstrict : ∀ y, ‖y‖ ≤ B.r₀ → HasStrictFDerivAt B.C (B.C' y) y)
    (hdr : DifferentiableOn ℂ r (ball 0 ρ)) {x : Xᵦ}
    (hx : ‖x‖ ≤ min B.a₃ (ρ / (1 + B.B)) / 2) (z : Xᵦ) :
    ‖fderiv ℂ (twoRunShift A B Q₁ Q r) x z‖ ≤
      4 * twoRunShiftCoeff A B qA κr δ * ‖x‖ * ‖z‖ := by
  have hB := B.B_nonneg
  have hQA := (norm_nonneg Q).trans hQ
  have ha := B.a₃_pos
  have hf := differentiableOn_twoRunShift A B Q₁ Q r hstrict hdr
  refine (fderiv ℂ _ x).le_of_opNorm_le (hf.norm_fderiv_le_of_le_mul_norm_sq
    (by positivity) (twoRunShiftCoeff_nonneg A B hQA hκr hδ) ?_ hx) z
  intro y hy
  obtain ⟨hb, hρ'⟩ := lt_min_iff.mp (mem_ball_zero_iff.mp hy)
  exact norm_twoRunShift_le A B Q₁ Q r hQ hκr hr hδ hdef hb.le
    ((B.norm_T_le_mul hb.le).trans ((le_div_iff₀' (by positivity)).mp hρ'.le))

end CoreLean.Linearising
