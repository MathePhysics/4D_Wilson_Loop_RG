module

public import CoreLean.PotentialOrders
public import CoreLean.CubicCauchy

@[expose] public section

/-! Local norm orders and the first two Fréchet derivatives at the centre. -/

namespace CoreLean.PotentialOrders

open Filter Topology Metric Asymptotics
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {f : E → F}

theorem Order.value_zero {n : ℕ} (hf : Order f (n + 1)) : f 0 = 0 := by
  obtain ⟨C,r,_,hr,h⟩ := hf
  exact norm_le_zero_iff.1 (by simpa using h 0 (by simpa using hr))

theorem Order.hasFDerivAt_zero (hf : Order f 2) : HasFDerivAt f (0 : E →L[ℂ] F) 0 := by
  have h₀ := hf.value_zero (n := 1)
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add,h₀,sub_zero,ContinuousLinearMap.zero_apply]
  rw [isLittleO_iff]
  obtain ⟨C,r,hC,hr,h⟩ := hf
  intro ε hε
  have hR : 0 < min r (ε / (C + 1)) := lt_min hr (div_pos hε (by positivity))
  filter_upwards [ball_mem_nhds (0 : E) hR] with x hx
  have hu := mem_ball_zero_iff.1 hx
  have hxl : ‖x‖ ≤ ε / (C + 1) := (hu.trans_le (min_le_right _ _)).le
  have hB := (le_div_iff₀ (show 0 < C + 1 by positivity)).1 hxl
  have hCx : C * ‖x‖ ≤ ε := by nlinarith only [hB,norm_nonneg x]
  calc
    ‖f x‖ ≤ C * ‖x‖ ^ 2 := h x (hu.trans_le (min_le_left _ _))
    _ = (C * ‖x‖) * ‖x‖ := by rw [pow_two,mul_assoc]
    _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hCx (norm_nonneg x)

theorem Order.fderiv_zero (hf : Order f 2) : fderiv ℂ f 0 = 0 := hf.hasFDerivAt_zero.fderiv

/-- Differentiating a holomorphic cubic order gives a quadratic order,
including the centre omitted by the punctured-ball estimate. -/
theorem Order.fderiv_two [CompleteSpace F] (hf : Order f 3) (ha : AnalyticAt ℂ f 0) :
    Order (fderiv ℂ f) 2 := by
  have hF₀ : fderiv ℂ f 0 = 0 := hf.of_succ.fderiv_zero
  obtain ⟨C,r,hC,hr,hf'⟩ := hf
  obtain ⟨ρ,hρ,han⟩ := ha.exists_ball_analyticOnNhd
  let R := min r ρ
  have hR : 0 < R := lt_min hr hρ
  have hr' : R ≤ r := min_le_left _ _
  have hρ' : R ≤ ρ := min_le_right _ _
  have hd : DifferentiableOn ℂ f (ball 0 R) := han.differentiableOn.mono (ball_subset_ball hρ')
  have hSize (x : E) (hx : ‖x‖ < R) : ‖f x‖ ≤ C * ‖x‖ ^ 3 := hf' x (hx.trans_le hr')
  refine ⟨8 * C,R / 2,by positivity,by positivity,?_⟩
  intro x hx
  by_cases h₀ : x = 0
  · rw [h₀,hF₀]
    simp
  · exact deriv_order hC hR hd hSize h₀ (by linarith only [hx])

/-- The quadratic derivative bound integrates to cubic growth on the
same small ball. -/
theorem order_three_of_derivative {C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r) (h₀ : f 0 = 0)
    (ha : AnalyticOnNhd ℂ f (ball 0 r)) (hB : ∀ x : E, ‖x‖ < r → ‖fderiv ℂ f x‖ ≤ C * ‖x‖ ^ 2) :
    Order f 3 := by
  refine ⟨C,r,hC,hr,?_⟩
  intro x hx
  have hd := (convex_closedBall (0 : E) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℂ) (f := f) (C := C * ‖x‖^2)
    (fun y hy => (ha y (mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hy).trans_lt hx))).differentiableAt)
    (fun y hy => (hB y ((mem_closedBall_zero_iff.1 hy).trans_lt hx)).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (mem_closedBall_zero_iff.1 hy) 2) hC))
    (mem_closedBall_self (norm_nonneg x)) (mem_closedBall_zero_iff.2 le_rfl)
  rw [h₀,sub_zero,sub_zero] at hd
  exact hd.trans_eq (by ring)

/-- A holomorphic function whose first three Taylor terms vanish has a
cubic norm bound, using the analytic-series remainder. -/
theorem order_three_of_jets [CompleteSpace F] (ha : AnalyticAt ℂ f 0) (h₀ : f 0 = 0)
    (h₁ : fderiv ℂ f 0 = 0) (h₂ : fderiv ℂ (fderiv ℂ f) 0 = 0) : Order f 3 := by
  obtain ⟨p,r,hp⟩ := ha
  have hTail := hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 3
  have hP (x : E) : p.partialSum 3 x = 0 := by
    have e₀ := hp.factorial_smul x 0
    have e₁ := hp.factorial_smul x 1
    have e₂ := hp.factorial_smul x 2
    have z₀ : p 0 (fun _ => x) = 0 := by simpa [h₀] using e₀
    have z₁ : p 1 (fun _ => x) = 0 := by simpa [h₁] using e₁
    have z₂ : p 2 (fun _ => x) = 0 := by
      have en : (2 : ℕ) • p 2 (fun _ => x) = 0 := by simpa [iteratedFDeriv_two_apply,h₂] using e₂
      have e : (2 : ℂ) • p 2 (fun _ => x) = 0 := by rw [two_smul]; simpa only [two_nsmul] using en
      exact (smul_eq_zero.mp e).resolve_left (by norm_num)
    simp only [FormalMultilinearSeries.partialSum,Finset.sum_range_succ,Finset.sum_range_zero,z₀,z₁,z₂,add_zero]
  simp only [zero_add,hP,sub_zero] at hTail
  obtain ⟨C,hC₀,hC⟩ := hTail.exists_nonneg
  obtain ⟨r',hr',hB⟩ := Metric.mem_nhds_iff.1 hC.bound
  refine ⟨C,r',hC₀,hr',?_⟩
  intro x hx
  have h := hB (mem_ball_zero_iff.2 hx)
  change ‖f x‖ ≤ C * ‖‖x‖^3‖ at h
  rwa [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg x) _)] at h

/-- The physical action remainder has cubic order on its complex Lie space. -/
theorem order_V0_lie {N n : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)
    (ha : a ≠ 0) (U : Config N n) (hU : ∀ i x, U i x ∈ G.complexified) :
    Order (fun A : lieForms hG => V0 a hG U A.val) 3 := by
  let f (A : lieForms hG) := V0 a hG U A.val
  have han (A : lieForms hG) : AnalyticAt ℂ f A :=
    (analyticAt_V0 a hG ha U A.val).comp ((lieForms hG).subtypeL.analyticAt A)
  have hCube (A : lieForms hG) (_ : A ∈ (⊤ : Submodule ℂ (lieForms hG))) :
      ∃ C : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖f (z • A)‖ ≤ C * ‖z‖ ^ 3 :=
    V0_cube a hG ha hU A.property
  refine order_three_of_jets (han 0) ?_ ?_ ?_
  · have hU₀ : expMul a (0 : Form1 N n) U = U := by
      funext i x
      simp [expMul]
    simp [V0,hU₀,pair1,pair0,ntr]
  · ext A
    exact (second_order_zero han ⊤ hCube (Submodule.mem_top (x := A)) (Submodule.mem_top (x := A))).1
  · ext A B
    exact (second_order_zero han ⊤ hCube (Submodule.mem_top (x := A)) (Submodule.mem_top (x := B))).2

end

end CoreLean.PotentialOrders
