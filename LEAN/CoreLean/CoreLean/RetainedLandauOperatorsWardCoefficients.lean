import CoreLean.RetainedLandauOperatorsWardChart
import CoreLean.WardIdentities

/-! Identify the Ward coefficients of the relative action with the current
and the physical Hessian. -/

namespace CoreLean.WalkLocal

open Filter Asymptotics
open PairConcrete ConcretePairing SequenceOperators
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

variable {N n : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "BondIndex" => Fin 4 × Site n
local notation "Chart" => BondIndex → Mat
local notation "GLN" => Matˣ

/-- An ordinary form as the exponent at the bonds of the relative chart. -/
def retainedLandauChartForm (a : ℂ) (A : Form1 N n) : Chart :=
  fun b => a • A b.1 b.2

private lemma chartForm_smul (a s : ℂ) (A : Form1 N n) :
    s • retainedLandauChartForm a A = retainedLandauChartForm a (s • A) := by
  funext b
  exact smul_comm s a _

private lemma chartForm_add (a : ℂ) (A B : Form1 N n) :
    retainedLandauChartForm a (A + B) = retainedLandauChartForm a A + retainedLandauChartForm a B := by
  funext b
  exact smul_add a _ _

private lemma chartAction_exp (a : ℂ) (V : Config N n) (A : Form1 N n) :
    (retainedLandauChartAction V ∘ Ward.expI) (retainedLandauChartForm a A) = action (expMul a A V) := by
  let P (b : BondIndex) : GLN := expU ((Complex.I * a) • A b.1 b.2)
  have hp : Ward.expI (retainedLandauChartForm a A) = fun b => (P b : Mat) := by
    funext b
    simp only [Ward.expI, retainedLandauChartForm, P, expU_val, smul_smul]
  change retainedLandauChartAction V (Ward.expI (retainedLandauChartForm a A)) = _
  rw [hp, retainedLandauChartAction_units]
  rfl

private theorem chart_exp_analyticAt (B : Chart) :
    AnalyticAt ℂ (Ward.expI (Bd := BondIndex) (𝔸 := Mat)) B := by
  refine analyticAt_pi_iff.2 fun b => ?_
  have hlin : AnalyticAt ℂ (fun U : Chart => Complex.I • U b) B :=
    ((Complex.I • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : BondIndex => Mat) b).analyticAt B)
  exact (NormedSpace.exp_analytic (𝕂 := ℂ) _).comp hlin

private theorem chartAction_holoNearZero (V : Config N n) :
    ∃ r : ℝ, 0 < r ∧
      AnalyticOnNhd ℂ (retainedLandauChartAction V ∘ Ward.expI) (Metric.ball (0 : Chart) r) := by
  obtain ⟨r, hr, h⟩ := Metric.continuousAt_iff.mp
    (Ward.continuous_expI (Bd := BondIndex) (𝔸 := Mat)).continuousAt 1 zero_lt_one
  refine ⟨r, hr, fun B hB => ?_⟩
  have hP : Ward.expI B ∈ Metric.ball (1 : Chart) 1 := by
    have := h (Metric.mem_ball.mp hB)
    rwa [Ward.expI_zero] at this
  exact (retainedLandauChartAction_analytic V _ hP).comp (chart_exp_analyticAt B)

private theorem first_coefficient_of_ray {F : Chart → ℂ} (B : Chart)
    (hF : DifferentiableAt ℂ F (0 : Chart)) (c : ℂ)
    (hc : HasDerivAt (fun s : ℂ => F (s • B)) c 0) : fderiv ℂ F 0 B = c := by
  have hl : HasDerivAt (fun s : ℂ => s • B) B 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).smul_const B
  exact (hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (zero_smul ℂ B).symm).unique hc

attribute [local irreducible] retainedLandauChartAction Ward.expI action

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
-- Match the chart derivative with the derivative of the physical action.
/-- The first differential of the chart action is the physical current. -/
theorem retainedLandauChart_first (a : ℂ) (hG : G.LieInput) (ha : a ≠ 0)
    (V : Config N n) (hV : ∀ i x, V i x ∈ G.complexified)
    (A : Form1 N n) (hA : ∀ i x, A i x ∈ G.lieC) :
    fderiv ℂ (retainedLandauChartAction V ∘ Ward.expI) 0 (retainedLandauChartForm a A) =
      pair1 a A (current a hG V) := by
  let F := retainedLandauChartAction V ∘ Ward.expI
  let B := retainedLandauChartForm a A
  obtain ⟨r, hr, hF⟩ := chartAction_holoNearZero V
  have hd : HasDerivAt (fun s : ℂ => F (s • B)) (pair1 a A (current a hG V)) 0 := by
    refine (hasDerivAt_action_expMul a hG ha hV hA).congr_of_eventuallyEq ?_
    exact Eventually.of_forall fun s => by
      change F (s • retainedLandauChartForm a A) = action (expMul a (s • A) V)
      rw [chartForm_smul]
      exact chartAction_exp a V (s • A)
  exact first_coefficient_of_ray B (hF 0 (Metric.mem_ball_self hr)).differentiableAt _ hd

private theorem second_coefficient_of_ray {F : Chart → ℂ} (B : Chart)
    {r : ℝ} (hr : 0 < r) (hF : AnalyticOnNhd ℂ F (Metric.ball 0 r))
    (c₀ c₁ c₂ : ℂ) (C : ℝ)
    (h₀ : F 0 = c₀) (h₁ : HasDerivAt (fun s : ℂ => F (s • B)) c₁ 0)
    (hBound : ∀ s : ℂ, ‖s‖ ≤ 1 → ‖F (s • B) - c₀ - s * c₁ - s ^ 2 / 2 * c₂‖ ≤ C * ‖s‖ ^ 3) :
    iteratedFDeriv ℂ 2 F 0 ![B,B] = c₂ := by
  let g (s : ℂ) := F (s • B)
  have hf₀ : AnalyticAt ℂ F (0 : Chart) := hF 0 (Metric.mem_ball_self hr)
  have hlin : AnalyticAt ℂ (fun s : ℂ => s • B) 0 := analyticAt_id.smul analyticAt_const
  have hg : AnalyticAt ℂ g 0 := hf₀.comp_of_eq hlin (zero_smul ℂ B)
  have hg0 : g 0 = c₀ := by simp only [g, zero_smul, h₀]
  have hg1 : iteratedDeriv 1 g 0 = c₁ := by
    simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using h₁.deriv
  have hRayDeriv : deriv g =ᶠ[𝓝 (0 : ℂ)] fun s => fderiv ℂ F (s • B) B := by
    filter_upwards [Ward.ray_mem hr B] with s hs
    have hl : HasDerivAt (fun t : ℂ => t • B) B s := by
      simpa using (hasDerivAt_id s).smul_const B
    exact (((hF (s • B) hs).differentiableAt.hasFDerivAt).comp_hasDerivAt s hl).deriv
  have hg2 : iteratedDeriv 2 g 0 = iteratedFDeriv ℂ 2 F 0 ![B,B] := by
    have h := Ward.iteratedDeriv_ray hr hF B B 1
    have hh : Ward.rayVec B B 1 = ![B,B] := by funext i; fin_cases i <;> rfl
    rw [hh, iteratedDeriv_one] at h
    calc
      iteratedDeriv 2 g 0 = deriv (deriv g) 0 := by
        change iteratedDeriv (1 + 1) g 0 = _
        rw [iteratedDeriv_succ, iteratedDeriv_one]
      _ = _ := hRayDeriv.deriv.self_of_nhds.trans h
  obtain ⟨H, hH, hTaylor⟩ := Ward.taylor_four hg
  let d₂ := iteratedDeriv 2 g 0
  let d₃ := iteratedDeriv 3 g 0
  let P (s : ℂ) := d₂ / 2 - c₂ / 2 + s * (d₃ / 6) + s ^ 2 * H s
  have hP : ContinuousAt P 0 :=
    ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).add ((continuousAt_id.pow 2).mul hH))
  have hNorm : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s ^ 2 * P s‖ ≤ C * ‖s‖ ^ 3 := by
    have hB : Metric.ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds _ zero_lt_one)
    filter_upwards [hTaylor.filter_mono nhdsWithin_le_nhds, hB] with s hs ht
    have hEq : s ^ 2 * P s = g s - c₀ - s * c₁ - s ^ 2 / 2 * c₂ := by
      rw [hs, hg1, iteratedDeriv_zero, hg0]
      simp only [P, d₂, d₃]
      ring
    rw [hEq]
    have ht' : ‖s‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using ht
    exact hBound s ht'.le
  have he : P 0 = 0 := Ward.eq_zero_of_pow_bound hP hNorm
  have he' : d₂ = c₂ := by
    simp only [P, zero_mul, add_zero] at he
    linear_combination 2 * he
  exact hg2.symm.trans he'

set_option maxRecDepth 4096 in
/-- The diagonal second differential of the chart action is the
quadratic form of the physical Hessian. -/
theorem retainedLandauChart_second_diag (a : ℂ) (hG : G.LieInput) (ha : a ≠ 0)
    (V : Config N n) (hV : ∀ i x, V i x ∈ G.complexified)
    (A : Form1 N n) (hA : ∀ i x, A i x ∈ G.lieC) :
    iteratedFDeriv ℂ 2 (retainedLandauChartAction V ∘ Ward.expI) 0
      ![retainedLandauChartForm a A, retainedLandauChartForm a A] =
      pair1 a A (hessOp a hG V A) := by
  let F := retainedLandauChartAction V ∘ Ward.expI
  let B := retainedLandauChartForm a A
  have he (s : ℂ) : F (s • B) = action (expMul a (s • A) V) := by
    change F (s • retainedLandauChartForm a A) = _
    rw [chartForm_smul]
    exact chartAction_exp a V (s • A)
  have h₀ : F 0 = action V := by
    have h := he 0
    rw [zero_smul, zero_smul] at h
    have hV₀ : expMul a (0 : Form1 N n) V = V := by
      funext i x
      simp [expMul]
    rwa [hV₀] at h
  have h₁ := (hasDerivAt_action_expMul a hG ha hV hA).congr_of_eventuallyEq (Eventually.of_forall he)
  obtain ⟨r, hr, hF⟩ := chartAction_holoNearZero V
  obtain ⟨C, hC⟩ := action_expansion_hessOp a hG ha hV hA
  have hFC : AnalyticOnNhd ℂ F (Metric.ball (0 : Chart) r) := hF
  exact second_coefficient_of_ray B hr hFC _ _ _ C h₀ h₁ (fun s hs => by rw [he]; exact hC s hs)

set_option maxRecDepth 4096 in
/-- The second differential of the chart action is the physical
bilinear Hessian on complexified Lie-valued fields. -/
theorem retainedLandauChart_second (a : ℂ) (hG : G.LieInput) (ha : a ≠ 0)
    (V : Config N n) (hV : ∀ i x, V i x ∈ G.complexified)
    (A B : Form1 N n) (hA : ∀ i x, A i x ∈ G.lieC) (hB : ∀ i x, B i x ∈ G.lieC) :
    iteratedFDeriv ℂ 2 (retainedLandauChartAction V ∘ Ward.expI) 0
      ![retainedLandauChartForm a A, retainedLandauChartForm a B] =
      pair1 a A (hessLin a hG ha V B) := by
  let F := retainedLandauChartAction V ∘ Ward.expI
  let X := retainedLandauChartForm a A
  let Y := retainedLandauChartForm a B
  let H := iteratedFDeriv ℂ 2 F 0
  let Δ := hessLin a hG ha V
  have hAA : H ![X,X] = pair1 a A (Δ A) := retainedLandauChart_second_diag a hG ha V hV A hA
  have hBB : H ![Y,Y] = pair1 a B (Δ B) := retainedLandauChart_second_diag a hG ha V hV B hB
  have hAB : H ![X+Y,X+Y] = pair1 a (A+B) (Δ (A+B)) := by
    have h := retainedLandauChart_second_diag a hG ha V hV (A+B)
      (fun i x => (GaugeGroup.lieCSubmodule hG).add_mem (hA i x) (hB i x))
    rw [chartForm_add] at h
    exact h
  obtain ⟨r, hr, hF⟩ := chartAction_holoNearZero V
  have hSym : H ![X,Y] = H ![Y,X] := by
    have h := (hF 0 (Metric.mem_ball_self hr)).contDiffAt.iteratedFDeriv_comp_perm ![Y,X] (Equiv.swap 0 1)
    have he : (![Y,X] ∘ Equiv.swap (0 : Fin 2) 1) = ![X,Y] := by
      funext i; fin_cases i <;> rfl
    rwa [he] at h
  have hΔSym : pair1 a A (Δ B) = pair1 a B (Δ A) := by
    change pair1 a A (hessOp a hG V B) = pair1 a B (hessOp a hG V A)
    rw [pair1_hessOp_eq a hG ha V B hA, pair1_hessOp_eq a hG ha V A hB,
      pair2_comm a (D1 a V A), hessBil_comm a B A]
  rw [Ward.ml2_add0, Ward.ml2_add1, Ward.ml2_add1, hAA, hBB, ← hSym,
    map_add, pair1_add_left, pair1_add_right, pair1_add_right, ← hΔSym] at hAB
  change H ![X,Y] = pair1 a A (Δ B)
  linear_combination hAB / 2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
-- Compare the chart endpoint generators with the physical defects.
/-- The first two physical Ward identities at the actual current.
The mixed identity relates the physical Hessian on a gauge direction
to the polarised gauge defect. -/
theorem retainedLandauPhysicalWard (a : ℂ) (hG : G.LieInput) (ha : a ≠ 0)
    (V : Config N n) (hV : ∀ i x, V i x ∈ G.complexified)
    (u : Form0 N n) (hu : ∀ x, u x ∈ G.lieC)
    (A : Form1 N n) (hA : ∀ i x, A i x ∈ G.lieC) :
    pair1 a (D0L a V u) (current a hG V) = 0 ∧
    pair1 a A (hessLin a hG ha V (D0L a V u)) =
      (2 : ℂ)⁻¹ * pair1 a (defect1 V u A) (current a hG V) := by
  let F := retainedLandauChartAction V ∘ Ward.expI
  let B := retainedLandauChartForm a A
  let X := retainedLandauChartForm a (D0L a V u)
  let E := defect1 V u A
  let Y := retainedLandauChartForm a ((2 : ℂ)⁻¹ • E)
  have hD (i : Fin 4) (x : Site n) : D0L a V u i x ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).smul_mem _
      ((GaugeGroup.lieCSubmodule hG).sub_mem
        (GaugeGroup.Ad_mem_lieC hG (hV i x) (hu _)) (hu x))
  have hY (i : Fin 4) (x : Site n) : ((2 : ℂ)⁻¹ • E) i x ∈ G.lieC := by
    change (2 : ℂ)⁻¹ • (Complex.I • brk (u x) (A i x) -
      Complex.I • brk (A i x) (Ad (V i x) (u (x + unit n i)))) ∈ G.lieC
    exact (GaugeGroup.lieCSubmodule hG).smul_mem _
      ((GaugeGroup.lieCSubmodule hG).sub_mem
        ((GaugeGroup.lieCSubmodule hG).smul_mem _
          (GaugeGroup.commutator_mem_lieC hG (hu x) (hA i x)))
        ((GaugeGroup.lieCSubmodule hG).smul_mem _
          (GaugeGroup.commutator_mem_lieC hG (hA i x)
            (GaugeGroup.Ad_mem_lieC hG (hV i x) (hu _)))))
  have h₀ : (fun b : BondIndex => u b.2 - Ad (V b.1 b.2) (u (b.2 + unit n b.1))) = -X := by
    funext b
    change _ = -(a • (a⁻¹ • (Ad (V b.1 b.2) (u (b.2 + unit n b.1)) - u b.2)))
    rw [smul_smul, mul_inv_cancel₀ ha, one_smul, neg_sub]
  have h₁ : (fun b : BondIndex => (2 : ℂ)⁻¹ •
      Ward.adX B b (u b.2 + Ad (V b.1 b.2) (u (b.2 + unit n b.1)))) = Y := by
    funext b
    simp only [Ward.adX, B, retainedLandauChartForm, ContinuousLinearMap.neg_apply,
      BakerCampbellHausdorff.ad_apply, Y, E, Pi.smul_apply, Ad_smul]
    change (2 : ℂ)⁻¹ • -(brk (Complex.I • a • A b.1 b.2)
      (u b.2 + Ad (V b.1 b.2) (u (b.2 + unit n b.1)))) =
      a • ((2 : ℂ)⁻¹ • (Complex.I • brk (u b.2) (A b.1 b.2) -
        Complex.I • brk (A b.1 b.2) (Ad (V b.1 b.2) (u (b.2 + unit n b.1)))))
    rw [brk_smul_left, brk_smul_left, brk_add_right, ← smul_neg, ← smul_neg, neg_add]
    have e : -brk (A b.1 b.2) (u b.2) = brk (u b.2) (A b.1 b.2) := by
      unfold brk
      abel
    rw [e]
    module
  obtain ⟨e₀, e₁⟩ := retainedLandauChart_ward V u B
  change fderiv ℂ F 0 (fun b => u b.2 - Ad (V b.1 b.2) (u (b.2 + unit n b.1))) = 0 at e₀
  rw [h₀, map_neg, neg_eq_zero, retainedLandauChart_first a hG ha V hV _ hD] at e₀
  refine ⟨e₀, ?_⟩
  change iteratedFDeriv ℂ 2 F 0
      ![B,fun b => u b.2 - Ad (V b.1 b.2) (u (b.2 + unit n b.1))] +
    fderiv ℂ F 0 (fun b => (2 : ℂ)⁻¹ • Ward.adX B b (u b.2 + Ad (V b.1 b.2) (u (b.2 + unit n b.1)))) = 0 at e₁
  rw [h₀, h₁, show -X = (-1 : ℂ) • X by rw [neg_one_smul], Ward.ml2_smul1,
    retainedLandauChart_second a hG ha V hV A (D0L a V u) hA hD,
    retainedLandauChart_first a hG ha V hV _ hY, pair1_smul_left, neg_one_mul] at e₁
  exact sub_eq_zero.mp (by linear_combination -e₁)

end

end CoreLean.WalkLocal
