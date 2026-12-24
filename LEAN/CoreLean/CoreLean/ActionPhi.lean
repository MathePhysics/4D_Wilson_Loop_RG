module

public import CoreLean.ActionIdentity
public import CoreLean.CubicGradient
public import CoreLean.ZoneSelf

@[expose] public section

/-! # The least action as a function of the data

BALABAN_CORE.tex (`7b1bc7ee4571`), `lem:action-coefficient`: "`Π^a(B₁, B₂) ≔ ∂²/∂s∂t A(U_j(e^{i(sB₁ + tB₂)}))|_{s=t=0}`"
(`eq:action-polarisation`), and its proof: "`g(B) ≔ A(U(B))`, so that `Π^a(B₁, B₂)` is the second derivative of `g` at
`0` in the directions `B₁`, `B₂`."

The configuration `U_j(e^{iB})` of the chart is `C(B) = E(B)^{u(B)}` with `E(B) = e^{ia₀𝓗(B)}` (`zoneE`), and the action
is invariant under the gauge transformations, so `A(U_j(e^{iB})) = A(E(B))`; we take `Φ(B) ≔ A(E(B))` (`actPhi`) and
`Π^a ≔ D²Φ(0)` (`actForm`). `E(B) = e^{ia₀𝓗(B)}·id` (`zoneE_eq_expMul`), `𝓗(0) = 0`, so `Φ(0) = 0` (`actPhi_zero`);
`Φ` is analytic at `0` (`actPhi_analyticAt`), and its derivative at `0` vanishes (`actPhi_hasFDerivAt`): the
derivative of `X ↦ A(e^{iaX}·id)` at `0` is `⟨·, J(id)⟩ = 0` (`lem:hessian`(i), the current of `id` vanishing). The
power series of an analytic function with `f(0) = 0`, `Df(0) = 0` gives `|f(y) − ½D²f(0)[y, y]| ⩽ C|y|³` near `0`
(`quad_taylor`), so `|Φ(B) − ½Π^a(B, B)| ⩽ C|B|³` (`actPhi_taylor`).
* `quad_taylor`, `current_oneC`, `zoneE_eq_expMul`, `actPhi`, `actForm`, `actPhi_zero`, `actPhi_analyticAt`,
  `actPhi_hasFDerivAt`, `actPhi_taylor`. -/

open Set Filter Topology Asymptotics
open scoped Matrix.Norms.L2Operator Nat

noncomputable section

namespace CoreLean

/-- **The quadratic Taylor bound** of an analytic function with `f(0) = 0` and `Df(0) = 0`. -/
theorem quad_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → ℂ} (hf : AnalyticAt ℂ f 0)
    (h0 : f 0 = 0) (h1 : fderiv ℂ f 0 = 0) :
    ∃ C : ℝ, ∀ᶠ y in 𝓝 (0 : E), ‖f y - 1 / 2 * iteratedFDeriv ℂ 2 f 0 ![y, y]‖ ≤ C * ‖y‖ ^ 3 := by
  obtain ⟨p, r, hp⟩ := hf
  have hO := hp.hasFPowerSeriesAt.isBigO_sub_partialSum_pow 3
  obtain ⟨C, hC⟩ := hO.bound
  refine ⟨C, ?_⟩
  filter_upwards [hC] with y hy
  rw [zero_add, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hy
  have hdiag : (![y, y] : Fin 2 → E) = fun _ => y := by funext i; fin_cases i <;> rfl
  have hp0 : p 0 (fun _ => y) = 0 := by rw [hp.coeff_zero, h0]
  have hp1 : p 1 (fun _ => y) = 0 := by
    have := hp.factorial_smul y 1
    rw [Nat.factorial_one, one_smul, iteratedFDeriv_one_apply, h1] at this
    simpa using this
  have hp2 : p 2 (fun _ => y) = 1 / 2 * iteratedFDeriv ℂ 2 f 0 ![y, y] := by
    have := hp.factorial_smul y 2
    rw [hdiag, ← this, Nat.factorial_two, nsmul_eq_mul]
    push_cast; ring
  have hps : p.partialSum 3 y = 1 / 2 * iteratedFDeriv ℂ 2 f 0 ![y, y] := by
    simp only [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hp0, hp1, hp2]; ring
  rw [← hps]
  exact hy

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open RelativeAverage

lemma current_oneC {n : ℕ} [NeZero n] (a : ℂ) (hG : G.LieInput) : current a hG (oneC (N := N) (n := n)) = 0 := by
  have hc : curv a hG (oneC (N := N) (n := n)) = 0 := by
    funext μ ν x; simp only [curv, plaq_oneC, imW_one, WalkFamilies.piProj_zero, smul_zero]; rfl
  unfold current; rw [hc]
  funext μ x
  simp [Ds2, Dbw, Ad]

/-- `⟨∂X, ∂X⟩ = O(|X|²)`. -/
lemma curvEnergy_le {n : ℕ} [NeZero n] (a : ℂ) (ha : a ≠ 0) (A : Form1 N n) :
    ‖curvEnergy a A‖ ≤ (Fintype.card (Site n) * 16 : ℝ) * (16 * ‖a‖ ^ 2 * ‖A‖ ^ 2) := by
  have hcomp : ∀ μ x, ‖A μ x‖ ≤ ‖A‖ := fun μ x => (norm_le_pi_norm (A μ) x).trans (norm_le_pi_norm A μ)
  have ha0 : 0 < ‖a‖ := norm_pos_iff.2 ha
  have hD : ∀ μ ν x, ‖D1 a oneC A μ ν x‖ ≤ 4 * ‖A‖ / ‖a‖ := fun μ ν x => by
    have hAd : ∀ X : Mat, Ad (1 : Matˣ) X = X := fun X => by simp [Ad]
    have hf : ∀ κ l y, ‖Dfw a oneC κ (A l) y‖ ≤ 2 * ‖A‖ / ‖a‖ := fun κ l y => by
      have h2 : ‖A l (y + unit n κ) - A l y‖ ≤ 2 * ‖A‖ :=
        (norm_sub_le _ _).trans (by linarith [hcomp l (y + unit n κ), hcomp l y])
      show ‖a⁻¹ • (Ad (oneC κ y) (A l (y + unit n κ)) - A l y)‖ ≤ _
      rw [show oneC κ y = (1 : Matˣ) from rfl, hAd, norm_smul, norm_inv, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right h2 ha0.le
    calc ‖D1 a oneC A μ ν x‖ ≤ ‖Dfw a oneC μ (A ν) x‖ + ‖Dfw a oneC ν (A μ) x‖ := norm_sub_le _ _
      _ ≤ 2 * ‖A‖ / ‖a‖ + 2 * ‖A‖ / ‖a‖ := add_le_add (hf _ _ _) (hf _ _ _)
      _ = 4 * ‖A‖ / ‖a‖ := by ring
  have hterm : ∀ μ ν x, ‖a ^ 4 * ntr (D1 a oneC A μ ν x ^ 2)‖ ≤ 16 * ‖a‖ ^ 2 * ‖A‖ ^ 2 := fun μ ν x => by
    rw [norm_mul, norm_pow]
    have h1 : ‖ntr (D1 a oneC A μ ν x ^ 2)‖ ≤ ‖D1 a oneC A μ ν x‖ ^ 2 :=
      (norm_ntr_le_opNorm _).trans (by rw [sq, sq]; exact norm_mul_le _ _)
    have h2 : ‖D1 a oneC A μ ν x‖ ^ 2 ≤ (4 * ‖A‖ / ‖a‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hD μ ν x) 2
    calc ‖a‖ ^ 4 * ‖ntr (D1 a oneC A μ ν x ^ 2)‖ ≤ ‖a‖ ^ 4 * (4 * ‖A‖ / ‖a‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
      _ = 16 * ‖a‖ ^ 2 * ‖A‖ ^ 2 := by field_simp; ring
  unfold curvEnergy
  calc _ ≤ ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
        ‖if μ < ν then a ^ 4 * ntr (D1 a oneC A μ ν x ^ 2) else 0‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun μ _ => norm_sum_le _ _))
    _ ≤ ∑ _x : Site n, ∑ _μ : Fin 4, ∑ _ν : Fin 4, 16 * ‖a‖ ^ 2 * ‖A‖ ^ 2 := by
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
        split_ifs
        · exact hterm μ ν x
        · rw [norm_zero]; positivity
    _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

/-- **The derivative of `X ↦ A(e^{iaX}·id)` at `0` vanishes**: the function is `O(|X|²)`. -/
lemma hasFDerivAt_action_one {n : ℕ} [NeZero n] (a : ℂ) (ha : a ≠ 0) :
    HasFDerivAt (fun A : Form1 N n => action (expMul a A oneC)) (0 : Form1 N n →L[ℂ] ℂ) 0 := by
  have h0 : expMul a (0 : Form1 N n) oneC = oneC := by funext μ x; simp [expMul, oneC]
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, h0, action_oneC, sub_zero, zero_apply]
  set K := (Fintype.card (Site n) * 16 : ℝ)
  have hO : (fun A : Form1 N n => action (expMul a A oneC)) =O[𝓝 0] fun A => ‖A‖ ^ 2 := by
    refine IsBigO.of_bound (K * (16 * ‖a‖ ^ 2) / 2 + K * ((4 * ‖a‖) ^ 3 * Real.exp (4 * ‖a‖))) ?_
    filter_upwards [Metric.ball_mem_nhds (0 : Form1 N n) one_pos] with A hA
    rw [Metric.mem_ball, dist_zero_right] at hA
    have h1 := action_one_expansion (n := n) a ha A
    have h2 := curvEnergy_le a ha A
    have hK : 0 ≤ K := by positivity
    have hA1 : ‖A‖ ≤ 1 := hA.le
    have hA0 := norm_nonneg A
    have h3 : (4 * ‖a‖ * ‖A‖) ^ 3 * Real.exp (4 * ‖a‖ * ‖A‖) ≤ (4 * ‖a‖) ^ 3 * Real.exp (4 * ‖a‖) * ‖A‖ ^ 2 := by
      have he : Real.exp (4 * ‖a‖ * ‖A‖) ≤ Real.exp (4 * ‖a‖) :=
        Real.exp_le_exp.2 (by nlinarith [norm_nonneg a])
      have hp : ‖A‖ ^ 3 ≤ ‖A‖ ^ 2 := by nlinarith
      calc (4 * ‖a‖ * ‖A‖) ^ 3 * Real.exp (4 * ‖a‖ * ‖A‖) = (4 * ‖a‖) ^ 3 * ‖A‖ ^ 3 * Real.exp (4 * ‖a‖ * ‖A‖) := by
            ring
        _ ≤ (4 * ‖a‖) ^ 3 * ‖A‖ ^ 2 * Real.exp (4 * ‖a‖) := by gcongr
        _ = _ := by ring
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖A‖ ^ 2)]
    calc ‖action (expMul a A oneC)‖ = ‖(action (expMul a A oneC) - 1 / 2 * curvEnergy a A) +
          1 / 2 * curvEnergy a A‖ := by rw [sub_add_cancel]
      _ ≤ ‖action (expMul a A oneC) - 1 / 2 * curvEnergy a A‖ + ‖1 / 2 * curvEnergy a A‖ := norm_add_le _ _
      _ ≤ K * ((4 * ‖a‖ * ‖A‖) ^ 3 * Real.exp (4 * ‖a‖ * ‖A‖)) + 1 / 2 * (K * (16 * ‖a‖ ^ 2 * ‖A‖ ^ 2)) := by
          refine add_le_add h1 ?_
          rw [norm_mul]; norm_num; linarith
      _ ≤ K * ((4 * ‖a‖) ^ 3 * Real.exp (4 * ‖a‖) * ‖A‖ ^ 2) + 1 / 2 * (K * (16 * ‖a‖ ^ 2 * ‖A‖ ^ 2)) := by
          gcongr
      _ = _ := by ring
  refine hO.trans_isLittleO ?_
  have := isLittleO_norm_pow_id (E' := Form1 N n) (n := 2) (by norm_num)
  exact this

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- `E(B) = e^{ia₀𝓗(B)}·id`. -/
lemma zoneE_eq_expMul (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → Mat) :
    zoneE c B = expMul (aC (zoneT S Q univ j hj)) (zoneH c B) oneC := by
  unfold zoneE
  rw [zoneOne_value S Q univ hj]
  funext μ x
  simp only [AverageHolo.moveC, expMul]
  exact congrArg (fun X : Mat => expU X * oneC μ x) (smul_smul Complex.I (aC (zoneT S Q univ j hj)) (zoneH c B μ x))

/-- `Φ(B) = A(e^{ia₀𝓗(B)})`. -/
def actPhi (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) : ℂ :=
  action (zoneE c (fun b => (B b : Mat)))

/-- **`Π^a = D²Φ(0)`** (`eq:action-polarisation`). -/
def actForm (c : ZoneChart S Q univ j hj) (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) : ℂ :=
  iteratedFDeriv ℂ 2 (actPhi S Q hj c) 0 ![B₁, B₂]

/-- The coercion of the data to matrices, a continuous linear map. -/
def coeL : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) →L[ℂ] (LBond (zoneT S Q univ j hj) → Mat) :=
  ContinuousLinearMap.pi fun b => (G.lieCSubmodule hG).subtypeL.comp (ContinuousLinearMap.proj b)

lemma actPhi_eq (c : ZoneChart S Q univ j hj) :
    actPhi S Q hj c = (fun A => action (expMul (aC (zoneT S Q univ j hj)) A oneC)) ∘ zoneH c ∘
      coeL S Q hj := by
  funext B
  simp only [actPhi, Function.comp, zoneE_eq_expMul]
  rfl

lemma zoneH_zero (c : ZoneChart S Q univ j hj) : zoneH c 0 = 0 := c.move.1

lemma actPhi_zero [NeZero (SequenceAverages.N0 (zoneT S Q univ j hj))] (c : ZoneChart S Q univ j hj) :
    actPhi S Q hj c 0 = 0 := by
  rw [actPhi_eq]
  simp only [Function.comp, map_zero, zoneH_zero]
  have : expMul (aC (zoneT S Q univ j hj)) (0 : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))) oneC = oneC := by
    funext μ x; simp [expMul, oneC]
  rw [this, action_oneC]

lemma actPhi_analyticAt [NeZero (SequenceAverages.N0 (zoneT S Q univ j hj))] (c : ZoneChart S Q univ j hj)
    (hr : 0 < Q.P.C_d * cubeEps S Q) : AnalyticAt ℂ (actPhi S Q hj c) 0 := by
  rw [actPhi_eq]
  refine (analyticAt_action_expMul _ oneC _).comp ?_
  refine AnalyticAt.comp ?_ ((coeL S Q hj).analyticAt 0)
  rw [map_zero]
  exact zoneH_analyticAt (c := c) (B := 0) (by rw [norm_zero]; exact hr) (fun _ => (G.lieCSubmodule hG).zero_mem)

/-- **`DΦ(0) = 0`.** -/
lemma actPhi_hasFDerivAt [NeZero (SequenceAverages.N0 (zoneT S Q univ j hj))] (c : ZoneChart S Q univ j hj)
    (hr : 0 < Q.P.C_d * cubeEps S Q) :
    HasFDerivAt (actPhi S Q hj c) (0 : (LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) →L[ℂ] ℂ) 0 := by
  have hg := hasFDerivAt_action_one (N := N) (n := SequenceAverages.N0 (zoneT S Q univ j hj))
    (aC (zoneT S Q univ j hj)) (aC_ne (zoneT S Q univ j hj))
  have hH : HasFDerivAt (zoneH c ∘ coeL S Q hj) (fderiv ℂ (zoneH c) 0 ∘L coeL S Q hj) 0 := by
    have := (zoneH_analyticAt (c := c) (B := 0) (by rw [norm_zero]; exact hr)
      (fun _ => (G.lieCSubmodule hG).zero_mem)).differentiableAt.hasFDerivAt
    rw [← map_zero (coeL S Q hj)] at this
    exact this.comp 0 (coeL S Q hj).hasFDerivAt
  have hH0 : (zoneH c ∘ coeL S Q hj) 0 = 0 := by simp [zoneH_zero]
  rw [← hH0] at hg
  have h := hg.comp 0 hH
  rw [ContinuousLinearMap.zero_comp] at h
  rw [actPhi_eq]
  exact h

/-- **`|Φ(B) − ½Π^a(B, B)| ⩽ C|B|³`** near `0`. -/
theorem actPhi_taylor [NeZero (SequenceAverages.N0 (zoneT S Q univ j hj))] (c : ZoneChart S Q univ j hj)
    (hr : 0 < Q.P.C_d * cubeEps S Q) :
    ∃ C : ℝ, ∀ᶠ B in 𝓝 (0 : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG),
      ‖actPhi S Q hj c B - 1 / 2 * actForm S Q hj c B B‖ ≤ C * ‖B‖ ^ 3 :=
  quad_taylor (actPhi_analyticAt S Q hj c hr) (actPhi_zero S Q hj c) (actPhi_hasFDerivAt S Q hj c hr).fderiv

end RetainedSmallField
end CoreLean

end
