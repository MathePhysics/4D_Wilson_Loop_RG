module

public import CoreLean.ActionLowerBound
public import CoreLean.ActionCoefficients

@[expose] public section

/-! # The polarisation of the action through the field of the chart

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`, `eq:action-polarisation-field`:
"`Π^a(B₁, B₂) = ⟨∂K(B₁), ∂K(B₂)⟩`", with `K(δB)` the derivative of `𝓗(𝔟_B)` at `B = 0`.

`Φ(B) = A(e^{ia₀𝓗(B)})` holds exactly (`actPhi_eq`), with `𝓗(0) = 0`, so that, as for `Y`, `Π^a(B, B) = ⟨∂KB, ∂KB⟩`
with `K = D𝓗(0)` (`zoneH_energy`). The pairing `⟨∂X, ∂X'⟩` (`curvForm`) is bilinear and symmetric with
`⟨∂X, ∂X⟩ = curvEnergy X`, and `Π^a` is bilinear and symmetric by its expansion in coefficients
(`action_coefficients`); both are determined by their values on the diagonal (`curvForm_polar`, `polar_of_expansion`),
hence `Π^a(B₁, B₂) = ⟨∂KB₁, ∂KB₂⟩` (`actForm_eq_curvForm`).
* `curvForm`, `curvForm_self`, `D1_oneC_add`, `curvForm_polar`, `polar_of_expansion`, `zoneH_energy`,
  `actForm_eq_curvForm`. -/

open Set Filter Topology Metric Asymptotics
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths RetainedVariational WalkLocal ActionAxial

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

section Curv

variable {n : ℕ} [NeZero n] (a : ℂ)

/-- The pairing `⟨∂X, ∂X'⟩ = Σ_{x, μ<ν}a⁴ tr (∂X)_{μν}(x)(∂X')_{μν}(x)`. -/
def curvForm (A A' : Form1 N n) : ℂ :=
  ∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν then a ^ 4 * ntr (D1 a oneC A μ ν x * D1 a oneC A' μ ν x) else 0

omit [NeZero N] in
lemma curvForm_self (A : Form1 N n) : curvForm a A A = curvEnergy a A := by
  unfold curvForm curvEnergy
  simp only [sq]

omit [NeZero N] [NeZero n] in
lemma D1_oneC_add (A A' : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    D1 a oneC (A + A') μ ν x = D1 a oneC A μ ν x + D1 a oneC A' μ ν x := by
  rw [D1_oneC, D1_oneC, D1_oneC]
  simp only [Pi.add_apply, smul_sub, smul_add]
  abel

omit [NeZero N] in
/-- **`⟨∂(u + v), ∂(u + v)⟩ − ⟨∂(u − v), ∂(u − v)⟩ = 4⟨∂u, ∂v⟩`.** -/
lemma curvForm_polar (u v : Form1 N n) :
    curvEnergy a (u + v) - curvEnergy a (u - v) = 4 * curvForm a u v := by
  rw [← curvForm_self, ← curvForm_self]
  unfold curvForm
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · rw [D1_oneC_add, D1_oneC_sub]
    have e : (D1 a oneC u μ ν x + D1 a oneC v μ ν x) * (D1 a oneC u μ ν x + D1 a oneC v μ ν x) -
        (D1 a oneC u μ ν x - D1 a oneC v μ ν x) * (D1 a oneC u μ ν x - D1 a oneC v μ ν x) =
        (2 : ℂ) • (D1 a oneC u μ ν x * D1 a oneC v μ ν x) + (2 : ℂ) • (D1 a oneC v μ ν x * D1 a oneC u μ ν x) := by
      rw [two_smul, two_smul]; noncomm_ring
    have hc : ntr (D1 a oneC v μ ν x * D1 a oneC u μ ν x) = ntr (D1 a oneC u μ ν x * D1 a oneC v μ ν x) := by
      unfold ntr; rw [Matrix.trace_mul_comm]
    rw [← mul_sub, ← ntrL_apply, ← ntrL_apply, ← map_sub, e, map_add, map_smul, map_smul, ntrL_apply, ntrL_apply, hc]
    ring
  · ring

end Curv

omit [NeZero N] in
/-- **A form with a symmetric expansion in coefficients is determined by its diagonal**:
`Π(u + v, u + v) − Π(u − v, u − v) = 4Π(u, v)`. -/
lemma polar_of_expansion {ι : Type*} [Fintype ι] {V : Submodule ℂ Mat} (Pol : (ι → V) → (ι → V) → ℂ)
    (P : ι → ι → ℂ) (hexp : ∀ B₁ B₂, Pol B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hsym : ∀ b b', P b b' = P b' b) (u v : ι → V) :
    Pol (u + v) (u + v) - Pol (u - v) (u - v) = 4 * Pol u v := by
  have hswap : ∑ b, ∑ b', P b b' * Matrix.trace ((v b : Mat) * (u b' : Mat)) =
      ∑ b, ∑ b', P b b' * Matrix.trace ((u b : Mat) * (v b' : Mat)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rw [hsym, Matrix.trace_mul_comm]
  have hdiag : ∀ b b', Matrix.trace ((((u + v) b : V) : Mat) * (((u + v) b' : V) : Mat)) -
      Matrix.trace ((((u - v) b : V) : Mat) * (((u - v) b' : V) : Mat)) =
      2 * Matrix.trace ((u b : Mat) * (v b' : Mat)) + 2 * Matrix.trace ((v b : Mat) * (u b' : Mat)) := fun b b' => by
    simp only [Pi.add_apply, Pi.sub_apply, Submodule.coe_add, Submodule.coe_sub]
    rw [← Matrix.trace_sub, add_mul, mul_add, mul_add, sub_mul, mul_sub, mul_sub]
    simp only [Matrix.trace_add, Matrix.trace_sub]
    ring
  have hpt : ∀ b b', P b b' * Matrix.trace ((((u + v) b : V) : Mat) * (((u + v) b' : V) : Mat)) -
      P b b' * Matrix.trace ((((u - v) b : V) : Mat) * (((u - v) b' : V) : Mat)) =
      2 * (P b b' * Matrix.trace ((u b : Mat) * (v b' : Mat))) +
        2 * (P b b' * Matrix.trace ((v b : Mat) * (u b' : Mat))) := fun b b' => by
    rw [← mul_sub, hdiag]; ring
  rw [hexp, hexp, hexp, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib, hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hswap]
  ring

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **`Π^a(B, B) = ⟨∂KB, ∂KB⟩`** with `K = D𝓗(0)`. -/
lemma zoneH_energy (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q)
    (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    actForm S Q hj c B B = curvEnergy (aC (zoneT S Q univ j hj)) (fderiv ℂ (zoneH c) 0 (dataL hG _ B)) := by
  have hK : HasFDerivAt (zoneH c) (fderiv ℂ (zoneH c) 0) 0 :=
    (zoneH_analyticAt (c := c) (B := 0) (by rw [norm_zero]; exact hr)
      (fun _ => (G.lieCSubmodule hG).zero_mem)).differentiableAt.hasFDerivAt
  have hcurve : (fun t : ℝ => zoneH c ((t : ℂ) • dataL hG _ B) - (t : ℂ) • fderiv ℂ (zoneH c) 0 (dataL hG _ B))
      =o[𝓝 0] (fun t => t) := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hK
    simp only [zero_add, zoneH_zero, sub_zero] at hK
    have hT : Tendsto (fun t : ℝ => (t : ℂ) • dataL hG _ B) (𝓝 0) (𝓝 0) :=
      (Complex.continuous_ofReal.smul continuous_const).tendsto' 0 0 (by simp)
    have hO : (fun t : ℝ => (t : ℂ) • dataL hG _ B) =O[𝓝 0] (fun t => t) := by
      refine IsBigO.of_bound ‖dataL hG _ B‖ (Eventually.of_forall fun t => ?_)
      rw [norm_smul, Complex.norm_real, mul_comm]
    have h := (hK.comp_tendsto hT).trans_isBigO hO
    refine h.congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl
    simp only [Function.comp_apply, map_smul]
  have hwO : (fun t : ℝ => (t : ℂ) • fderiv ℂ (zoneH c) 0 (dataL hG _ B)) =O[𝓝 0] (fun t => t) := by
    refine IsBigO.of_bound ‖fderiv ℂ (zoneH c) 0 (dataL hG _ B)‖ (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_real, mul_comm]
  have hYO : (fun t : ℝ => zoneH c ((t : ℂ) • dataL hG _ B)) =O[𝓝 0] (fun t => t) := by
    have := hcurve.isBigO.add hwO
    simpa only [sub_add_cancel] using this
  have hY0 : Tendsto (fun t : ℝ => zoneH c ((t : ℂ) • dataL hG _ B)) (𝓝 0) (𝓝 0) :=
    hYO.trans_tendsto (continuous_id.tendsto' 0 0 rfl)
  have hB0 : Tendsto (fun t : ℝ => (t : ℂ) • B) (𝓝 0) (𝓝 0) :=
    (Complex.continuous_ofReal.smul continuous_const).tendsto' 0 0 (by simp)
  have hBO : (fun t : ℝ => (t : ℂ) • B) =O[𝓝 0] (fun t => t) := by
    refine IsBigO.of_bound ‖B‖ (Eventually.of_forall fun t => ?_)
    rw [norm_smul, Complex.norm_real, mul_comm]
  have hcube : ∀ {f : ℝ → ℝ}, f =O[𝓝 0] (fun t => t) → (fun t => f t ^ 3) =o[𝓝 0] (fun t => t ^ 2) := fun hf =>
    (hf.pow 3).trans_isLittleO (isLittleO_pow_pow (𝕜 := ℝ) (by norm_num : 2 < 3))
  obtain ⟨C, hT⟩ := actPhi_taylor S Q hj c hr
  have hP1 : (fun t : ℝ => actPhi S Q hj c ((t : ℂ) • B) - 1 / 2 * actForm S Q hj c ((t : ℂ) • B) ((t : ℂ) • B))
      =o[𝓝 0] (fun t => t ^ 2) :=
    (IsBigO.of_bound C ((hB0.eventually hT).mono fun t ht => by rw [norm_pow, norm_norm]; exact ht)).trans_isLittleO
      (hcube hBO.norm_left)
  have hP2 : (fun t : ℝ => action (expMul (aC (zoneT S Q univ j hj)) (zoneH c ((t : ℂ) • dataL hG _ B)) oneC) -
      1 / 2 * curvEnergy (aC (zoneT S Q univ j hj)) (zoneH c ((t : ℂ) • dataL hG _ B))) =o[𝓝 0]
      (fun t => t ^ 2) := by
    refine (IsBigO.of_bound ((Fintype.card (Site (SequenceAverages.N0 (zoneT S Q univ j hj))) * 16 : ℝ) *
      ((4 * ‖aC (zoneT S Q univ j hj)‖) ^ 3 * Real.exp (4 * ‖aC (zoneT S Q univ j hj)‖)))
      ?_).trans_isLittleO (hcube hYO.norm_left)
    filter_upwards [hY0.eventually (Metric.closedBall_mem_nhds (0 : Form1 N (SequenceAverages.N0
      (zoneT S Q univ j hj))) one_pos)] with t ht
    rw [dist_zero_right] at ht
    refine (action_one_expansion (aC (zoneT S Q univ j hj)) (aC_ne _) _).trans ?_
    rw [norm_pow, norm_norm]
    have hy0 : 0 ≤ ‖zoneH c ((t : ℂ) • dataL hG _ B)‖ := norm_nonneg _
    have ha0 : 0 ≤ ‖aC (zoneT S Q univ j hj)‖ := norm_nonneg _
    have e2 : Real.exp (4 * ‖aC (zoneT S Q univ j hj)‖ * ‖zoneH c ((t : ℂ) • dataL hG _ B)‖) ≤
        Real.exp (4 * ‖aC (zoneT S Q univ j hj)‖) :=
      Real.exp_le_exp.2 (by
        have := mul_le_mul_of_nonneg_left ht (by positivity : (0 : ℝ) ≤ 4 * ‖aC (zoneT S Q univ j hj)‖)
        linarith only [this])
    have hk : (0 : ℝ) ≤ (Fintype.card (Site (SequenceAverages.N0 (zoneT S Q univ j hj))) * 16 : ℝ) := by positivity
    calc _ ≤ (Fintype.card (Site (SequenceAverages.N0 (zoneT S Q univ j hj))) * 16 : ℝ) *
          ((4 * ‖aC (zoneT S Q univ j hj)‖ * ‖zoneH c ((t : ℂ) • dataL hG _ B)‖) ^ 3 *
            Real.exp (4 * ‖aC (zoneT S Q univ j hj)‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e2 (by positivity)) hk
      _ = _ := by ring
  have q1 : ∀ (z : ℂ) (u : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))),
      curvEnergy (aC (zoneT S Q univ j hj)) (z • u) = z ^ 2 * curvEnergy (aC (zoneT S Q univ j hj)) u :=
    fun z u => curvEnergy_smul _ z u
  have q2 : ∀ u v : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj)),
      ‖curvEnergy (aC (zoneT S Q univ j hj)) u - curvEnergy (aC (zoneT S Q univ j hj)) v‖ ≤
        (Fintype.card (Site (SequenceAverages.N0 (zoneT S Q univ j hj))) * 16 : ℝ) *
          (16 * ‖aC (zoneT S Q univ j hj)‖ ^ 2) * ‖u - v‖ * (‖u‖ + ‖v‖) :=
    fun u v => curvEnergy_sub_le _ (aC_ne _) u v
  have hP3 := quad_along (curvEnergy (aC (zoneT S Q univ j hj))) (by positivity) q1 q2 hcurve
  -- `Φ(tB) = A(e^{ia₀𝓗(tB)})` exactly
  have hP0 : ∀ t : ℝ, actPhi S Q hj c ((t : ℂ) • B) =
      action (expMul (aC (zoneT S Q univ j hj)) (zoneH c ((t : ℂ) • dataL hG _ B)) oneC) := fun t => by
    rw [actPhi_eq]
    show action (expMul (aC (zoneT S Q univ j hj)) (zoneH c (dataL hG _ ((t : ℂ) • B))) oneC) = _
    rw [map_smul]
  rw [← sub_eq_zero]
  refine eq_zero_of_sq_isLittleO ((((hP2.sub hP1).add (hP3.const_mul_left (1 / 2 : ℂ))).const_mul_left
    (2 : ℂ)) |>.congr' (Eventually.of_forall fun t => ?_) EventuallyEq.rfl)
  simp only [actForm_smul, hP0]
  ring

/-- **`Π^a(B₁, B₂) = ⟨∂KB₁, ∂KB₂⟩`** for coefficients `P` of `Π^a` which are symmetric. -/
lemma actForm_eq_curvForm (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q)
    (P : LBond (zoneT S Q univ j hj) → LBond (zoneT S Q univ j hj) → ℂ)
    (hexp : ∀ B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG,
      actForm S Q hj c B₁ B₂ = ∑ b, ∑ b', P b b' * Matrix.trace ((B₁ b : Mat) * (B₂ b' : Mat)))
    (hsym : ∀ b b', P b b' = P b' b) (B₁ B₂ : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) :
    actForm S Q hj c B₁ B₂ = curvForm (aC (zoneT S Q univ j hj)) (fderiv ℂ (zoneH c) 0 (dataL hG _ B₁))
      (fderiv ℂ (zoneH c) 0 (dataL hG _ B₂)) := by
  have h1 := polar_of_expansion (actForm S Q hj c) P hexp hsym B₁ B₂
  have h2 := curvForm_polar (aC (zoneT S Q univ j hj)) (fderiv ℂ (zoneH c) 0 (dataL hG _ B₁))
    (fderiv ℂ (zoneH c) 0 (dataL hG _ B₂))
  rw [zoneH_energy S Q hj c hr, zoneH_energy S Q hj c hr, map_add, map_sub, map_add, map_sub] at h1
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  exact mul_left_cancel₀ h4 (h1.symm.trans h2)

end RetainedSmallField
end CoreLean

end
