module

public import CoreLean.NC7b

@[expose] public section

/-! # `lem:near-cancellation`, Step 7 (part 3): the bound of `T`

Proof of `lem:near-cancellation`, Step 7: "By Lemma `lem:vanishing-moments` with `m = 4`, `K = Σ_{|γ|=4}∂^γK_γ` [...]
Moving the differences of `γ'` to `δB` and those of `γ''` to `B`, [...] so that
`|T| ≤ 35·16C_vm(δ, 4)(C_Φ/r)²Φ⁰(2R + 5)⁴h^{2+β}α'Σ_ze^{−δ|z|₁}(h^{2+β}α + 4hα1_{|z|₁ ≥ R−1})`".

With `iterate_difference` (`m = 4`), `K_{μν} = Σ_κ∂_{κ₀}∂_{κ₁}∂_{κ₂}∂_{κ₃}F_κ` over the `256` words `κ`, `‖F_κ(z)‖ ≤
(24q⁵)⁴Ae^{−δ|z|₁}`; `move_fourM` moves `∂_{κ₀}`, `∂_{κ₁}` to `δB_μ` and `∂_{κ₂}`, `∂_{κ₃}` to `B_ν`, and
`bilinear_boundM` with `D2_dB`, `D2_B` bounds each word (`T_bound`). The sum over `z` is at most
`h^{2+β}α·m_{2δ}(0) + 4hα·e^{δ/2}e^{−δR/2}m_δ(0)` (`weight_sum`).
* `weight_sum`, `fsm_Bz`, `T_bound`. -/

open Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

/-- **The sum over `z`.** -/
lemma weight_sum {δ R b₁ b₂ : ℝ} (hδ : 0 < δ) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    ∑' z, Real.exp (-δ * n1 z) * (b₁ + b₂ * (if R - 1 ≤ n1 z then 1 else 0)) ≤
      b₁ * momC (2 * δ) 0 + b₂ * (Real.exp (δ / 2) * Real.exp (-δ * R / 2)) * momC δ 0 := by
  have hs1 := summable_mono_exp 0 (show (0 : ℝ) < 2 * δ / 2 by positivity)
  have hs2 := summable_mono_exp 0 (half_pos hδ)
  have hm : ∀ z : Z4, |mono 0 z| = 1 := fun z => by simp [mono]
  have hb : ∀ z, Real.exp (-δ * n1 z) * (b₁ + b₂ * (if R - 1 ≤ n1 z then 1 else 0)) ≤
      b₁ * (|mono 0 z| * Real.exp (-(2 * δ / 2) * n1 z)) +
        b₂ * (Real.exp (δ / 2) * Real.exp (-δ * R / 2)) * (|mono 0 z| * Real.exp (-(δ / 2) * n1 z)) := fun z => by
    rw [hm, one_mul, one_mul, show -(2 * δ / 2) * n1 z = -δ * n1 z by ring]
    split_ifs with hz
    · have he : Real.exp (-δ * n1 z) ≤ Real.exp (δ / 2) * Real.exp (-δ * R / 2) * Real.exp (-(δ / 2) * n1 z) := by
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have := mul_le_mul_of_nonneg_left hz (half_pos hδ).le
        linarith only [this]
      have := mul_le_mul_of_nonneg_left he hb₂
      nlinarith only [this]
    · have : 0 ≤ b₂ * (Real.exp (δ / 2) * Real.exp (-δ * R / 2)) * Real.exp (-(δ / 2) * n1 z) := by positivity
      nlinarith only [this]
  have hsr : Summable fun z : Z4 => b₁ * (|mono 0 z| * Real.exp (-(2 * δ / 2) * n1 z)) +
      b₂ * (Real.exp (δ / 2) * Real.exp (-δ * R / 2)) * (|mono 0 z| * Real.exp (-(δ / 2) * n1 z)) := by
    exact (hs1.mul_left _).add (hs2.mul_left _)
  have hsl : Summable fun z : Z4 => Real.exp (-δ * n1 z) * (b₁ + b₂ * (if R - 1 ≤ n1 z then 1 else 0)) :=
    hsr.of_nonneg_of_le (fun z => mul_nonneg (Real.exp_pos _).le (by split_ifs <;> positivity)) hb
  refine (hsl.tsum_le_tsum hb hsr).trans_eq ?_
  rw [(hs1.mul_left _).tsum_add (hs2.mul_left _), tsum_mul_left, tsum_mul_left]
  rfl


variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {q : P} {R : ℝ} {Ed : Type*}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (Γ : NCGraph q R Ed)

/-- The data on `ℤ⁴` have finite supports. -/
lemma fsm_Bz (B : V hG Ed) (μ : Fin 4) : FSM (fun y => Bz Γ B y μ) := by
  classical
  refine (boxQ2 q (4 * R)).finite_toSet.subset fun y hy => ?_
  rw [Function.mem_support] at hy
  have hc : InCube q (4 * R) (y, μ) := by
    by_contra hc; apply hy; unfold Bz; rw [dite_eq_right_of_eq_false (eq_false hc)]
  rw [Finset.mem_coe, mem_boxQ2]
  intro i
  have := hc.1 i
  simp only [lpt_apply] at this
  linarith only [this]

/-- **The bound of `T_{μν}`.** -/
theorem T_bound (hR : 2 ≤ R) {δ A : ℝ} (hδ : 0 < δ) {K : Z4 → ℂ} (hK : ∀ z, ‖K z‖ ≤ A * Real.exp (-δ * n1 z))
    (hKm : VanMom K 4) {h α α' β : ℝ} {B δB : V hG Ed} (hB : DataBounds Γ h α β B) (hδB : DataBounds Γ h α' β δB)
    (h0 : 0 < h) (hα0 : 0 ≤ α) (hα'0 : 0 ≤ α')
    (hQ2 : ∀ b : BondQ q R, lpt b.1.1 ∉ cube q R → δB (Γ.bond b) = 0) (μ ν : Fin 4) :
    ‖∑' z, K z * PM (fun y => Bz Γ δB y μ) (fun w => Bz Γ B w ν) z‖ ≤
      256 * ((24 * qd δ ^ 5) ^ 4 * A) * (2 * R + 5) ^ 4 * (h ^ (2 + β) * α') *
        (h ^ (2 + β) * α * momC (2 * δ) 0 + 4 * (h * α) * (Real.exp (δ / 2) * Real.exp (-δ * R / 2)) * momC δ 0) := by
  have hA : 0 ≤ A := Decay.nonneg (f := K) (δ := δ) hK
  have hR0 : 0 ≤ R := by linarith only [hR]
  have hha : 0 ≤ h * α := mul_nonneg h0.le hα0
  have hg : 0 ≤ h ^ (2 + β) := Real.rpow_nonneg h0.le _
  have ha' : 0 ≤ h ^ (2 + β) * α' := mul_nonneg hg hα'0
  have hb₁ : 0 ≤ h ^ (2 + β) * α := mul_nonneg hg hα0
  have hb₂ : 0 ≤ 4 * (h * α) := by positivity
  obtain ⟨F, hFd, hKF⟩ := iterate_difference hδ 4 hK hKm
  have hf := fsm_Bz Γ δB μ
  have hgB := fsm_Bz Γ B ν
  have hP := hf.PM hgB
  -- the sum over the words
  have hsum : ∑' z, K z * PM (fun y => Bz Γ δB y μ) (fun w => Bz Γ B w ν) z =
      ∑ κ, ∑' z, F κ z * PM (dk (κ 1) (dk (κ 0) (fun y => Bz Γ δB y μ)))
        (fdM (κ 3) (fdM (κ 2) (fun w => Bz Γ B w ν))) z := by
    rw [hKF]
    simp only [Finset.sum_apply, Finset.sum_mul]
    rw [Summable.tsum_finsetSum fun κ _ => hP.mul_left _]
    refine Finset.sum_congr rfl fun κ _ => ?_
    exact move_fourM hf hgB (F κ) (κ 0) (κ 1) (κ 2) (κ 3)
  rw [hsum]
  -- one word
  have hW := weight_sum (R := R) hδ hb₁ hb₂
  have hcard := card_boxQ2 q hR0
  have hword : ∀ κ : Fin 4 → Fin 4, ‖∑' z, F κ z * PM (dk (κ 1) (dk (κ 0) (fun y => Bz Γ δB y μ)))
      (fdM (κ 3) (fdM (κ 2) (fun w => Bz Γ B w ν))) z‖ ≤
        (24 * qd δ ^ 5) ^ 4 * A * (2 * R + 5) ^ 4 * (h ^ (2 + β) * α') *
          (h ^ (2 + β) * α * momC (2 * δ) 0 + 4 * (h * α) * (Real.exp (δ / 2) * Real.exp (-δ * R / 2)) *
            momC δ 0) := fun κ => by
    have hb := bilinear_boundM (boxQ2 q R) (fun y hy => (D2_dB Γ hR hδB ha' hQ2 μ (κ 0) (κ 1) y).2 hy) hδ
      (fun y => (D2_dB Γ hR hδB ha' hQ2 μ (κ 0) (κ 1) y).1) hb₁ hb₂ (hFd κ)
      (fun y hy z => D2_B Γ hR hB hha hb₁ ν (κ 2) (κ 3) hy z) (((hf.dk _).dk _).PM ((hgB.fdM _).fdM _))
    refine hb.trans ?_
    have hCK : 0 ≤ (24 * qd δ ^ 5) ^ 4 * A := by have := qd_ge_one hδ; positivity
    have hW0 : 0 ≤ ∑' z, Real.exp (-δ * n1 z) * (h ^ (2 + β) * α + 4 * (h * α) *
        (if R - 1 ≤ n1 z then 1 else 0)) := tsum_nonneg fun z => mul_nonneg (Real.exp_pos _).le
          (by split_ifs <;> positivity)
    calc _ ≤ (24 * qd δ ^ 5) ^ 4 * A * (2 * R + 5) ^ 4 * (h ^ (2 + β) * α') *
          ∑' z, Real.exp (-δ * n1 z) * (h ^ (2 + β) * α + 4 * (h * α) * (if R - 1 ≤ n1 z then 1 else 0)) := by
          refine mul_le_mul_of_nonneg_right ?_ hW0
          refine mul_le_mul_of_nonneg_right ?_ ha'
          exact mul_le_mul_of_nonneg_left hcard hCK
      _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun κ _ => hword κ).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring_nf
  rfl

end RetainedNear
end CoreLean

end
