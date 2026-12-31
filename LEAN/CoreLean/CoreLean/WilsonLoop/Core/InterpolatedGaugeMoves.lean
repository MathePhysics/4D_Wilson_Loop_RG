module

public import CoreLean.ChartLog
public import CoreLean.WilsonLoop.Core.InterpolatedGaugeFamily
public import CoreLean.WilsonLoop.Core.JoinedReal

/-!
# The holomorphic gauge transformation between two families of data

Core, `prop:chain-membership`(iii), `def:evaluation-pairs`: the averages of two configurations of a chain, over the members of a family of pairs, are holomorphic along the segment from `-i` to `i`, real at the real parameters near zero, and near fixed data with values in `G`.  The choice of `InterpolatedGaugeFamily`
is applied to their logarithms, which are symmetric by the identity theorem.

## Main statements

* `conjU_eq_on_segment`: `M(-iy)` is the adjoint inverse of `M(iy)`.
* `exists_holomorphic_gauge_of_moves`: the holomorphic gauge transformation.
-/

@[expose] public section

open Filter Set Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open ConjAlgebra

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The symmetry of a holomorphic family which is real at real parameters**: the value at `-iy` is the adjoint inverse of the value at `iy`. -/
theorem conjU_eq_on_segment {M : ℂ → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hM : ∀ y ∈ Icc (-1 : ℝ) 1, AnalyticAt ℂ (fun z ↦ (M z : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) (hr : ∀ᶠ r : ℝ in 𝓝 0, M r ∈ G.carrier) {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    M ((-y : ℝ) * Complex.I) = conjU (M (y * Complex.I)) := by
  have hs (t : ℝ) : star ((t : ℂ) * Complex.I) = ((-t : ℝ) : ℂ) * Complex.I := by simp
  have hneg {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : -t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hg : ∀ t ∈ Icc (-1 : ℝ) 1, AnalyticAt ℂ (fun z ↦ ((conjU (M (star z)) : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (t * Complex.I) := by
    intro t ht
    have h₁ := analyticAt_star_star (hM _ (hneg ht))
    rw [hs, neg_neg] at h₁
    exact AnalyticAt.val_units_inv (g := fun z ↦ star (M (star z))) h₁
  have h := eq_on_segment (f := fun z ↦ (M z : Matrix (Fin N) (Fin N) ℂ)) hM hg (hr.mono fun r h ↦ by
    have e : star (r : ℂ) = r := Complex.conj_ofReal r
    simp only [e, conjU_of_unitary (G.unitary _ h)]) (hneg hy)
  refine Units.ext (h.trans ?_)
  simp only [hs, neg_neg]

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- **The holomorphic gauge transformation between two families of data** (Core, `prop:chain-membership`(iii)).  Let `M₁(z)` and `M₂(z)` be data on finitely many bonds, holomorphic along the segment from `-i` to `i`, real at the real `z` near zero, and moves of data `U₁`, `U₂` with values in `G` by at most
`2^{-12}` on the segment.  If at every point of the segment some `e^{il}`, `‖l(v)‖ ≤ η(v)`, carries `M₂` to `M₁` up to `κ`, then one holomorphic function `l(z)` with values in `𝔤` at real `z` does so up to `49284κ + ε`. -/
theorem exists_holomorphic_gauge_of_moves (hG : G.LieInput) {s t : ι → V} {M₁ M₂ : ℂ → ι → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U₁ U₂ : ι → (Matrix (Fin N) (Fin N) ℂ)ˣ} {κ : ι → ℝ} {η : V → ℝ} {ε : ℝ} (hU₁ : ∀ e, U₁ e ∈ G.carrier) (hU₂ : ∀ e, U₂ e ∈ G.carrier)
    (hM₁ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, AnalyticAt ℂ (fun z ↦ (M₁ z e : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) (hM₂ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, AnalyticAt ℂ (fun z ↦ (M₂ z e : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I))
    (hr₁ : ∀ᶠ r : ℝ in 𝓝 0, ∀ e, M₁ r e ∈ G.carrier) (hr₂ : ∀ᶠ r : ℝ in 𝓝 0, ∀ e, M₂ r e ∈ G.carrier) (hm₁ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, ∃ T ∈ G.lieC, ‖T‖ ≤ 1 / 2 ^ 12 ∧ M₁ (y * Complex.I) e = expU (Complex.I • T) * U₁ e)
    (hm₂ : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, ∃ T ∈ G.lieC, ‖T‖ ≤ 1 / 2 ^ 12 ∧ M₂ (y * Complex.I) e = expU (Complex.I • T) * U₂ e) (hκ : ∀ e, κ e ≤ 1 / 2 ^ 30) (hη₀ : ∀ v, 0 < η v) (hη : ∀ v, η v ≤ 1 / 2 ^ 20) (hε : 0 < ε)
    (hex : ∀ y ∈ Icc (-1 : ℝ) 1, ∃ l : V → Matrix (Fin N) (Fin N) ℂ, (∀ v, l v ∈ G.lieC ∧ ‖l v‖ ≤ η v) ∧ ∀ e, IsBondGauge G (κ e) (M₁ (y * Complex.I) e) (M₂ (y * Complex.I) e) (l (s e)) (l (t e))) :
    ∃ l : ℂ → V → Matrix (Fin N) (Fin N) ℂ, (∀ v, Differentiable ℂ fun z ↦ l z v) ∧ (∀ z v, l z v ∈ G.lieC) ∧ (∀ (r : ℝ) v, l r v ∈ G.lie) ∧
      ∀ y ∈ Icc (-1 : ℝ) 1, (∀ v, ‖l (y * Complex.I) v‖ ≤ 64 * η v) ∧ ∀ e, IsBondGauge G (49284 * κ e + ε) (M₁ (y * Complex.I) e) (M₂ (y * Complex.I) e) (l (y * Complex.I) (s e)) (l (y * Complex.I) (t e)) := by
  have hneg {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : -y ∈ Icc (-1 : ℝ) 1 := ⟨by linarith only [hy.2], by linarith only [hy.1]⟩
  -- the logarithms of a family
  have key {M : ℂ → ι → (Matrix (Fin N) (Fin N) ℂ)ˣ} {U : ι → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hU : ∀ e, U e ∈ G.carrier) (hM : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, AnalyticAt ℂ (fun z ↦ (M z e : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) (hr : ∀ᶠ r : ℝ in 𝓝 0, ∀ e, M r e ∈ G.carrier)
      (hm : ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, ∃ T ∈ G.lieC, ‖T‖ ≤ 1 / 2 ^ 12 ∧ M (y * Complex.I) e = expU (Complex.I • T) * U e) :
      ∃ B : ℝ → ι → Matrix (Fin N) (Fin N) ℂ, ContinuousOn B (Icc (-1) 1) ∧ (∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, B y e ∈ G.lieC ∧ ‖B y e‖ ≤ 1 / 2 ^ 12) ∧ (∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, B (-y) e = (B y e).conjTranspose) ∧
        ∀ y ∈ Icc (-1 : ℝ) 1, ∀ e, M (y * Complex.I) e = expU (Complex.I • B y e) * U e := by
    choose! T hT hTn hTe using hm
    refine ⟨T, ?_, fun y hy e ↦ ⟨hT y hy e, hTn y hy e⟩, fun y hy e ↦ ?_, hTe⟩
    · refine continuousOn_pi.2 fun e y hy ↦ ContinuousAt.continuousWithinAt ?_ |>.congr (f := fun y : ℝ ↦ (-Complex.I) • LogM ((M (y * Complex.I) e : Matrix (Fin N) (Fin N) ℂ) * (((U e)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ))) (fun t ht ↦ ?_) ?_
      · have h₁ : (M (y * Complex.I) e : Matrix (Fin N) (Fin N) ℂ) * (((U e)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) = NormedSpace.exp (Complex.I • T y e) := by
          rw [hTe y hy e, Units.val_mul, mul_assoc, Units.mul_inv, mul_one, expU_val]
        have h₂ : ‖(M (y * Complex.I) e : Matrix (Fin N) (Fin N) ℂ) * (((U e)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ < 1 := by
          rw [h₁]
          exact norm_exp_sub_one_lt_one (by rw [CoreLean.norm_I_smul]; linarith only [hTn y hy e, Real.log_two_gt_d9])
        have h₃ : ContinuousAt (fun y : ℝ ↦ (M (y * Complex.I) e : Matrix (Fin N) (Fin N) ℂ) * (((U e)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) y :=
          (ContinuousAt.comp (f := fun y : ℝ ↦ (y : ℂ) * Complex.I) (hM y hy e).continuousAt (by fun_prop)).mul continuousAt_const
        exact (ContinuousAt.comp (f := fun y : ℝ ↦ (M (y * Complex.I) e : Matrix (Fin N) (Fin N) ℂ) * (((U e)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) (analyticOnNhd_LogM _ h₂).continuousAt h₃).const_smul (-Complex.I)
      all_goals
        have hlog {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : T t e = (-Complex.I) • LogM ((M (t * Complex.I) e : Matrix (Fin N) (Fin N) ℂ) * (((U e)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) := by
          rw [hTe t ht e, Units.val_mul, mul_assoc, Units.mul_inv, mul_one, expU_val, LogM_exp (by rw [CoreLean.norm_I_smul]; linarith only [hTn t ht e, Real.log_two_gt_d9]), smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
        first
          | exact hlog ht
          | exact hlog hy
    · have h₁ := conjU_eq_on_segment (M := fun z ↦ M z e) (fun y hy ↦ hM y hy e) (hr.mono fun r h ↦ h e) hy
      rw [hTe y hy e, hTe _ (hneg hy) e, conjU_mul, conjU_expU, conjU_of_unitary (G.unitary _ (hU e))] at h₁
      exact eq_of_expU_I_smul_eq_of_small ((hTn _ (hneg hy) e).trans_lt (by norm_num)) (by rw [Matrix.l2_opNorm_conjTranspose]; exact (hTn y hy e).trans_lt (by norm_num)) (mul_right_cancel h₁)
  obtain ⟨B₁, c₁, m₁, s₁, e₁⟩ := key hU₁ hM₁ hr₁ hm₁
  obtain ⟨B₂, c₂, m₂, s₂, e₂⟩ := key hU₂ hM₂ hr₂ hm₂
  obtain ⟨l, h₁, h₂, h₃, h₄⟩ := exists_holomorphic_bondGauge hG (s := s) (t := t) hU₁ hU₂ c₁ c₂ m₁ m₂ s₁ s₂ hκ hη₀ hη hε fun y hy ↦ by
    obtain ⟨l, hl, hl'⟩ := hex y hy
    exact ⟨l, hl, fun e ↦ by rw [← e₁ y hy, ← e₂ y hy]; exact hl' e⟩
  exact ⟨l, h₁, h₂, h₃, fun y hy ↦ ⟨(h₄ y hy).1, fun e ↦ by rw [e₁ y hy, e₂ y hy]; exact (h₄ y hy).2 e⟩⟩

end CoreLean.WilsonLoop
