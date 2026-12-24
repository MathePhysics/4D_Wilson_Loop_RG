module

public import CoreLean.LieCChart
public import CoreLean.ChartLog
public import CoreLean.AverageHolo

@[expose] public section

/-! # Holomorphy along the moved configurations from holomorphy in relative coordinates

The walk terms are holomorphic in relative exponential coordinates `p ↦ e^{iA(p)}U₀` about a configuration `U₀`
small on their cubes, `A(p₀) = 0`, `A` holomorphic with values in `𝔤^c` (`scalar_dirichlet_walk_analyticAt_relative`).
(W2) asks for holomorphy along `w ↦ e^{i(B₀ + φ(w))}U` with `B₀`, `φ(w)` in `𝔤^c`. About `U₀ = e^{iB₀}U` the
configurations `e^{i(B₀+φ(w))}U` are `e^{iX(w)}U₀` with `X(w) = -i Log(e^{i(B₀+φ(w))}e^{-iB₀})` for `w` near `0`, and
`X(w) ∈ 𝔤^c` there (`exp_perturb`, `LogM_exp`); `X` is holomorphic (`analyticOnNhd_LogM`). Outside a neighbourhood of
`0` the exponent is replaced by `0`, which keeps it in `𝔤^c` and does not change it near `0`. -/

open NormedSpace Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open AverageHolo in
/-- **Holomorphy along `w ↦ e^{i(B₀+φ(w))}U` from holomorphy in relative coordinates about `e^{iB₀}U`.** -/
theorem holo_of_relative {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] {E₂ : Type*}
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (F : Config N n → E₂) (U : Config N n)
    (B₀ : Fin 4 → Site n → Mat) (hB₀ : ∀ μ x, B₀ μ x ∈ G.lieC) {W : Type} [NormedAddCommGroup W]
    [NormedSpace ℂ W] (φ : W →L[ℂ] (Fin 4 → Site n → Mat)) (hφ : ∀ w μ x, φ w μ x ∈ G.lieC)
    (hrel : ∀ A : W → Fin 4 → Site n → Mat, A 0 = 0 → (∀ μ x, AnalyticAt ℂ (fun w => A w μ x) 0) →
      (∀ w μ x, A w μ x ∈ G.lieC) →
      AnalyticAt ℂ (fun w => F (fun μ x => expU (Complex.I • A w μ x) * moveC U B₀ μ x)) 0) :
    AnalyticAt ℂ (fun w => F (moveC U (B₀ + φ w))) 0 := by
  classical
  -- the product `P(w) = e^{i(B₀+φ(w))}e^{-iB₀}` and its logarithm
  let P (w : W) (μ : Fin 4) (x : Site n) : Mat := exp (Complex.I • (B₀ μ x + φ w μ x)) * exp (Complex.I • -B₀ μ x)
  let X (w : W) (μ : Fin 4) (x : Site n) : Mat := (-Complex.I) • LogM (P w μ x)
  let cond (w : W) (μ : Fin 4) (x : Site n) : Prop :=
    ‖φ w μ x‖ ≤ 1 ∧ 10 * Real.exp (2 * (‖B₀ μ x‖ + 1)) * ‖φ w μ x‖ ≤ 1 / 256
  let A (w : W) (μ : Fin 4) (x : Site n) : Mat := if cond w μ x then X w μ x else 0
  have hP0 : ∀ μ x, P 0 μ x = 1 := fun μ x => by
    simp only [P, map_zero, Pi.zero_apply, add_zero, smul_neg]
    exact BakerCampbellHausdorff.exp_mul_exp_neg ℂ _
  -- the continuity of `w ↦ φ(w)μx` at `0`
  have hφc : ∀ μ x, Continuous fun w => φ w μ x := fun μ x =>
    (continuous_apply x).comp ((continuous_apply μ).comp φ.continuous)
  -- near `0` the condition holds
  have hcond : ∀ μ x, ∀ᶠ w in 𝓝 (0 : W), cond w μ x := fun μ x => by
    have h0 : (fun w => ‖φ w μ x‖) 0 = 0 := by simp
    have hcn : Continuous fun w => ‖φ w μ x‖ := (hφc μ x).norm
    have e1 : ∀ᶠ w in 𝓝 (0 : W), ‖φ w μ x‖ < 1 :=
      hcn.continuousAt.eventually_lt continuousAt_const (by simp)
    have hK : 0 < 10 * Real.exp (2 * (‖B₀ μ x‖ + 1)) := by positivity
    have e2 : ∀ᶠ w in 𝓝 (0 : W), 10 * Real.exp (2 * (‖B₀ μ x‖ + 1)) * ‖φ w μ x‖ < 1 / 256 :=
      (continuous_const.mul hcn).continuousAt.eventually_lt continuousAt_const (by simp)
    filter_upwards [e1, e2] with w h1 h2
    exact ⟨h1.le, h2.le⟩
  -- near `0` the product is near `1`
  have hPc : ∀ μ x, Continuous fun w => P w μ x := fun μ x => by
    have hc : Continuous fun w => Complex.I • (B₀ μ x + φ w μ x) := by
      refine Continuous.const_smul ?_ Complex.I
      exact continuous_const.add (hφc μ x)
    have hexp : Continuous (exp : Mat → Mat) :=
      continuous_iff_continuousAt.2 fun z => (exp_analytic (𝕂 := ℂ) z).continuousAt
    exact (hexp.comp hc).mul continuous_const
  have hnear : ∀ μ x, ∀ᶠ w in 𝓝 (0 : W), ‖P w μ x - 1‖ < 1 := fun μ x => by
    have h : ContinuousAt (fun w => ‖P w μ x - 1‖) 0 := ((hPc μ x).sub continuous_const).norm.continuousAt
    have h0 : ‖P 0 μ x - 1‖ = 0 := by rw [hP0]; simp
    exact h.eventually_lt continuousAt_const (by rw [h0]; norm_num)
  -- the exponent is in `𝔤^c`
  have hX : ∀ w μ x, cond w μ x → X w μ x ∈ G.lieC := fun w μ x hc => by
    obtain ⟨Z, hZ, hZn, hZe⟩ := exp_perturb hG (hB₀ μ x) (hφ w μ x) hc.1 hc.2
    have hZs : ‖Z‖ < Real.log 2 := by
      have h1 := Real.log_two_gt_d9
      have h2 := hc.2
      linarith
    have hP : P w μ x = exp (Complex.I • Z) := hZe
    have hL : LogM (P w μ x) = Complex.I • Z := by
      rw [hP]
      exact (LogM_exp_I_mem hZ hZs).1
    show (-Complex.I) • LogM (P w μ x) ∈ G.lieC
    rw [hL, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    exact hZ
  have hAlie : ∀ w μ x, A w μ x ∈ G.lieC := fun w μ x => by
    by_cases hc : cond w μ x
    · simp only [A, if_pos hc]; exact hX w μ x hc
    · simp only [A, if_neg hc]; exact (GaugeGroup.lieCSubmodule hG).zero_mem
  have hA0 : A 0 = 0 := by
    funext μ x
    have hc : cond 0 μ x := by simp [cond]
    simp only [A, if_pos hc, X, hP0, LogM_one, smul_zero, Pi.zero_apply]
  -- the exponent is holomorphic at `0`
  have hAan : ∀ μ x, AnalyticAt ℂ (fun w => A w μ x) 0 := fun μ x => by
    have hXa : AnalyticAt ℂ (fun w => X w μ x) 0 := by
      have hPa : AnalyticAt ℂ (fun w => P w μ x) 0 := by
        have hl : AnalyticAt ℂ (fun w => Complex.I • (B₀ μ x + φ w μ x)) 0 := by
          have hφa : AnalyticAt ℂ (fun w => φ w μ x) 0 :=
            ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => Mat) x).comp
              ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → Mat) μ).comp φ)).analyticAt 0
          exact (analyticAt_const.add hφa).const_smul (c := Complex.I)
        exact ((exp_analytic _).comp hl).mul analyticAt_const
      have hLa : AnalyticAt ℂ (LogM (N := N)) (P 0 μ x) :=
        analyticOnNhd_LogM _ (by show ‖P 0 μ x - 1‖ < 1; rw [hP0]; simp)
      exact (AnalyticAt.comp (f := fun w => P w μ x) (x := (0 : W)) hLa hPa).const_smul (c := -Complex.I)
    refine hXa.congr ?_
    filter_upwards [hcond μ x] with w hw
    simp only [A, if_pos hw]
  -- the relative configurations are the moved ones near `0`
  have hev : ∀ᶠ w in 𝓝 (0 : W),
      (fun μ x => expU (Complex.I • A w μ x) * moveC U B₀ μ x) = moveC U (B₀ + φ w) := by
    have hall : ∀ᶠ w in 𝓝 (0 : W), ∀ μ x, cond w μ x ∧ ‖P w μ x - 1‖ < 1 := by
      rw [eventually_all]
      intro μ
      rw [eventually_all]
      intro x
      filter_upwards [hcond μ x, hnear μ x] with w h1 h2
      exact ⟨h1, h2⟩
    filter_upwards [hall] with w hw
    funext μ x
    obtain ⟨hc, hn⟩ := hw μ x
    apply Units.ext
    have hIA : Complex.I • A w μ x = LogM (P w μ x) := by
      simp only [A, if_pos hc, X, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    simp only [moveC, Units.val_mul, expU_val, hIA, exp_LogM hn, Pi.add_apply, P]
    rw [← mul_assoc, mul_assoc (exp (Complex.I • (B₀ μ x + φ w μ x))), smul_neg,
      BakerCampbellHausdorff.exp_neg_mul_exp ℂ, mul_one]
  refine (hrel A hA0 hAan hAlie).congr ?_
  filter_upwards [hev] with w hw
  rw [hw]

/-- **A projection onto `𝔤^c`**: a `ℂ`-linear map with values in `𝔤^c` which fixes `𝔤^c`. -/
lemma exists_lieC_proj {G : GaugeGroup N} (hG : G.LieInput) :
    ∃ Pr : Mat →L[ℂ] Mat, (∀ X, Pr X ∈ G.lieC) ∧ ∀ X ∈ G.lieC, Pr X = X := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (GaugeGroup.lieCSubmodule hG)
  let P₀ : Mat →ₗ[ℂ] Mat := (GaugeGroup.lieCSubmodule hG).subtype ∘ₗ
    (GaugeGroup.lieCSubmodule hG).projectionOnto q hq
  refine ⟨LinearMap.toContinuousLinearMap P₀, fun X => ?_, fun X hX => ?_⟩
  · exact ((GaugeGroup.lieCSubmodule hG).projectionOnto q hq X).2
  · show (((GaugeGroup.lieCSubmodule hG).projectionOnto q hq X : GaugeGroup.lieCSubmodule hG) : Mat) = X
    exact congrArg Subtype.val
      (Submodule.projectionOnto_apply_left hq (⟨X, hX⟩ : GaugeGroup.lieCSubmodule hG))

open AverageHolo in
/-- **Holomorphy along the moved configurations from one holomorphy in relative coordinates**: if
`B ↦ F(e^{iPr(B)}e^{iB₀}U)` is holomorphic at `0` on the `1`-forms, `Pr` a projection onto `𝔤^c`, then
`w ↦ F(e^{i(B₀+φ(w))}U)` is holomorphic at `0` for every complex-linear `φ` with values in `𝔤^c`. -/
theorem holo_of_relative_proj {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ} [NeZero n] {E₂ : Type*}
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] (F : Config N n → E₂) (U : Config N n)
    (B₀ : Fin 4 → Site n → Mat) (hB₀ : ∀ μ x, B₀ μ x ∈ G.lieC) (Pr : Mat →L[ℂ] Mat)
    (hPr : ∀ X ∈ G.lieC, Pr X = X)
    (hrel : AnalyticAt ℂ (fun B : Fin 4 → Site n → Mat =>
      F (fun μ x => expU (Complex.I • Pr (B μ x)) * moveC U B₀ μ x)) 0)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (φ : W →L[ℂ] (Fin 4 → Site n → Mat))
    (hφ : ∀ w μ x, φ w μ x ∈ G.lieC) :
    AnalyticAt ℂ (fun w => F (moveC U (B₀ + φ w))) 0 := by
  refine holo_of_relative hG F U B₀ hB₀ φ hφ fun A hA0 hAan hAlie => ?_
  have hAa : AnalyticAt ℂ A 0 :=
    AnalyticAt.pi fun μ => AnalyticAt.pi fun x => hAan μ x
  have hcomp := AnalyticAt.comp (g := fun B : Fin 4 → Site n → Mat =>
      F (fun μ x => expU (Complex.I • Pr (B μ x)) * moveC U B₀ μ x)) (f := A) (x := (0 : W))
    (by rw [hA0]; exact hrel) hAa
  refine hcomp.congr (Filter.Eventually.of_forall fun w => ?_)
  show F (fun μ x => expU (Complex.I • Pr (A w μ x)) * moveC U B₀ μ x) =
    F (fun μ x => expU (Complex.I • A w μ x) * moveC U B₀ μ x)
  simp only [hPr _ (hAlie w _ _)]

end CoreLean.WalkFamilies
