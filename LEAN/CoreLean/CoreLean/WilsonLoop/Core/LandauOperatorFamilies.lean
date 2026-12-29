module

public import CoreLean.WilsonLoop.Core.LandauOperatorPositive
public import CoreLean.WilsonLoop.Core.LevelLinearSetting
public import CoreLean.WilsonLoop.Core.LevelOperatorsAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.AverageCovariance

/-!
# Analytic families of Landau operators, their units, and the gauge parameter of the Landau gauge

The operators `Δ'_𝖺 = DᵀD + a PᵀP`, `R` and `Δ_𝖺 = h + D R Dᵀ + b QᵀQ` of Core `def:operators`
(`constraintLaplacian`, `landauProjection`, `landauOperator`), and the gauge parameter `Δ'_𝖺⁻¹ R Dᵀ`
of the Landau gauge (`landauGaugeParameter`), are analytic along analytic families of `h`, `D`, `Q`,
`P` where `Δ'_𝖺` and `P Δ'_𝖺⁻² Pᵀ` are invertible, and have the scaling of a
change of units.  The averages `P̃_{j-1} ⋯ P̃_0` of the `0`-forms along the levels, which enter
them, are analytic in the configuration near the trivial one.

## Main statements

* `CoreLean.WilsonLoop.constraintLaplacian_smul`, `landauProjection_smul`, `landauOperator_smul`:
  the change of units `D ↦ c D`.
* `AnalyticAt.landauProjection_apply`, `AnalyticAt.landauOperator_apply`,
  `AnalyticAt.landauGaugeParameter_apply`: the analyticity.
* `CoreLean.WilsonLoop.analyticAt_seqComp_levelGaugeAverage_apply`: the averages of the `0`-forms
  are analytic along real families through `1`.

## References

* Core `def:operators`(i)–(iv), `def:landau-operators`(i), `prop:relative-average-order`;
  Supplement `S-sec:symbols` ("The operators").
-/

@[expose] public section

open LinearMap
open scoped Matrix.Norms.L2Operator Ring

noncomputable section

namespace CoreLean.WilsonLoop

section Operators

variable {X Y Ybar Z : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup Ybar] [InnerProductSpace ℝ Ybar] [FiniteDimensional ℝ Ybar]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-! ### Units -/

/-- `Δ'_𝖺` under the change of units `D ↦ c D`, `a ↦ c² a`. -/
theorem constraintLaplacian_smul (c : ℝ) (D : Y →ₗ[ℝ] X) (P : Y →ₗ[ℝ] Ybar) (a : ℝ) :
    constraintLaplacian (c • D) P (c ^ 2 * a) = c ^ 2 • constraintLaplacian D P a := by
  have hD : (c • D).adjoint = c • D.adjoint := by simp
  rw [constraintLaplacian, constraintLaplacian, hD, smul_comp, comp_smul, smul_smul, smul_add,
    smul_smul, pow_two]
  rfl

/-- The projection `R` does not depend on the units. -/
theorem landauProjection_smul {c : ℝ} (hc : c ≠ 0) (D : Y →ₗ[ℝ] X) (P : Y →ₗ[ℝ] Ybar) (a : ℝ) :
    landauProjection (c • D) P (c ^ 2 * a) = landauProjection D P a := by
  rw [landauProjection, constraintLaplacian_smul]
  exact congrArg (LinearMap.id - ·)
    (ringInverse_smul_comp_adjoint_comp_ringInverse_averageInverseSq_smul (pow_ne_zero 2 hc) _ _)

/-- The gauge parameter `λ = G'RDᵀ` of the Landau gauge under the change of units `D ↦ c D`,
`a ↦ c² a`. -/
theorem landauGaugeParameter_smul {c : ℝ} (hc : c ≠ 0) (D : Y →ₗ[ℝ] X) (P : Y →ₗ[ℝ] Ybar) (a : ℝ) :
    landauGaugeParameter (c • D) P (c ^ 2 * a) = c⁻¹ • landauGaugeParameter D P a := by
  have hD : (c • D).adjoint = c • D.adjoint := by simp
  rw [landauGaugeParameter, landauGaugeParameter, constraintLaplacian_smul,
    landauProjection_smul hc, hD, Ring.inverse_smul (pow_ne_zero 2 hc), comp_smul, comp_smul,
    smul_comp, smul_smul, show c * (c ^ 2)⁻¹ = c⁻¹ by field_simp]

/-- `Δ_𝖺` under the change of units `D ↦ c D`, `h ↦ c² h`, with the coefficients `c² a`, `c² b`. -/
theorem landauOperator_smul {c : ℝ} (hc : c ≠ 0) (h : Module.End ℝ X) (D : Y →ₗ[ℝ] X)
    (Q : X →ₗ[ℝ] Z) (P : Y →ₗ[ℝ] Ybar) (a b : ℝ) :
    landauOperator (c ^ 2 • h) (c • D) Q P (c ^ 2 * a) (c ^ 2 * b) =
      c ^ 2 • landauOperator h D Q P a b := by
  have hD : (c • D).adjoint = c • D.adjoint := by simp
  rw [landauOperator, landauOperator, landauProjection_smul hc, hD, comp_smul, comp_smul, smul_comp,
    smul_smul, smul_add, smul_add, smul_smul, ← pow_two]
  rfl

/-! ### Analyticity -/

section Analytic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {t₀ : E} {h : E → Module.End ℝ X}
  {D : E → Y →ₗ[ℝ] X} {Q : E → X →ₗ[ℝ] Z} {P : E → Y →ₗ[ℝ] Ybar} {a b : ℝ}

/-- `Δ'_𝖺` is analytic along analytic families. -/
theorem _root_.AnalyticAt.constraintLaplacian_apply
    (hD : ∀ y, AnalyticAt ℝ (fun t ↦ D t y) t₀) (hP : ∀ y, AnalyticAt ℝ (fun t ↦ P t y) t₀)
    (y : Y) : AnalyticAt ℝ (fun t ↦ constraintLaplacian (D t) (P t) a y) t₀ :=
  (AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hD) hD y).add
    ((AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hP) hP y).fun_const_smul (c := a))

/-- **`R` is analytic along analytic families** where `Δ'_𝖺` is invertible and `P` is onto. -/
theorem _root_.AnalyticAt.landauProjection_apply
    (hD : ∀ y, AnalyticAt ℝ (fun t ↦ D t y) t₀) (hP : ∀ y, AnalyticAt ℝ (fun t ↦ P t y) t₀)
    (hu : IsUnit (constraintLaplacian (D t₀) (P t₀) a)) (hs : Function.Surjective (P t₀)) (y : Y) :
    AnalyticAt ℝ (fun t ↦ landauProjection (D t) (P t) a y) t₀ := by
  have hΔ := AnalyticAt.constraintLaplacian_apply (a := a) hD hP
  have hG := AnalyticAt.linearMap_ringInverse hΔ hu
  have hM := AnalyticAt.linearMap_ringInverse (AnalyticAt.linearMap_averageInverseSq hΔ hu hP)
    (isSymmetric_constraintLaplacian.isUnit_averageInverseSq hu hs)
  exact analyticAt_const.sub (AnalyticAt.linearMap_comp hG (AnalyticAt.linearMap_comp
    (AnalyticAt.linearMap_adjoint hP) (AnalyticAt.linearMap_comp hM
      (AnalyticAt.linearMap_comp hP hG))) y)

/-- **`Δ_𝖺` is analytic along analytic families** where `Δ'_𝖺` is invertible and `P` is onto. -/
theorem _root_.AnalyticAt.landauOperator_apply
    (hh : ∀ x, AnalyticAt ℝ (fun t ↦ h t x) t₀) (hD : ∀ y, AnalyticAt ℝ (fun t ↦ D t y) t₀)
    (hQ : ∀ x, AnalyticAt ℝ (fun t ↦ Q t x) t₀) (hP : ∀ y, AnalyticAt ℝ (fun t ↦ P t y) t₀)
    (hu : IsUnit (constraintLaplacian (D t₀) (P t₀) a)) (hs : Function.Surjective (P t₀)) (x : X) :
    AnalyticAt ℝ (fun t ↦ landauOperator (h t) (D t) (Q t) (P t) a b x) t₀ :=
  ((hh x).add (AnalyticAt.linearMap_comp hD (AnalyticAt.linearMap_comp
    (AnalyticAt.landauProjection_apply hD hP hu hs) (AnalyticAt.linearMap_adjoint hD)) x)).add
    ((AnalyticAt.linearMap_comp (AnalyticAt.linearMap_adjoint hQ) hQ x).fun_const_smul (c := b))

/-- **The gauge parameter of the Landau gauge is analytic along analytic families** where `Δ'_𝖺` is
invertible and `P` is onto. -/
theorem _root_.AnalyticAt.landauGaugeParameter_apply
    (hD : ∀ y, AnalyticAt ℝ (fun t ↦ D t y) t₀) (hP : ∀ y, AnalyticAt ℝ (fun t ↦ P t y) t₀)
    (hu : IsUnit (constraintLaplacian (D t₀) (P t₀) a)) (hs : Function.Surjective (P t₀)) (x : X) :
    AnalyticAt ℝ (fun t ↦ landauGaugeParameter (D t) (P t) a x) t₀ :=
  AnalyticAt.linearMap_comp
    (AnalyticAt.linearMap_ringInverse (AnalyticAt.constraintLaplacian_apply hD hP) hu)
    (AnalyticAt.linearMap_comp (AnalyticAt.landauProjection_apply hD hP hu hs)
      (AnalyticAt.linearMap_adjoint hD)) x

end Analytic

end Operators

/-! ### The averages of the `0`-forms -/

section Averages

open _root_.CoreLean.GaugeGroup MultiscaleAverages SequenceOperators RelativeAverage

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {p₀ : E}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {h m k : ℕ} {r : ℝ} {U : E → Config N (nn h m k 0)}

/-- **The block average is holomorphic along complex families through `1`** (Core
`eq:block-average`): the transports are (`RelativeAverage.trans_analyticAt`). -/
theorem analyticAt_blockAvg_of_eq_one {n : ℕ} [NeZero n] {T : Type*} [NormedAddCommGroup T]
    [NormedSpace ℂ T] {W : T → Config N n} {t₀ : T}
    (hW : ∀ σ w, AnalyticAt ℂ (fun t ↦ ((W t σ w : GLN) : Mat)) t₀) (h1 : W t₀ = 1)
    (lam : Site n → Mat) (y : Site n) {h : ℕ} :
    AnalyticAt ℂ (fun t ↦ blockAvg (W t) lam y h) t₀ := by
  simp only [blockAvg]
  refine (Finset.analyticAt_fun_sum _ fun x _ ↦ ?_).fun_const_smul
  have hg : GoodAt (W t₀) y h := by
    rw [h1, ← oneC_eq_one]
    exact goodAt_oneC _ _
  exact SFBounds.Ad_analyticAt (trans_analyticAt W hW _ h x (hg.1 x)
    ((hg.2 x).trans (by norm_num))) analyticAt_const

/-- **The block average `Q'(W)` of the `0`-forms is holomorphic along complex families through
`1`** (Core `eq:block-average`; `analyticAt_blockAvg_of_eq_one` at every site). -/
theorem analyticAt_QpStep_apply_of_eq_one {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]
    {j : ℕ} {W : T → Config N (nn h m k j)} {t₀ : T}
    (hW : ∀ σ w, AnalyticAt ℂ (fun t ↦ ((W t σ w : GLN) : Mat)) t₀) (h1 : W t₀ = 1)
    (l : Form0 N (nn h m k j)) : AnalyticAt ℂ (fun t ↦ QpStep h m k j (W t) l) t₀ :=
  analyticAt_pi_iff.2 fun y ↦ analyticAt_blockAvg_of_eq_one hW h1 l (up h m k j y)

/-- **The coarse gauge average `P̃_j` is real analytic along real families through `1`** (Core
`eq:block-average`, `lem:average-domain`(ii)), `j < k`. -/
theorem analyticAt_levelGaugeAverage_apply (hr : 0 < r) (hr₁ : r ≤ 1)
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1) {j : ℕ}
    (hj : j < k) (f : LieSpace.L2 hG (Site (nn h m k j))) :
    AnalyticAt ℝ (fun p ↦ levelGaugeAverage hG h m k (Average.InBall r) Average.logU (U p) j f)
      p₀ := by
  have hc := Config.analyticAt_comp_of_forall_analyticAt
    (F := fun W ↦ (((2 * h + 1 : ℕ) : ℂ) ^ 2 • QpStep h m k j W) (LieSpace.valL2 hG _ f))
    (fun _ _ hW hW₀ ↦ (analyticAt_QpStep_apply_of_eq_one hW (hW₀.trans
      (by rw [h1, Mpow_inBall_one hj.le])) _).fun_const_smul (c := ((2 * h + 1 : ℕ) : ℂ) ^ 2))
    (analyticAt_real_Mpow_inBall_apply_of_eq_one hr hr₁ hU h1 hj.le)
  exact ((LieSpace.projL2 hG _).toContinuousLinearMap.analyticAt _).comp hc

/-- **The composite `P̃_{j-1} ⋯ P̃_0` of the averages of the `0`-forms is real analytic along real
families through `1`**, `j ≤ k`. -/
theorem analyticAt_seqComp_levelGaugeAverage_apply (hr : 0 < r) (hr₁ : r ≤ 1)
    (hU : ∀ σ w, AnalyticAt ℝ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (h1 : U p₀ = 1) {j : ℕ}
    (hj : j ≤ k) (f : LieSpace.L2 hG (Site (nn h m k 0))) :
    AnalyticAt ℝ (fun p ↦
      seqComp (levelGaugeAverage hG h m k (Average.InBall r) Average.logU (U p)) j f) p₀ := by
  induction j generalizing f with
  | zero => exact analyticAt_const
  | succ j ih =>
    exact AnalyticAt.linearMap_comp
      (analyticAt_levelGaugeAverage_apply hG hr hr₁ hU h1 (by omega)) (ih (by omega)) f

end Averages

end CoreLean.WilsonLoop
