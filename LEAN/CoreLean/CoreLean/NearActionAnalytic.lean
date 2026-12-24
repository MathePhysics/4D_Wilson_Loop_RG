module

public import CoreLean.CubicGradient
public import CoreLean.NearActionTerm

@[expose] public section

/-! # The action terms are holomorphic

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "The action terms": "The function `G_z` is holomorphic".

The summand of one plaquette of `e^{iaA}𝐔` is a holomorphic function of `A` (`analyticAt_actionTerm_expMul`, the
argument of `analyticAt_action_expMul` for one summand), and so is the weighted action (`analyticAt_actionW_expMul`).
* `analyticAt_actionTerm_expMul`, `analyticAt_actionW_expMul`. -/

open Matrix Complex BakerCampbellHausdorff
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The summand of one plaquette is holomorphic.** -/
theorem analyticAt_actionTerm_expMul (U : Config N n) (A₀ : Form1 N n) (μ ν : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun A : Form1 N n => actionTerm (expMul a A U) μ ν x) A₀ := by
  simp only [actionTerm, reW, ntr_smul, ntr_add']
  have hP : ∀ A : Form1 N n, ((plaq (expMul a A U) μ ν x : GLN) : Mat) =
      NormedSpace.exp ((I * a) • A μ x) * NormedSpace.exp ((I * a) • Ad (U μ x) (A ν (x + unit n μ))) *
        (plaq U μ ν x : Mat) * NormedSpace.exp ((I * a) • Ad (U ν x) (-A μ (x + unit n ν))) *
        NormedSpace.exp ((I * a) • -A ν x) := fun A => by
    have := (plaq_expMul_smul a A U μ ν x 1).1
    simpa only [one_smul] using this
  have hPi : ∀ A : Form1 N n, (((plaq (expMul a A U) μ ν x)⁻¹ : GLN) : Mat) =
      NormedSpace.exp (-((I * a) • -A ν x)) *
        NormedSpace.exp (-((I * a) • Ad (U ν x) (-A μ (x + unit n ν)))) *
        ((plaq U μ ν x)⁻¹ : GLN) * NormedSpace.exp (-((I * a) • Ad (U μ x) (A ν (x + unit n μ)))) *
        NormedSpace.exp (-((I * a) • A μ x)) := fun A => by
    have := (plaq_expMul_smul a A U μ ν x 1).2
    simpa only [one_smul] using this
  simp only [hP, hPi]
  have hc1 := analyticAt_exp_comp ((analyticAt_coord μ x A₀).const_smul (c := I * a))
  have hc2 := analyticAt_exp_comp (analyticAt_Ad_coord (U μ x) (I * a) ν (x + unit n μ) A₀)
  have hc3 : AnalyticAt ℂ (fun A : Form1 N n =>
      NormedSpace.exp ((I * a) • Ad (U ν x) (-A μ (x + unit n ν)))) A₀ := by
    simp only [Ad_neg, smul_neg]
    exact analyticAt_exp_comp (analyticAt_Ad_coord (U ν x) (I * a) μ (x + unit n ν) A₀).neg
  have hc4 : AnalyticAt ℂ (fun A : Form1 N n => NormedSpace.exp ((I * a) • -A ν x)) A₀ :=
    analyticAt_exp_comp ((analyticAt_coord ν x A₀).neg.const_smul (c := I * a))
  have hd1 : AnalyticAt ℂ (fun A : Form1 N n => NormedSpace.exp (-((I * a) • -A ν x))) A₀ :=
    analyticAt_exp_comp ((analyticAt_coord ν x A₀).neg.const_smul (c := I * a)).neg
  have hd2 : AnalyticAt ℂ (fun A : Form1 N n =>
      NormedSpace.exp (-((I * a) • Ad (U ν x) (-A μ (x + unit n ν))))) A₀ := by
    simp only [Ad_neg, smul_neg, neg_neg]
    exact analyticAt_exp_comp (analyticAt_Ad_coord (U ν x) (I * a) μ (x + unit n ν) A₀)
  have hd3 := analyticAt_exp_comp (analyticAt_Ad_coord (U μ x) (I * a) ν (x + unit n μ) A₀).neg
  have hd4 := analyticAt_exp_comp ((analyticAt_coord μ x A₀).const_smul (c := I * a)).neg
  have hntr : ∀ {f : Form1 N n → Mat}, AnalyticAt ℂ f A₀ → AnalyticAt ℂ (fun A => ntr (f A)) A₀ :=
    fun hf => (ntrL.analyticAt _).comp hf
  exact analyticAt_const.sub (analyticAt_const.mul
    ((hntr ((((hc1.mul hc2).mul analyticAt_const).mul hc3).mul hc4)).add
      (hntr ((((hd1.mul hd2).mul analyticAt_const).mul hd3).mul hd4))))

/-- **`A ↦ A(h, e^{iaA}𝐔)` is holomorphic.** -/
theorem analyticAt_actionW_expMul (h : Site n → ℝ) (U : Config N n) (A₀ : Form1 N n) :
    AnalyticAt ℂ (fun A : Form1 N n => actionW h (expMul a A U)) A₀ := by
  unfold actionW
  refine Finset.analyticAt_fun_sum _ fun x _ => Finset.analyticAt_fun_sum _ fun μ _ =>
    Finset.analyticAt_fun_sum _ fun ν _ => ?_
  split_ifs
  · exact analyticAt_const.mul (analyticAt_actionTerm_expMul a U A₀ μ ν x)
  · exact analyticAt_const

end CoreLean

end
