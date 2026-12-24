module

public import CoreLean.DA4
public import CoreLean.NearActionAnalytic
public import CoreLean.LACubeTerms
public import CoreLean.HoloOsgood5
public import CoreLean.LAKActionSum

@[expose] public section

/-! # The constituents of the second kind are holomorphic jointly in the configuration and the field

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the function `𝖪_𝔠` of an action term is
`−β_j∫₀¹𝖣^a(t)dt`, a function of the configuration and of `𝓗` (`lem:direct-action`); along a family of pairs the
configuration is `e^{ia₀B}U₁` with `B` holomorphic in the parameter. The action summand of a plaquette is a holomorphic
function of the values of a configuration and their inverses (`analyticAt_actionTerm_of`, the argument of
`analyticAt_actionTerm_expMul` without its special form), so `(B, A) ↦ A(w, e^{ia₀A}e^{ia₀B}U₁)` is entire
(`analyticAt_actionW_expMul₂`), and `(B, 𝓗) ↦ KAction(e^{ia₀B}U₁; 𝓗)` is entire (`KAction_expMul_analyticAt`, the
argument of `KAction_analyticAt` with the parameter `B`).
* `analyticAt_actionTerm_of`, `analyticAt_actionW_of`, `analyticAt_actionW_expMul₂`, `KAction_expMul_analyticAt`. -/

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The action summand of a plaquette is holomorphic in the values of a configuration and their inverses.** -/
theorem analyticAt_actionTerm_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {W : E → Config N n} {p₀ : E}
    (hW : ∀ μ x, AnalyticAt ℂ (fun p => ((W p μ x : GLN) : Mat)) p₀)
    (hWi : ∀ μ x, AnalyticAt ℂ (fun p => (((W p μ x)⁻¹ : GLN) : Mat)) p₀) (μ ν : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun p => actionTerm (W p) μ ν x) p₀ := by
  have hP : ∀ p, ((plaq (W p) μ ν x : GLN) : Mat) = (W p μ x : Mat) * (W p ν (x + unit n μ) : Mat) *
      (((W p μ (x + unit n ν))⁻¹ : GLN) : Mat) * (((W p ν x)⁻¹ : GLN) : Mat) := fun p => by
    rw [plaq_eq]; simp only [Units.val_mul]
  have hPi : ∀ p, (((plaq (W p) μ ν x)⁻¹ : GLN) : Mat) = (W p ν x : Mat) * (W p μ (x + unit n ν) : Mat) *
      (((W p ν (x + unit n μ))⁻¹ : GLN) : Mat) * (((W p μ x)⁻¹ : GLN) : Mat) := fun p => by
    rw [plaq_eq]; simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, mul_assoc]
  have h1 : AnalyticAt ℂ (fun p => (W p μ x : Mat) * (W p ν (x + unit n μ) : Mat) *
      (((W p μ (x + unit n ν))⁻¹ : GLN) : Mat) * (((W p ν x)⁻¹ : GLN) : Mat)) p₀ :=
    (((hW μ x).mul (hW ν _)).mul (hWi μ _)).mul (hWi ν x)
  have h2 : AnalyticAt ℂ (fun p => (W p ν x : Mat) * (W p μ (x + unit n ν) : Mat) *
      (((W p ν (x + unit n μ))⁻¹ : GLN) : Mat) * (((W p μ x)⁻¹ : GLN) : Mat)) p₀ :=
    (((hW ν x).mul (hW μ _)).mul (hWi ν _)).mul (hWi μ x)
  have e : (fun p => actionTerm (W p) μ ν x) = fun p => 1 - ntrL ((1 / 2 : ℂ) •
      ((W p μ x : Mat) * (W p ν (x + unit n μ) : Mat) * (((W p μ (x + unit n ν))⁻¹ : GLN) : Mat) *
        (((W p ν x)⁻¹ : GLN) : Mat) + (W p ν x : Mat) * (W p μ (x + unit n ν) : Mat) *
        (((W p ν (x + unit n μ))⁻¹ : GLN) : Mat) * (((W p μ x)⁻¹ : GLN) : Mat))) := funext fun p => by
    unfold actionTerm reW
    rw [hP, hPi, ntrL_apply]
  have h3 : AnalyticAt ℂ (fun p => (1 / 2 : ℂ) •
      ((W p μ x : Mat) * (W p ν (x + unit n μ) : Mat) * (((W p μ (x + unit n ν))⁻¹ : GLN) : Mat) *
        (((W p ν x)⁻¹ : GLN) : Mat) + (W p ν x : Mat) * (W p μ (x + unit n ν) : Mat) *
        (((W p ν (x + unit n μ))⁻¹ : GLN) : Mat) * (((W p μ x)⁻¹ : GLN) : Mat))) p₀ :=
    (analyticAt_const (v := (1 / 2 : ℂ))).smul (h1.add h2)
  rw [e]
  exact analyticAt_const.sub ((ntrL.analyticAt _).comp h3)

/-- **The weighted action is holomorphic in the values of a configuration and their inverses.** -/
theorem analyticAt_actionW_of {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {W : E → Config N n} {p₀ : E}
    (hW : ∀ μ x, AnalyticAt ℂ (fun p => ((W p μ x : GLN) : Mat)) p₀)
    (hWi : ∀ μ x, AnalyticAt ℂ (fun p => (((W p μ x)⁻¹ : GLN) : Mat)) p₀) (h : Site n → ℝ) :
    AnalyticAt ℂ (fun p => actionW h (W p)) p₀ := by
  unfold actionW
  refine Finset.analyticAt_fun_sum _ fun x _ => Finset.analyticAt_fun_sum _ fun μ _ =>
    Finset.analyticAt_fun_sum _ fun ν _ => ?_
  split_ifs
  · exact analyticAt_const.mul (analyticAt_actionTerm_of hW hWi μ ν x)
  · exact analyticAt_const

/-- **`(B, A) ↦ A(w, e^{iaA}e^{iaB}U₁)` is entire.** -/
theorem analyticAt_actionW_expMul₂ (a : ℂ) (h : Site n → ℝ) (U₁ : Config N n) (q₀ : Form1 N n × Form1 N n) :
    AnalyticAt ℂ (fun q : Form1 N n × Form1 N n => actionW h (expMul a q.2 (expMul a q.1 U₁))) q₀ := by
  have hco : ∀ (μ : Fin 4) (x : Site n), AnalyticAt ℂ (fun q : Form1 N n × Form1 N n => q.1 μ x) q₀ ∧
      AnalyticAt ℂ (fun q : Form1 N n × Form1 N n => q.2 μ x) q₀ := fun μ x =>
    ⟨(((ContinuousLinearMap.proj x).comp (ContinuousLinearMap.proj μ)).comp
        (ContinuousLinearMap.fst ℂ (Form1 N n) (Form1 N n))).analyticAt q₀,
      (((ContinuousLinearMap.proj x).comp (ContinuousLinearMap.proj μ)).comp
        (ContinuousLinearMap.snd ℂ (Form1 N n) (Form1 N n))).analyticAt q₀⟩
  have hexp : ∀ {f : Form1 N n × Form1 N n → Mat}, AnalyticAt ℂ f q₀ → AnalyticAt ℂ (fun q => NormedSpace.exp (f q)) q₀ :=
    fun {f} hf => (NormedSpace.exp_analytic (𝕂 := ℂ) (f q₀)).comp hf
  refine analyticAt_actionW_of (fun μ x => ?_) (fun μ x => ?_) h
  · simp only [expMul, Units.val_mul, expU_val]
    exact (hexp ((hco μ x).2.const_smul (c := I * a))).mul
      ((hexp ((hco μ x).1.const_smul (c := I * a))).mul analyticAt_const)
  · have e : (fun q : Form1 N n × Form1 N n => (((expMul a q.2 (expMul a q.1 U₁) μ x)⁻¹ : GLN) : Mat)) =
        fun q => (((U₁ μ x)⁻¹ : GLN) : Mat) * NormedSpace.exp (-((I * a) • q.1 μ x)) *
          NormedSpace.exp (-((I * a) • q.2 μ x)) := funext fun q => by
      simp only [expMul, _root_.mul_inv_rev, Units.val_mul, expU_inv, expU_val, mul_assoc]
    rw [e]
    exact (analyticAt_const.mul (hexp ((hco μ x).1.const_smul (c := I * a)).neg)).mul
      (hexp ((hco μ x).2.const_smul (c := I * a)).neg)

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex

/-- **`(B, 𝓗) ↦ 𝖪_𝔠(e^{ia₀B}U₁; 𝓗)` is entire** for a constituent of the second kind (see the module documentation). -/
theorem KAction_expMul_analyticAt {S : SeqDom} {n : ℕ} (β : ℝ) (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ)
    (z : Site (SequenceAverages.N0 S)) (i : GIdx S n) (U₁ : Config N (SequenceAverages.N0 S))
    (q₀ : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun q : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      KAction β φ j z i (expMul (a0 S : ℂ) q.1 U₁) q.2) q₀ := by
  set wt : Site (SequenceAverages.N0 S) → ℝ := fun x => φ x * hBase S.L j z x with hwt
  set Gf : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ :=
    fun q => actionW wt (expMul (a0 S : ℂ) q.2 (expMul (a0 S : ℂ) q.1 U₁)) with hGf
  have hGa : AnalyticOnNhd ℂ Gf Set.univ := fun q _ => analyticAt_actionW_expMul₂ (a0 S : ℂ) wt U₁ q
  set Ψ : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) × ℂ → ℂ := fun r =>
    fderiv ℂ Gf (r.1.1, r.2 • r.1.2) ((0 : Form1 N (SequenceAverages.N0 S)),
      (fun μ y => ((zetaSite i y : ℝ) : ℂ) • r.1.2 μ y : Form1 N (SequenceAverages.N0 S))) with hΨ
  have hΨd : ∀ r, DifferentiableAt ℂ Ψ r := fun r => by
    have h1 : Differentiable ℂ (fderiv ℂ Gf) := fun q => (hGa.fderiv q (Set.mem_univ _)).differentiableAt
    have h2 : Differentiable ℂ (fun r : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) × ℂ =>
        ((r.1.1, r.2 • r.1.2) : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))) := by fun_prop
    have h3 : Differentiable ℂ (fun r : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) × ℂ =>
        (((0 : Form1 N (SequenceAverages.N0 S)),
          (fun μ y => ((zetaSite i y : ℝ) : ℂ) • r.1.2 μ y : Form1 N (SequenceAverages.N0 S))) : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))) := by fun_prop
    exact ((h1.comp h2) r).clm_apply (h3 r)
  have hΨa : AnalyticOnNhd ℂ Ψ Set.univ :=
    HoloOsgood.analyticOnNhd_of_differentiableOn isOpen_univ fun r _ => (hΨd r).differentiableWithinAt
  -- the integrand is `Ψ`
  have hK : (fun q : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) => KAction β φ j z i (expMul (a0 S : ℂ) q.1 U₁) q.2) =
      fun q => -(β : ℂ) * ∫ t in (0 : ℝ)..1, Ψ (q, (t : ℂ)) := funext fun q => by
    unfold KAction
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    show DirectAction.Da (a0 S) wt (expMul (a0 S : ℂ) q.1 U₁) q.2 (zetaSite i) t = Ψ (q, (t : ℂ))
    rw [DirectAction.Da_eq_fderiv]
    have hz : DirectAction.zform (t : ℂ) 0 (zetaSite i) q.2 = (t : ℂ) • q.2 := by
      funext μ y; simp [DirectAction.zform]
    rw [hz]
    have hG1 := (hGa (q.1, (t : ℂ) • q.2) (Set.mem_univ _)).differentiableAt.hasFDerivAt
    have hG2 : HasFDerivAt (fun A : Form1 N (SequenceAverages.N0 S) => ((q.1, A) : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))))
        (ContinuousLinearMap.inr ℂ (Form1 N (SequenceAverages.N0 S)) (Form1 N (SequenceAverages.N0 S)))
        ((t : ℂ) • q.2) := hasFDerivAt_prodMk_right (𝕜 := ℂ) q.1 ((t : ℂ) • q.2)
    have hG3 := (hG1.comp ((t : ℂ) • q.2) hG2).fderiv
    have e : (fun A : Form1 N (SequenceAverages.N0 S) => actionW wt (expMul (a0 S : ℂ) A (expMul (a0 S : ℂ) q.1 U₁))) =
        Gf ∘ fun A => ((q.1, A) : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) := rfl
    rw [e, hG3]
    rfl
  rw [hK]
  refine AnalyticAt.mul analyticAt_const (HoloOsgood.analyticAt_of_eventually_differentiableAt
    (Filter.Eventually.of_forall fun q' => ?_))
  have hcont : Continuous (fun y : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) × ℝ => ((y.1, (y.2 : ℂ)) : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) × ℂ)) :=
    continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  have hF₁ : ContinuousOn (Function.uncurry fun (q : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) (t : ℝ) => Ψ (q, (t : ℂ)))
      (Set.univ ×ˢ Set.uIcc (0 : ℝ) 1) := fun x _ =>
    (ContinuousAt.comp (g := Ψ) (f := fun y : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) × ℝ => ((y.1, (y.2 : ℂ)) : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) × ℂ)) (hΨd _).continuousAt
        hcont.continuousAt).continuousWithinAt
  have hF₂ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableOn ℂ (fun q => Ψ (q, (t : ℂ))) Set.univ := fun t _ q _ =>
    (DifferentiableAt.comp (g := Ψ) (f := fun y : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) => (y, (t : ℂ))) q
      (hΨd _) (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt
  have hF₃ : ContinuousOn (fun x : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) × ℝ => fderiv ℂ (fun y => Ψ (y, (x.2 : ℂ))) x.1)
      (Set.univ ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have hfd : ContinuousOn (fun p => fderiv ℂ Ψ p) Set.univ := (hΨa.fderiv).continuousOn
    have e : ∀ x ∈ Set.univ ×ˢ Set.uIcc (0 : ℝ) 1, fderiv ℂ (fun y => Ψ (y, (x.2 : ℂ))) x.1 =
        (fderiv ℂ Ψ (x.1, (x.2 : ℂ))).comp (ContinuousLinearMap.inl ℂ _ ℂ) := fun x _ => by
      have h1 := (hΨd (x.1, (x.2 : ℂ))).hasFDerivAt
      have h2 : HasFDerivAt (fun y : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) => (y, (x.2 : ℂ))) (ContinuousLinearMap.inl ℂ _ ℂ) x.1 :=
        hasFDerivAt_prodMk_left (𝕜 := ℂ) x.1 (x.2 : ℂ)
      exact (h1.comp x.1 h2).fderiv
    have hc1 : ContinuousOn (fun x : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) × ℝ => fderiv ℂ Ψ (x.1, (x.2 : ℂ))) (Set.univ ×ˢ Set.uIcc (0 : ℝ) 1) :=
      ContinuousOn.comp (g := fun p => fderiv ℂ Ψ p) (f := fun y : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) × ℝ => ((y.1, (y.2 : ℂ)) : (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) × ℂ)) hfd
        hcont.continuousOn fun _ _ => Set.mem_univ _
    refine ContinuousOn.congr ?_ e
    exact hc1.clm_comp continuousOn_const
  exact (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := MeasureTheory.volume)
    Filter.univ_mem hF₁ hF₂ hF₃).differentiableAt

end RetainedSmallField

end CoreLean
