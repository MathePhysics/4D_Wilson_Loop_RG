module

public import CoreLean.PairDirichletQuadraticAnalytic
public import CoreLean.LACubeTerms
public import CoreLean.HoloOsgood5
public import CoreLean.LAKActionSum

@[expose] public section

/-! # The constituents of the second kind are holomorphic in the configuration and in the field

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the constituents of the second kind are formed
at the configuration of a pair which depends holomorphically on a parameter. The action of a plaquette is a polynomial in
the values of the configuration and of their inverses:
* `val_family_analyticAt`, `hol_family_analyticAt`, `actionTerm_family_analyticAt`, `actionW_family_analyticAt`: along a
  family of configurations whose values and inverse values are holomorphic, the transports along paths and the weighted
  action are holomorphic;
* `expMul_moved_family_analyticAt`: the family `(p, A) ↦ e^{iaA}V(p)` has holomorphic values and inverse values;
* `analyticAt_integral01`: `x ↦ ∫₀¹Ψ(x, t) dt` is holomorphic on an open set on which `Ψ` is holomorphic for all `t`;
* `KAction_family_analyticAt`: `𝖪_𝔠 = −β_j∫₀¹𝖣^a(t) dt` is holomorphic jointly in the parameter of the configuration and
  in the field (its integrand is the partial derivative in the field of the holomorphic `(p, A) ↦ A(w, e^{ia₀A}V(p))`,
  `partial_fderiv_joint_analyticAt`).
* `val_family_analyticAt`, `hol_family_analyticAt`, `actionTerm_family_analyticAt`, `actionW_family_analyticAt`,
  `expMul_moved_family_analyticAt`, `analyticAt_integral01`, `KAction_family_analyticAt`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

section Family

variable {N n : ℕ} [NeZero n] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The values of a family on a bond and their inverses are holomorphic.** -/
theorem val_family_analyticAt (V : P → Config N n) {p₀ : P}
    (hV : ∀ μ x, AnalyticAt ℂ (fun p => ((V p μ x : GLN) : Mat)) p₀)
    (hVi : ∀ μ x, AnalyticAt ℂ (fun p => (((V p μ x)⁻¹ : GLN) : Mat)) p₀) (b : Bond n) :
    AnalyticAt ℂ (fun p => (((V p).val b : GLN) : Mat)) p₀ ∧
      AnalyticAt ℂ (fun p => ((((V p).val b)⁻¹ : GLN) : Mat)) p₀ := by
  unfold Config.val
  cases hb : b.pos
  · simp only [Bool.false_eq_true, if_false, inv_inv]
    exact ⟨hVi _ _, hV _ _⟩
  · simp only [if_true]
    exact ⟨hV _ _, hVi _ _⟩

/-- **The transports of a family along a path and their inverses are holomorphic.** -/
theorem hol_family_analyticAt (V : P → Config N n) {p₀ : P}
    (hV : ∀ μ x, AnalyticAt ℂ (fun p => ((V p μ x : GLN) : Mat)) p₀)
    (hVi : ∀ μ x, AnalyticAt ℂ (fun p => (((V p μ x)⁻¹ : GLN) : Mat)) p₀) (γ : List (Bond n)) :
    AnalyticAt ℂ (fun p => (((V p).hol γ : GLN) : Mat)) p₀ ∧
      AnalyticAt ℂ (fun p => ((((V p).hol γ)⁻¹ : GLN) : Mat)) p₀ := by
  induction γ with
  | nil =>
    simp only [Config.hol, List.map_nil, List.prod_nil, inv_one, Units.val_one]
    exact ⟨analyticAt_const, analyticAt_const⟩
  | cons b γ ih =>
    obtain ⟨h1, h2⟩ := val_family_analyticAt V hV hVi b
    simp only [Config.hol, List.map_cons, List.prod_cons, mul_inv_rev, Units.val_mul] at ih ⊢
    exact ⟨h1.mul ih.1, ih.2.mul h2⟩

/-- **The action term of a plaquette of a family is holomorphic.** -/
theorem actionTerm_family_analyticAt (V : P → Config N n) {p₀ : P}
    (hV : ∀ μ x, AnalyticAt ℂ (fun p => ((V p μ x : GLN) : Mat)) p₀)
    (hVi : ∀ μ x, AnalyticAt ℂ (fun p => (((V p μ x)⁻¹ : GLN) : Mat)) p₀) (μ ν : Fin 4) (x : Site n) :
    AnalyticAt ℂ (fun p => actionTerm (V p) μ ν x) p₀ := by
  obtain ⟨h1, h2⟩ := hol_family_analyticAt V hV hVi (plaqPath μ ν x)
  unfold actionTerm reW plaq
  have hntr : ∀ {f : P → Mat}, AnalyticAt ℂ f p₀ → AnalyticAt ℂ (fun p => ntr (f p)) p₀ :=
    fun hf => (ntrL.analyticAt _).comp hf
  exact analyticAt_const.sub (hntr ((h1.add h2).const_smul (c := (1 / 2 : ℂ))))

/-- **The weighted action of a family is holomorphic.** -/
theorem actionW_family_analyticAt (h : Site n → ℝ) (V : P → Config N n) {p₀ : P}
    (hV : ∀ μ x, AnalyticAt ℂ (fun p => ((V p μ x : GLN) : Mat)) p₀)
    (hVi : ∀ μ x, AnalyticAt ℂ (fun p => (((V p μ x)⁻¹ : GLN) : Mat)) p₀) :
    AnalyticAt ℂ (fun p => actionW h (V p)) p₀ := by
  unfold actionW
  refine Finset.analyticAt_fun_sum _ fun x _ => Finset.analyticAt_fun_sum _ fun μ _ =>
    Finset.analyticAt_fun_sum _ fun ν _ => ?_
  split_ifs
  · exact analyticAt_const.mul (actionTerm_family_analyticAt V hV hVi μ ν x)
  · exact analyticAt_const

/-- **The moved family `(p, A) ↦ e^{iaA}V(p)` has holomorphic values and inverse values.** -/
theorem expMul_moved_family_analyticAt (a : ℂ) (V : P → Config N n) {p₀ : P} (A₀ : Form1 N n)
    (hV : ∀ μ x, AnalyticAt ℂ (fun p => ((V p μ x : GLN) : Mat)) p₀)
    (hVi : ∀ μ x, AnalyticAt ℂ (fun p => (((V p μ x)⁻¹ : GLN) : Mat)) p₀) :
    (∀ μ x, AnalyticAt ℂ (fun q : P × Form1 N n => ((expMul a q.2 (V q.1) μ x : GLN) : Mat)) (p₀, A₀)) ∧
      ∀ μ x, AnalyticAt ℂ (fun q : P × Form1 N n => (((expMul a q.2 (V q.1) μ x)⁻¹ : GLN) : Mat)) (p₀, A₀) := by
  have hc : ∀ μ x, AnalyticAt ℂ (fun q : P × Form1 N n => q.2 μ x) (p₀, A₀) := fun μ x =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => Mat) x).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → Mat) μ).comp
        (ContinuousLinearMap.snd ℂ P (Form1 N n)))).analyticAt _
  refine ⟨fun μ x => ?_, fun μ x => ?_⟩
  · have e1 : AnalyticAt ℂ (fun q : P × Form1 N n => NormedSpace.exp ((Complex.I * a) • q.2 μ x)) (p₀, A₀) :=
      (NormedSpace.exp_analytic _).comp ((hc μ x).const_smul (c := Complex.I * a))
    have e2 : AnalyticAt ℂ (fun q : P × Form1 N n => ((V q.1 μ x : GLN) : Mat)) (p₀, A₀) :=
      AnalyticAt.comp_of_eq (g := fun p => ((V p μ x : GLN) : Mat)) (f := fun q : P × Form1 N n => q.1) (hV μ x)
        analyticAt_fst rfl
    simp only [expMul, Units.val_mul, expU_val]
    exact e1.mul e2
  · have e1 : AnalyticAt ℂ (fun q : P × Form1 N n => (((V q.1 μ x)⁻¹ : GLN) : Mat)) (p₀, A₀) :=
      AnalyticAt.comp_of_eq (g := fun p => (((V p μ x)⁻¹ : GLN) : Mat)) (f := fun q : P × Form1 N n => q.1)
        (hVi μ x) analyticAt_fst rfl
    have e2 : AnalyticAt ℂ (fun q : P × Form1 N n => NormedSpace.exp (-((Complex.I * a) • q.2 μ x))) (p₀, A₀) :=
      (NormedSpace.exp_analytic _).comp ((hc μ x).const_smul (c := Complex.I * a)).neg
    simp only [expMul, mul_inv_rev, Units.val_mul, expU_inv, expU_val]
    exact e1.mul e2

end Family

/-- **`x ↦ ∫₀¹Ψ(x, t) dt` is holomorphic** at the points of an open set on which `Ψ` is holomorphic for all `t`. -/
theorem analyticAt_integral01 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {O : Set E} (hO : IsOpen O) {Ψ : E × ℂ → ℂ} (hΨ : ∀ x ∈ O, ∀ t : ℂ, AnalyticAt ℂ Ψ (x, t)) {x₀ : E}
    (hx₀ : x₀ ∈ O) : AnalyticAt ℂ (fun x => ∫ t in (0 : ℝ)..1, Ψ (x, (t : ℂ))) x₀ := by
  have hΨd : ∀ x ∈ O, ∀ t : ℂ, DifferentiableAt ℂ Ψ (x, t) := fun x hx t => (hΨ x hx t).differentiableAt
  have hOC : IsOpen (O ×ˢ (Set.univ : Set ℂ)) := hO.prod isOpen_univ
  have hΨa : AnalyticOnNhd ℂ Ψ (O ×ˢ (Set.univ : Set ℂ)) := fun p hp => hΨ p.1 hp.1 p.2
  refine HoloOsgood.analyticAt_of_eventually_differentiableAt ?_
  filter_upwards [hO.mem_nhds hx₀] with x' hx'
  have hcont : Continuous (fun y : E × ℝ => ((y.1, (y.2 : ℂ)) : E × ℂ)) :=
    continuous_fst.prodMk (Complex.continuous_ofReal.comp continuous_snd)
  have hF₁ : ContinuousOn (Function.uncurry fun (x : E) (t : ℝ) => Ψ (x, (t : ℂ))) (O ×ˢ Set.uIcc (0 : ℝ) 1) :=
    fun y hy => (ContinuousAt.comp (g := Ψ) (f := fun y : E × ℝ => ((y.1, (y.2 : ℂ)) : E × ℂ))
      (hΨd _ hy.1 _).continuousAt hcont.continuousAt).continuousWithinAt
  have hF₂ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, DifferentiableOn ℂ (fun x => Ψ (x, (t : ℂ))) O := fun t _ x hx =>
    (DifferentiableAt.comp (g := Ψ) (f := fun y : E => (y, (t : ℂ))) x (hΨd _ hx _)
      (differentiableAt_id.prodMk (differentiableAt_const _))).differentiableWithinAt
  have hF₃ : ContinuousOn (fun y : E × ℝ => fderiv ℂ (fun z => Ψ (z, (y.2 : ℂ))) y.1) (O ×ˢ Set.uIcc (0 : ℝ) 1) := by
    have hfd : ContinuousOn (fun p => fderiv ℂ Ψ p) (O ×ˢ (Set.univ : Set ℂ)) := (hΨa.fderiv).continuousOn
    have e : ∀ y ∈ O ×ˢ Set.uIcc (0 : ℝ) 1, fderiv ℂ (fun z => Ψ (z, (y.2 : ℂ))) y.1 =
        (fderiv ℂ Ψ (y.1, (y.2 : ℂ))).comp (ContinuousLinearMap.inl ℂ E ℂ) := fun y hy => by
      have h1 := (hΨd _ hy.1 (y.2 : ℂ)).hasFDerivAt
      have h2 : HasFDerivAt (fun z : E => (z, (y.2 : ℂ))) (ContinuousLinearMap.inl ℂ E ℂ) y.1 :=
        hasFDerivAt_prodMk_left (𝕜 := ℂ) y.1 (y.2 : ℂ)
      exact (h1.comp y.1 h2).fderiv
    have hc1 : ContinuousOn (fun y : E × ℝ => fderiv ℂ Ψ (y.1, (y.2 : ℂ))) (O ×ˢ Set.uIcc (0 : ℝ) 1) :=
      ContinuousOn.comp (g := fun p => fderiv ℂ Ψ p) (f := fun y : E × ℝ => ((y.1, (y.2 : ℂ)) : E × ℂ)) hfd
        hcont.continuousOn fun y hy => ⟨hy.1, Set.mem_univ _⟩
    refine ContinuousOn.congr ?_ e
    exact hc1.clm_comp continuousOn_const
  exact (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := MeasureTheory.volume)
    (hO.mem_nhds hx') hF₁ hF₂ hF₃).differentiableAt

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete RetainedVariational

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- **The constituent of the second kind is holomorphic jointly in the parameter of a family of configurations and in
the field** (see the module documentation). -/
theorem KAction_family_analyticAt {S : SeqDom} {n : ℕ} (β : ℝ) (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ)
    (z : Site (SequenceAverages.N0 S)) (i : GIdx S n) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] (V : P → Config N (SequenceAverages.N0 S)) {O : Set P} (hO : IsOpen O)
    (hV : ∀ p ∈ O, ∀ μ x, AnalyticAt ℂ (fun p' => ((V p' μ x : GLN) : Mat)) p)
    (hVi : ∀ p ∈ O, ∀ μ x, AnalyticAt ℂ (fun p' => (((V p' μ x)⁻¹ : GLN) : Mat)) p) {p₀ : P} (hp₀ : p₀ ∈ O)
    (H₀ : Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun q : P × Form1 N (SequenceAverages.N0 S) => KAction β φ j z i (V q.1) q.2) (p₀, H₀) := by
  set wt : Site (SequenceAverages.N0 S) → ℝ := fun x => φ x * hBase S.L j z x with hwt
  set g : P × Form1 N (SequenceAverages.N0 S) → ℂ := fun q => actionW wt (expMul (a0 S : ℂ) q.2 (V q.1)) with hgd
  have hg : ∀ q : P × Form1 N (SequenceAverages.N0 S), q.1 ∈ O → AnalyticAt ℂ g q := fun q hq => by
    obtain ⟨h1, h2⟩ := expMul_moved_family_analyticAt (a := (a0 S : ℂ)) (V := V) (A₀ := q.2) (hV q.1 hq) (hVi q.1 hq)
    exact actionW_family_analyticAt wt (fun q' : P × Form1 N (SequenceAverages.N0 S) => expMul (a0 S : ℂ) q'.2 (V q'.1))
      h1 h2
  set Ψ : (P × Form1 N (SequenceAverages.N0 S)) × ℂ → ℂ := fun r =>
    fderiv ℂ (fun A => g (r.1.1, A)) (r.2 • r.1.2) (fun μ y => ((zetaSite i y : ℝ) : ℂ) • r.1.2 μ y) with hΨd
  have hΨ : ∀ x ∈ O ×ˢ (Set.univ : Set (Form1 N (SequenceAverages.N0 S))), ∀ t : ℂ, AnalyticAt ℂ Ψ (x, t) := by
    intro x hx t
    have hpart := WalkLocal.partial_fderiv_joint_analyticAt (f := g) (hg (x.1, t • x.2) hx.1)
    have hin : AnalyticAt ℂ (fun r : (P × Form1 N (SequenceAverages.N0 S)) × ℂ => (r.1.1, r.2 • r.1.2)) (x, t) :=
      (analyticAt_fst.comp analyticAt_fst).prod (analyticAt_snd.smul (analyticAt_snd.comp analyticAt_fst))
    have hD := AnalyticAt.comp_of_eq (g := fun q : P × Form1 N (SequenceAverages.N0 S) =>
      fderiv ℂ (fun b => g (q.1, b)) q.2) hpart hin rfl
    have hv : AnalyticAt ℂ (fun r : (P × Form1 N (SequenceAverages.N0 S)) × ℂ =>
        (fun μ y => ((zetaSite i y : ℝ) : ℂ) • r.1.2 μ y : Form1 N (SequenceAverages.N0 S))) (x, t) := by
      have hl : Differentiable ℂ (fun r : (P × Form1 N (SequenceAverages.N0 S)) × ℂ =>
          (fun μ y => ((zetaSite i y : ℝ) : ℂ) • r.1.2 μ y : Form1 N (SequenceAverages.N0 S))) := by fun_prop
      set L : ((P × Form1 N (SequenceAverages.N0 S)) × ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S) :=
        { toFun := fun r => fun μ y => ((zetaSite i y : ℝ) : ℂ) • r.1.2 μ y
          map_add' := fun r r' => by funext μ y; simp [smul_add]
          map_smul' := fun c r => by funext μ y; simp [smul_comm c]
          cont := hl.continuous } with hLd
      exact L.analyticAt _
    exact hD.clm_apply hv
  have hK : (fun q : P × Form1 N (SequenceAverages.N0 S) => KAction β φ j z i (V q.1) q.2) =
      fun q => -(β : ℂ) * ∫ t in (0 : ℝ)..1, Ψ (q, (t : ℂ)) := funext fun q => by
    unfold KAction
    congr 1
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [DirectAction.Da_eq_fderiv]
    have hz : DirectAction.zform (t : ℂ) 0 (zetaSite i) q.2 = (t : ℂ) • q.2 := by
      funext μ y; simp [DirectAction.zform]
    rw [hz]
  rw [hK]
  exact analyticAt_const.mul (analyticAt_integral01 (hO.prod isOpen_univ) hΨ ⟨hp₀, Set.mem_univ _⟩)

end RetainedSmallField
end CoreLean
