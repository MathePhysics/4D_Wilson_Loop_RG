module

public import CoreLean.WilsonLoop.Core.BaseOperatorsPairData
public import CoreLean.WilsonLoop.Core.FlowStepCurve
public import CoreLean.WilsonLoop.Core.FlowSteps
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeContinuation
public import CoreLean.WilsonLoop.Core.StepPointBounds

/-!
# The objects of a step of the flow along holomorphic families

The form of a configuration relative to another, the data on the path of the flow, the minimiser at them,
the derivative of the axial gauge, the constraint field of two maps of data, and the lift `H₁` at a base are
holomorphic along a family whose members depend holomorphically on a parameter, at a parameter where
they are defined (Core, `lem:collar-flow`, "holomorphic in the parameters").  The parameter is in any
complex normed space.

## Main statements

* `CoreLean.WilsonLoop.analyticAt_logForm`.
* `CoreLean.WilsonLoop.FlowArgument.analyticAt_dataAt`.
* `CoreLean.WilsonLoop.DomainSeq.analyticAt_minimiserAt`.
* `CoreLean.WilsonLoop.LocalisedSetting.analyticAt_lift`.
* `CoreLean.WilsonLoop.LocalisedSetting.analyticAt_dataConstraint`.
* `CoreLean.WilsonLoop.LocalisedSetting.exists_analyticAt_moveGaugeDeriv`.

## References

* Core `lem:collar-flow`, `lem:complex-minimisers`, `eq:constraint-field`, `def:landau-operators`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Blocks SequenceAverages SequenceIndex SequenceOperators PairConcrete RetainedGauge
  RetainedVariational SmallFieldBlocks WalkLocal BlockFormDirichlet SFBounds Filter Lattices SeqDom

variable {N : ℕ} {S : Scales} {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {q₀ : 𝓔}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The exponential of a holomorphic family is holomorphic. -/
theorem analyticAt_expU_family {f : 𝓔 → Mat} (hf : AnalyticAt ℂ f q₀) :
    AnalyticAt ℂ (fun q ↦ (expU (f q) : Mat)) q₀ :=
  (NormedSpace.exp_analytic (𝕂 := ℂ) (f q₀)).comp_of_eq hf rfl

/-- **The form of a configuration relative to another is holomorphic in both**, where they are near. -/
theorem analyticAt_logForm {U W : 𝓔 → Config N S.size} {μ : Fin 4} {x : Site S.size}
    (hU : AnalyticAt ℂ (fun q ↦ (U q μ x : Mat)) q₀) (hW : AnalyticAt ℂ (fun q ↦ (W q μ x : Mat)) q₀)
    (h : ‖((W q₀ μ x * (U q₀ μ x)⁻¹ : (Mat)ˣ) : Mat) - 1‖ < 1) :
    AnalyticAt ℂ (fun q ↦ logForm (U q) (W q) μ x) q₀ := by
  have h₁ : AnalyticAt ℂ (fun q ↦ ((W q μ x * (U q μ x)⁻¹ : (Mat)ˣ) : Mat)) q₀ := by
    simp only [Units.val_mul]
    exact hW.fun_mul (AnalyticAt.val_units_inv hU)
  exact (((analyticOnNhd_LogM _ h).comp_of_eq h₁ rfl).fun_const_smul (c := -Complex.I)).fun_const_smul
    (c := (S.spacing 0 : ℂ)⁻¹)

/-- **The data on the path of the flow are holomorphic in the argument and in the parameter `s`**, at a
bond at which the average is defined. -/
theorem FlowArgument.analyticAt_dataAt {I : 𝓔 → FlowArgument N S} {s : 𝓔 → ℂ} {i : ℕ} (hi : i ≤ S.k)
    {b : Fin 4 × Site (S.cellNum i)} (hE : AnalyticAt ℂ (fun q ↦ (I q).exponent i b.1 b.2) q₀)
    (hs : AnalyticAt ℂ s q₀)
    (hdef : S.IsAverageDefined i hi (expMul (S.spacing 0 : ℂ) (s q₀ • (I q₀).move) (I q₀).config) b)
    (hmove : ∀ b' ∈ bondsIn (S.bondCells hi b), AnalyticAt ℂ (fun q ↦ (I q).move b'.1 b'.2) q₀)
    (hconf : ∀ b' ∈ bondsIn (S.bondCells hi b),
      AnalyticAt ℂ (fun q ↦ ((I q).config b'.1 b'.2 : Mat)) q₀) :
    AnalyticAt ℂ (fun q ↦ ((I q).dataAt (s q) i b.1 b.2 : Mat)) q₀ := by
  have h₁ : AnalyticAt ℂ (fun q ↦ (S.complexAverage i hi
      (expMul (S.spacing 0 : ℂ) (s q • (I q).move) (I q).config) b.1 b.2 : Mat)) q₀ := by
    refine Scales.IsAverageDefined.analyticAt
      (U := fun q ↦ expMul (S.spacing 0 : ℂ) (s q • (I q).move) (I q).config) hdef fun b' hb' ↦ ?_
    have h₂ : AnalyticAt ℂ (fun q ↦ (Complex.I * (S.spacing 0 : ℂ)) • (s q • (I q).move b'.1 b'.2)) q₀ :=
      (hs.fun_smul (hmove b' hb')).fun_const_smul
    have h₃ := (analyticAt_expU_family h₂).fun_mul (hconf b' hb')
    exact h₃
  have h₄ : AnalyticAt ℂ (fun q ↦ s q • (Complex.I • (I q).exponent i b.1 b.2)) q₀ :=
    hs.fun_smul hE.fun_const_smul
  refine ((analyticAt_expU_family h₄).fun_mul h₁).congr (.of_forall fun q ↦ ?_)
  beta_reduce
  rw [FlowArgument.dataAt, Units.val_mul, Scales.complexAverages_of_le _ hi]

variable [NeZero N] {G : GaugeGroup N} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

/-- **The minimiser at complex data is holomorphic in the data**, where it is defined. -/
theorem DomainSeq.analyticAt_minimiserAt [NeZero R'] {D' : DomainSeq S e' he' R'} {hG : G.LieInput}
    {Y' : Finset (Site S.size)} (hcol : D'.HasCollar Y') {a₀v : ℝ} {Z : MinimiserCentre G S}
    {V : 𝓔 → ComplexData N S} (hdef : D'.IsMinimiserAtDefined hG Y' a₀v Z (V q₀))
    (hV : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi, b ∈ S.bondsWithin i hi Y' →
      AnalyticAt ℂ (fun q ↦ (V q i b.1 b.2 : Mat)) q₀) {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn Y') :
    AnalyticAt ℂ (fun q ↦ (D'.minimiserAt hG Y' Z (V q) b.1 b.2 : Mat)) q₀ := by
  refine DomainSeq.IsComplexAxialMinimiserDefined.analyticAt
    (V := fun q ↦ (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi Y') (V q)
      Z.data.toComplex).toLayer D') hdef hcol.Ω_one_subset (fun c ↦ ?_) hb
  by_cases hc : ((c.1.2.2, D'.lbondSite c) : Fin 4 × Site (S.cellNum c.scale)) ∈
      S.bondsWithin c.scale c.2.1 Y'
  · refine (hV c.scale c.2.1 _ (D'.mem_layerBonds_lbondSite c) hc).congr (.of_forall fun q ↦ ?_)
    exact (congrArg Units.val (ComplexData.piecewise_apply_of_mem
      (B := fun i hi ↦ S.bondsWithin i hi Y') (W := V q) (W' := Z.data.toComplex) c.2.1 hc)).symm
  · refine (analyticAt_const (v := (Z.data.toComplex c.scale c.1.2.2 (D'.lbondSite c) : Mat))).congr
      (.of_forall fun q ↦ ?_)
    exact (congrArg Units.val (ComplexData.piecewise_apply_of_notMem
      (B := fun i hi ↦ S.bondsWithin i hi Y') (W := V q) (W' := Z.data.toComplex) c.2.1 hc)).symm

/-- **The lift `H₁` is holomorphic along a family of forms, currents, and data** (Core,
`def:landau-operators`), at a pair at which the operators are defined. -/
theorem HasBaseOperators.analyticAt_dirichletH1_family {S₁ : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
    {L : ℕ} {C : BaseConstants N L} {ΩD : Set (Tor (ellT S₁.L S₁.mT))}
    {U : Config N (SequenceAverages.N0 S₁)} {X J : Form1 N (SequenceAverages.N0 S₁)} {α₁ β γ : ℝ}
    (hops : HasBaseOperators hG C S₁ ΩD U X J α₁ β γ)
    {X' J' : 𝓔 → Form1 N (SequenceAverages.N0 S₁)} {d : 𝓔 → LBond S₁ → Mat} (hX₀ : X' q₀ = X)
    (hJ₀ : J' q₀ = J) (htr : ∀ q, truncD S₁ (S₁.ef ⁻¹' ΩD) (X' q) = X' q)
    (hX : AnalyticAt ℂ X' q₀) (hJ : AnalyticAt ℂ J' q₀)
    (hd : ∀ c ∈ retainedLayerBonds S₁ ΩD, AnalyticAt ℂ (fun q ↦ d q c) q₀) :
    AnalyticAt ℂ (fun q ↦ dirichletH1 hG ΩD (AverageHolo.moveC U (X' q)) (J' q) (d q)) q₀ := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : 𝓔 → (retainedLayerBonds S₁ ΩD → Mat) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S₁),
    T = fun q ↦ dirichletH1 hG ΩD (AverageHolo.moveC U (X' q)) (J' q) ∘ₗ
      retainedLayerExtendL ΩD := ⟨_, rfl⟩
  have hTν (ν : retainedLayerBonds S₁ ΩD → Mat) : AnalyticAt ℂ (fun q ↦ T q ν) q₀ := by
    have h₁ : AnalyticAt ℂ (fun q ↦ dirichletH1 hG ΩD
        (AverageHolo.moveC U (truncD S₁ (S₁.ef ⁻¹' ΩD) (X' q))) (J' q) (extendLayerData S₁ ν)) q₀ :=
      AnalyticAt.comp_of_eq (x := q₀) (f := fun q ↦ (X' q, J' q))
        (g := fun p : Form1 N (SequenceAverages.N0 S₁) × Form1 N (SequenceAverages.N0 S₁) ↦
          dirichletH1 hG ΩD (AverageHolo.moveC U (truncD S₁ (S₁.ef ⁻¹' ΩD) p.1)) p.2
            (extendLayerData S₁ ν)) (hops.analyticAt_dirichletH1 ν) (hX.prod hJ) (by rw [hX₀, hJ₀])
    refine h₁.congr (.of_forall fun q ↦ ?_)
    beta_reduce
    rw [htr q, hT]
    simp only [LinearMap.comp_apply]
    rw [WalkLocal.retainedLayerExtendL_eq]
  have hν : AnalyticAt ℂ (fun q ↦ retainedLayerRestrictL ΩD (d q)) q₀ :=
    analyticAt_pi_iff.2 fun c ↦ hd c.val c.property
  refine (analyticAt_linearMap_apply (T := T) hTν hν).congr (.of_forall fun q ↦ ?_)
  beta_reduce
  rw [hT]
  simp only [LinearMap.comp_apply]
  exact dirichletH1_extend_restrict hG _ _ (d q)

namespace LocalisedSetting

omit [NeZero N] in
/-- The cut form is holomorphic in the form on the bonds of `Y'`. -/
theorem analyticAt_cutForm [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {A : 𝓔 → Form1 N S.size}
    (hA : ∀ b ∈ bondsIn 𝔖.Y, AnalyticAt ℂ (fun q ↦ A q b.1 b.2) q₀) :
    AnalyticAt ℂ (fun q ↦ 𝔖.cutForm (A q)) q₀ := by
  refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
  by_cases hx : x ∈ 𝔖.Y ∧ x + unit S.size μ ∈ 𝔖.Y
  · simp only [cutForm, ite_eq_left hx]
    exact (hA (μ, x) (mem_bondsIn.2 hx)).fun_const_smul
  · simp only [cutForm, ite_eq_right hx]
    exact analyticAt_const

/-- The cut current is holomorphic in the configuration on the bonds of `X`. -/
theorem analyticAt_cutCurrent [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput)
    {W : 𝓔 → Config N S.size}
    (hW : ∀ b ∈ bondsIn 𝔖.X, AnalyticAt ℂ (fun q ↦ (W q b.1 b.2 : Mat)) q₀) :
    AnalyticAt ℂ (fun q ↦ 𝔖.cutCurrent hG (W q)) q₀ := by
  classical
  obtain ⟨W₁, hW₁⟩ : ∃ W₁ : 𝓔 → Config N S.size, W₁ = fun q μ x ↦
    if (μ, x) ∈ bondsIn 𝔖.X then W q μ x else 1 := ⟨_, rfl⟩
  have hW₁a (μ : Fin 4) (x : Site S.size) : AnalyticAt ℂ (fun q ↦ (W₁ q μ x : Mat)) q₀ := by
    by_cases hb : (μ, x) ∈ bondsIn 𝔖.X
    · simp only [hW₁, ite_eq_left hb]; exact hW (μ, x) hb
    · simp only [hW₁, ite_eq_right hb]; exact analyticAt_const
  refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun x ↦ ?_
  by_cases hx : x ∈ 𝔖.Y ∧ x + unit S.size μ ∈ 𝔖.Y
  · simp only [cutCurrent, ite_eq_left hx]
    refine (RetainedSmallField.current_family_analyticAt (S.spacing 0 : ℂ) hG W₁ hW₁a μ x).congr
      (.of_forall fun q ↦ ?_)
    exact current_congr_of_eqOnBondsIn (S.spacing 0 : ℂ) hG (D := 𝔖.X) (b := (μ, x))
      (fun b hb ↦ by rw [hW₁]; exact ite_eq_left hb) (𝔖.mem_innerBondsIn_X hx.1 μ)
  · simp only [cutCurrent, ite_eq_right hx]
    exact analyticAt_const

/-- **The lift `H₁` is holomorphic along a family of bases and data** (Core, `def:landau-operators`), at a
base at which the operators are defined. -/
theorem analyticAt_lift [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {hG : G.LieInput} {L : ℕ}
    {C : BaseConstants N L} {e₁ : ℕ} (he₁ : e₁ ≤ e') {U : Config N S.size} {A : 𝓔 → Form1 N S.size}
    {W : 𝓔 → Config N S.size} {d : 𝓔 → LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Mat} {α₁ β γ : ℝ}
    (hops : HasBaseOperators hG C (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
      (U.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
      ((𝔖.cutForm (A q₀)).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
      ((𝔖.cutCurrent hG (W q₀)).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) α₁ β γ)
    (hA : ∀ b ∈ bondsIn 𝔖.Y, AnalyticAt ℂ (fun q ↦ A q b.1 b.2) q₀)
    (hW : ∀ b ∈ bondsIn 𝔖.X, AnalyticAt ℂ (fun q ↦ (W q b.1 b.2 : Mat)) q₀)
    (hd : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      AnalyticAt ℂ (fun q ↦ d q c) q₀) (μ : Fin 4) (x : Site S.size) :
    AnalyticAt ℂ (fun q ↦ 𝔖.lift hG he₁ U (A q) (W q) (d q) μ x) q₀ := by
  have hn := (𝔖.D'.reblock e₁ he₁).size_eq_N0
  have hcast {F : 𝓔 → Form1 N S.size} (hF : AnalyticAt ℂ F q₀) :
      AnalyticAt ℂ (fun q ↦ (F q).cast hn) q₀ := by
    refine analyticAt_pi_iff.2 fun ν ↦ analyticAt_pi_iff.2 fun z ↦ ?_
    obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = z := ⟨z.cast hn.symm, Site.cast_cast_symm hn z⟩
    simp only [Form1.cast_apply_cast]
    exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hF ν) y
  have h₂ := hops.analyticAt_dirichletH1_family (X' := fun q ↦ (𝔖.cutForm (A q)).cast hn)
    (J' := fun q ↦ (𝔖.cutCurrent hG (W q)).cast hn) (d := d) rfl rfl
    (fun q ↦ 𝔖.truncD_cutForm he₁ (A q)) (hcast (𝔖.analyticAt_cutForm hA))
    (hcast (𝔖.analyticAt_cutCurrent hG hW)) hd
  refine (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h₂ μ) (x.cast hn)).congr (.of_forall fun q ↦ ?_)
  beta_reduce
  rw [LocalisedSetting.lift, Form1.cast_apply_eq]

omit [NeZero N] in
/-- **The constraint field of two maps of data is holomorphic along a family of data** (Core,
`eq:constraint-field`), near data `V` at which the constraint field of the moves is holomorphic. -/
theorem analyticAt_dataConstraint [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {e₁ : ℕ}
    (he₁ : e₁ ≤ e') (hRM : 2 * S.L ≤ (𝔖.D'.reblock e₁ he₁).toSeqDom.R *
      S.L ^ (𝔖.D'.reblock e₁ he₁).toSeqDom.mM)
    (hwide : (𝔖.D'.reblock e₁ he₁).toSeqDom.IsWide (S.toTorus 𝔖.Y))
    {V : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → (Mat)ˣ}
    (hpair : AnalyticAt ℂ (constraintPair V) (0, 0)) {D₁ D₀ : 𝓔 → ComplexData N S}
    (h₁ : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      (D₁ q₀).toLayer (𝔖.D'.reblock e₁ he₁) c = V c)
    (h₀ : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      (D₀ q₀).toLayer (𝔖.D'.reblock e₁ he₁) c = V c)
    (hD₁ : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      AnalyticAt ℂ (fun q ↦ ((D₁ q).toLayer (𝔖.D'.reblock e₁ he₁) c : Mat)) q₀)
    (hD₀ : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
      AnalyticAt ℂ (fun q ↦ ((D₀ q).toLayer (𝔖.D'.reblock e₁ he₁) c : Mat)) q₀)
    {c : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom}
    (hc : c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y)) :
    AnalyticAt ℂ (fun q ↦ 𝔖.dataConstraint he₁ (D₁ q) (D₀ q) c) q₀ := by
  classical
  -- the rows of a family of data relative to `V`
  have key {D : 𝓔 → ComplexData N S}
      (h : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
        (D q₀).toLayer (𝔖.D'.reblock e₁ he₁) c = V c)
      (hD : ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
        AnalyticAt ℂ (fun q ↦ ((D q).toLayer (𝔖.D'.reblock e₁ he₁) c : Mat)) q₀) :
      ∃ B : 𝓔 → LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Mat, B q₀ = 0 ∧ AnalyticAt ℂ B q₀ ∧
        ∀ᶠ q in 𝓝 q₀, ∀ c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y),
          retainedBackgroundMovedData V (B q) c = (D q).toLayer (𝔖.D'.reblock e₁ he₁) c := by
    have hone (c : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom)
        (hc : c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y)) :
        (((D q₀).toLayer (𝔖.D'.reblock e₁ he₁) c * (V c)⁻¹ : (Mat)ˣ) : Mat) = 1 := by
      rw [h c hc, mul_inv_cancel, Units.val_one]
    have hratio (c : LBond (𝔖.D'.reblock e₁ he₁).toSeqDom)
        (hc : c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y)) :
        AnalyticAt ℂ (fun q ↦ (((D q).toLayer (𝔖.D'.reblock e₁ he₁) c * (V c)⁻¹ : (Mat)ˣ) : Mat))
          q₀ := by
      simp only [Units.val_mul]
      exact (hD c hc).fun_mul analyticAt_const
    refine ⟨fun q c ↦ if c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y) then
      (-Complex.I) • LogM (((D q).toLayer (𝔖.D'.reblock e₁ he₁) c * (V c)⁻¹ : (Mat)ˣ) : Mat) else 0,
      ?_, analyticAt_pi_iff.2 fun c ↦ ?_, ?_⟩
    · funext c
      by_cases hc : c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
      · simp only [ite_eq_left hc, hone c hc, LogM_one, smul_zero, Pi.zero_apply]
      · simp only [ite_eq_right hc, Pi.zero_apply]
    · by_cases hc : c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
      · simp only [ite_eq_left hc]
        refine ((analyticOnNhd_LogM _ ?_).comp_of_eq (hratio c hc) rfl).fun_const_smul
        change ‖(((D q₀).toLayer (𝔖.D'.reblock e₁ he₁) c * (V c)⁻¹ : (Mat)ˣ) : Mat) - 1‖ < 1
        rw [hone c hc, sub_self, norm_zero]; exact zero_lt_one
      · simp only [ite_eq_right hc]; exact analyticAt_const
    · have hnear : ∀ᶠ q in 𝓝 q₀, ∀ c,
          c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y) →
          ‖(((D q).toLayer (𝔖.D'.reblock e₁ he₁) c * (V c)⁻¹ : (Mat)ˣ) : Mat) - 1‖ < 1 := by
        refine eventually_all.2 fun c ↦ ?_
        by_cases hc : c ∈ retainedLayerBonds (𝔖.D'.reblock e₁ he₁).toSeqDom (S.toTorus 𝔖.Y)
        · have h₂ : ContinuousAt (fun q ↦
              ‖(((D q).toLayer (𝔖.D'.reblock e₁ he₁) c * (V c)⁻¹ : (Mat)ˣ) : Mat) - 1‖) q₀ :=
            ((hratio c hc).continuousAt.sub continuousAt_const).norm
          refine (h₂.eventually (gt_mem_nhds ?_)).mono fun _ h₃ _ ↦ h₃
          simp only [hone c hc, sub_self, norm_zero, zero_lt_one]
        · exact .of_forall fun _ h₃ ↦ absurd h₃ hc
      filter_upwards [hnear] with q hq c hc
      have h₂ : expU (Complex.I • ((-Complex.I) •
          LogM (((D q).toLayer (𝔖.D'.reblock e₁ he₁) c * (V c)⁻¹ : (Mat)ˣ) : Mat))) =
            (D q).toLayer (𝔖.D'.reblock e₁ he₁) c * (V c)⁻¹ := Units.ext (by
        rw [expU_val, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
        exact exp_LogM (hq c hc))
      rw [retainedBackgroundMovedData, ite_eq_left hc, h₂, inv_mul_cancel_right]
  obtain ⟨B₁, k₁, k₂, k₃⟩ := key h₁ hD₁
  obtain ⟨B₀, l₁, l₂, l₃⟩ := key h₀ hD₀
  have h₂ : AnalyticAt ℂ (fun q ↦ constraintPair V (B₁ q, B₀ q)) q₀ :=
    AnalyticAt.comp_of_eq (g := constraintPair V) (f := fun q ↦ (B₁ q, B₀ q)) hpair (k₂.prod l₂)
      (by rw [k₁, l₁])
  refine (analyticAt_pi_iff.1 h₂ c).congr ?_
  filter_upwards [k₃, l₃] with q hq₁ hq₀
  exact constraintField_congr_of_mem_retained hwide hRM hq₁ hq₀ hc

/-- **The derivative of the axial gauge is holomorphic along a family of bases and forms** (Core,
`lem:collar-flow`, "Three linear maps"): at a site of `Y'` the map `Λ_W K` is a holomorphic function of the
form of the base and of `K`, both on the bonds of `Y'`, where the form is at most `c₀` in the unit of the
spacing. -/
theorem exists_analyticAt_moveGaugeDeriv (G : GaugeGroup N) [CompactSpace G.carrier] {L : ℕ}
    (hL : 3 ≤ L) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
      {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R'), S.L = L →
      2 * S.L ≤ R' * S.L ^ e' → 𝔖.D'.HasCollar 𝔖.Y → ∀ {e₁ : ℕ} (he₁ : e₁ ≤ e') {t : ℝ}, 0 ≤ t →
      t ≤ c₀ → ∀ {U : SupportField G 𝔖.X}, ∀ {hG : G.LieInput}, IsReferenceField 𝔖 hG t U →
      ∀ {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {q₀ : 𝓔} {A K : 𝓔 → Form1 N S.size},
      (∀ᶠ q in 𝓝 q₀, ∀ x ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt x * ‖A q μ x‖ ≤ c₀) →
      (∀ b ∈ bondsIn 𝔖.Y, AnalyticAt ℂ (fun q ↦ A q b.1 b.2) q₀) →
      (∀ b ∈ bondsIn 𝔖.Y, AnalyticAt ℂ (fun q ↦ K q b.1 b.2) q₀) → ∀ x ∈ 𝔖.Y,
      AnalyticAt ℂ (fun q ↦ moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
        ((𝔖.cutConfig (U.extend 1).toConfig (A q)).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
        ((K q).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
        (x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)) q₀ := by
  obtain ⟨ρ, C, hρ, -, hcharts⟩ := exists_hasMoveCharts (N := N) G ((L - 1) / 2) (by omega)
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  refine ⟨min ρ (ρ / (L : ℝ) ^ 2), by positivity, ?_⟩
  intro S e e' he he' R R' _ 𝔖 hSL hRM hcol e₁ he₁ t ht htc U hG hU 𝓔 _ _ q₀ A K hAs hA hK x hx
  subst hSL
  have hn := (𝔖.D'.reblock e₁ he₁).size_eq_N0
  have hRM₁ : 2 * S.L ≤ (R' * S.L ^ (e' - e₁)) * S.L ^ e₁ :=
    hRM.trans_eq (DomainSeq.reblock_mul_pow S he₁ R').symm
  have hcol₁ : (𝔖.D'.reblock e₁ he₁).HasCollar 𝔖.Y := hcol
  have htρ : (S.L : ℝ) ^ 2 * t ≤ ρ :=
    (le_div_iff₀' (by positivity)).1 (htc.trans (min_le_right _ _))
  have hh : SequenceAverages.hS (𝔖.D'.reblock e₁ he₁).toSeqDom = (S.L - 1) / 2 := by
    have h : S.L = 2 * SequenceAverages.hS (𝔖.D'.reblock e₁ he₁).toSeqDom + 1 :=
      SequenceAverages.L_eq (𝔖.D'.reblock e₁ he₁).toSeqDom
    omega
  -- the truncated forms
  obtain ⟨T, hT⟩ : ∃ T : Form1 N S.size → Form1 N (SequenceAverages.N0 (𝔖.D'.reblock e₁ he₁).toSeqDom),
    T = fun B ↦ Form1.cast hn (fun (μ : Fin 4) (z : Site S.size) ↦
      if z ∈ 𝔖.Y ∧ z + unit S.size μ ∈ 𝔖.Y then B μ z else 0) := ⟨_, rfl⟩
  have hcut (B : Form1 N S.size) : (𝔖.cutConfig (U.extend 1).toConfig B).cast hn =
      AverageHolo.moveC ((U.extend 1).toConfig.cast hn)
        (aC (𝔖.D'.reblock e₁ he₁).toSeqDom • T B) := by
    rw [hT]; exact 𝔖.cutConfig_cast_eq (he₁ := he₁) rfl hn (U.extend 1).toConfig B
  have hTval (B : Form1 N S.size) (μ : Fin 4) (y : Site S.size) :
      T B μ (y.cast hn) = if y ∈ 𝔖.Y ∧ y + unit S.size μ ∈ 𝔖.Y then B μ y else 0 := by
    rw [hT]; exact Form1.cast_apply_cast hn _ μ y
  have hsp (y : Site S.size) : vectorBlockSpacing (𝔖.D'.reblock e₁ he₁).toSeqDom (y.cast hn) =
      𝔖.D'.spacingAt y :=
    (DomainSeq.spacingAt_eq_vectorBlockSpacing (D := 𝔖.D'.reblock e₁ he₁) y).symm
  have hTa {B : 𝓔 → Form1 N S.size} (hB : ∀ b ∈ bondsIn 𝔖.Y, AnalyticAt ℂ (fun q ↦ B q b.1 b.2) q₀) :
      AnalyticAt ℂ (fun q ↦ T (B q)) q₀ := by
    refine analyticAt_pi_iff.2 fun μ ↦ analyticAt_pi_iff.2 fun z ↦ ?_
    obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = z := ⟨z.cast hn.symm, Site.cast_cast_symm hn z⟩
    simp only [hTval]
    by_cases hy : y ∈ 𝔖.Y ∧ y + unit S.size μ ∈ 𝔖.Y
    · simp only [ite_eq_left hy]; exact hB (μ, y) (mem_bondsIn.2 hy)
    · simp only [ite_eq_right hy]; exact analyticAt_const
  -- the charts of the bases
  have hchart (B : Form1 N S.size)
      (hB : ∀ y ∈ 𝔖.Y, ∀ μ, 𝔖.D'.spacingAt y * ‖B μ y‖ ≤ min ρ (ρ / (S.L : ℝ) ^ 2)) :
      HasMoveCharts G (𝔖.D'.reblock e₁ he₁).toSeqDom ((U.extend 1).toConfig.cast hn) (T B) C := by
    refine hcharts (𝔖.D'.reblock e₁ he₁).toSeqDom hh ((U.extend 1).toConfig.cast hn) t ht htρ
      ((LatticeKappa.isGField_cast hn).2 (U.extend 1).isGField_toConfig)
      (fun p hp ↦ determiningBlockPlaquetteChart_of_baseFieldBounds
        (S := (𝔖.D'.reblock e₁ he₁).toSeqDom) ((𝔖.D'.reblock e₁ he₁).supportCollar_iff.2 hcol₁) hRM₁
        (Set.image_mono (Finset.coe_subset.2 𝔖.Y_subset_X)) ht (hU.retainedBaseFieldBounds ht he₁) hp)
      (T B) fun μ z ↦ ?_
    obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = z := ⟨z.cast hn.symm, Site.cast_cast_symm hn z⟩
    rw [hTval, hsp]
    split_ifs with h
    · exact (hB y h.1 μ).trans (min_le_left _ _)
    · rw [norm_zero, mul_zero]; exact hρ.le
  obtain ⟨p, hp⟩ : ∃ p : BPt (𝔖.D'.reblock e₁ he₁).toSeqDom,
    p = determiningBlockOfFine (𝔖.D'.reblock e₁ he₁).toSeqDom (x.cast hn) := ⟨_, rfl⟩
  have hxp : (𝔖.D'.reblock e₁ he₁).toSeqDom.ef (x.cast hn) ∈
      (𝔖.D'.reblock e₁ he₁).toSeqDom.Δy p.val := by
    rw [hp]; exact mem_determiningBlockOfFine _ _
  rcases Nat.eq_zero_or_pos p.val.1 with h0 | h1
  · refine (analyticAt_const (v := (0 : Matrix (Fin N) (Fin N) ℂ))).congr ?_
    filter_upwards [hAs] with q hq
    rw [hcut (A q)]
    exact ((hchart (A q) hq).deriv_eq_zero p h0 ((K q).cast hn) (x.cast hn) hxp).symm
  have hY {y : Site S.size} (hy : (𝔖.D'.reblock e₁ he₁).toSeqDom.ef (y.cast hn) ∈
      (𝔖.D'.reblock e₁ he₁).toSeqDom.Δy p.val) : y ∈ 𝔖.Y :=
    hcol.Ω_one_subset (𝔖.D'.mem_toDomSeq_Ω.1 ((𝔖.D'.toDomSeq.mem_iff y 1).2 (by
      have h : 𝔖.D'.toDomSeq.sc y = p.val.1 :=
        ((𝔖.D'.reblock e₁ he₁).sc_eq_and_mem_sites_of_ef_mem_Δy p hy).1
      rw [h]; exact h1)))
  have key := analyticAt_moveGaugeDeriv_family (S := (𝔖.D'.reblock e₁ he₁).toSeqDom)
    (U := (U.extend 1).toConfig.cast hn)
    (X := fun q ↦ aC (𝔖.D'.reblock e₁ he₁).toSeqDom • T (A q)) (K := fun q ↦ T (K q)) (B := q₀)
    (fun j hj ↦ le_trans (by omega) (RetainedUnit.four_h_le_nn (𝔖.D'.reblock e₁ he₁).toSeqDom hj))
    (hTa hA).fun_const_smul (hchart (A q₀) hAs.self_of_nhds).chart_move (hTa hK) (x.cast hn)
  refine key.congr ?_
  filter_upwards [hAs] with q hq
  rw [hcut (A q)]
  -- the derivative reads the form on the block
  have h := (hchart (A q) hq).norm_deriv_le p (T (K q) - (K q).cast hn) 0 le_rfl
    (fun μ z h₁ h₂ ↦ ?_) (x.cast hn) hxp
  · rw [mul_zero, mul_zero, norm_le_zero_iff] at h
    unfold moveGaugeDeriv at h ⊢
    rw [map_sub, smul_sub, sub_eq_zero] at h
    exact h
  · obtain ⟨y, rfl⟩ : ∃ y : Site S.size, y.cast hn = z := ⟨z.cast hn.symm, Site.cast_cast_symm hn z⟩
    rw [← Site.cast_add_unit] at h₂
    have h₃ : (T (K q) - (K q).cast hn) μ (y.cast hn) = K q μ y - K q μ y := by
      rw [Pi.sub_apply, Pi.sub_apply, hTval, Form1.cast_apply_cast, ite_eq_left ⟨hY h₁, hY h₂⟩]
    rw [h₃, sub_self, norm_zero]

end LocalisedSetting

end CoreLean.WilsonLoop
