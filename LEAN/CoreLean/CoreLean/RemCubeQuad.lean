module

public import CoreLean.RemCubeParam
public import CoreLean.RemPhiFamily
public import CoreLean.RelativeAverageAnalytic

@[expose] public section

/-! # The cube functions are holomorphic in the quadruple

`lem:remainder-local`(ii): the functions are holomorphic in the quadruple on `Y` and in `A`. For a family of quadruples
`Quad.move U (v + φ(w))` (`φ` linear with values in the `𝔤^c`-valued quadruples with antisymmetric second entry),
the function with parameters is holomorphic jointly in the parameters, `w` and the data (`PFConclusions`(iii) with
`τ`, `φ`, `χ` the three projections), and `Φ_□` at the configuration of the quadruple of the restricted field is
holomorphic jointly in these (`phiBox_analyticAt_family`; the values of `e^{ia₀B}U` and their inverses are holomorphic
in `B`).
* `moveC_inv_analyticAt`, `paramField_quad_analyticAt`, `cubeFun_quad_analyticAt`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

/-- The inverses of the values of `B ↦ e^{iB}V` are holomorphic. -/
lemma moveC_inv_analyticAt {N n : ℕ} [NeZero n] (V : Config N n) (B₀ : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ) (μ : Fin 4)
    (z : Site n) :
    AnalyticAt ℂ (fun B : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ =>
      ((((AverageHolo.moveC V B) μ z)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ)) B₀ := by
  have h1 : AnalyticAt ℂ (fun B : Fin 4 → Site n → Matrix (Fin N) (Fin N) ℂ => B μ z) B₀ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n => Matrix (Fin N) (Fin N) ℂ) z).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site n → Matrix (Fin N) (Fin N) ℂ) μ)).analyticAt B₀
  simp only [AverageHolo.moveC, mul_inv_rev, Units.val_mul, expU_inv_val]
  exact analyticAt_const.fun_mul ((NormedSpace.exp_analytic _).comp_of_eq
    ((h1.fun_const_smul (c := Complex.I)).neg) rfl)

namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  ParamExp

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

/-- **The function with parameters is holomorphic jointly in the parameters, the quadruple and the data.** -/
theorem paramField_quad_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (σ : Finset Torus) (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) (U : Config N (SequenceAverages.N0 S))
    (v : Q4) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Q4)
    (hφ : ∀ w, LieCQuad G (v + φ w)) (hφs : ∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x)
    (t : σ → ℂ) (ht : ∀ c, ‖t c‖ < Real.exp κp) (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat)
    (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟 ≤ c₁₂) :
    AnalyticAt ℂ (fun q : (σ → ℂ) × W × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) =>
      (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ q.1) (Quad.move U (v + φ q.2.1)) q.2.2).val)
      (t, 0, 𝔟) := by
  obtain ⟨-, -, hhol, -⟩ := hPF σ hσ U t v hv hskew hadm ht
  have h := hhol ((σ → ℂ) × W × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat)) (ContinuousLinearMap.fst ℂ _ _)
    (φ.comp ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)))
    ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))
    (fun w => hφ _) (fun w μ ν x => hφs _ μ ν x) 𝔟 h𝔟 h𝔟s
  have h' : AnalyticAt ℂ (fun w : (σ → ℂ) × W × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) =>
      (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ (t + w.1)) (Quad.move U (v + φ w.2.1))
        (𝔟 + w.2.2)).val) 0 := by
    have hc := ((Submodule.subtypeL _).analyticAt _).comp h
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_comp, Submodule.coe_subtypeL', Submodule.coe_subtype] using hc
  have hshift : AnalyticAt ℂ (fun q : (σ → ℂ) × W × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) =>
      q - (t, 0, 𝔟)) (t, 0, 𝔟) := analyticAt_id.sub analyticAt_const
  have hc := AnalyticAt.comp_of_eq h' hshift (by simp)
  refine hc.congr (Filter.Eventually.of_forall fun q => ?_)
  simp only [Function.comp_apply, Prod.fst_sub, Prod.snd_sub, sub_zero, add_sub_cancel]

/-- **`Φ_□` at the configuration of the quadruple of the restricted field is holomorphic** jointly in the parameters,
the quadruple and the data. -/
theorem cubeFun_quad_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (σ : Finset Torus) (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) (U : Config N (SequenceAverages.N0 S))
    (v : Q4) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v))
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (φ : W →L[ℂ] Q4)
    (hφ : ∀ w, LieCQuad G (v + φ w)) (hφs : ∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x)
    (C : Set Torus) (ζ : Site (SequenceAverages.N0 S) → ℝ) (η : ℝ)
    (t : σ → ℂ) (ht : ∀ c, ‖t c‖ < Real.exp κp) (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat)
    (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟 ≤ c₁₂) :
    AnalyticAt ℂ (fun q : (σ → ℂ) × W × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) =>
      DirectAction.phiBox ζ (Quad.move U (v + φ q.2.1)).U η
        (formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ q.1) (Quad.move U (v + φ q.2.1))
          q.2.2).val)) (t, 0, 𝔟) := by
  have hF := paramField_quad_analyticAt hG hPF σ hσ U v hv hskew hadm φ hφ hφs t ht 𝔟 h𝔟 h𝔟s
  have hA : AnalyticAt ℂ (fun q : (σ → ℂ) × W × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) =>
      formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ q.1) (Quad.move U (v + φ q.2.1))
        q.2.2).val) (t, 0, 𝔟) :=
    AnalyticAt.comp_of_eq (g := fun X => formPL C X) (f := fun q : (σ → ℂ) × W ×
      (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) => (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅
        (extendParam σ q.1) (Quad.move U (v + φ q.2.1)) q.2.2).val) ((formPL C).analyticAt _) hF rfl
  -- the moved configuration and its inverses
  have hB : AnalyticAt ℂ (fun q : (σ → ℂ) × W × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) =>
      (((SequenceAverages.a0 S : ℝ) : ℂ)) • (v + φ q.2.1).1) (t, 0, 𝔟) := by
    set L : ((σ → ℂ) × W × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat)) →L[ℂ] F1 :=
      (ContinuousLinearMap.fst ℂ _ _).comp (φ.comp ((ContinuousLinearMap.fst ℂ _ _).comp
        (ContinuousLinearMap.snd ℂ _ _)))
    have h1 : AnalyticAt ℂ (fun q : (σ → ℂ) × W × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) =>
        (φ q.2.1).1) (t, 0, 𝔟) :=
      (L.analyticAt (t, 0, 𝔟)).congr (Filter.Eventually.of_forall fun q => rfl)
    exact (analyticAt_const.add h1).const_smul (c := (((SequenceAverages.a0 S : ℝ) : ℂ)))
  refine phiBox_analyticAt_family ζ η (fun q => (Quad.move U (v + φ q.2.1)).U)
    (fun q : (σ → ℂ) × W × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) =>
      formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ q.1) (Quad.move U (v + φ q.2.1))
        q.2.2).val) (t, 0, 𝔟) (fun μ y => ?_) (fun μ y => ?_) hA
  · exact AnalyticAt.comp_of_eq (g := fun B => (((AverageHolo.moveC U B) μ y : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) (RelativeAverage.moveC_analyticAt U _ μ y) hB rfl
  · exact AnalyticAt.comp_of_eq (g := fun B => ((((AverageHolo.moveC U B) μ y)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ)) (moveC_inv_analyticAt U _ μ y) hB rfl

end WalkFamilies
end CoreLean
