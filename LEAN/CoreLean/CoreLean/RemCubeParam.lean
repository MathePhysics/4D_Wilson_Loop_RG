module

public import CoreLean.ParamFinalG
public import CoreLean.ParamLocA
public import CoreLean.RemPhiHolo

@[expose] public section

/-! # The cube functions are holomorphic in the parameters and in the data

The hypotheses `hfan` of `eq:parameter-localisation` and the holomorphy of the cube terms in `A`: for `f(s, 𝔟) =
Φ(ℋ_n(s; 𝔟)|_C)` with `Φ` holomorphic, `f` is holomorphic at every `(s, 𝔟)` with `s` in the polydisc of the radius
`e^{κ₁}` and `𝔟` with values in `𝔤^c` and `E·n_b(𝔟) ≤ c₁₂` (`prop:parameter-field`(iii), `PFConclusions`, with the
directions `τ = (id, 0)` of the parameters and `χ = (0, id)` of the data).
* `paramField_joint_analyticAt`, `cubeFun_analyticAt`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

/-- **The field with parameters is holomorphic jointly in the parameters and the data** at `(t, 𝔟)` with `t` in the
polydisc and `𝔟` `𝔤^c`-valued and small. -/
theorem paramField_joint_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (σ : Finset Torus) (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) (U : Config N (SequenceAverages.N0 S))
    (v : Q4) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v))
    (t : σ → ℂ) (ht : ∀ c, ‖t c‖ < Real.exp κp) (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat)
    (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟 ≤ c₁₂) :
    AnalyticAt ℂ (fun p : (σ → ℂ) × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) =>
      (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ p.1) (Quad.move U v) p.2).val) (t, 𝔟) := by
  obtain ⟨-, -, hhol, -⟩ := hPF σ hσ U t v hv hskew hadm ht
  have h := hhol ((σ → ℂ) × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat)) (ContinuousLinearMap.fst ℂ _ _) 0
    (ContinuousLinearMap.snd ℂ _ _) (fun w => by simpa using hv) (fun w μ ν x => by simpa using hskew μ ν x) 𝔟 h𝔟 h𝔟s
  have h' : AnalyticAt ℂ (fun w : (σ → ℂ) × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) =>
      (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ (t + w.1)) (Quad.move U v) (𝔟 + w.2)).val) 0 := by
    have hc := ((Submodule.subtypeL _).analyticAt _).comp h
    simpa only [Function.comp_def, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.zero_apply,
      add_zero, Submodule.coe_subtypeL', Submodule.coe_subtype] using hc
  have hshift : AnalyticAt ℂ (fun p : (σ → ℂ) × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) => p - (t, 𝔟)) (t, 𝔟) :=
    analyticAt_id.sub analyticAt_const
  have hc := AnalyticAt.comp_of_eq h' hshift (by simp)
  refine hc.congr (Filter.Eventually.of_forall fun p => ?_)
  simp only [Function.comp_apply, Prod.fst_sub, Prod.snd_sub, add_sub_cancel]


/-- **`f(s, 𝔟) = Φ(ℋ_n(s; 𝔟)|_C)` is holomorphic** at `(t, 𝔟)` for `Φ` holomorphic. -/
theorem cubeFun_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (σ : Finset Torus) (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) (U : Config N (SequenceAverages.N0 S))
    (v : Q4) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v))
    (C : Set Torus) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Φf : F1 → E}
    (hΦ : ∀ X, AnalyticAt ℂ Φf X)
    (t : σ → ℂ) (ht : ∀ c, ‖t c‖ < Real.exp κp) (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat)
    (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κp) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟 ≤ c₁₂) :
    AnalyticAt ℂ (fun p : (σ → ℂ) × (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) =>
      Φf (formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ p.1) (Quad.move U v) p.2).val))
      (t, 𝔟) := by
  have h := paramField_joint_analyticAt hG hPF σ hσ U v hv hskew hadm t ht 𝔟 h𝔟 h𝔟s
  have h2 := ((formPL C).analyticAt _).comp h
  exact (hΦ _).comp h2


end WalkFamilies
end CoreLean
