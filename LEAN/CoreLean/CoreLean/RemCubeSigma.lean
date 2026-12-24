module

public import CoreLean.RemCubeQuad
public import CoreLean.ParamTermCongr
public import CoreLean.ParamLocalisationE

@[expose] public section

/-! # The cube terms of a lift are formed from the field of the lift

`lem:remainder-local`(ii), with F597: the term `f_{□,Y}` of a lift `σ' ⊆ σ₀(□)`, `Y = Y_c(□) ∪ σ'`, is formed in (i)
from the function with parameters of `σ₀`, which needs the quadruple on `Y(σ₀)`; but it reads that function at the
parameters vanishing outside `σ'` only (`term_congr_on`), where it is the function with parameters of `σ'`
(`PFMono`), formed on `Y(σ') = Y` and `Z(σ')`. So the term is the term of the function of `σ'`, with its parameters
read through the restriction `s ↦ s|_{σ'}` (`cube_term_sigma`); both functions are holomorphic on the polydisc of the
radius `e^κ` (`cubeFun_quad_analyticAt` at the family `w ↦ v`).
* `restrLift`, `cube_term_sigma`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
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

/-- **The restriction of the parameters of `σ₀` to the cells of `σ ⊆ σ₀`**, a continuous linear map. -/
def restrLift {σ₀ : Finset Torus} (σ : Finset σ₀) : (σ₀ → ℂ) →L[ℂ] (finT σ → ℂ) :=
  ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ₀ => ℂ) ⟨c.val, finT_sub σ c.prop⟩

lemma restrLift_apply {σ₀ : Finset Torus} (σ : Finset σ₀) (s : σ₀ → ℂ) (c : finT σ) :
    restrLift σ s c = s ⟨c.val, finT_sub σ c.prop⟩ := rfl

/-- **The term of a lift is the term of the function of the lift.** -/
theorem cube_term_sigma {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hMono : PFMono hG m n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅) (hκ : 0 < κp)
    (σ₀ : Finset Torus) (hσ₀ : (σ₀ : Set Torus) ⊆ paramCubes (S := S) m n Yc) (U : Config N (SequenceAverages.N0 S))
    (v : Q4) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ₀)
      (Quad.move U v))
    (𝔟 : LBond S → Mat) (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : ∀ σ : Finset Torus, σ ⊆ σ₀ → Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ) 𝔟) ≤ c₁₂)
    (C : Set Torus) (ζ : Site (SequenceAverages.N0 S) → ℝ) (η : ℝ) (l : List σ₀) (σ' : Finset σ₀) :
    term l σ' (fun s =>
      DirectAction.phiBox ζ (Quad.move U v).U η
        (formP C (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ s) (Quad.move U v)
          (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) -
      DirectAction.phiBox ζ (Quad.move U v).U η
        (formP C (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ s) (Quad.move U v)
          (rowsOf (ZSigma hD m n Yc σ₀) 0)).val)) 0 =
    term l σ' (fun s =>
      DirectAction.phiBox ζ (Quad.move U v).U η
        (formP C (paramField hG m n Yc (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam (finT σ') (restrLift σ' s))
          (Quad.move U v) (rowsOf (ZSigma hD m n Yc (finT σ')) 𝔟)).val) -
      DirectAction.phiBox ζ (Quad.move U v).U η
        (formP C (paramField hG m n Yc (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam (finT σ') (restrLift σ' s))
          (Quad.move U v) (rowsOf (ZSigma hD m n Yc (finT σ')) 0)).val)) 0 := by
  have hR1 : 1 < Real.exp κp := Real.one_lt_exp_iff.2 hκ
  have hσ' : ((finT σ' : Finset Torus) : Set Torus) ⊆ paramCubes (S := S) m n Yc :=
    (Finset.coe_subset.2 (finT_sub σ')).trans hσ₀
  have hadm' := hadm.mono (YSigma_mono (S := S) (m := m) (n := n) (Yc := Yc) (Finset.coe_subset.2 (finT_sub σ')))
  have h0L : ∀ c : LBond S, (0 : LBond S → Mat) c ∈ G.lieC := fun _ => (G.lieCSubmodule hG).zero_mem
  have hc₁₂ : 0 ≤ c₁₂ := by
    have h1 := h𝔟s σ₀ subset_rfl
    have h2 := retainedTripleSetLayerNorm_nonneg (S := S) (ZSigma hD m n Yc σ₀) (fun _ => 1) (fun _ => zero_le_one)
      (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)
    exact (mul_nonneg (Real.exp_pos _).le h2).trans h1
  have h0s : ∀ σ : Finset Torus, σ ⊆ σ₀ → Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1)
        (rowsOf (ZSigma hD m n Yc σ) (0 : LBond S → Mat)) ≤ c₁₂ := by
    intro σ _
    have h : retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1)
        (rowsOf (ZSigma hD m n Yc σ) (0 : LBond S → Mat)) ≤ 0 :=
      (retainedTripleSetLayerNorm_le (S := S) _ _ _ le_rfl).2 fun c => by simp [rowsOf]
    have h' := mul_le_mul_of_nonneg_left h (Real.exp_pos (112 * κp)).le
    linarith only [h', hc₁₂]
  -- the holomorphy of the two functions of the parameters, at the constant family `w ↦ v`
  have hv0 : ∀ w : ℂ, LieCQuad G (v + (0 : ℂ →L[ℂ] Q4) w) := fun w => by simpa using hv
  have hs0 : ∀ (w : ℂ) μ ν x, (v + (0 : ℂ →L[ℂ] Q4) w).2.1 μ ν x = -(v + (0 : ℂ →L[ℂ] Q4) w).2.1 ν μ x :=
    fun w => by simpa using hskew
  have hA : ∀ (σ : Finset Torus) (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
      (ha : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
        (Quad.move U v)) (𝔞 : LBond S → Mat) (h𝔞 : ∀ c, 𝔞 c ∈ G.lieC)
      (h𝔞s : Real.exp (112 * κp) *
        retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ) 𝔞) ≤ c₁₂)
      (t : σ → ℂ), (∀ c, ‖t c‖ < Real.exp κp) →
      AnalyticAt ℂ (fun s : σ → ℂ => DirectAction.phiBox ζ (Quad.move U v).U η
        (formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ s) (Quad.move U v)
          (rowsOf (ZSigma hD m n Yc σ) 𝔞)).val)) t := by
    intro σ hσ ha 𝔞 h𝔞 h𝔞s t ht
    have H := cubeFun_quad_analyticAt hG hPF σ hσ U v hv hskew (by simpa using ha) (0 : ℂ →L[ℂ] Q4) hv0 hs0 C ζ η
      t ht (rowsOf (ZSigma hD m n Yc σ) 𝔞) (fun c => h𝔞 c.val) h𝔞s
    have hin : AnalyticAt ℂ (fun s : σ → ℂ => (s, (0 : ℂ), rowsOf (ZSigma hD m n Yc σ) 𝔞)) t :=
      analyticAt_id.prod (analyticAt_const.prod analyticAt_const)
    refine (AnalyticAt.comp_of_eq H hin rfl).congr (Filter.Eventually.of_forall fun s => ?_)
    simp only [Function.comp_apply, map_zero, add_zero]
  refine term_congr_on l σ' hR1 (fun p hp => ?_) (fun p hp => ?_) (fun p hp hp0 => ?_)
  · exact (hA σ₀ hσ₀ hadm 𝔟 h𝔟 (h𝔟s σ₀ subset_rfl) p hp).sub
      (hA σ₀ hσ₀ hadm 0 h0L (h0s σ₀ subset_rfl) p hp)
  · have hρp : ∀ c, ‖restrLift σ' p c‖ < Real.exp κp := fun c => hp _
    have hρa : AnalyticAt ℂ (fun s : σ₀ → ℂ => restrLift σ' s) p := (restrLift σ').analyticAt p
    have h1 := AnalyticAt.comp_of_eq (hA (finT σ') hσ' hadm' 𝔟 h𝔟 (h𝔟s _ (finT_sub σ')) (restrLift σ' p) hρp) hρa rfl
    have h2 := AnalyticAt.comp_of_eq (hA (finT σ') hσ' hadm' 0 h0L (h0s _ (finT_sub σ')) (restrLift σ' p) hρp) hρa rfl
    exact h1.sub h2
  · have e1 := hMono σ₀ hσ₀ U v hv hskew hadm 𝔟 h𝔟 h𝔟s σ' p hp hp0
    have e0 := hMono σ₀ hσ₀ U v hv hskew hadm 0 h0L h0s σ' p hp hp0
    simp only [e1, e0]
    rfl

end WalkFamilies
end CoreLean
