module

public import CoreLean.RemCubeLoc
public import CoreLean.RemCubeHolo

@[expose] public section

/-! # The terms of a cube of the step as functions of the data

The proof of `lem:remainder-local`: for a cube `□` of the step, the centred function
`f_□(s; A) = Φ_□(ℋ_n(s; 𝔟(A))|_□) − Φ_□(ℋ_n(s; 0)|_□)` has, at `s = (1, …, 1)`, the expansion of
`eq:parameter-localisation` over the joined sets `σ` (`cube_expansion_loc`), and its terms are holomorphic in `A`
(`term_comp_holo`, with the holomorphy of the cube values jointly in the parameters and the data,
`cubeFun_analyticAt`). Here the data `𝔟(w)` are any holomorphic function of `w` near `0` with `𝔤^c`-valued values which
are small on every `Z(σ)`.
* `rowsOfL`, `cube_terms`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology ParamExp

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} {RW : ℕ}

local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)

/-- The rows of `Z` of a function on the bonds of the layers, as a continuous linear map. -/
def rowsOfL (Z : Set Torus) : (LBond S → Mat) →L[ℂ] (retainedTripleSetRows (S := S) Z → Mat) :=
  ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond S => Mat) c.val

omit [NeZero N] in
lemma rowsOfL_apply (Z : Set Torus) (r : LBond S → Mat) : rowsOfL Z r = rowsOf Z r := rfl

/-- **The terms of a cube as functions of the data**: for data `𝔟(w)`, holomorphic near `w = 0`, `𝔤^c`-valued and small
on every `Z(σ)`, the centred cube function `F(w; s)` has the expansion of `eq:parameter-localisation` at
`s = (1, …, 1)`, and its terms are holomorphic in `w` at `0`. -/
theorem cube_terms {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hLoc : PFLocalisation hG m n Yc κ₁ β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅) (hc₁₂ : 0 ≤ c₁₂)
    {κp : ℝ} (hκ1 : 1 ≤ κp) (hκ₁ : κp < κ₁)
    {Ycells : Set Torus} (hYL : Ycells ⊆ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (hYc : Yc = ⋃ c ∈ Ycells, cell (piSide (S := S) m n) c)
    (σ₀ : Finset Torus) (hσ₀ : (σ₀ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    (U : Config N (SequenceAverages.N0 S)) (v : Q4) (hv : LieCQuad G v)
    (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ₀)
      (Quad.move U v))
    (CS : Set Torus) (hCS : CS ⊆ Yc)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (Φf : F1 → E)
    (hΦ : ∀ X, AnalyticAt ℂ Φf X)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] (b : W → LBond S → Mat)
    {ρ : ℝ} (hρ : 0 < ρ)
    (hb : ∀ w, ‖w‖ < ρ → AnalyticAt ℂ b w ∧ (∀ c, b w c ∈ G.lieC) ∧ ∀ σ : Finset Torus, σ ⊆ σ₀ →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1)
        (rowsOf (ZSigma hD m n Yc σ) (b w)) ≤ c₁₂)
    (F : W → (σ₀ → ℂ) → E)
    (hF : ∀ w p, F w p = Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p)
        (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) (b w))).val) -
      Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val)) :
    (∀ w, ‖w‖ < ρ → F w (fun _ => 1) = ∑ σ ∈ (Finset.univ : Finset σ₀).powerset.filter
          (fun σ => ∀ c ∈ σ, c.val ∈ reachCells (S := S) m n Ycells (finT σ : Set Torus)),
        term (Finset.univ : Finset σ₀).toList σ (F w) 0) ∧
      ∀ σ : Finset σ₀, AnalyticAt ℂ (fun w => term (Finset.univ : Finset σ₀).toList σ (F w) 0) 0 := by
  refine ⟨fun w hw => ?_, fun σ => ?_⟩
  · obtain ⟨-, hbl, hbs⟩ := hb w hw
    obtain ⟨F', hexp, -⟩ := cube_expansion_loc hG hPF hLoc hc₁₂ hκ1 hκ₁ hYL hYc σ₀ hσ₀ U v hv hskew hadm (b w) hbl
      hbs CS hCS Φf hΦ (F w) (hF w)
    exact hexp
  · -- `term_comp_holo` with `G(s, r) = Φ(ℋ_n(s; r)|_C) − Φ(ℋ_n(s; 0)|_C)` on the small `𝔤^c`-valued `r`
    set Rg : Set (LBond S → Mat) := {r | (∀ c, r c ∈ G.lieC) ∧ ∀ σ : Finset Torus, σ ⊆ σ₀ →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1)
        (rowsOf (ZSigma hD m n Yc σ) r) ≤ c₁₂}
    set G' : (σ₀ → ℂ) × (LBond S → Mat) → E := fun q =>
      Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ q.1) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc σ₀) q.2)).val) -
      Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ q.1) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val) with hG'
    have h0 : ∀ c : LBond S, (0 : LBond S → Mat) c ∈ G.lieC :=
      fun _ => (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
    have h0z : retainedTripleSetLayerNorm (ZSigma hD m n Yc σ₀) (fun _ => 1)
        (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat)) ≤ 0 :=
      (retainedTripleSetLayerNorm_le _ _ _ le_rfl).2 fun c => by
        show _ * ‖(0 : LBond S → Mat) c.val‖ ≤ 0
        rw [Pi.zero_apply, norm_zero, mul_zero]
    have h0s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ₀) (fun _ => 1)
        (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat)) ≤ c₁₂ :=
      (mul_le_mul_of_nonneg_left h0z (Real.exp_pos _).le).trans (by rw [mul_zero]; exact hc₁₂)
    have hGa : ∀ s r, (∀ i, ‖s i‖ < Real.exp κ₁) → r ∈ Rg → AnalyticAt ℂ G' (s, r) := by
      intro s r hs hr
      -- the joint holomorphy of the cube value at the rows of `Z(σ₀)`
      have h1 := cubeFun_analyticAt hG hPF σ₀ hσ₀ U v hv hskew hadm CS hΦ s hs (rowsOf (ZSigma hD m n Yc σ₀) r)
        (fun c => hr.1 c.val) (hr.2 σ₀ subset_rfl)
      have h2 := cubeFun_analyticAt hG hPF σ₀ hσ₀ U v hv hskew hadm CS hΦ s hs
        (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat)) (fun c => h0 c.val) h0s
      set ρL : ((σ₀ → ℂ) × (LBond S → Mat)) →L[ℂ] ((σ₀ → ℂ) × (retainedTripleSetRows (ZSigma hD m n Yc σ₀) → Mat)) :=
        (ContinuousLinearMap.fst ℂ _ _).prod ((rowsOfL (ZSigma hD m n Yc σ₀)).comp (ContinuousLinearMap.snd ℂ _ _))
      have hin1 : AnalyticAt ℂ (fun q : (σ₀ → ℂ) × (LBond S → Mat) => ρL q) (s, r) := ρL.analyticAt _
      have hin2 : AnalyticAt ℂ (fun q : (σ₀ → ℂ) × (LBond S → Mat) =>
          (q.1, rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))) (s, r) :=
        analyticAt_fst.prod analyticAt_const
      have hc1 := AnalyticAt.comp_of_eq h1 hin1 rfl
      have hc2 := AnalyticAt.comp_of_eq h2 hin2 rfl
      exact hc1.sub hc2
    have hbR : ∀ w, ‖w‖ < ρ → AnalyticAt ℂ b w ∧ b w ∈ Rg := fun w hw =>
      ⟨(hb w hw).1, (hb w hw).2.1, (hb w hw).2.2⟩
    have h := term_comp_holo (lt_of_lt_of_le one_pos hκ1 |>.trans hκ₁) hρ Rg hGa hbR
      (Finset.univ : Finset σ₀).toList σ
    have e : (fun w => term (Finset.univ : Finset σ₀).toList σ (F w) 0) =
        fun w => term (Finset.univ : Finset σ₀).toList σ (fun s => G' (s, b w)) 0 := by
      funext w
      congr 1
      funext p
      rw [hF]
    rw [e]
    exact h

end WalkFamilies
end CoreLean
