module

public import CoreLean.ParamLocalisationE
public import CoreLean.RemCubeExp

@[expose] public section

/-! # `eq:parameter-localisation` for the centred cube functions from `prop:parameter-field`

The proof of `lem:remainder-local` applies `eq:parameter-localisation` to the centred function
`f_□(s; A) = Φ_□(ℋ_n(s; 𝔟)|_□) − Φ_□(ℋ_n(s; 0)|_□)`. With the conclusions of `prop:parameter-field` at `κ₁`
(`PFConclusions`, `PFLocalisation`, as `parameter_field` gives them) and `1 ≤ κ' < κ₁`: `f` is holomorphic on the
polydisc of the radius `e^{κ₁}` (`cubeFun_analyticAt`), hence bounded on that of the radius `e^{κ'}`
(`exists_bound_polydisc`); the expansion of `lem:parameter-expansion` at `κ'` (`parameter_expansion_open`) has the
terms bounded by `F e^{−(κ'−1)#σ}`, and a term vanishes unless every cube of `σ` is reached from the centre, since
`f(s_σ)` does not depend on the other variables (`PFLocalisation` for `𝔟` and for `0`).
* `cube_expansion_loc`. -/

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

/-- **`eq:parameter-localisation` for the centred cube function** `f(s) = Φ(ℋ_n(s; 𝔟)|_C) − Φ(ℋ_n(s; 0)|_C)`, `Φ`
holomorphic, from `prop:parameter-field` at `κ₁ > κ' ≥ 1`. -/
theorem cube_expansion_loc {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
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
    (𝔟 : LBond S → Mat) (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : ∀ σ : Finset Torus, σ ⊆ σ₀ → Real.exp (112 * κ₁) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ) 𝔟) ≤ c₁₂)
    (CS : Set Torus) (hCS : CS ⊆ Yc)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (Φf : F1 → E)
    (hΦ : ∀ X, AnalyticAt ℂ Φf X) (f : (σ₀ → ℂ) → E)
    (hf : ∀ p, f p = Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p)
        (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) -
      Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val)) :
    ∃ F : ℝ, f (fun _ => 1) = ∑ σ ∈ (Finset.univ : Finset σ₀).powerset.filter
          (fun σ => ∀ c ∈ σ, c.val ∈ reachCells (S := S) m n Ycells (finT σ : Set Torus)),
        term (Finset.univ : Finset σ₀).toList σ f 0 ∧
      ∀ σ, ‖term (Finset.univ : Finset σ₀).toList σ f 0‖ ≤ F * Real.exp (-(κp - 1) * σ.card) := by
  have hexp : Real.exp κp < Real.exp κ₁ := Real.exp_lt_exp.2 hκ₁
  have h0 : ∀ c : LBond S, (0 : LBond S → Mat) c ∈ G.lieC := fun _ => (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  have h0s : ∀ σ : Finset Torus, σ ⊆ σ₀ → Real.exp (112 * κ₁) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1)
        (rowsOf (ZSigma hD m n Yc σ) (0 : LBond S → Mat)) ≤ c₁₂ := by
    intro σ _
    have hn : retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1)
        (rowsOf (ZSigma hD m n Yc σ) (0 : LBond S → Mat)) ≤ 0 :=
      (retainedTripleSetLayerNorm_le _ _ _ le_rfl).2 fun c => by
        show _ * ‖(0 : LBond S → Mat) c.val‖ ≤ 0
        rw [Pi.zero_apply, norm_zero, mul_zero]
    exact (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans (by rw [mul_zero]; exact hc₁₂)
  -- the holomorphy of the two cube values on the polydisc of the radius `e^{κ₁}`
  have han : ∀ 𝔟' : LBond S → Mat, (∀ c, 𝔟' c ∈ G.lieC) → (∀ σ : Finset Torus, σ ⊆ σ₀ → Real.exp (112 * κ₁) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ) 𝔟') ≤ c₁₂) →
      ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κ₁) → AnalyticAt ℂ (fun p =>
        Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
          (rowsOf (ZSigma hD m n Yc σ₀) 𝔟')).val)) p := by
    intro 𝔟' h𝔟' h𝔟s' p hp
    have h := cubeFun_analyticAt hG hPF σ₀ hσ₀ U v hv hskew hadm CS hΦ p hp (rowsOf (ZSigma hD m n Yc σ₀) 𝔟')
      (fun c => h𝔟' c.val) (h𝔟s' σ₀ subset_rfl)
    have hin : AnalyticAt ℂ (fun q : σ₀ → ℂ => (q, rowsOf (ZSigma hD m n Yc σ₀) 𝔟')) p :=
      analyticAt_id.prod analyticAt_const
    have hc := AnalyticAt.comp_of_eq h hin rfl
    exact hc
  have hfan1 : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κ₁) → AnalyticAt ℂ f p := fun p hp => by
    have e : f = fun p => Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p)
        (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) -
      Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val) := funext hf
    rw [e]
    exact (han 𝔟 h𝔟 h𝔟s p hp).sub (han (0 : LBond S → Mat) h0 h0s p hp)
  obtain ⟨F, hfF⟩ := RemainderLocal.exists_bound_polydisc hexp hfan1
  refine ⟨F, ?_⟩
  set l := (Finset.univ : Finset σ₀).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hlu : ∀ i, i ∈ l := fun i => Finset.mem_toList.2 (Finset.mem_univ i)
  obtain ⟨hexpn, hbound, hvanish⟩ := parameter_expansion_open l hl hlu hκ1 f
    (fun p hp => hfan1 p fun i => (hp i).trans hexp) (fun p hp => hfF p hp)
  refine ⟨?_, hbound⟩
  rw [hexpn]
  symm
  apply Finset.sum_filter_of_ne
  intro σ _ hne
  by_contra hreach
  apply hne
  push Not at hreach
  set σ' := σ.filter (fun c => c.val ∈ reachCells (S := S) m n Ycells (finT σ : Set Torus))
  obtain ⟨Δ, hΔσ, hΔ⟩ := hreach
  refine hvanish σ σ' (Finset.filter_subset _ _) (fun h => hΔ ?_) ?_
  · have : Δ ∈ σ' := by rw [h]; exact hΔσ
    exact (Finset.mem_filter.1 this).2
  intro Δ' hΔ' p hp hp0
  obtain ⟨hΔ'σ, hΔ'r⟩ : Δ' ∈ σ ∧ Δ'.val ∉ reachCells (S := S) m n Ycells (finT σ : Set Torus) := by
    rw [Finset.mem_sdiff, Finset.mem_filter] at hΔ'
    exact ⟨hΔ'.1, fun h => hΔ'.2 ⟨hΔ'.1, h⟩⟩
  have hp1 : ∀ i, ‖p i‖ < Real.exp κ₁ := fun i => (hp i).trans hexp
  rw [hf, hf, hLoc Ycells hYL hYc σ₀ hσ₀ U v hv hskew hadm 𝔟 h𝔟 h𝔟s CS hCS σ p hp1 hp0 Δ' hΔ'σ hΔ'r,
    hLoc Ycells hYL hYc σ₀ hσ₀ U v hv hskew hadm (0 : LBond S → Mat) h0 h0s CS hCS σ p hp1 hp0 Δ' hΔ'σ hΔ'r]

end WalkFamilies
end CoreLean
