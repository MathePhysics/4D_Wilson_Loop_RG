module

public import CoreLean.RemCubeLoc
public import CoreLean.RemCubeSigma

@[expose] public section

/-! # The expansion of the function of a constituent

BALABAN_CORE.tex, proof of `prop:localised-action`, "The expansions and the potentials": "For a constituent `𝔠` and a
quadruple `q` at which it is formed, let `f_𝔠(s) ≔ 𝖪_𝔠` at the pair of `q` and at the field `𝓗°(q; s; a)` with the
centre `Y_𝔠`. It is holomorphic in `s`, in `a`, and in the quadruple, and bounded by the right side of
`eq:constituent-direct`, `eq:constituent-action`, or `eq:constituent-cube`, uniformly in `s`. […] So, with the terms
`eq:parameter-expansion`, `f_𝔠(1, …, 1) = Σ_{Y₀}f_{𝔠,Y₀}`, `|f_{𝔠,Y₀}| ≤ sup_s|f_𝔠(s)|e^{−(κ₁−1)#(Y₀∖Y_𝔠)}`
(`eq:constituent-expansion`)".

`cons_expansion_loc`: `cube_expansion_loc` for a function `f(s) = Ψ(ℋ_n(s; 𝔟)|_C, ℋ_n(s; 0)|_C)` of the two fields
(for the constituents, `Ψ(X, Y) = 𝖪_𝔠(X − Y)`, `𝖪_𝔠` reading the field on `C`), holomorphic at the values of the
fields on the polydisc of the radius `e^{κ'}` rather than everywhere, and bounded there by a given `F`: the expansion
over the joined `σ` (each field does not depend on the variable of a cube of `σ` outside the reach of `σ`,
`PFLocalisation`), with the terms bounded by `Fe^{−(κ'−1)#σ}` (`parameter_expansion_open`).
* `field_analyticAt`, `cons_expansion_loc`. -/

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

/-- **The field with parameters, read on `C`, is holomorphic in the parameters** on the polydisc of the radius
`e^{κ₁}`. -/
theorem field_analyticAt {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (σ₀ : Finset Torus) (hσ₀ : (σ₀ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    (U : Config N (SequenceAverages.N0 S)) (v : Q4) (hv : LieCQuad G v)
    (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ₀)
      (Quad.move U v))
    (𝔟 : LBond S → Mat) (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : Real.exp (112 * κ₁) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ₀) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟) ≤ c₁₂)
    (CS : Set Torus) (p : σ₀ → ℂ) (hp : ∀ i, ‖p i‖ < Real.exp κ₁) :
    AnalyticAt ℂ (fun p => formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p)
      (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) p := by
  have h := cubeFun_analyticAt hG hPF σ₀ hσ₀ U v hv hskew hadm CS (E := F1) (Φf := id) (fun _ => analyticAt_id) p hp
    (rowsOf (ZSigma hD m n Yc σ₀) 𝔟) (fun c => h𝔟 c.val) h𝔟s
  have hin : AnalyticAt ℂ (fun q : σ₀ → ℂ => (q, rowsOf (ZSigma hD m n Yc σ₀) 𝔟)) p :=
    analyticAt_id.prod analyticAt_const
  have hc := AnalyticAt.comp_of_eq h hin rfl
  exact hc

/-- **`eq:constituent-expansion`** for a function of the two fields read on `C` (see the module documentation). -/
theorem cons_expansion_loc {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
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
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (Ψ : F1 × F1 → E)
    (f : (σ₀ → ℂ) → E)
    (hf : ∀ p, f p = Ψ (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p)
        (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val,
      formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val))
    (hΨ : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κp) → AnalyticAt ℂ Ψ
      (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p)
        (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val,
      formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val))
    {F : ℝ} (hfF : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κp) → ‖f p‖ ≤ F) :
    f (fun _ => 1) = ∑ σ ∈ (Finset.univ : Finset σ₀).powerset.filter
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
  -- the holomorphy of `f` on the polydisc of the radius `e^{κ'}`
  have hfan : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κp) → AnalyticAt ℂ f p := fun p hp => by
    have hp1 : ∀ i, ‖p i‖ < Real.exp κ₁ := fun i => (hp i).trans hexp
    have e : f = fun p => Ψ (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p)
        (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val,
      formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val) := funext hf
    rw [e]
    exact AnalyticAt.comp_of_eq (hΨ p hp)
      ((field_analyticAt hG hPF σ₀ hσ₀ U v hv hskew hadm 𝔟 h𝔟 (h𝔟s σ₀ subset_rfl) CS p hp1).prod
        (field_analyticAt hG hPF σ₀ hσ₀ U v hv hskew hadm 0 h0 (h0s σ₀ subset_rfl) CS p hp1)) rfl
  set l := (Finset.univ : Finset σ₀).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hlu : ∀ i, i ∈ l := fun i => Finset.mem_toList.2 (Finset.mem_univ i)
  obtain ⟨hexpn, hbound, hvanish⟩ := parameter_expansion_open l hl hlu hκ1 f hfan hfF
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

/-- **`eq:constituent-expansion` for a function `𝖪` of the field which reads it on `C`**: for
`f(s) = 𝖪(ℋ_n(s; 𝔟) − ℋ_n(s; 0))` with `𝖪(A|_C) = 𝖪(A)`, holomorphic at the differences of the fields read on `C` on
the polydisc of the radius `e^{κ'}` and bounded there by `F`. -/
theorem cons_expansion_K {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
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
    (CS : Set Torus) (hCS : CS ⊆ Yc) (K : F1 → ℂ) (hK : ∀ A, K (formP CS A) = K A)
    (hKan : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κp) → AnalyticAt ℂ K
      (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p)
        (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val -
      formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val))
    {F : ℝ} (hKF : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κp) →
      ‖K ((paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p)
        (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val -
      (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val)‖ ≤ F) :
    let f : (σ₀ → ℂ) → ℂ := fun p => K ((paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p)
        (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val -
      (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val)
    f (fun _ => 1) = ∑ σ ∈ (Finset.univ : Finset σ₀).powerset.filter
          (fun σ => ∀ c ∈ σ, c.val ∈ reachCells (S := S) m n Ycells (finT σ : Set Torus)),
        term (Finset.univ : Finset σ₀).toList σ f 0 ∧
      ∀ σ, ‖term (Finset.univ : Finset σ₀).toList σ f 0‖ ≤ F * Real.exp (-(κp - 1) * σ.card) := by
  intro f
  have hΨan : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κp) → AnalyticAt ℂ (fun XY : F1 × F1 => K (XY.1 - XY.2))
      (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p)
        (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val,
      formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ p) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val) := fun p hp =>
    AnalyticAt.comp_of_eq (hKan p hp) (analyticAt_fst.sub analyticAt_snd) rfl
  refine cons_expansion_loc hG hPF hLoc hc₁₂ hκ1 hκ₁ hYL hYc σ₀ hσ₀ U v hv hskew hadm 𝔟 h𝔟 h𝔟s CS hCS
    (fun XY : F1 × F1 => K (XY.1 - XY.2)) f (fun p => ?_) hΨan (fun p hp => hKF p hp)
  show K _ = K (_ - _)
  rw [← formP_sub, hK]

/-- **The term of a lift is the term of the function of the lift**, for a function `𝖪` of the difference of the two
fields read on `C`, holomorphic at these differences for every `σ ⊆ σ₀` on the polydisc of the radius `e^{κ_p}`. -/
theorem cons_term_sigma {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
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
    (C : Set Torus) (K : F1 → ℂ)
    (hKan : ∀ σ : Finset Torus, σ ⊆ σ₀ → ∀ t : σ → ℂ, (∀ c, ‖t c‖ < Real.exp κp) → AnalyticAt ℂ K
      (formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v)
          (rowsOf (ZSigma hD m n Yc σ) 𝔟)).val -
        formP C (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ t) (Quad.move U v)
          (rowsOf (ZSigma hD m n Yc σ) 0)).val))
    (l : List σ₀) (σ' : Finset σ₀) :
    term l σ' (fun s => K
      (formP C (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ s) (Quad.move U v)
          (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val -
        formP C (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam σ₀ s) (Quad.move U v)
          (rowsOf (ZSigma hD m n Yc σ₀) 0)).val)) 0 =
    term l σ' (fun s => K
      (formP C (paramField hG m n Yc (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam (finT σ') (restrLift σ' s))
          (Quad.move U v) (rowsOf (ZSigma hD m n Yc (finT σ')) 𝔟)).val -
        formP C (paramField hG m n Yc (finT σ') ωH KH ω0 K0 ωT KT a₃ a₅ (extendParam (finT σ') (restrLift σ' s))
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
  refine term_congr_on l σ' hR1 (fun p hp => ?_) (fun p hp => ?_) (fun p hp hp0 => ?_)
  · exact AnalyticAt.comp_of_eq (hKan σ₀ subset_rfl p hp)
      ((field_analyticAt hG hPF σ₀ hσ₀ U v hv hskew hadm 𝔟 h𝔟 (h𝔟s σ₀ subset_rfl) C p hp).sub
        (field_analyticAt hG hPF σ₀ hσ₀ U v hv hskew hadm 0 h0L (h0s σ₀ subset_rfl) C p hp)) rfl
  · have hρp : ∀ c, ‖restrLift σ' p c‖ < Real.exp κp := fun c => hp _
    have hρa : AnalyticAt ℂ (fun s : σ₀ → ℂ => restrLift σ' s) p := (restrLift σ').analyticAt p
    have h1 := AnalyticAt.comp_of_eq
      (field_analyticAt hG hPF (finT σ') hσ' U v hv hskew hadm' 𝔟 h𝔟 (h𝔟s _ (finT_sub σ')) C (restrLift σ' p) hρp)
      hρa rfl
    have h2 := AnalyticAt.comp_of_eq
      (field_analyticAt hG hPF (finT σ') hσ' U v hv hskew hadm' 0 h0L (h0s _ (finT_sub σ')) C (restrLift σ' p) hρp)
      hρa rfl
    exact AnalyticAt.comp_of_eq (hKan (finT σ') (finT_sub σ') (restrLift σ' p) hρp) (h1.sub h2) rfl
  · have e1 := hMono σ₀ hσ₀ U v hv hskew hadm 𝔟 h𝔟 h𝔟s σ' p hp hp0
    have e0 := hMono σ₀ hσ₀ U v hv hskew hadm 0 h0L h0s σ' p hp hp0
    simp only [e1, e0]
    rfl

end WalkFamilies
end CoreLean
