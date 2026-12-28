module

public import CoreLean.RemCubeDiff
public import CoreLean.RemCubeParam
public import CoreLean.RemPolyBound
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

@[expose] public section

/-! # `eq:parameter-localisation` for the cube functions of `lem:remainder-local`

The proof of `lem:remainder-local`: "At `s = (1, …, 1)`, `eq:parameter-localisation` gives `f_□(1; A) = Σ_{Y₀}f_{□,Y₀}(A)`."
`parameter_localisation` at a parameter `κ' < κ₁` (the field does not depend on it) for the function
`f(s) = Φ(ℋ_n(s; 𝔟)|_{C_S})`, with its hypotheses from `prop:parameter-field` at `κ₁` (`PFConclusions`): the holomorphy
of `f` and of the `σ`-fields on the polydisc (`cubeFun_analyticAt`), a bound of `f` on the polydisc of the radius
`e^{κ'}` (`exists_bound_polydisc`), and the balls of the canonical functions (`hball_of_PF`, item (x)).
* `cube_expansion`. -/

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
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "F1" => Form1 N (SequenceAverages.N0 S)
local notation "Src" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)
local notation "Q4" => Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
  Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

variable {G : GaugeGroup N} (hG : G.LieInput) (h4L : 4 < S.L) (hM3 : 3 ≤ S.mM)
  (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) (hRM4 : 4 * (S.L : ℝ) + 2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ))
  {m n : ℕ} (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅)
  (hmn : m + n ≤ S.mT + S.k) {Yc : Set (Tor (ellT S.L S.mT))} {κp : ℝ} (hκp : 0 ≤ κp) {β : ℝ} (hβ : 0 ≤ β)
  {B δ θ : ℝ} (hδ : 0 < δ) (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m)
  (hlog : 4 * 3 * Real.log S.L ≤ δ / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hr : (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hθ0 : 0 ≤ θ)
  (hθ : θ ≤ δ / 2 / 2) {ccube cE γ : ℝ} {RX : ℕ}
  (h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ)) (h10 : 10 < S.L ^ S.mT) (hc0 : 0 ≤ ccube)
  {IH : Type} {ωH : IH → RWalk hD RW} {bH : IH → ℝ} {KH : IH → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (hHf : IsWalkFamily G (dataKind S) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B (-1) δ ωH bH KH)
  (hHL : LieValued G KH) (hHV : ∀ i Φ f μ x, x ∉ enl (ωH i).first.1 0 → KH i Φ f μ x = 0)
  (hHr : ∀ i, (ωH i).first.2 = 0)
  {I0 : Type} {ω0 : I0 → RWalk hD RW} {b0 : I0 → ℝ} {K0 : I0 → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (h0f : IsWalkFamily G (dataKind S) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B (-1) δ ω0 b0 K0)
  (h0L : LieValued G K0) (h0V : ∀ i Φ f μ x, x ∉ enl (ω0 i).first.1 0 → K0 i Φ f μ x = 0)
  (h0r : ∀ i, (ω0 i).first.2 = 0)
  {IT : Type} {ωT : IT → RWalk hD RW} {bT : IT → ℝ} {KT : IT → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  (hTf : IsWalkFamily G (divKind β) (fieldKind1 β) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
    B 1 δ ωT bT KT)
  (hTL : LieValued G KT) (hTV : ∀ i Φ f μ x, x ∉ enl (ωT i).first.1 0 → KT i Φ f μ x = 0)
  (hTr : ∀ i, (ωT i).first.2 = 0) (hTl : ∀ i, (ωT i).last.2 = 0)
  (hTfac : ∃ K' : IT → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S), (∀ i Φ, KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap
      (fSource Φ.U))) ∧ ∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))),
        (∀ μ x, x ∈ enl (ωT i).last.1 0 → x ∈ bondsOf Ω μ) →
          (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ)
  (hHread : ∀ j Φ (f f' : LBond S → Matrix (Fin N) (Fin N) ℂ),
    (∀ c : LBond S, cm c ∈ enl (ωH j).last.1 0 → f c = f' c) → KH j Φ f = KH j Φ f')
  (h0read : ∀ j Φ (f f' : LBond S → Matrix (Fin N) (Fin N) ℂ),
    (∀ c : LBond S, cm c ∈ enl (ω0 j).last.1 0 → f c = f' c) → K0 j Φ f = K0 j Φ f')



include hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r
  hTf hTL hTV hTr hTl hTfac hHread h0read

/-- **`eq:parameter-localisation` for `f(s) = Φ(ℋ_n(s; 𝔟)|_{C_S})`** with `Φ` holomorphic, from `prop:parameter-field`
at `κ₁ > κp`. -/
theorem cube_expansion (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
    (hloc : IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β))
    {cPair cAvg c₆ BT B' c₄ κ κ' a₅ C₇ : ℝ}
    (hinst : TripleSetInst hG S.L β θ cPair cAvg c₆ BT B' c₄ κ κ' a₅ C₇) (hBpos : 0 < B)
    (hBT : (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * (Real.exp (16 * κp) * countND RW * B) *
        (Real.exp (16 * S.L * ccube) + 2)) ≤ BT)
    (P : RetainedPropagatorCorollaryParameters S.L) {θb ϱ : ℝ}
    (hGeo : RetainedTripleSetGeometry (Set.univ : Set Torus) P θb ϱ θ) (hPm : P.size.m₁ ≤ S.mM)
    (hR' : 12 * S.L ≤ S.R) (hc512 : ccube ≤ 1 / 512) (hc2 : 32 * (S.L : ℝ) ^ 2 * ccube ≤ 1)
    (hcP1 : 10 * (S.L : ℝ) ^ 2 * ccube ≤ cPair) (hcP2 : (S.L : ℝ) ^ 2 * ccube ≤ cPair)
    (hcA1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cAvg) (hcA2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cAvg)
    (hc6 : Real.sqrt N * (10 * (S.L : ℝ) ^ 2 * ccube) + 10 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * ccube) ≤
      c₆ / (S.L : ℝ) ^ 2)
    (hγ0 : 0 ≤ γ) (hγC : 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ ≤ min 1 (1 / C₇))
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B')
    {cL cJ rJ : ℝ} (hLev : PFLevelConsts G S.L cL) (hRow : PFRowConsts G S.L cJ rJ) (hrJ : 0 < rJ)
    (hcL1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cL) (hcL2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cL)
    (hcJ1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cJ) (hcJ2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cJ)
    (hκ1 : 1 ≤ κp)
    {Ycells : Set Torus} (hYL : Ycells ⊆ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (hYc : Yc = ⋃ c ∈ Ycells, cell (piSide (S := S) m n) c)
    {σ₀ : Finset Torus} (hσ₀ : (σ₀ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    {U : Config N (SequenceAverages.N0 S)} {v : Q4} (hv : LieCQuad G v)
    (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ₀)
      (Quad.move U v))
    (𝔟 : LBond S → Mat) {CS : Set Torus} (hCS : CS ⊆ Yc)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (Φf : F1 → E)
    (hΦ : ∀ X, AnalyticAt ℂ Φf X)
    {κ₁ c₁₂ C₁₉ : ℝ} (hκ₁ : κp < κ₁)
    (hPF : PFConclusions hG m n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius S.L c₄ κ κ' B') a₅)
    (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : ∀ σ : Finset Torus, σ ⊆ σ₀ → Real.exp (112 * κ₁) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ) 𝔟) ≤ c₁₂) :
    Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ₀ fun _ => 1) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) =
      ∑ σ ∈ (Finset.univ : Finset σ₀).powerset.filter
          (fun σ => ∀ c ∈ σ, c.val ∈ reachCells (S := S) m n Ycells (finT σ : Set Torus)),
        term (Finset.univ : Finset σ₀).toList σ (fun p => Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT
          (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ₀ p) (Quad.move U v)
          (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val)) 0 := by
  have hexp : Real.exp κp < Real.exp κ₁ := Real.exp_lt_exp.2 hκ₁
  set f : (σ₀ → ℂ) → E := fun p => Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT
    (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ₀ p) (Quad.move U v)
    (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) with hfdef
  set fσ : Finset σ₀ → (σ₀ → ℂ) → E := fun σ p => Φf (formP CS (paramField hG m n Yc (finT σ) ωH KH ω0 K0 ωT KT
    (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam (finT σ) (fun c => p ⟨c.val, finT_sub σ c.prop⟩))
    (Quad.move U v) (rowsOf (ZSigma hD m n Yc (finT σ)) 𝔟)).val) with hfσdef
  -- the holomorphy of `f` on the polydisc of the radius `e^{κ₁}`
  have hfan1 : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κ₁) → AnalyticAt ℂ f p := fun p hp => by
    have h := cubeFun_analyticAt hG hPF σ₀ hσ₀ U v hv hskew hadm CS hΦ p hp (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)
      (fun c => h𝔟 c.val) (h𝔟s σ₀ subset_rfl)
    have hin : AnalyticAt ℂ (fun q : σ₀ → ℂ => (q, rowsOf (ZSigma hD m n Yc σ₀) 𝔟)) p :=
      analyticAt_id.prod analyticAt_const
    have hc := AnalyticAt.comp_of_eq h hin rfl
    exact hc
  have hfan : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κp) → AnalyticAt ℂ f p := fun p hp =>
    hfan1 p fun i => (hp i).trans hexp
  obtain ⟨F, hfF⟩ := RemainderLocal.exists_bound_polydisc hexp hfan1
  -- the `σ`-fields
  have hfσan : ∀ σ, ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κp) → AnalyticAt ℂ (fσ σ) p := fun σ p hp => by
    have hσ' : ((finT σ : Finset Torus) : Set Torus) ⊆ paramCubes (S := S) m n Yc :=
      (Finset.coe_subset.2 (finT_sub σ)).trans hσ₀
    have hadmσ := hadm.mono (YSigma_mono (S := S) (m := m) (n := n) (Yc := Yc) (Finset.coe_subset.2 (finT_sub σ)))
    set ρ : (σ₀ → ℂ) →L[ℂ] (finT σ → ℂ) :=
      ContinuousLinearMap.pi fun c : finT σ =>
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ₀ => ℂ) ⟨c.val, finT_sub σ c.prop⟩
    have hρ : ∀ c, ‖ρ p c‖ < Real.exp κ₁ := fun c => (hp _).trans hexp
    have h := cubeFun_analyticAt hG hPF (finT σ) hσ' U v hv hskew hadmσ CS hΦ (ρ p) hρ
      (rowsOf (ZSigma hD m n Yc (finT σ)) 𝔟) (fun c => h𝔟 c.val) (h𝔟s (finT σ) (finT_sub σ))
    have hin : AnalyticAt ℂ (fun q : σ₀ → ℂ => (ρ q, rowsOf (ZSigma hD m n Yc (finT σ)) 𝔟)) p :=
      (ρ.analyticAt p).prod analyticAt_const
    have hc := AnalyticAt.comp_of_eq h hin rfl
    exact hc
  have hball := hball_of_PF hG hPF σ₀ hσ₀ U v hv hskew hadm 𝔟 h𝔟 h𝔟s
  have hres := parameter_localisation hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL
    hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hHread h0read hwep h28 hloc hinst hBpos hBT P hGeo hPm hR'
    hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC ha₅ h4 hLev hRow hrJ hcL1 hcL2 hcJ1 hcJ2 hκ1 hYL hYc hσ₀ hv hskew hadm
    𝔟 hCS Φf fσ (fun σ p => rfl) f (fun p => rfl) hfan (F := F) (fun p hp => hfF p hp) hfσan
    (fun σ hσ t ht => hball σ hσ t fun c => (ht c).trans hexp)
  exact hres.1


/-- **`eq:parameter-localisation` for the centred cube function `f(s) = Φ(ℋ_n(s; 𝔟)|_{C_S}) − Φ(ℋ_n(s; 0)|_{C_S})`**
with `Φ` holomorphic, from `prop:parameter-field` at `κ₁ > κp`: the expansion over the joined `σ` and the bound of the
terms by a bound of `f` on the polydisc of the radius `e^{κp}`. -/
theorem cube_expansion_centred (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
    (hloc : IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β))
    {cPair cAvg c₆ BT B' c₄ κ κ' a₅ C₇ : ℝ}
    (hinst : TripleSetInst hG S.L β θ cPair cAvg c₆ BT B' c₄ κ κ' a₅ C₇) (hBpos : 0 < B)
    (hBT : (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * (Real.exp (16 * κp) * countND RW * B) *
        (Real.exp (16 * S.L * ccube) + 2)) ≤ BT)
    (P : RetainedPropagatorCorollaryParameters S.L) {θb ϱ : ℝ}
    (hGeo : RetainedTripleSetGeometry (Set.univ : Set Torus) P θb ϱ θ) (hPm : P.size.m₁ ≤ S.mM)
    (hR' : 12 * S.L ≤ S.R) (hc512 : ccube ≤ 1 / 512) (hc2 : 32 * (S.L : ℝ) ^ 2 * ccube ≤ 1)
    (hcP1 : 10 * (S.L : ℝ) ^ 2 * ccube ≤ cPair) (hcP2 : (S.L : ℝ) ^ 2 * ccube ≤ cPair)
    (hcA1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cAvg) (hcA2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cAvg)
    (hc6 : Real.sqrt N * (10 * (S.L : ℝ) ^ 2 * ccube) + 10 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * ccube) ≤
      c₆ / (S.L : ℝ) ^ 2)
    (hγ0 : 0 ≤ γ) (hγC : 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ ≤ min 1 (1 / C₇))
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B')
    {cL cJ rJ : ℝ} (hLev : PFLevelConsts G S.L cL) (hRow : PFRowConsts G S.L cJ rJ) (hrJ : 0 < rJ)
    (hcL1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cL) (hcL2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cL)
    (hcJ1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cJ) (hcJ2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cJ)
    (hκ1 : 1 ≤ κp)
    {Ycells : Set Torus} (hYL : Ycells ⊆ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (hYc : Yc = ⋃ c ∈ Ycells, cell (piSide (S := S) m n) c)
    {σ₀ : Finset Torus} (hσ₀ : (σ₀ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    {U : Config N (SequenceAverages.N0 S)} {v : Q4} (hv : LieCQuad G v)
    (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ₀)
      (Quad.move U v))
    (𝔟 : LBond S → Mat) {CS : Set Torus} (hCS : CS ⊆ Yc)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (Φf : F1 → E)
    (hΦ : ∀ X, AnalyticAt ℂ Φf X)
    {κ₁ c₁₂ C₁₉ : ℝ} (hκ₁ : κp < κ₁)
    (hPF : PFConclusions hG m n Yc κ₁ β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉
      (retainedLinearisingRadius S.L c₄ κ κ' B') a₅)
    (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : ∀ σ : Finset Torus, σ ⊆ σ₀ → Real.exp (112 * κ₁) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ) 𝔟) ≤ c₁₂)  (hc₁₂ : 0 ≤ c₁₂) :
    ∃ F : ℝ,
      (Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ₀ fun _ => 1) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) -
       Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ₀ fun _ => 1) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val) =
      ∑ σ ∈ (Finset.univ : Finset σ₀).powerset.filter
          (fun σ => ∀ c ∈ σ, c.val ∈ reachCells (S := S) m n Ycells (finT σ : Set Torus)),
        term (Finset.univ : Finset σ₀).toList σ (fun p =>
          Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
            (extendParam σ₀ p) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) -
          Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
            (extendParam σ₀ p) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val)) 0) ∧
      ∀ σ, ‖term (Finset.univ : Finset σ₀).toList σ (fun p =>
          Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
            (extendParam σ₀ p) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) -
          Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
            (extendParam σ₀ p) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val)) 0‖ ≤
        F * Real.exp (-(κp - 1) * σ.card) := by
  have hexp : Real.exp κp < Real.exp κ₁ := Real.exp_lt_exp.2 hκ₁
  have h0 : ∀ c : LBond S, (0 : LBond S → Mat) c ∈ G.lieC := fun _ => (GaugeGroup.mem_lieCSubmodule hG).1 (zero_mem _)
  have h0s : ∀ σ : Finset Torus, σ ⊆ σ₀ → Real.exp (112 * κ₁) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ) (0 : LBond S → Mat)) ≤ c₁₂ := by
    intro σ _
    have hn : retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ) (0 : LBond S → Mat)) ≤ 0 :=
      (retainedTripleSetLayerNorm_le _ _ _ le_rfl).2 fun c => by
        show _ * ‖(0 : LBond S → Mat) c.val‖ ≤ 0
        rw [Pi.zero_apply, norm_zero, mul_zero]
    exact (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le).trans (by rw [mul_zero]; exact hc₁₂)
  -- the holomorphy of the two cube values on the polydisc of the radius `e^{κ₁}`
  have han : ∀ 𝔟' : LBond S → Mat, (∀ c, 𝔟' c ∈ G.lieC) → (∀ σ : Finset Torus, σ ⊆ σ₀ → Real.exp (112 * κ₁) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ) 𝔟') ≤ c₁₂) →
      ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κ₁) → AnalyticAt ℂ (fun p =>
        Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
          (extendParam σ₀ p) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟')).val)) p := by
    intro 𝔟' h𝔟' h𝔟s' p hp
    have h := cubeFun_analyticAt hG hPF σ₀ hσ₀ U v hv hskew hadm CS hΦ p hp (rowsOf (ZSigma hD m n Yc σ₀) 𝔟')
      (fun c => h𝔟' c.val) (h𝔟s' σ₀ subset_rfl)
    have hin : AnalyticAt ℂ (fun q : σ₀ → ℂ => (q, rowsOf (ZSigma hD m n Yc σ₀) 𝔟')) p :=
      analyticAt_id.prod analyticAt_const
    have hc := AnalyticAt.comp_of_eq h hin rfl
    exact hc
  have hfan1 : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κ₁) → AnalyticAt ℂ (fun p =>
      Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ₀ p) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) -
      Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ₀ p) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) (0 : LBond S → Mat))).val)) p := fun p hp =>
    (han 𝔟 h𝔟 h𝔟s p hp).sub (han (0 : LBond S → Mat) h0 h0s p hp)
  obtain ⟨F, hfF⟩ := RemainderLocal.exists_bound_polydisc hexp hfan1
  refine ⟨F, cube_expansion_pair hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL
    hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hHread h0read hwep h28 hloc hinst hBpos hBT P hGeo hPm hR'
    hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC ha₅ h4 hLev hRow hrJ hcL1 hcL2 hcJ1 hcJ2 hκ1 hYL hYc hσ₀ hv hskew hadm
    𝔟 (0 : LBond S → Mat) hCS Φf _ (fun p => rfl) (fun p hp => hfan1 p fun i => (hp i).trans hexp) (fun p hp => hfF p hp) ?_⟩
  intro 𝔟' h𝔟' σ hσ t ht
  rcases h𝔟' with rfl | h𝔟'
  · exact hball_of_PF hG hPF σ₀ hσ₀ U v hv hskew hadm 𝔟' h𝔟 h𝔟s σ hσ t fun c => (ht c).trans hexp
  · rw [Set.mem_singleton_iff] at h𝔟'
    subst h𝔟'
    exact hball_of_PF hG hPF σ₀ hσ₀ U v hv hskew hadm (0 : LBond S → Mat) h0 h0s σ hσ t fun c => (ht c).trans hexp

end WalkFamilies
end CoreLean
