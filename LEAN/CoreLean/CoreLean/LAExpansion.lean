module

public import CoreLean.RemCubeDiff

@[expose] public section

/-! # `eq:parameter-localisation` for a function of the two fields

BALABAN_CORE.tex, proof of `prop:localised-action`, "The expansions and the potentials": "For a constituent `𝔠` and a
quadruple `q` at which it is formed, let `f_𝔠(s) ≔ 𝖪_𝔠` at the pair of `q` and at the field `𝓗°(q; s; a)` with the
centre `Y_𝔠`. […] The field is read on a subset of the centre, the centre is connected, and by the locality of
Proposition `prop:parameter-field`(iv), `f_𝔠(s)` depends on the parameters, on `a`, and on the quadruple in the
connected component of `Y(σ)` which contains the centre; the argument which gives `eq:parameter-localisation` uses no
more than this."

The field `𝓗° = 𝓗_n(s; 𝔟) − 𝓗_n(s; 0)` is a function of the two fields with parameters; `cube_expansion_two` is
`cube_expansion_pair` for a function `Ψ` of the pair `(ℋ_n(s; 𝔟₁)|_C, ℋ_n(s; 𝔟₂)|_C)`: each of the two fields does not
change when the parameter of a cube of `σ` outside the reach of `σ` is set to `0` (`cube_dead` with the identity), so
neither does `Ψ`, and the expansion reduces to the joined `σ`. -/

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

/-- **`eq:parameter-localisation` for `f(s) = Ψ(ℋ_n(s; 𝔟₁)|_C, ℋ_n(s; 𝔟₂)|_C)`.** -/
theorem cube_expansion_two (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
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
    (𝔟₁ 𝔟₂ : LBond S → Mat) {CS : Set Torus} (hCS : CS ⊆ Yc)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (Ψ : F1 × F1 → E)
    (f : (σ₀ → ℂ) → E)
    (hf : ∀ p, f p = Ψ (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT
      (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ₀ p) (Quad.move U v)
      (rowsOf (ZSigma hD m n Yc σ₀) 𝔟₁)).val, formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT
      (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ₀ p) (Quad.move U v)
      (rowsOf (ZSigma hD m n Yc σ₀) 𝔟₂)).val))
    (hfan : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κp) → AnalyticAt ℂ f p) {F : ℝ}
    (hfF : ∀ p : σ₀ → ℂ, (∀ i, ‖p i‖ < Real.exp κp) → ‖f p‖ ≤ F)
    (hball : ∀ 𝔟 ∈ ({𝔟₁, 𝔟₂} : Set (LBond S → Mat)), ∀ σ : Finset Torus, σ ⊆ σ₀ → ∀ t : σ → ℂ,
      (∀ c, ‖t c‖ < Real.exp κp) →
      landauFieldNorm (Quad.move U v).U (fun _ => 1) ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0
        ωT KT (extendParam σ t) (Quad.move U v)).H₀ (rowsOf (ZSigma hD m n Yc σ) 𝔟)).val ≤ a₅ ∧
      landauFieldNorm (Quad.move U v).U (fun _ => 1) ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0
        ωT KT (extendParam σ t) (Quad.move U v)).green (retainedTripleCompress hG (ZSigma hD m n Yc σ)
        (retainedTripleSource (Quad.move U v).U ((Quad.move U v).K, (Quad.move U v).ψ, (Quad.move U v).p)))).val ≤
          a₅ / 4) :
    f (fun _ => 1) = ∑ σ ∈ (Finset.univ : Finset σ₀).powerset.filter
        (fun σ => ∀ c ∈ σ, c.val ∈ reachCells (S := S) m n Ycells (finT σ : Set Torus)),
        term (Finset.univ : Finset σ₀).toList σ f 0 ∧
      ∀ σ, ‖term (Finset.univ : Finset σ₀).toList σ f 0‖ ≤ F * Real.exp (-(κp - 1) * σ.card) := by
  set l := (Finset.univ : Finset σ₀).toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hlu : ∀ i, i ∈ l := fun i => Finset.mem_toList.2 (Finset.mem_univ i)
  obtain ⟨hexp, hbound, hvanish⟩ := parameter_expansion_open l hl hlu hκ1 f hfan hfF
  refine ⟨?_, hbound⟩
  rw [hexp]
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
  have hd : ∀ 𝔟 ∈ ({𝔟₁, 𝔟₂} : Set (LBond S → Mat)),
      formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ₀ p) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val =
      formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ₀ (Function.update p Δ' 0)) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val :=
    fun 𝔟 h𝔟 => cube_dead hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr
      h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hHread h0read hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2
      hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC ha₅ h4 hLev hRow hrJ hcL1 hcL2 hcJ1 hcJ2 hYL hYc hσ₀ hv hskew hadm 𝔟 hCS
      (E := F1) id (hball 𝔟 h𝔟) σ p hp hp0 Δ' hΔ'σ hΔ'r
  rw [hf, hf, hd 𝔟₁ (Set.mem_insert _ _), hd 𝔟₂ (Set.mem_insert_of_mem _ rfl)]

end WalkFamilies
end CoreLean
