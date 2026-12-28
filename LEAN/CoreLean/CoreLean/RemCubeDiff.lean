module

public import CoreLean.ParamFinalG
public import CoreLean.ParamLocalisationD

@[expose] public section

/-! # `eq:parameter-localisation` for the centred cube functions

The proof of `lem:remainder-local` centres the function of `A` before localising it:
`f_□(s; A) = Φ_□(ℋ_n(s; 𝔟)|_□) − Φ_□(ℋ_n(s; 0)|_□)`, and applies `eq:parameter-localisation` to this difference. The
value `Φ(ℋ_n(s; 𝔟)|_C)` does not depend on the variable of a cube of `σ` outside the reach of `σ`, at the parameters
supported in `σ` (`cube_dead`, the step of the proof of `parameter_localisation` which uses the field); a difference
of two such values has the same property, so the expansion of `parameter_expansion_open` reduces to the joined `σ`
(`cube_expansion_pair`).
* `hball_of_PF`, `cube_dead`, `cube_expansion_pair`. -/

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



/-- **The balls of `eq:parameter-localisation`** (`hball`): for every `σ ⊆ σ₀` and parameters in the polydisc,
`‖H₀𝔟‖ ≤ a₅` and `‖G̃(source)‖ ≤ a₅/4` at the data `𝔟` read on the rows of `Z(σ)`, from `PFConclusions`(x). -/
theorem hball_of_PF {G : GaugeGroup N} (hG : G.LieInput) {m n : ℕ} {Yc : Set Torus}
    {κp β B δ θ ccube cE γ : ℝ} {RX : ℕ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
    {KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ω0 : I0 → RWalk hD RW}
    {K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1} {ωT : IT → RWalk hD RW} {KT : IT → Quad S N → Src →L[ℂ] F1}
    {c₁₂ C₁₉ a₃ a₅ : ℝ}
    (hPF : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (σ₀ : Finset Torus) (hσ₀ : (σ₀ : Set Torus) ⊆ paramCubes (S := S) m n Yc) (U : Config N (SequenceAverages.N0 S))
    (v : Q4) (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ₀)
      (Quad.move U v))
    (𝔟 : LBond S → Mat) (h𝔟 : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟s : ∀ σ : Finset Torus, σ ⊆ σ₀ → Real.exp (112 * κp) *
      retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) (rowsOf (ZSigma hD m n Yc σ) 𝔟) ≤ c₁₂) :
    ∀ σ : Finset Torus, σ ⊆ σ₀ → ∀ t : σ → ℂ, (∀ c, ‖t c‖ < Real.exp κp) →
      landauFieldNorm (Quad.move U v).U (fun _ => 1) ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0
        ωT KT (extendParam σ t) (Quad.move U v)).H₀ (rowsOf (ZSigma hD m n Yc σ) 𝔟)).val ≤ a₅ ∧
      landauFieldNorm (Quad.move U v).U (fun _ => 1) ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0
        ωT KT (extendParam σ t) (Quad.move U v)).green (retainedTripleCompress hG (ZSigma hD m n Yc σ)
        (retainedTripleSource (Quad.move U v).U ((Quad.move U v).K, (Quad.move U v).ψ, (Quad.move U v).p)))).val ≤
          a₅ / 4 := by
  intro σ hσ t ht
  have hσ' : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc := (Finset.coe_subset.2 hσ).trans hσ₀
  have hadmσ := hadm.mono (YSigma_mono (S := S) (m := m) (n := n) (Yc := Yc) (Finset.coe_subset.2 hσ))
  obtain ⟨-, -, -, -, -, -, -, -, -, hx, -⟩ := hPF σ hσ' U t v hv hskew hadmσ ht
  exact hx (rowsOf (ZSigma hD m n Yc σ) 𝔟) (fun c => h𝔟 c.val) (h𝔟s σ hσ)

include hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r
  hTf hTL hTV hTr hTl hTfac hHread h0read

/-- **`Φ(ℋ_n(s; 𝔟)|_C)` does not depend on the variable of a cube `Δ ∈ σ` outside the reach of `σ`**, at the
parameters supported in `σ`. -/
theorem cube_dead (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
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
    {Ycells : Set Torus} (hYL : Ycells ⊆ Lat (ellT S.L S.mT) (piSide (S := S) m n))
    (hYc : Yc = ⋃ c ∈ Ycells, cell (piSide (S := S) m n) c)
    {σ₀ : Finset Torus} (hσ₀ : (σ₀ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    {U : Config N (SequenceAverages.N0 S)} {v : Q4} (hv : LieCQuad G v)
    (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ₀)
      (Quad.move U v))
    (𝔟 : LBond S → Mat) {CS : Set Torus} (hCS : CS ⊆ Yc)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (Φf : F1 → E)
    (hball : ∀ σ : Finset Torus, σ ⊆ σ₀ → ∀ t : σ → ℂ, (∀ c, ‖t c‖ < Real.exp κp) →
      landauFieldNorm (Quad.move U v).U (fun _ => 1) ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0
        ωT KT (extendParam σ t) (Quad.move U v)).H₀ (rowsOf (ZSigma hD m n Yc σ) 𝔟)).val ≤ a₅ ∧
      landauFieldNorm (Quad.move U v).U (fun _ => 1) ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0
        ωT KT (extendParam σ t) (Quad.move U v)).green (retainedTripleCompress hG (ZSigma hD m n Yc σ)
        (retainedTripleSource (Quad.move U v).U ((Quad.move U v).K, (Quad.move U v).ψ, (Quad.move U v).p)))).val ≤
          a₅ / 4)
    (σ : Finset σ₀) (p : σ₀ → ℂ) (hp : ∀ i, ‖p i‖ < Real.exp κp) (hp0 : ∀ i ∉ σ, p i = 0)
    (Δ' : σ₀) (hΔ'σ : Δ' ∈ σ) (hΔ'r : Δ'.val ∉ reachCells (S := S) m n Ycells (finT σ : Set Torus)) :
    Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ₀ p) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) =
      Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ₀ (Function.update p Δ' 0)) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) := by
  -- the field of `σ₀` is the field of `σ` at the parameters supported in `σ`
  have heq : ∀ q : σ₀ → ℂ, (∀ i, ‖q i‖ < Real.exp κp) → (∀ i ∉ σ, q i = 0) →
      Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ₀ q) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) =
      Φf (formP CS (paramField hG m n Yc (finT σ) ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam (finT σ) (fun c => q ⟨c.val, finT_sub σ c.prop⟩)) (Quad.move U v)
        (rowsOf (ZSigma hD m n Yc (finT σ)) 𝔟)).val) := by
    intro q hq hq0
    obtain ⟨hB, hf₀⟩ := hball σ₀ subset_rfl q hq
    have h := paramField_mono hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV
      hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hHread h0read hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512
      hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC ha₅ h4 (finT_sub σ) hσ₀ hv hskew hadm hq
      (fun c hc => hq0 c (fun h => hc ((mem_finT σ c).2 h))) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟) hB hf₀
    rw [h]
    rfl
  have hpu : ∀ i, ‖Function.update p Δ' 0 i‖ < Real.exp κp := fun i => by
    by_cases h : i = Δ'
    · subst h; simp only [Function.update_self, norm_zero]; exact Real.exp_pos _
    · rw [Function.update_of_ne h]; exact hp i
  have hpu0 : ∀ i ∉ σ, Function.update p Δ' 0 i = 0 := fun i hi => by
    have : i ≠ Δ' := fun h => hi (h ▸ hΔ'σ)
    rw [Function.update_of_ne this]; exact hp0 i hi
  rw [heq p hp hp0, heq _ hpu hpu0]
  set tσ : finT σ → ℂ := fun c => p ⟨c.val, finT_sub σ c.prop⟩
  have hΔT : Δ'.val ∈ finT σ := (mem_finT σ Δ').2 hΔ'σ
  set ΔT : finT σ := ⟨Δ'.val, hΔT⟩
  have hupd : (fun c : finT σ => Function.update p Δ' 0 ⟨c.val, finT_sub σ c.prop⟩) = Function.update tσ ΔT 0 := by
    funext c
    by_cases h : c = ΔT
    · subst h; simp [tσ, ΔT]
    · have h' : (⟨c.val, finT_sub σ c.prop⟩ : σ₀) ≠ Δ' := fun he => h (Subtype.ext (by
        have := congrArg Subtype.val he; simpa [ΔT] using this))
      rw [Function.update_of_ne h', Function.update_of_ne h]
  rw [hupd]
  have hσT : ((finT σ : Finset Torus) : Set Torus) ⊆ paramCubes (S := S) m n Yc :=
    (Finset.coe_subset.2 (finT_sub σ)).trans hσ₀
  have hadmT := hadm.mono (YSigma_mono (S := S) (m := m) (n := n) (Yc := Yc) (Finset.coe_subset.2 (finT_sub σ)))
  have htσ : ∀ c, ‖tσ c‖ < Real.exp κp := fun c => hp _
  have htσ' : ∀ c, ‖Function.update tσ ΔT 0 c‖ < Real.exp κp := fun c => by
    by_cases h : c = ΔT
    · subst h; simp only [Function.update_self, norm_zero]; exact Real.exp_pos _
    · rw [Function.update_of_ne h]; exact htσ c
  obtain ⟨hB, hf₀⟩ := hball (finT σ) (finT_sub σ) tσ htσ
  obtain ⟨hB', hf₀'⟩ := hball (finT σ) (finT_sub σ) (Function.update tσ ΔT 0) htσ'
  have hdead := paramField_dead hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV
    hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2 hcP1 hcP2
    hcA1 hcA2 hc6 hγ0 hγC ha₅ h4 hLev hRow hrJ hcL1 hcL2 hcJ1 hcJ2 hYL hYc hσT hv hskew hadmT htσ ΔT hΔ'r
    (rowsOf (ZSigma hD m n Yc (finT σ)) 𝔟) hB hf₀ hB' hf₀'
  have hCY : CS ⊆ Y0Set (S := S) m n Ycells (finT σ : Set Torus) := by
    intro z hz
    have hz' := hCS hz
    rw [hYc] at hz'
    simp only [Set.mem_iUnion] at hz'
    obtain ⟨c, hc, hzc⟩ := hz'
    simp only [Y0Set, Set.mem_iUnion]
    exact ⟨c, ⟨c, hc, Relation.ReflTransGen.refl⟩, hzc⟩
  conv_lhs => arg 1; rw [← formP_formP_sub hCY]
  conv_rhs => arg 1; rw [← formP_formP_sub hCY, hdead]


/-- **`eq:parameter-localisation` for `f(s) = Φ(ℋ_n(s; 𝔟₁)|_C) − Φ(ℋ_n(s; 𝔟₂)|_C)`.** -/
theorem cube_expansion_pair (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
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
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (Φf : F1 → E)
    (f : (σ₀ → ℂ) → E)
    (hf : ∀ p, f p = Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT
      (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ₀ p) (Quad.move U v)
      (rowsOf (ZSigma hD m n Yc σ₀) 𝔟₁)).val) - Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT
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
      Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ₀ p) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) =
      Φf (formP CS (paramField hG m n Yc σ₀ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ₀ (Function.update p Δ' 0)) (Quad.move U v) (rowsOf (ZSigma hD m n Yc σ₀) 𝔟)).val) :=
    fun 𝔟 h𝔟 => cube_dead hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr
      h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hHread h0read hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2
      hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC ha₅ h4 hLev hRow hrJ hcL1 hcL2 hcJ1 hcJ2 hYL hYc hσ₀ hv hskew hadm 𝔟 hCS
      Φf (hball 𝔟 h𝔟) σ p hp hp0 Δ' hΔ'σ hΔ'r
  rw [hf, hf, hd 𝔟₁ (Set.mem_insert _ _), hd 𝔟₂ (Set.mem_insert_of_mem _ rfl)]

end WalkFamilies
end CoreLean
