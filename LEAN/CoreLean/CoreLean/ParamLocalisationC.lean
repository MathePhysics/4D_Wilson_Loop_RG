module

public import CoreLean.ParamLocT
public import CoreLean.ParamLocalisationB

@[expose] public section

/-!
# `eq:parameter-localisation`, C: a parameter outside `Y₀(σ)` does not change the field on `Y₀(σ)`

`paramField_dead`: for a cell `Δ ∈ σ` which is not joined to `Y_c` inside `Y(σ)`, `ℋ_n` formed on `Z(σ)` at parameters
`t` and at `t` with `t(Δ) = 0` agree on `Y₀(σ)`: `Y₀(σ)` splits `Y(σ)` (`splitBy_reach`), the parameters agree on the
cells which meet `Y₀(σ)` (a site lies in exactly one cell), and `prop:parameter-field`(iv) (`paramField_local`).
* `formP_formP_sub`, `paramField_dead`. -/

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


omit [NeZero N] in
theorem formP_formP_sub {C C' : Set Torus} (h : C ⊆ C') (A : F1) : formP C (formP C' A) = formP C A := by
  funext μ x
  by_cases hx : S.ef x ∈ C
  · simp [formP, hx, h hx]
  · simp [formP, hx]

include hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r
  hTf hTL hTV hTr hTl hTfac

/-- **A parameter outside `Y₀(σ)` does not change `ℋ_n` on `Y₀(σ)`.** -/
theorem paramField_dead (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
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
    {σ : Finset Torus} (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    {U : Config N (SequenceAverages.N0 S)} {t : σ → ℂ} {v : Q4} (hv : LieCQuad G v)
    (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp) (Δ : σ)
    (hΔ : Δ.val ∉ reachCells (S := S) m n Ycells σ)
    (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) :
    let Φ := Quad.move U v
    let t' := Function.update t Δ 0
    let op := paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) Φ
    let op' := paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t') Φ
    let f₀ := op.green (retainedTripleCompress hG (ZSigma hD m n Yc σ) (retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p)))
    let f₀' := op'.green (retainedTripleCompress hG (ZSigma hD m n Yc σ) (retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p)))
    landauFieldNorm Φ.U (fun _ => 1) (op.H₀ 𝔟).val ≤ a₅ → landauFieldNorm Φ.U (fun _ => 1) f₀.val ≤ a₅ / 4 →
    landauFieldNorm Φ.U (fun _ => 1) (op'.H₀ 𝔟).val ≤ a₅ → landauFieldNorm Φ.U (fun _ => 1) f₀'.val ≤ a₅ / 4 →
    formP (Y0Set (S := S) m n Ycells σ) (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT
        (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ t') Φ 𝔟).val =
      formP (Y0Set (S := S) m n Ycells σ) (paramField hG m n Yc σ ωH KH ω0 K0 ωT KT
        (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ t) Φ 𝔟).val := by
  intro Φ t' op op' f₀ f₀' hB hf hB' hf'
  have hσL : (σ : Set Torus) ⊆ Lat (ellT S.L S.mT) (piSide (S := S) m n) := fun c hc => (hσ hc).1
  have hsplit := splitBy_reach (hD := hD) (RW := RW) hmn hYL hσL hYc
  have ht' : ∀ c, ‖t' c‖ < Real.exp κp := fun c => by
    by_cases h : c = Δ
    · subst h; simp only [t', Function.update_self, norm_zero]; exact Real.exp_pos _
    · simp only [t', Function.update_of_ne h]; exact ht c
  have hEq : Φ.EqOn Φ (S.ef ⁻¹' Y0Set (S := S) m n Ycells σ) :=
    ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
  have hs : ∀ c ∈ paramCubes (S := S) m n Yc,
      (∃ x : Site (SequenceAverages.N0 S), S.ef x ∈ Y0Set (S := S) m n Ycells σ ∧ S.ef x ∈ cell (piSide (S := S) m n) c) →
      extendParam σ t c = extendParam σ t' c := by
    intro c hcP ⟨x, hxY, hxc⟩
    by_cases hc : c ∈ σ
    · have hne : (⟨c, hc⟩ : σ) ≠ Δ := by
        intro he
        apply hΔ
        simp only [Y0Set, Set.mem_iUnion] at hxY
        obtain ⟨c', hc', hxc'⟩ := hxY
        have hc'L : c' ∈ Lat (ellT S.L S.mT) (piSide (S := S) m n) := by
          obtain ⟨c₀, hc₀, hpath⟩ := hc'
          rcases Relation.ReflTransGen.cases_tail hpath with h | ⟨b, -, hb⟩
          · rw [h]; exact hYL hc₀
          · exact (Set.union_subset hYL hσL) hb.2.1
        have := cell_unique hmn hc'L hcP.1 hxc' hxc
        rw [← he]
        show c ∈ _
        rw [← this]
        exact hc'
      simp only [extendParam, hc, dite_true, t', Function.update_of_ne hne]
    · simp [extendParam, hc]
  exact paramField_local hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr
    h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2 hcP1 hcP2 hcA1
    hcA2 hc6 hγ0 hγC ha₅ h4 hLev hRow hrJ hcL1 hcL2 hcJ1 hcJ2 hσ hv hv hskew hskew hadm hadm ht ht' hsplit hEq hs
    𝔟 𝔟 rfl hB hf hB' hf'

end WalkFamilies
end CoreLean
