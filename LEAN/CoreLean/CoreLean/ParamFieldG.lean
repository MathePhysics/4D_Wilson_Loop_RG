module

public import CoreLean.ParamFieldF
public import CoreLean.ParamCanonical3

@[expose] public section

/-!
# `prop:parameter-field`(iii), (v), (vii): the function at one quadruple

`paramFieldSrc` is `ℋ_n(s; 𝔟; 𝔣)`. At one quadruple the conclusions of `prop:triple-set` hold
(`pf_fixedPoints_at`, the constant family), and `tripleSolCan_lipschitz` and `tripleSolCan_zero` give the bounds.
-/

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
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)


/-- **The function of the fluctuation with parameters at an arbitrary force** `ℋ_n(s; 𝔟; 𝔣)`
(`prop:parameter-field`(vii)): the function `ℋ(𝔟; 𝔣)` of the triple `(H(s), H₀(s), G̃(s))`; `ℋ_n(s; 𝔟)` is
`ℋ_n(s; 𝔟; G̃(s)π_Z𝐉)` (`paramField_eq_src`). -/
def paramFieldSrc {G : GaugeGroup N} (hG : G.LieInput) (m n : ℕ) (Yc : Set Torus) (σ : Finset Torus)
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW) (KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ω0 : I0 → RWalk hD RW) (K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ωT : IT → RWalk hD RW) (KT : IT → Quad S N → Src →L[ℂ] F1) (a₃ a₅ : ℝ) (s : Torus → ℂ) (Φ : Quad S N)
    (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) (𝔣 : retainedTripleFineSpace hG (ZSigma hD m n Yc σ)) :
    retainedTripleFineSpace hG (ZSigma hD m n Yc σ) :=
  tripleSolCan hG (ZSigma hD m n Yc σ) Φ.U (Φ.K, Φ.ψ, Φ.p)
    (paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT s Φ) a₃ a₅ 𝔟 𝔣

theorem paramField_eq_src {G : GaugeGroup N} (hG : G.LieInput) (m n : ℕ) (Yc : Set Torus) (σ : Finset Torus)
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW) (KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ω0 : I0 → RWalk hD RW) (K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ωT : IT → RWalk hD RW) (KT : IT → Quad S N → Src →L[ℂ] F1) (a₃ a₅ : ℝ) (s : Torus → ℂ) (Φ : Quad S N)
    (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) :
    paramField hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ s Φ 𝔟 =
      paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT a₃ a₅ s Φ 𝔟
        ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT s Φ).green
          (retainedTripleCompress hG (ZSigma hD m n Yc σ) (retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p)))) :=
  rfl

/-- The second entry of a moved quadruple. -/
theorem quad_move_src (U : Config N (SequenceAverages.N0 S)) (v : Q4) :
    ((Quad.move U v).K, (Quad.move U v).ψ, (Quad.move U v).p) = v.2 := rfl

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

include hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r
  hTf hTL hTV hTr hTl hTfac


/-- **The conclusions of `prop:triple-set` at one quadruple** (the constant family on `ℂ`). -/
theorem pf_fixedPoints_at (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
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
    {σ : Finset Torus} (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) {U : Config N (SequenceAverages.N0 S)}
    {t : σ → ℂ} {v : Q4} (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp) :
    RetainedTripleSetFixedPointsAt hG (ZSigma hD m n Yc σ) (0 : ℂ) (fun _ => (Quad.move U v).U) (fun _ => v.2)
      (fun _ => paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t)
        (Quad.move U v)) β B' θ (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ) c₄ κ κ' a₅ C₇ := by
  have h := pf_fixedPoints hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr
    h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2 hcP1 hcP2 hcA1
    hcA2 hc6 hγ0 hγC hσ (U := U) (t := t) (v := v) (W := ℂ) (τ := 0) (φ := 0)
    (fun w => by simpa only [ContinuousLinearMap.zero_apply, add_zero] using hv)
    (fun w μ ν x => by simpa only [ContinuousLinearMap.zero_apply, add_zero] using hskew μ ν x) (w₁ := 0)
    ⟨by simpa only [ContinuousLinearMap.zero_apply, add_zero] using hadm,
      by simpa only [ContinuousLinearMap.zero_apply, add_zero] using ht⟩
  simpa only [ContinuousLinearMap.zero_apply, add_zero] using h

/-- **`prop:parameter-field`(iii), (v), (vii): the Lipschitz bound** of `ℋ_n(s; 𝔟; 𝔣)` at a quadruple, in every
weighted norm of a rate `θ/2`, for data with values in `𝔤^c`, `B'‖𝔟‖ ≤ a₅`, `‖H₀(s)𝔟‖ < a₅`, and forces
`‖𝔣‖ < a₅/4`. -/
theorem paramFieldSrc_lipschitz (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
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
    {σ : Finset Torus} (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) {U : Config N (SequenceAverages.N0 S)}
    {t : σ → ℂ} {v : Q4} (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp)  (ha₅ : 0 < a₅)
    (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B') (hB'0 : 0 ≤ B') (hC₇ : 0 ≤ C₇) {w : Bp S → ℝ}
    (hw : landauWeightOfRate (θ / 2) w) {𝔟 𝔟' : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat}
    (h𝔟L : ∀ c, 𝔟 c ∈ G.lieC) (h𝔟L' : ∀ c, 𝔟' c ∈ G.lieC)
    (hB1 : B' * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟 ≤ a₅)
    (hB2 : B' * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟' ≤ a₅)
    (hH1 : landauFieldNorm (Quad.move U v).U (fun _ => 1)
      ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)).H₀ 𝔟).val
        < a₅)
    (hH2 : landauFieldNorm (Quad.move U v).U (fun _ => 1)
      ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)).H₀ 𝔟').val
        < a₅)
    {𝔣 𝔣' : retainedTripleFineSpace hG (ZSigma hD m n Yc σ)}
    (hf1 : landauFieldNorm (Quad.move U v).U (fun _ => 1) 𝔣.val < a₅ / 4)
    (hf2 : landauFieldNorm (Quad.move U v).U (fun _ => 1) 𝔣'.val < a₅ / 4) :
    retainedTripleResponseNorm (Quad.move U v).U w β
      (paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ t)
        (Quad.move U v) 𝔟 𝔣 -
      paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ t)
        (Quad.move U v) 𝔟' 𝔣').val ≤
      C₇ * (retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) w (𝔟 - 𝔟') +
        retainedTripleResponseNorm (Quad.move U v).U w β (𝔣 - 𝔣').val) := by
  simp only [paramFieldSrc, quad_move_src]
  exact tripleSolCan_lipschitz (pf_fixedPoints_at hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0
    hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2
    hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hadm ht) ha₅ h4 hw h𝔟L h𝔟L' hB1 hB2 hH1 hH2 hf1 hf2 hB'0 hC₇

/-- `ℋ_n(s; 0; 0) = 0` at a quadruple. -/
theorem paramFieldSrc_zero (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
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
    {σ : Finset Torus} (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) {U : Config N (SequenceAverages.N0 S)}
    {t : σ → ℂ} {v : Q4} (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp)  (ha₅ : 0 < a₅)
    (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B') :
    paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ t)
      (Quad.move U v) 0 0 = 0 := by
  have hfp := pf_fixedPoints_at hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0
    hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR' hc512 hc2
    hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hadm ht
  have h0 := tripleSolCan_zero hfp ha₅ h4
  simp only [paramFieldSrc, quad_move_src]
  exact h0

end WalkFamilies
end CoreLean
