module

public import CoreLean.ParamCanonical
public import CoreLean.ParamFieldE

@[expose] public section

/-!
# `prop:parameter-field`(iii): the function of the fluctuation with parameters and its holomorphy

`paramField` is `ℋ_n(s; 𝔟)` of `def:parameter-operators`(ii): the canonical reconstructed solution
(`tripleSolCan`) of the triple of the operators with parameters (`paramTripleOps`). It is one function of the
parameters, the quadruple, and the data; `paramField_analyticAt` gives its holomorphy along every complex-linear
family (`tripleSolCan_analyticAt`, with the conclusions of `prop:triple-set` at the good points, `pf_fixedPoints`).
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


/-- **The function of the fluctuation with parameters** `ℋ_n(s; 𝔟)` (`def:parameter-operators`(ii)): the
reconstructed solution of the triple `(H(s), H₀(s), G̃(s))` on `Z(σ)` at the moved configuration of the quadruple,
with the data `𝔟` on the rows of `Z(σ)` and the force `𝔣₀ = G̃(s)π_Z𝐉`, `𝐉 = D^*_𝐔K + D_𝐔ψ + p`, at the radii
`a₃`, `a₅` of `prop:triple-set`. -/
def paramField {G : GaugeGroup N} (hG : G.LieInput) (m n : ℕ) (Yc : Set Torus) (σ : Finset Torus)
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW) (KH : IH → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ω0 : I0 → RWalk hD RW) (K0 : I0 → Quad S N → (LBond S → Mat) →L[ℂ] F1)
    (ωT : IT → RWalk hD RW) (KT : IT → Quad S N → Src →L[ℂ] F1) (a₃ a₅ : ℝ) (s : Torus → ℂ) (Φ : Quad S N)
    (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) : retainedTripleFineSpace hG (ZSigma hD m n Yc σ) :=
  tripleSolCan hG (ZSigma hD m n Yc σ) Φ.U (Φ.K, Φ.ψ, Φ.p)
    (paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT s Φ) a₃ a₅ 𝔟
    ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT s Φ).green
      (retainedTripleCompress hG (ZSigma hD m n Yc σ) (retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p))))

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


/-- **`prop:parameter-field`(iii), the holomorphy**: along every complex-linear family `w ↦ (t + τw, v + φw, 𝔟 + χw)`
of parameters on `σ`, `𝔤^c`-valued entries (`K` antisymmetric), and data, good at `0`, with `B'‖𝔟‖ ≤ a₅` and, for
`𝔄 = H₀𝔟` and the force `𝔣₀` at `0`, `‖𝔄‖ < a₅`, `‖𝔣₀‖ < a₅/4` and `2‖𝔣₀‖ + C₇(γ''‖𝔄‖ + ‖𝔄‖²) + ‖𝔄‖ < a₅`, the
function `ℋ_n` is analytic at `0`. -/
theorem paramField_analyticAt (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
    (hloc : IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β))
    {cPair cAvg c₆ BT B' c₄ κ κ' a₅ C₇ : ℝ}
    (hinst : TripleSetInst hG S.L β θ cPair cAvg c₆ BT B' c₄ κ κ' a₅ C₇) (hBpos : 0 < B)
    (hBT : (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * (Real.exp (16 * κp) * countND RW * B) *
        (Real.exp (16 * S.L * ccube) + 2)) ≤ BT)
    (ha₅ : 0 < a₅) (h4 : 4 * a₅ ≤ retainedLinearisingRadius S.L c₄ κ κ' B')
    (P : RetainedPropagatorCorollaryParameters S.L) {θb ϱ : ℝ}
    (hGeo : RetainedTripleSetGeometry (Set.univ : Set Torus) P θb ϱ θ) (hPm : P.size.m₁ ≤ S.mM)
    (hR' : 12 * S.L ≤ S.R) (hc512 : ccube ≤ 1 / 512) (hc2 : 32 * (S.L : ℝ) ^ 2 * ccube ≤ 1)
    (hcP1 : 10 * (S.L : ℝ) ^ 2 * ccube ≤ cPair) (hcP2 : (S.L : ℝ) ^ 2 * ccube ≤ cPair)
    (hcA1 : (S.L : ℝ) ^ 2 * (10 * (S.L : ℝ) ^ 2 * ccube) ≤ cAvg) (hcA2 : (S.L : ℝ) * ((S.L : ℝ) ^ 2 * ccube) ≤ cAvg)
    (hc6 : Real.sqrt N * (10 * (S.L : ℝ) ^ 2 * ccube) + 10 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) ^ 2 * ccube) ≤
      c₆ / (S.L : ℝ) ^ 2)
    (hγ0 : 0 ≤ γ) (hγC : 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ ≤ min 1 (1 / C₇))
    {σ : Finset Torus} (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) {U : Config N (SequenceAverages.N0 S)}
    {t : σ → ℂ} {v : Q4} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {τ : W →L[ℂ] (σ → ℂ)} {φ : W →L[ℂ] Q4} (hv : ∀ w, LieCQuad G (v + φ w))
    (hskew : ∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x)
    (h0 : pfGood (hD := hD) (RW := RW) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) m n Yc σ κp U t v τ φ 0)
    {𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat}
    {χ : W →L[ℂ] (retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat)} (h𝔟L : ∀ c, 𝔟 c ∈ G.lieC)
    (h𝔟B : B' * retainedTripleSetLayerNorm (ZSigma hD m n Yc σ) (fun _ => 1) 𝔟 ≤ a₅)
    (hB₀ : landauFieldNorm (Quad.move U v).U (fun _ => 1)
      ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)).H₀ 𝔟).val
        < a₅)
    (hf₀ : landauFieldNorm (Quad.move U v).U (fun _ => 1)
      ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)).green
        (retainedTripleCompress hG (ZSigma hD m n Yc σ) (retainedTripleSource (Quad.move U v).U
          ((Quad.move U v).K, (Quad.move U v).ψ, (Quad.move U v).p)))).val < a₅ / 4)
    (hE : 2 * landauFieldNorm (Quad.move U v).U (fun _ => 1)
      ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)).green
        (retainedTripleCompress hG (ZSigma hD m n Yc σ) (retainedTripleSource (Quad.move U v).U
          ((Quad.move U v).K, (Quad.move U v).ψ, (Quad.move U v).p)))).val +
      C₇ * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ * landauFieldNorm (Quad.move U v).U (fun _ => 1)
        ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)).H₀ 𝔟).val
        + landauFieldNorm (Quad.move U v).U (fun _ => 1)
        ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)).H₀
          𝔟).val ^ 2) + landauFieldNorm (Quad.move U v).U (fun _ => 1)
        ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)).H₀ 𝔟).val
        < a₅) :
    AnalyticAt ℂ (fun w => paramField hG m n Yc σ ωH KH ω0 K0 ωT KT
      (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ (t + τ w)) (Quad.move U (v + φ w)) (𝔟 + χ w)) 0 := by
  have hfp : ∀ w, pfGood (hD := hD) (RW := RW) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) m n Yc σ κp
      U t v τ φ w → _ := fun w hw => pf_fixedPoints hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12
    h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR'
    hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hw
  have hops := pf_ops_analyticAt hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL
    hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hσ hv h0
  have hVan : ∀ i x, AnalyticAt ℂ (fun w => ((Quad.move U (v + φ w)).U i x : Mat)) 0 := fun i x =>
    move_link_analyticAt U v φ i x
  have hsan : AnalyticAt ℂ (fun w => (v + φ w).2) 0 :=
    ((ContinuousLinearMap.snd ℂ _ _).analyticAt _).comp (analyticAt_const.add (φ.analyticAt 0))
  have hJ : AnalyticAt ℂ (fun w => retainedTripleCompress hG (ZSigma hD m n Yc σ)
      (retainedTripleSource (Quad.move U (v + φ w)).U (v + φ w).2)) 0 :=
    ((LinearMap.toContinuousLinearMap (retainedTripleCompress hG (ZSigma hD m n Yc σ))).analyticAt _).comp
      (retainedTripleSource_analyticAt hVan hsan)
  have hfan := analyticAt_linearMap_apply (T := fun w => (paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0
    ωT KT (extendParam σ (t + τ w)) (Quad.move U (v + φ w))).green) hops.2.2 hJ
  have hν : AnalyticAt ℂ (fun w => 𝔟 + χ w) 0 := analyticAt_const.add (χ.analyticAt 0)
  have e0 : t + τ 0 = t := by rw [map_zero, add_zero]
  have e0' : v + φ 0 = v := by rw [map_zero, add_zero]
  have e0'' : 𝔟 + χ 0 = 𝔟 := by rw [map_zero, add_zero]
  refine tripleSolCan_analyticAt (hfp 0 h0) ((pf_good_eventually hloc hv h0).mono fun w hw => ?_) ha₅ h4
    (fun i x => (hVan i x).continuousAt) hops.2.1 hν hfan ?_ ?_ ?_ ?_ ?_
  · obtain ⟨D, -, hD⟩ := hfp w hw
    exact ⟨D, hD⟩
  · simpa only [e0''] using h𝔟L
  · simpa only [e0''] using h𝔟B
  · simpa only [e0, e0', e0'', map_zero, add_zero] using hB₀
  · simpa only [e0, e0', map_zero, add_zero] using hf₀
  · simpa only [e0, e0', e0'', map_zero, add_zero] using hE

end WalkFamilies
end CoreLean
