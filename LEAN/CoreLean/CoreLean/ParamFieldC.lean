module

public import CoreLean.ParamBackground
public import CoreLean.ParamFieldB

@[expose] public section

/-!
# `prop:parameter-field`: the canonical triple at the good points

In the setting of `parameter_triple_of_families` on `𝔔_X`, at a good point of a family the canonical triple
`paramTripleOps` has the values `H(s)`, `H₀(s)`, `G̃(s)` and (T1), (T3) with the constant of that theorem, the
transports in the windows of `Z(σ)` being at most `e^{16Lc_cube}` (`window_transport`) (`pf_ops_good`); its maps are
analytic along the family (`pf_ops_analyticAt`).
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

/-- **The canonical triple at a good point** has the values of the operators with parameters and (T1), (T3) with
the constant of `parameter_triple_of_families`, the window transports being at most `e^{16Lc_cube}`. -/
theorem pf_ops_good {σ : Finset Torus} {U : Config N (SequenceAverages.N0 S)} {t : σ → ℂ} {v : Q4} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℂ W] {τ : W →L[ℂ] (σ → ℂ)} {φ : W →L[ℂ] Q4} {w : W}
    (h : pfGood (hD := hD) (RW := RW) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) m n Yc σ κp U t v τ φ w) :
    let Zs := ZSigma hD m n Yc σ
    let s := extendParam σ (t + τ w)
    let Φ := Quad.move U (v + φ w)
    let op := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT s Φ
    let b := Real.exp (16 * κp) * countND RW * B
    let Bt := (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * b * (Real.exp (16 * S.L * ccube) + 2))
    (∀ ν, (op.H ν).val = opParam m n Yc ωH KH s Φ (extRows Zs ν)) ∧
      (∀ ν, (op.H₀ ν).val = opParam m n Yc ω0 K0 s Φ (extRows Zs ν)) ∧
      (∀ g, (op.green g).val = opParam m n Yc ωT KT s Φ (0, 0, g.val)) ∧
      RetainedTripleSetOperatorBounds (S := S) hG Zs Φ.U op β Bt θ := by
  intro Zs s Φ op b Bt
  obtain ⟨hs, hs0⟩ := pf_params (m := m) (n := n) (Yc := Yc) (κp := κp) h.2
  obtain ⟨op', hH, hH₀, hg, hb⟩ := parameter_triple_of_families hG h4L hM3 hsep hRM4 hMw hn hmn hκp hs hs0 Φ h.1
    β hβ hδ hδM hlog hr hθ0 hθ hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac (Real.exp_pos _).le
    (fun y hy x x' γ' hx hx' hp Z => window_transport hD h12 h10 hc0 h.1 y hy x x' γ' hx hx' hp Z)
  have e : op = op' := paramTripleOps_eq hH hH₀ hg
  rw [e]
  exact ⟨hH, hH₀, hg, hb⟩

/-- **The maps of the canonical triple are analytic along the family at a good point**: near the point they have the
values of the operators with parameters (`pf_ops_good`, the good points being open), which are analytic
(`pf_opParam_analyticAt`). -/
theorem pf_ops_analyticAt (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
    (hloc : IsLocalDomains G (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)) {σ : Finset Torus}
    (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) {U : Config N (SequenceAverages.N0 S)} {t : σ → ℂ}
    {v : Q4} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {τ : W →L[ℂ] (σ → ℂ)} {φ : W →L[ℂ] Q4}
    (hv : ∀ w, LieCQuad G (v + φ w)) {w₁ : W}
    (h : pfGood (hD := hD) (RW := RW) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) m n Yc σ κp U t v τ φ w₁) :
    let op := fun w => paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ (t + τ w))
      (Quad.move U (v + φ w))
    (∀ ν, AnalyticAt ℂ (fun w => (op w).H ν) w₁) ∧ (∀ ν, AnalyticAt ℂ (fun w => (op w).H₀ ν) w₁) ∧
      ∀ g, AnalyticAt ℂ (fun w => (op w).green g) w₁ := by
  intro op
  have hev := pf_good_eventually hloc hv h
  have hgood : ∀ w, pfGood (hD := hD) (RW := RW) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) m n Yc σ κp
      U t v τ φ w → _ := fun w hw => pf_ops_good hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10
    hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hw
  have dk := dataKind_isBlockNorm (N := N) S (CoreLean.WalkFamilies.L_le_RM hR)
  have fk := fieldKind1_isBlockNorm (N := N) (S := S) β
  have dvk := divKind_isBlockNorm (N := N) (S := S) β
  refine ⟨fun ν => ?_, fun ν => ?_, fun g => ?_⟩
  · refine analyticAt_submodule_of_val ((pf_opParam_analyticAt hwep h28 hsep hMw hn hmn Yc dk fk
      dataKind_isSeminormKind (fieldKind1_isSeminormKind β) hloc hHf hκp hδ hδM hσ U t v τ φ hv h
      (extRows (ZSigma hD m n Yc σ) ν)).congr ?_)
    filter_upwards [hev] with w hw
    exact ((hgood w hw).1 ν).symm
  · refine analyticAt_submodule_of_val ((pf_opParam_analyticAt hwep h28 hsep hMw hn hmn Yc dk fk
      dataKind_isSeminormKind (fieldKind1_isSeminormKind β) hloc h0f hκp hδ hδM hσ U t v τ φ hv h
      (extRows (ZSigma hD m n Yc σ) ν)).congr ?_)
    filter_upwards [hev] with w hw
    exact ((hgood w hw).2.1 ν).symm
  · refine analyticAt_submodule_of_val ((pf_opParam_analyticAt hwep h28 hsep hMw hn hmn Yc dvk fk
      (divKind_isSeminormKind β) (fieldKind1_isSeminormKind β) hloc hTf hκp hδ hδM hσ U t v τ φ hv h
      ((0, 0, g.val) : Src)).congr ?_)
    filter_upwards [hev] with w hw
    exact ((hgood w hw).2.2.1 g).symm

end WalkFamilies
end CoreLean
