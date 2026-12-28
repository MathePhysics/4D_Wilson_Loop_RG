module

public import CoreLean.ParamFieldC
public import CoreLean.ParamFieldD

@[expose] public section

/-!
# `prop:parameter-field`: the conclusions of `prop:triple-set` along a family

At every good point of a family the triple of the operators with parameters, with the moved configuration and the
second entry `(K, ψ, p)`, has the conclusions of `prop:triple-set` (`pf_fixedPoints`).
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


/-- **The conclusions of `prop:triple-set` at every good point** of a family `(t + τw, v + φw)`, for the triple
`(paramTripleOps, Φ.U, (K, ψ, p))` on `Z(σ)` with `Y = 𝕋`: the configurations and the source are analytic, the maps
of the triple are analytic (`pf_ops_analyticAt`), and near the point the background (`triple_background`), the data
(`triple_data`, `γ'' = 5L⁴L^{2β}γ`), and (T1), (T3) (`pf_ops_good`) hold. -/
theorem pf_fixedPoints (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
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
    {t : σ → ℂ} {v : Q4} {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
    {τ : W →L[ℂ] (σ → ℂ)} {φ : W →L[ℂ] Q4} (hv : ∀ w, LieCQuad G (v + φ w))
    (hskew : ∀ w μ ν x, (v + φ w).2.1 μ ν x = -(v + φ w).2.1 ν μ x) {w₁ : W}
    (h : pfGood (hD := hD) (RW := RW) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) m n Yc σ κp U t v τ φ w₁) :
    RetainedTripleSetFixedPointsAt hG (ZSigma hD m n Yc σ) w₁ (fun w => (Quad.move U (v + φ w)).U)
      (fun w => (v + φ w).2)
      (fun w => paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ (t + τ w))
        (Quad.move U (v + φ w))) β B' θ (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ) c₄ κ κ' a₅ C₇ := by
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hBtpos : 0 < (2 + (S.L : ℝ) ^ 2 * Real.exp (θ * (4 * S.L + 2))) * ((S.L : ℝ) ^ (3 : ℝ) *
      (S.toContSeq).c1 (1 / 4) (δ / 2) * (Real.exp (16 * κp) * countND RW * B) *
        (Real.exp (16 * S.L * ccube) + 2)) := by
    have hc1 := c1_pos S (by norm_num : (0 : ℝ) < 1 / 4) (half_pos hδ)
    have hN : (0 : ℝ) < countND RW := by unfold countND; positivity
    have hL3 : (0 : ℝ) < (S.L : ℝ) ^ (3 : ℝ) := Real.rpow_pos_of_pos hL0 _
    positivity
  have hops := pf_ops_analyticAt hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL
    hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hσ hv h
  -- the configurations, recentred at `w₁`
  have hVan : ∀ i x, x ∈ bondsOf (S.ef ⁻¹' (Set.univ : Set Torus)) i →
      AnalyticAt ℂ (fun w => ((Quad.move U (v + φ w)).U i x : Mat)) w₁ := fun i x _ => by
    refine analyticAt_of_shift ?_
    have e : (fun w => ((Quad.move U (v + φ (w₁ + w))).U i x : Mat)) =
        fun w => ((Quad.move U ((v + φ w₁) + φ w)).U i x : Mat) := by
      funext w; rw [map_add, add_assoc]
    rw [e]
    exact move_link_analyticAt U (v + φ w₁) φ i x
  have hsan : AnalyticAt ℂ (fun w => (v + φ w).2) w₁ :=
    ((ContinuousLinearMap.snd ℂ _ _).analyticAt _).comp (analyticAt_const.add (φ.analyticAt w₁))
  refine (hinst S rfl Set.univ (ZSigma hD m n Yc σ) Set.univ P θb ϱ (10 * (S.L : ℝ) ^ 2 * ccube)
    ((S.L : ℝ) ^ 2 * ccube) (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ) hGeo (Set.subset_univ _)
    (fun _ _ => Set.subset_univ _) (by positivity) hcP1 (by positivity) hcP2 hcA1 hcA2 hc6
    (by have := Real.rpow_nonneg hL0.le (2 * β); positivity) hγC W w₁ _ _ _ hVan hsan
    (fun ν => ⟨hops.1 ν, hops.2.1 ν⟩) hops.2.2 ?_).2
  filter_upwards [pf_good_eventually hloc hv h] with w hw
  refine ⟨triple_background hD hR' h12 hc512 hw.1 _ (fun hh => hh hPm), ?_, ?_⟩
  · exact triple_data hD hR' h12 h10 hc0 hc2 hβ hγ0 hw.1 (fun i j x _ => ⟨(hv w).2.1 i j x, hskew w i j x⟩)
      (fun x _ => (hv w).2.2.1 x) (fun i x _ => (hv w).2.2.2 i x)
  · exact tripleSetOperatorBounds_mono hG hBtpos hBT (pf_ops_good hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog
      hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hw).2.2.2

end WalkFamilies
end CoreLean
