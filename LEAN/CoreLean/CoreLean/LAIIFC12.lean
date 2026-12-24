module

public import CoreLean.ParamFieldG
public import CoreLean.WalkExpansionParameters

@[expose] public section

/-! # The inputs of the lifts in one setting: the fixed points and the summability of the walk sums

BALABAN_CORE.tex, `prop:parameter-field` and `lem:walk-expansion-parameters`: at a quadruple admissible for `𝔔_X` on
`Y(σ)` and parameters below `e^{κ₁}`, the walk sums `Σ_ι s_{ω(ι)}K_ι(Φ)f` of the three families converge
(`lem:walk-expansion-parameters`(i), with the operators defined on `Y(σ)` by (ii), `walk_expansion_parameters`)
(`pf_opParam_summable`), and the conclusions of `prop:triple-set` hold at the quadruple with the constants of the
instance (`pf_fixedPoints_at`, unfolded to the linearising step `D`) (`pf_lift_half`). These are the parts of `LiftInputs`
in one setting which do not read the data at the rows.
* `pf_opParam_summable`, `pf_lift_half`. -/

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

omit [NeZero N] in
/-- **The walk sums converge at an admissible quadruple with parameters below `e^{κ₁}`**
(`lem:walk-expansion-parameters`(i), (ii)). -/
theorem pf_opParam_summable {G : GaugeGroup N} (h28 : 28 ≤ S.L) (hsep : 27 * ((20 + 2 * RW) * S.L) ≤ S.R) {m n : ℕ}
    (hMw : (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m) (hn : S.Ω (n + 1) = ∅) (hmn : m + n ≤ S.mT + S.k)
    (Yc : Set Torus) {E₁ E₂ : Type} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℂ E₂] [FiniteDimensional ℂ E₁] [FiniteDimensional ℂ E₂] {κ₁ : ObjKind (N := N) (S := S) E₁}
    {κ₂ : ObjKind (N := N) (S := S) E₂} (hb₁ : κ₁.IsBlockNorm) (hb₂ : κ₂.IsBlockNorm)
    (hs₁ : κ₁.IsSeminormKind) (hs₂ : κ₂.IsSeminormKind) {𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    (hloc : IsLocalDomains G 𝔔) {B : ℝ} {p : ℤ} {δ : ℝ} {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
    {K : I → Quad S N → E₁ →L[ℂ] E₂} (hK : IsWalkFamily G κ₁ κ₂ 𝔔 B p δ ω b K) {κp : ℝ} (hκp : 0 ≤ κp)
    (hδ : 0 < δ) (hδM : 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m) {σ : Finset Torus}
    (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) (U : Config N (SequenceAverages.N0 S)) (t : σ → ℂ)
    (v : Q4) (hadm : Admissible hD RW 𝔔 (YSigma (S := S) m n Yc σ) (Quad.move U v))
    (ht : ∀ c, ‖t c‖ < Real.exp κp) (f : E₁) :
    Summable fun ι => walkParam m n Yc (extendParam σ t) (ω ι) • K ι (Quad.move U v) f := by
  have hw := walk_expansion_parameters G (hD := hD) (RW := RW) h28 hsep m n hMw hn hmn Yc κ₁ κ₂ hb₁ hb₂ hs₁ hs₂ 𝔔
    hloc B p δ ω b K hK κp hκp hδ hδM
  obtain ⟨hg1, hg2⟩ := pf_params (S := S) (m := m) (n := n) (Yc := Yc) ht
  have hPD := (((hw.2.2.1 σ hσ).1 (extendParam σ t) hg1 hg2).2 (Quad.move U v) hadm).1
  exact (hw.2.1 (extendParam σ t) hg1 _ (Quad.move U v) hPD).1 f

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



include hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r
  hTf hTL hTV hTr hTl hTfac

/-- **The inputs of the lifts in one setting** (see the module documentation). -/
theorem pf_lift_half (h28 : 28 ≤ S.L)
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
    (∃ D, RetainedTripleSetFixedPointsAtD hG (ZSigma hD m n Yc σ) (0 : ℂ) (fun _ => (Quad.move U v).U)
      (fun _ => ((Quad.move U v).K, (Quad.move U v).ψ, (Quad.move U v).p))
      (fun _ => paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v))
      β B' θ (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ) c₄ κ κ' a₅ C₇ D) ∧
    (∀ ν : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat,
      Summable fun ι => walkParam m n Yc (extendParam σ t) (ωH ι) • KH ι (Quad.move U v) (extRows (ZSigma hD m n Yc σ) ν)) ∧
    (∀ ν : retainedTripleSetRows (S := S) (ZSigma hD m n Yc σ) → Mat,
      Summable fun ι => walkParam m n Yc (extendParam σ t) (ω0 ι) • K0 ι (Quad.move U v) (extRows (ZSigma hD m n Yc σ) ν)) ∧
    (∀ g : retainedTripleFineSpace (S := S) hG (ZSigma hD m n Yc σ),
      Summable fun ι => walkParam m n Yc (extendParam σ t) (ωT ι) • KT ι (Quad.move U v) (0, 0, g.val)) := by
  obtain ⟨D, -, hD'⟩ := pf_fixedPoints_at hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf
    hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac (walk_expansion_parameters G) h28 hloc hinst hBpos hBT P hGeo
    hPm hR' hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hadm ht
  have dk := dataKind_isBlockNorm (N := N) S (CoreLean.WalkFamilies.L_le_RM hR)
  have fk := fieldKind1_isBlockNorm (N := N) (S := S) β
  have dvk := divKind_isBlockNorm (N := N) (S := S) β
  refine ⟨⟨D, hD'⟩, fun ν => ?_, fun ν => ?_, fun g => ?_⟩
  · exact pf_opParam_summable h28 hsep hMw hn hmn Yc dk fk dataKind_isSeminormKind (fieldKind1_isSeminormKind β) hloc
      hHf hκp hδ hδM hσ U t v hadm ht _
  · exact pf_opParam_summable h28 hsep hMw hn hmn Yc dk fk dataKind_isSeminormKind (fieldKind1_isSeminormKind β) hloc
      h0f hκp hδ hδM hσ U t v hadm ht _
  · exact pf_opParam_summable h28 hsep hMw hn hmn Yc dvk fk (divKind_isSeminormKind β) (fieldKind1_isSeminormKind β)
      hloc hTf hκp hδ hδM hσ U t v hadm ht _

end WalkFamilies
end CoreLean
