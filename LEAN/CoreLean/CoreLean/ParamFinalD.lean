module

public import CoreLean.ParamLocT
public import CoreLean.ParamFinalC
public import CoreLean.ParamFinalB

@[expose] public section

/-!
# `prop:parameter-field`(vii): the locality and the covariance for an arbitrary force

`ℋ_n(s; 𝔟; 𝔣)` for a force `𝔣` in the place of `𝔣₀ = G̃(s)π_Z𝐉`: the covariance (vi) with `Ad_u𝔣` at the transformed
quadruple (`paramFieldSrc_covariant`), and the locality (iv) for forces whose `C`-parts agree (`paramFieldSrc_local`).
The proofs are those of `paramField_covariant` and `paramField_local`, in which the force enters only through the
fixed point of the canonical triple; the current `𝐉` enters the gradient of the potential as before.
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
local notation "Fine" => Site (SequenceAverages.N0 S)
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

include hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r
  hTf hTL hTV hTr hTl hTfac

/-- **`prop:parameter-field`(vii), the covariance (vi) for an arbitrary force**: at a quadruple `Φ` admissible on `Y(σ)` and a complex gauge
transformation `u` with `‖Ad_{u(x)}‖ ≤ 16` whose transform `Φ^u` is admissible on `Y(σ)`,
`ℋ_n(Φ^u; s; Ad_u𝔟; Ad_u𝔣) = Ad_uℋ_n(Φ; s; 𝔟; 𝔣)`, for data whose lift `𝔄 = H₀(s)𝔟` and force `𝔣` (with `Ad_u𝔣` at the transformed quadruple) satisfy
`‖𝔄‖ ≤ a₅/16`, `‖𝔣‖ ≤ a₅/64`, `2‖𝔣‖ + C₇(γ'‖𝔄‖ + ‖𝔄‖²) ≤ a₅/16`, and this number plus `‖𝔄‖` below `ρ`. -/
theorem paramFieldSrc_covariant (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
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
    {σ : Finset Torus} (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc) {U : Config N (SequenceAverages.N0 S)}
    {t : σ → ℂ} {v : Q4} (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v)) (ht : ∀ c, ‖t c‖ < Real.exp κp)
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.complexified)
    (h16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖)
    (hadm' : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      ((Quad.move U v).gauge u))
    {ρ : ℝ} (hρ : ρ ≤ retainedLinearisingRadius S.L c₄ κ κ' B' / 16) (hρr : (S.L : ℝ) * ((1 + BT) * ρ) < rJ / 16)
    (𝔟 : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat) (𝔣 𝔣' : retainedTripleFineSpace hG (ZSigma hD m n Yc σ))
    (h𝔣 : 𝔣'.val = AdF1 u 𝔣.val) :
    let Zs := ZSigma hD m n Yc σ
    let Φ := Quad.move U v
    let op := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) Φ
    let γ' := 5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ
    let nA := landauFieldNorm Φ.U (fun _ => 1) (op.H₀ 𝔟).val
    let nf := landauFieldNorm Φ.U (fun _ => 1) 𝔣.val
    nA ≤ a₅ / 16 → nf ≤ a₅ / 64 → 2 * nf + C₇ * (γ' * nA + nA ^ 2) ≤ a₅ / 16 →
    2 * nf + C₇ * (γ' * nA + nA ^ 2) + nA < ρ →
    (paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ t)
        (Φ.gauge u) (rowAd Zs u 𝔟) 𝔣').val =
      AdF1 u (paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ t) Φ 𝔟 𝔣).val := by
  intro Zs Φ op γ' nA nf hB hf hF16 hFρ
  set Φ' := Quad.move (U.gauge u) (adQ u v) with hΦ'
  have eΦ : Φ.gauge u = Φ' := quad_move_gauge U u v
  have hadm'' : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      (YSigma (S := S) m n Yc σ) Φ' := eΦ ▸ hadm'
  have hv' := lieCQuad_adQ hG hu hv
  have hskew' : ∀ μ ν x, (adQ u v).2.1 μ ν x = -(adQ u v).2.1 ν μ x := fun μ ν x => by
    show Ad (u x) (v.2.1 μ ν x) = -Ad (u x) (v.2.1 ν μ x)
    rw [hskew, Ad_neg]
  -- the conclusions of `prop:triple-set` at both quadruples
  obtain ⟨D, hXD, hFPD⟩ := pf_fixedPoints_at hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10
    hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR'
    hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hadm ht
  obtain ⟨D', -, hFPD'⟩ := pf_fixedPoints_at hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10
    hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR'
    hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv' hskew' hadm'' ht
  -- the operators are conjugated
  have hpos : 0 < piSide (S := S) m n := by
    have := S.Lpos
    exact mul_pos (by positivity) (Lattices.sp_pos (k := S.k) S.Lpos n)
  have hs0 := (pf_params (m := m) (n := n) (Yc := Yc) (κp := κp) ht).2
  obtain ⟨hH1, hH01, hg1, hOps⟩ := pf_ops_good0 hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12
    h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm ht hBpos hBT
  obtain ⟨hH2, hH02, hg2, -⟩ := pf_ops_good0 hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12
    h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm'' ht hBpos hBT
  have hex' : ∃ op' : RetainedTripleSetOperators (S := S) hG Zs,
      (∀ ν, (op'.H ν).val = opParam m n Yc ωH KH (extendParam σ t) (Φ.gauge u) (extRows Zs ν)) ∧
      (∀ ν, (op'.H₀ ν).val = opParam m n Yc ω0 K0 (extendParam σ t) (Φ.gauge u) (extRows Zs ν)) ∧
      (∀ g, (op'.green g).val = opParam m n Yc ωT KT (extendParam σ t) (Φ.gauge u) (0, 0, g.val)) := by
    rw [eΦ]; exact ⟨_, hH2, hH02, hg2⟩
  obtain ⟨hH, hH₀, hg⟩ := paramTripleOps_gauge (Zs := Zs) hHf h0f hTf hu (s := extendParam σ t) hadm hadm'
    (fun ι h => X_sub_YSigma_of_ne hmn hpos hs0 (ωH ι) h) (fun ι h => X_sub_YSigma_of_ne hmn hpos hs0 (ω0 ι) h)
    (fun ι h => X_sub_YSigma_of_ne hmn hpos hs0 (ωT ι) h) ⟨_, hH1, hH01, hg1⟩ hex'
  rw [eΦ] at hH hH₀ hg
  rw [eΦ]
  set op' := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) Φ'
  -- the charts and the holomorphy of the rows at both configurations
  have hVU : Φ'.U = Φ.U.gauge u := (congrArg Quad.U eΦ).symm
  obtain ⟨hQ1, hR1⟩ := pf_rows_at hLev hRow hrJ hM3 hRM4 hR' h12 hc512 hc0 hcL1 hcL2 hcJ1 hcJ2 hadm
  obtain ⟨hQ2, hR2⟩ := pf_rows_at hLev hRow hrJ hM3 hRM4 hR' h12 hc512 hc0 hcL1 hcL2 hcJ1 hcJ2 hadm''
  rw [hVU] at hQ2 hR2
  have hm : 2 ≤ S.mM := by omega
  have hnl := CoreLean.SFBounds.hn_of_mM S hm
  have hRM : 2 * (S.L : ℝ) ≤ RM := by linarith only [hRM4]
  -- the bound of `H`
  have hw : landauWeightOfRate θ (fun _ : Bp S => (1 : ℝ)) :=
    ⟨fun _ => one_pos, fun y z => by
      rw [mul_one]; exact Real.one_le_exp (mul_nonneg hθ0 (dB_nonneg S y z))⟩
  have hHb : ∀ ν : retainedTripleSetRows Zs → Mat, (∀ c, ν c ∈ G.lieC) →
      u[(op.H ν).val] ≤ BT * retainedTripleSetLayerNorm Zs (fun _ => 1) ν := fun ν hL =>
    (u_le_landauFieldNorm _ _).trans ((retainedTripleResponseNorm_field_le _ _ hw.1 β _).trans
      (hOps.lift _ hw ν hL).1)
  have hBT0 : 0 ≤ BT := by
    have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
    have hc1 := c1_pos S (by norm_num : (0 : ℝ) < 1 / 4) (half_pos hδ)
    have hN : (0 : ℝ) < countND RW := by unfold countND; positivity
    have hL3 : (0 : ℝ) < (S.L : ℝ) ^ (3 : ℝ) := Real.rpow_pos_of_pos hL0 _
    exact le_trans (by positivity) hBT
  -- the source and the force
  have hJ : retainedTripleSource (Φ.U.gauge u) (adQ u v).2 = AdF1 u (retainedTripleSource Φ.U v.2) :=
    current_gauge Φ.U u v.2.1 v.2.2.1 v.2.2.2
  exact tripleSolCan_gauge_of_rows (q₀ := (0 : ℂ)) (V := fun _ => Φ.U) (V' := fun _ => Φ'.U)
    (s := fun _ => v.2) (s' := fun _ => (adQ u v).2) (op := fun _ => op) (op' := fun _ => op')
    hFPD (fun A hA => (hXD A hA).2) hFPD' hu h16 hρ hnl hRM hVU hJ (fun c => ⟨hQ1 c, hQ2 c⟩)
    (fun W hW b A hA => by
      rcases hW with rfl | rfl
      · exact hR1 b A hA
      · exact hR2 b A hA)
    hHb hρr hBT0 hH hH₀ hg ha₅ h4 𝔟 𝔣 𝔣' h𝔣 hB hf hF16 hFρ

/-- **`prop:parameter-field`(vii), the locality (iv) for an arbitrary force**, with forces whose `C`-parts agree: for a set `C` splitting `Y(σ)` (a union of connected components of `Y(σ)`), two
quadruples admissible on `Y(σ)` which agree on `C`, parameters which agree on the cells meeting `C`, and data with
equal rows in `C`, the values of `ℋ_n` at the bonds starting in `C` agree, for lifts of the data and forces in the balls
of the fixed points. -/
theorem paramFieldSrc_local (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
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
    {σ : Finset Torus} (hσ : (σ : Set Torus) ⊆ paramCubes (S := S) m n Yc)
    {U U' : Config N (SequenceAverages.N0 S)} {t t' : σ → ℂ} {v v' : Q4}
    (hv : LieCQuad G v) (hv' : LieCQuad G v')
    (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x) (hskew' : ∀ μ ν x, v'.2.1 μ ν x = -v'.2.1 ν μ x)
    (hadm : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U v))
    (hadm' : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) (YSigma (S := S) m n Yc σ)
      (Quad.move U' v'))
    (ht : ∀ c, ‖t c‖ < Real.exp κp) (ht' : ∀ c, ‖t' c‖ < Real.exp κp) {C : Set Torus}
    (hsplit : SplitBy (hD := hD) (RW := RW) (YSigma (S := S) m n Yc σ) (S.ef ⁻¹' C))
    (hΦ : (Quad.move U v).EqOn (Quad.move U' v') (S.ef ⁻¹' C))
    (hs : ∀ c ∈ paramCubes (S := S) m n Yc,
      (∃ x : Fine, S.ef x ∈ C ∧ S.ef x ∈ cell (piSide (S := S) m n) c) → extendParam σ t c = extendParam σ t' c)
    (𝔟 𝔟' : retainedTripleSetRows (ZSigma hD m n Yc σ) → Mat)
    (h𝔟 : rowP (ZSigma hD m n Yc σ) C 𝔟 = rowP (ZSigma hD m n Yc σ) C 𝔟')
    (𝔣 𝔣' : retainedTripleFineSpace hG (ZSigma hD m n Yc σ)) (h𝔣 : formP C 𝔣.val = formP C 𝔣'.val) :
    let Zs := ZSigma hD m n Yc σ
    let Φ := Quad.move U v
    let Φ' := Quad.move U' v'
    let op := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) Φ
    let op' := paramTripleOps hG Zs m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t') Φ'
    landauFieldNorm Φ.U (fun _ => 1) (op.H₀ 𝔟).val ≤ a₅ → landauFieldNorm Φ.U (fun _ => 1) 𝔣.val ≤ a₅ / 4 →
    landauFieldNorm Φ'.U (fun _ => 1) (op'.H₀ 𝔟').val ≤ a₅ → landauFieldNorm Φ'.U (fun _ => 1) 𝔣'.val ≤ a₅ / 4 →
    formP C (paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ t') Φ' 𝔟' 𝔣').val =
      formP C (paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT (retainedLinearisingRadius S.L c₄ κ κ' B') a₅
        (extendParam σ t) Φ 𝔟 𝔣).val := by
  intro Zs Φ Φ' op op' hB hf hB' hf'
  obtain ⟨D, -, hFPD⟩ := pf_fixedPoints_at hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10
    hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR'
    hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hadm ht
  obtain ⟨D', -, hFPD'⟩ := pf_fixedPoints_at hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10
    hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR'
    hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv' hskew' hadm' ht'
  obtain ⟨hHb, hH₀b, hGP⟩ := pf_blocks hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0
    hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm ht hBpos hBT hsplit
  obtain ⟨hHb', hH₀b', hGP'⟩ := pf_blocks hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0
    hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm' ht' hBpos hBT hsplit
  obtain ⟨hHC, hH₀C, hGC⟩ := pf_blocksC hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0
    hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hadm hadm' ht ht' hBpos hBT hsplit hΦ hs
  have hg := locGeom_of_split hsplit hR' h12
  have hV : ∀ i x, S.ef x ∈ C → S.ef (x + unit _ i) ∈ C → Φ'.U i x = Φ.U i x :=
    fun i x h1 h2 => (hΦ.2.1 i x h1 h2).1.symm
  have hm : 2 ≤ S.mM := by omega
  have hnl := CoreLean.SFBounds.hn_of_mM S hm
  have hRMn : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    have h : (2 * S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by push_cast at hRM4 ⊢; linarith only [hRM4]
    exact_mod_cast h
  have h2 : ∀ b : retainedTripleSetRows Zs, ContDiffAt ℂ 2 (PairConcrete.remMap S (fun _ => True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ.U b.val) 0 := fun b =>
    remMap_contDiff_of_rem Zs Φ.U b ((pf_rows_at hLev hRow hrJ hM3 hRM4 hR' h12 hc512 hc0 hcL1 hcL2 hcJ1 hcJ2
      hadm).2 b 0 fun e _ => by simp only [Pi.zero_apply, norm_zero, mul_zero]; exact hrJ.le)
  have h2' : ∀ b : retainedTripleSetRows Zs, ContDiffAt ℂ 2 (PairConcrete.remMap S (fun _ => True)
      (fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)) Φ'.U b.val) 0 := fun b =>
    remMap_contDiff_of_rem Zs Φ'.U b ((pf_rows_at hLev hRow hrJ hM3 hRM4 hR' h12 hc512 hc0 hcL1 hcL2 hcJ1 hcJ2
      hadm').2 b 0 fun e _ => by simp only [Pi.zero_apply, norm_zero, mul_zero]; exact hrJ.le)
  have hJ := pf_source_formP hG hg hΦ
  exact tripleSolCan_local_geom (q₀ := (0 : ℂ)) (V := fun _ => Φ.U) (V' := fun _ => Φ'.U)
    (s := fun _ => v.2) (s' := fun _ => v'.2) (op := fun _ => op) (op' := fun _ => op')
    hg hFPD hFPD' ha₅ h4 hV hnl hRMn h2 h2' hHb hHb' hHC hH₀b hH₀b' hH₀C hGP hGP' hGC hJ 𝔟 𝔟' h𝔟 𝔣 𝔣' h𝔣
    hB hf hB' hf'

/-- **`prop:parameter-field`(vii), the holomorphy**: along every complex-linear family `w ↦ (t + τw, v + φw, 𝔟 + χw, 𝔣 + ψw)`
of parameters on `σ`, `𝔤^c`-valued entries (`K` antisymmetric), and data, good at `0`, with `B'‖𝔟‖ ≤ a₅` and, for
`𝔄 = H₀𝔟` and the force `𝔣` at `0`, `‖𝔄‖ < a₅`, `‖𝔣‖ < a₅/4` and `2‖𝔣‖ + C₇(γ''‖𝔄‖ + ‖𝔄‖²) + ‖𝔄‖ < a₅`, the
function `ℋ_n(s; 𝔟; 𝔣)` is analytic at `0`. -/
theorem paramFieldSrc_analyticAt (hwep : WalkExpansionParametersStatement G hD RW) (h28 : 28 ≤ S.L)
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
    {𝔣 : retainedTripleFineSpace hG (ZSigma hD m n Yc σ)} {ψf : W →L[ℂ] retainedTripleFineSpace hG (ZSigma hD m n Yc σ)}
    (hB₀ : landauFieldNorm (Quad.move U v).U (fun _ => 1)
      ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)).H₀ 𝔟).val
        < a₅)
    (hf₀ : landauFieldNorm (Quad.move U v).U (fun _ => 1)
      𝔣.val < a₅ / 4)
    (hE : 2 * landauFieldNorm (Quad.move U v).U (fun _ => 1)
      𝔣.val +
      C₇ * (5 * (S.L : ℝ) ^ 4 * (S.L : ℝ) ^ (2 * β) * γ * landauFieldNorm (Quad.move U v).U (fun _ => 1)
        ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)).H₀ 𝔟).val
        + landauFieldNorm (Quad.move U v).U (fun _ => 1)
        ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)).H₀
          𝔟).val ^ 2) + landauFieldNorm (Quad.move U v).U (fun _ => 1)
        ((paramTripleOps hG (ZSigma hD m n Yc σ) m n Yc ωH KH ω0 K0 ωT KT (extendParam σ t) (Quad.move U v)).H₀ 𝔟).val
        < a₅) :
    AnalyticAt ℂ (fun w => paramFieldSrc hG m n Yc σ ωH KH ω0 K0 ωT KT
      (retainedLinearisingRadius S.L c₄ κ κ' B') a₅ (extendParam σ (t + τ w)) (Quad.move U (v + φ w)) (𝔟 + χ w)
        (𝔣 + ψf w)) 0 := by
  have hfp : ∀ w, pfGood (hD := hD) (RW := RW) (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) m n Yc σ κp
      U t v τ φ w → _ := fun w hw => pf_fixedPoints hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12
    h10 hc0 hHf hHL hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hinst hBpos hBT P hGeo hPm hR'
    hc512 hc2 hcP1 hcP2 hcA1 hcA2 hc6 hγ0 hγC hσ hv hskew hw
  have hops := pf_ops_analyticAt hG h4L hM3 hsep hRM4 hMw hn hmn hκp hβ hδ hδM hlog hr hθ0 hθ h12 h10 hc0 hHf hHL
    hHV hHr h0f h0L h0V h0r hTf hTL hTV hTr hTl hTfac hwep h28 hloc hσ hv h0
  have hVan : ∀ i x, AnalyticAt ℂ (fun w => ((Quad.move U (v + φ w)).U i x : Mat)) 0 := fun i x =>
    move_link_analyticAt U v φ i x
  have hfan : AnalyticAt ℂ (fun w => 𝔣 + ψf w) 0 := analyticAt_const.add (ψf.analyticAt 0)
  have hν : AnalyticAt ℂ (fun w => 𝔟 + χ w) 0 := analyticAt_const.add (χ.analyticAt 0)
  have e0 : t + τ 0 = t := by rw [map_zero, add_zero]
  have e0' : v + φ 0 = v := by rw [map_zero, add_zero]
  have e0'' : 𝔟 + χ 0 = 𝔟 := by rw [map_zero, add_zero]
  have e0f : 𝔣 + ψf 0 = 𝔣 := by rw [map_zero, add_zero]
  refine tripleSolCan_analyticAt (hfp 0 h0) ((pf_good_eventually hloc hv h0).mono fun w hw => ?_) ha₅ h4
    (fun i x => (hVan i x).continuousAt) hops.2.1 hν hfan ?_ ?_ ?_ ?_ ?_
  · obtain ⟨D, -, hD⟩ := hfp w hw
    exact ⟨D, hD⟩
  · simpa only [e0''] using h𝔟L
  · simpa only [e0''] using h𝔟B
  · simpa only [e0, e0', e0'', map_zero, add_zero] using hB₀
  · simpa only [e0, e0', e0f, map_zero, add_zero] using hf₀
  · simpa only [e0, e0', e0'', e0f, map_zero, add_zero] using hE


end WalkFamilies
end CoreLean
