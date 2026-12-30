module

public import CoreLean.US15f1
public import CoreLean.OldTerms
public import CoreLean.SecondOperatorWalksT
public import CoreLean.ParamMatch
public import CoreLean.ParamFinalI

@[expose] public section

/-!
# `prop:parameter-field`

`parameter_field`: in the setting of `lem:second-operator-walks`(ii) (`second_operator_walks_T`), with the rate
`δ = 2^{-18}δ_D` and `δ₅ = δ/8 = 2^{-21}δ_D`, there are `c_cube`, `c_E` and, for every `m_M`, a constant `B` of the families
and numbers `c₁₂ > 0`, `C₁₉`, uniform in the sequence and in `γ ≤ γ₀`, such that:
(i) the families of `lem:minimiser-walks`(i), (ii) (`H`, `H₀`) and of `lem:second-operator-walks`(iv) (`G̃` on sources in
divergence form, through `f_𝔰`) are families of walk terms on `𝔔_X` with the constants `(B, -1, δ)`, `(B, -1, δ)`,
`(B, 1, δ)`, the radii and the dependence of `prop:parameter-field`(i), and expansions of `H`, `H₀`, `G̃` at the good
quadruples; (ii)–(viii) and the localisation of `eq:parameter-localisation` hold for them (`PFConclusions`,
`PFLocalisation`) at every `κ₁ ≥ 0` with `2^{14}κ₁ ≤ δL^m` and
`γ ≤ c₁₂e^{-112κ₁}`.

The families are those of `second_operator_walks_T` at `γ₀`, which are families on `𝔔_X(γ) ⊂ 𝔔_X(γ₀)` for `γ ≤ γ₀`
(`QXT_sub`), with `c_cube` and `c_E` lowered to the bound `c⋆` of `parameter_field_uniform` (`IsWalkFamily.mono`),
the rates lowered to `δ` (`IsWalkFamily.mono_rate`), and the constants raised to their maximum `B` (`sowB`, which depends
on the sequence through `L` only, `sowB_congr`).
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology CompressedInverse ConcretePairing SFBounds

variable {N : ℕ} [NeZero N]

/-- The largest of `1` and the constants of the families of `H`, `H₀`, and `G̃` of `SOWConclusion`. -/
def sowB (S : SeqDom) (RW : ℕ) (γ δ₀ θΓ CQ Cπ Clf Cinv Bw' CG : ℝ) : ℝ :=
  let δπ := δ₀ / 2 ^ 18
  let δD := min (θΓ / 8) (δπ / 4)
  let c1 := fun (α δ : ℝ) => (S.toContSeq).c1 α δ
  let N2 := countN2 S.L RW
  let CXinv := Cinv * (1 + c1 (1 / 4) (δD / 4))
  let CT' := c1 (1 / 4) (δD / 2 ^ 3) * c1 (1 / 4) δπ * (S.L : ℝ) ^ 3 * N2 ^ 2 * CXinv * Clf * Cπ
  let CΔ' := 160 * N * CQ * (S.L : ℝ) ^ 9 * c1 (1 / 2) (δD / 2 ^ 5) * Real.exp (18 * (S.L : ℝ) ^ 2)
  let CΔ := CΔ' * CT' * γ
  let CH := c1 (1 / 4) (δD / 2 ^ 4) * c1 (1 / 4) (δD / 2 ^ 3) * (S.L : ℝ) ^ 4 * N2 ^ 2 * Cπ * Clf * CXinv
  let CH0 := c1 (1 / 4) (θΓ / 2 ^ 4) * c1 (1 / 4) (θΓ / 2 ^ 3) * (S.L : ℝ) ^ 4 * N2 ^ 2 * Bw' * Clf * Cinv
  let θc := c1 (1 / 4) (δD / 2 ^ 6) * (S.L : ℝ) ^ ((-1 : ℤ).natAbs) * N2 * Bw' * CΔ
  let θc' := c1 (1 / 4) (δD / 2 ^ 6 / 2 / 2) * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * N2 * (2 * θc) * Bw'
  let θd' := c1 (1 / 4) (δD / 2 ^ 6 / 2 / 2) * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * N2 * (2 * θc) * CG
  let δπc := δD / 2 ^ 9 * 2 ^ 18 / 2 ^ 18
  let δDc := min (θΓ / 8) (δπc / 4)
  let CXI := Cinv * (1 + c1 (1 / 4) (δDc / 4))
  let δ3 := δD / 2 ^ 14
  let C4 := fun BR : ℝ => c1 (1 / 4) (δ3 / 2 / 2 / 2) * (S.L : ℝ) ^ ((0 : ℤ).natAbs) * N2 * (Bw' + θc') *
    (c1 (1 / 4) (δ3 / 2 / 2) * (S.L : ℝ) ^ ((0 : ℤ).natAbs) * N2 * Clf *
      (c1 (1 / 4) (δ3 / 2) * (S.L : ℝ) ^ ((2 : ℤ).natAbs) * N2 * CXI *
        (c1 (1 / 4) δ3 * (S.L : ℝ) ^ ((1 : ℤ).natAbs) * N2 * Clf * BR)))
  max 1 (max (max CH CH0) ((CG + θd') + C4 (CG + θd')))

omit [NeZero N] in
/-- `sowB` depends on the sequence through `L` only. -/
theorem sowB_congr {S S' : SeqDom} (h : S.L = S'.L) (RW : ℕ) (γ δ₀ θΓ CQ Cπ Clf Cinv Bw' CG : ℝ) :
    sowB (N := N) S RW γ δ₀ θΓ CQ Cπ Clf Cinv Bw' CG = sowB (N := N) S' RW γ δ₀ θΓ CQ Cπ Clf Cinv Bw' CG := by
  have hc : ∀ α δ : ℝ, (S.toContSeq).c1 α δ = (S'.toContSeq).c1 α δ := fun α δ => by
    show (2 : ℝ) ^ 21 * ((S.L : ℕ) : ℝ) ^ 8 * Real.exp (2 * (α * δ)) * (α * δ)⁻¹ ^ 4 =
      (2 : ℝ) ^ 21 * ((S'.L : ℕ) : ℝ) ^ 8 * Real.exp (2 * (α * δ)) * (α * δ)⁻¹ ^ 4
    rw [h]
  simp only [sowB, hc, h]

omit [NeZero N] in
/-- **`𝔔_X` is increasing in `c_cube`, `c_E`, and `γ`.** -/
lemma QXT_sub {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} (G : GaugeGroup N) {c c' cE cE' γ γ' : ℝ}
    (h : c ≤ c') (hE : cE ≤ cE') (hγ : γ ≤ γ') (RX : ℕ) (β : ℝ) (q : Cube S hM hR) (r : ℕ) :
    QXT (hM := hM) (hR := hR) (N := N) G c cE RX γ β q r ⊆ QXT (hM := hM) (hR := hR) (N := N) G c' cE' RX γ' β q r := by
  intro Φ hΦ
  have h1 := QXT_mono (S := S) (hM := hM) (hR := hR) G h hE RX γ β q r hΦ
  refine ⟨h1.1, ?_⟩
  have h2 := h1.2
  simp only [QvT] at h2 ⊢
  split_ifs at h2 ⊢ with hr
  · exact ⟨h2.1, h2.2.trans_le hγ⟩
  · trivial

/-- **`prop:parameter-field`**, in the setting of `lem:second-operator-walks`(ii). -/
theorem parameter_field {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) (β : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (RW : ℕ) (hRW : 2 ≤ RW) :
    ∃ (m₀ e₀ mw : ℕ) (aw ccube cE γb δ : ℝ), 0 < aw ∧ 0 < ccube ∧ 0 < cE ∧ cE ≤ ccube ∧ 0 < γb ∧ 0 < δ ∧
    ∀ mM : ℕ, ∃ (B γ₀ c₁₂ C₁₉ : ℝ) (R3 R5 : ℝ → ℝ), 0 < B ∧ 0 < γ₀ ∧ 0 < c₁₂ ∧ 0 ≤ C₁₉ ∧
      (∀ κp, 0 < R3 κp ∧ 0 < R5 κp) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ S : SeqDom, S.L = R₀.L → S.mM = mM → ∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ}
      (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM),
      10 * S.L ^ S.mM < S.L ^ S.mT → 2 ≤ e → m₀ ≤ m' → e₀ ≤ e → mw ≤ S.mM → 21 * R₀.L ≤ S.L ^ (e - m') →
      (∀ l, 4 * SequenceAverages.hS S + 4 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l) →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      27 * ((20 + 2 * RW) * S.L) ≤ S.R →
    ∀ (RX : ℕ), 32 * S.L ≤ RX → ∀ (hRXW : RX ≤ RW),
    ∀ {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)],
    let 𝔔 := QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β
    let D := S.ef ⁻¹' ΩD
    let lg := fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ => LogM (W : Matrix (Fin N) (Fin N) ℂ)
    let Gv := fun Φ : Quad S N => GsD S hG (fun _ => True) lg Φ.U 1 D (PairConcrete.aC_ne S)
    let Qsa := fun Φ : Quad S N => LinearMap.toContinuousLinearMap (QseqStar S (fun _ => True) lg Φ.U)
    let good := fun Φ : Quad S N => Admissible hD RW 𝔔 Set.univ Φ ∧ WalkConfig G S ΩD aw Φ.U ∧
      (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC
    -- the families of `H`, `H₀` (`lem:minimiser-walks`(i), (ii)) and `G̃` (`lem:second-operator-walks`(iv))
    let IH := Trip3 (tωP hD RW hRW) (walkZ hD RW) (tωM hD hRW hRXW)
    let ωH := trip3W (tωP hD RW hRW) (walkZ hD RW) (tωM hD hRW hRXW)
    let KH := tKH hme heM hD G hG hRW hRXW γb
    let I0 := Trip3 (tωG hD hRW) (walkZ hD RW) (tωY hD hRW hRXW)
    let ω0 := trip3W (tωG hD hRW) (walkZ hD RW) (tωY hD hRW hRXW)
    let K0 := tKH0 hme heM hD G hG hRW hRXW γb
    let IT := (dwTI hD RW hRW ⊕ ProdIdx (tωC hD hRW hRXW) (dwTW hD RW hRW)) ⊕
      ProdIdx (tωB hD hRW hRXW) (tωT3 hD hRW hRXW)
    let ωT := tωGt hD hRW hRXW
    let KT := tKGt hme heM hD G hG hRW hRXW γb
    ∃ (bH : IH → ℝ) (b0 : I0 → ℝ) (bT : IT → ℝ),
    -- (i) the family of `H`
    (IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 B (-1) δ ωH bH KH ∧ LieValued G KH ∧
      (∀ i Φ f μ x, x ∉ enl (ωH i).first.1 0 → KH i Φ f μ x = 0) ∧ (∀ i, (ωH i).first.2 = 0) ∧
      (∀ j Φ (f f' : LBond S → Matrix (Fin N) (Fin N) ℂ), (∀ c : LBond S, cm c ∈ enl (ωH j).last.1 0 → f c = f' c) →
        KH j Φ f = KH j Φ f') ∧
      (∀ Φ, good Φ → IsWalkExpansion KH Φ (LinearMap.toContinuousLinearMap (hpiD hG D Φ))) ∧
      ∀ Φ, good Φ → hpiD hG D Φ = dirichletHpi hG ΩD Φ.U Φ.J) ∧
    -- (i) the family of `H₀`
    (IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 B (-1) δ ω0 b0 K0 ∧ LieValued G K0 ∧
      (∀ i Φ f μ x, x ∉ enl (ω0 i).first.1 0 → K0 i Φ f μ x = 0) ∧ (∀ i, (ω0 i).first.2 = 0) ∧
      (∀ j Φ (f f' : LBond S → Matrix (Fin N) (Fin N) ℂ), (∀ c : LBond S, cm c ∈ enl (ω0 j).last.1 0 → f c = f' c) →
        K0 j Φ f = K0 j Φ f') ∧
      (∀ ι (Φ Φ' : Quad S N), Φ.U = Φ'.U → K0 ι Φ = K0 ι Φ') ∧
      ∀ Φ, good Φ → ∃ Inv : (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] (LBond S → Matrix (Fin N) (Fin N) ℂ),
        IsInvOn (BlockFormDirichlet.retainedLayerBonds S ΩD) (yop S hG D Φ.U + zsum hG γb hD) Inv ∧
        IsWalkExpansion K0 Φ ((LinearMap.toContinuousLinearMap (Gv Φ)).comp ((Qsa Φ).comp Inv)) ∧
        ∀ ν, dirichletH0 hG ΩD Φ.U ν = Gv Φ (QseqStar S (fun _ => True) lg Φ.U (Inv (projD hG S ν)))) ∧
    -- (i) the family of `G̃` on sources in divergence form
    (IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 B 1 δ ωT bT KT ∧ LieValued G KT ∧
      (∀ i Φ f μ x, x ∉ enl (ωT i).first.1 0 → KT i Φ f μ x = 0) ∧ (∀ i, (ωT i).first.2 = 0 ∧ (ωT i).last.2 = 0) ∧
      (∃ K' : IT → Quad S N → Form1 N (SequenceAverages.N0 S) →L[ℂ] Form1 N (SequenceAverages.N0 S),
        (∀ i Φ, KT i Φ = (K' i Φ).comp (LinearMap.toContinuousLinearMap (fSource Φ.U))) ∧
        ∀ i Φ (Ω : Set (Site (SequenceAverages.N0 S))), (∀ μ x, x ∈ enl (ωT i).last.1 0 → x ∈ bondsOf Ω μ) →
          (K' i Φ).comp (LinearMap.toContinuousLinearMap (piF1 hG Ω)) = K' i Φ) ∧
      (∀ Φ, good Φ → IsWalkExpansion KT Φ ((LinearMap.toContinuousLinearMap (gtD hG D Φ)).comp
        (LinearMap.toContinuousLinearMap (fSource Φ.U)))) ∧
      ∀ Φ, good Φ → gtD hG D Φ = retainedSecondProjectedGreen hG ΩD Φ.U Φ.J) ∧
    -- (ii)–(viii)
    ∀ (P : RetainedPropagatorCorollaryParameters S.L) {θb ϱ : ℝ},
      RetainedTripleSetGeometry (Set.univ : Set (Tor (ellT S.L S.mT))) P θb ϱ (δ / 4) → P.size.m₁ ≤ S.mM →
    ∀ (m n : ℕ) (Yc : Set (Tor (ellT S.L S.mT))) (κp : ℝ), (20 + 2 * RW) * S.L * S.L ^ S.mM ≤ S.L ^ m →
      S.Ω (n + 1) = ∅ → m + n ≤ S.mT + S.k → 0 ≤ κp → 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ m →
      4 * 3 * Real.log S.L ≤ δ / 2 * ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      (S.toContSeq).r1 (1 / 4) (δ / 2) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      γ * Real.exp (112 * κp) ≤ c₁₂ →
      PFConclusions hG m n Yc κp β B δ (δ / 4) ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ (R3 κp) (R5 κp) ∧
      PFLocalisation hG m n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ (R3 κp) (R5 κp) ∧
      PFMono hG m n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ (R3 κp) (R5 κp) ∧
      PFSplitSrc hG m n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ (R3 κp) (R5 κp) := by
  obtain ⟨m₀, e₀, mw, aw, ccube, cE, δ₀, θΓ, γb, haw, hcc, hcE, hcEc, hc256, hδ₀, hθΓ, hθδ, hγb, hSOW⟩ :=
    second_operator_walks_T hG hGc hconn R₀ h28 β hβ0 hβ1 RW hRW
  set δD := min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) with hδD
  have hδD0 : 0 < δD := lt_min (by positivity) (by positivity)
  set δ := δD / 2 ^ 18 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨cstar, hcs, hU⟩ := parameter_field_uniform hG hGc hconn R₀.L h28 β δ hβ0.le hδ
  obtain ⟨aQ, haQ, hQ5⟩ := hQ_of_walkConfig hG hGc hconn R₀.L (by omega)
  set cc' := min ccube cstar with hcc'
  set cE' := min cE cc' with hcE'
  have hcc'0 : 0 < cc' := lt_min hcc hcs
  refine ⟨m₀, e₀, max mw 3, min aw aQ, cc', cE', γb, δ, lt_min haw haQ, hcc'0, lt_min hcE hcc'0, min_le_right _ _, hγb, hδ,
    fun mM => ?_⟩
  obtain ⟨CQ, Cπ, Kπ, Clf, Cinv, Bw', CG, γ₀, hCQ, hCπ, hKπ, hClf, hCinv, hBw, hCG, hγ₀, hSm⟩ := hSOW mM
  set B := sowB (N := N) R₀ RW γ₀ δ₀ θΓ CQ Cπ Clf Cinv Bw' CG with hBdef
  have hB1 : 1 ≤ B := by simp only [hBdef, sowB]; exact le_max_left _ _
  obtain ⟨c₁₂, C₁₉, R3, R5, hc12, hC19, hR35, hUU⟩ := hU RW B (zero_lt_one.trans_le hB1)
  refine ⟨B, γ₀, c₁₂, C₁₉, R3, R5, zero_lt_one.trans_le hB1, hγ₀, hc12, hC19, hR35, ?_⟩
  intro γ hγ hγγ₀ S hSL hmM hM hR e m' hme heM h10 he hm he₀ hmw hRe hnn hRM hsep RX hRX hRXW ΩD hD hWD 𝔔 D lg Gv Qsa good
    IH ωH KH I0 ω0 K0 IT ωT KT
  have hC := hSm γ₀ hγ₀ le_rfl S hSL hmM hM hR hme heM h10 he hm he₀ ((le_max_left _ _).trans hmw) hRe hnn hRM hsep
    RX hRX hRXW hD
  obtain ⟨-, -, ⟨bπ, -, -, hπinv⟩, -, -, -, -, ⟨bc, -, -, hcinv⟩, -, -, -,
    ⟨bT, hTr, hTfac, hTL, hTV, hTf, hTexp⟩,
    ⟨bH, hHr, hHread, hHL, hHV, hHf, hHexp⟩,
    ⟨b0, h0r, h0read, h0L, h0V, h0f, h0U, h0exp⟩⟩ := hC
  -- the families on `𝔔_X(c'_cube, c'_E, γ)`, at the rate `δ`, with the constant `B`
  have hsub : ∀ q r, 𝔔 q r ⊆ QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ₀ β q r := fun q r =>
    QXT_sub G (min_le_left _ _) (min_le_left _ _) hγγ₀ RX β q r
  have hgood : ∀ Φ, good Φ → Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ₀ β) Set.univ Φ ∧
      WalkConfig G S ΩD aw Φ.U ∧ (∀ μ ν x, Φ.K ν μ x = -Φ.K μ ν x) ∧ ∀ x, Φ.ψ x ∈ G.lieC :=
    fun Φ hΦ => ⟨fun q r hq hr hY => hsub q r (hΦ.1 q r hq hr hY), walkConfig_mono (min_le_left _ _) hΦ.2.1,
      hΦ.2.2⟩
  have hR21 : 21 * S.L ≤ S.R := le_trans (by nlinarith only [S.Lpos]) hsep
  have hQg : ∀ Φ : Quad S N, good Φ → ∀ (x : Form1 N (SequenceAverages.N0 S)) (c : LBond S),
      Qseq S (fun _ => True) lg Φ.U (piF1 hG D x) c ∈ G.lieC := fun Φ hΦ x c =>
    hQ5 S hSL hR21 hnn (min aw aQ) (min_le_right _ _) Φ.U hΦ.2.1 x c
  -- the identifications with the operators of `thm:critical`
  have hHid : ∀ Φ, good Φ → hpiD hG D Φ = dirichletHpi hG ΩD Φ.U Φ.J := fun Φ hΦ => by
    obtain ⟨Inv, hInv, -, -⟩ := hπinv Φ (hgood Φ hΦ)
    have hs := qgq_split_gen hG (fun Φ => SFBounds.DeltaAD S hG (fun _ => True) lg Φ.U 1 D (PairConcrete.aC_ne S) -
      deltaPiD hG D Φ) γb hD Φ
    beta_reduce at hs
    simp only [gpiD, D, lg, Gv] at hInv hs ⊢
    rw [hs] at hInv
    exact hpiD_eq_dirichletHpi hG γb hD Φ (hQg Φ hΦ) Inv hInv
  have hTid : ∀ Φ, good Φ → gtD hG D Φ = retainedSecondProjectedGreen hG ΩD Φ.U Φ.J := fun Φ hΦ => by
    obtain ⟨Inv, hInv, -, -⟩ := hcinv Φ (hgood Φ hΦ)
    have hs := qgq_split_gen hG (fun Φ => SFBounds.DeltaAD S hG (fun _ => True) lg Φ.U 1 D (PairConcrete.aC_ne S) -
      delta2D hG D Φ) γb hD Φ
    beta_reduce at hs
    simp only [gcD, D, lg, Gv] at hInv hs ⊢
    rw [hs] at hInv
    exact gtD_eq_secondGreen hG γb hD Φ (delta2D_eq_dirichlet hG Φ (hHid Φ hΦ)) (hQg Φ hΦ) Inv hInv
  have hBS : sowB (N := N) S RW γ₀ δ₀ θΓ CQ Cπ Clf Cinv Bw' CG = B := sowB_congr hSL _ _ _ _ _ _ _ _ _ _
  have dkn := (dataKind_isBlockNorm (N := N) S (CoreLean.WalkFamilies.L_le_RM hR)).nonneg
  have dvn := (divKind_isBlockNorm (N := N) (S := S) β).nonneg
  have hrH : δ ≤ δD / 2 ^ 5 := by rw [hδdef]; exact div_le_div_of_nonneg_left hδD0.le (by norm_num) (by norm_num)
  have hr0 : δ ≤ θΓ / 2 ^ 5 := by
    have h1 : δD ≤ θΓ / 8 := min_le_left _ _
    rw [hδdef]
    calc δD / 2 ^ 18 ≤ θΓ / 8 / 2 ^ 18 := div_le_div_of_nonneg_right h1 (by norm_num)
      _ ≤ θΓ / 2 ^ 5 := by
          have := hθΓ.le
          rw [div_div]; exact div_le_div_of_nonneg_left this (by norm_num) (by norm_num)
  have hHf' : IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 B (-1) δ ωH bH KH :=
    ((hHf.mono hsub).mono_rate dkn hrH).mono_B hD (le_trans (by
      simp only [sowB]; exact le_max_of_le_right (le_max_of_le_left (le_max_left _ _))) (le_of_eq hBS))
  have h0f' : IsWalkFamily G (dataKind S) (fieldKind1 β) 𝔔 B (-1) δ ω0 b0 K0 :=
    ((h0f.mono hsub).mono_rate dkn hr0).mono_B hD (le_trans (by
      simp only [sowB]; exact le_max_of_le_right (le_max_of_le_left (le_max_right _ _))) (le_of_eq hBS))
  have hTf' : IsWalkFamily G (divKind β) (fieldKind1 β) 𝔔 B 1 δ ωT bT KT :=
    ((hTf.mono hsub).mono_rate dvn (le_of_eq (by rw [hδdef]; ring))).mono_B hD (le_trans (by
      simp only [sowB]; exact le_max_of_le_right (le_max_right _ _)) (le_of_eq hBS))
  refine ⟨bH, b0, bT,
    ⟨hHf', hHL, hHV, hHr, hHread, fun Φ hΦ => hHexp Φ (hgood Φ hΦ), hHid⟩,
    ⟨h0f', h0L, h0V, h0r, h0read, h0U, fun Φ hΦ => ?_⟩,
    ⟨hTf', hTL, hTV, hTr, hTfac, fun Φ hΦ => hTexp Φ (hgood Φ hΦ), hTid⟩, ?_⟩
  · obtain ⟨Inv, hInv, hexp⟩ := h0exp Φ (hgood Φ hΦ)
    exact ⟨Inv, hInv, hexp, fun ν => dirichletH0_eq_inv hG γb hD Φ.U (hQg Φ hΦ) Inv hInv ν⟩
  intro P θb ϱ hGeo hPm m n Yc κp hMw hn hmn hκp hδM hlog hr hγE
  -- the setting of `parameter_field_uniform`
  have hM3 : 3 ≤ S.mM := (le_max_right _ _).trans hmw
  have hL1 : 1 ≤ S.L := S.Lpos
  have hLm1 : 1 ≤ S.L ^ S.mM := Nat.one_le_pow _ _ S.Lpos
  have hRM4 : 4 * (S.L : ℝ) + 2 < ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ (S.L : ℝ) ^ S.mM := by exact_mod_cast hLm1
    have h2 : (28 : ℝ) ≤ S.L := by exact_mod_cast (hSL ▸ h28)
    nlinarith only [hRM, h1, h2]
  have h12 : 12 * (S.L : ℝ) ^ 2 ≤ ((S.L ^ S.mM : ℕ) : ℝ) := by
    have h3 : S.L ^ 3 ≤ S.L ^ S.mM := Nat.pow_le_pow_right S.Lpos hM3
    have h28' : 28 ≤ S.L := hSL ▸ h28
    have h4 : 12 * S.L ^ 2 ≤ S.L ^ 3 := by
      have e : S.L ^ 3 = S.L ^ 2 * S.L := pow_succ _ 2
      rw [e, mul_comm 12]; exact Nat.mul_le_mul_left _ (by omega)
    exact_mod_cast h4.trans h3
  have h10' : 10 < S.L ^ S.mT := lt_of_le_of_lt (by omega) h10
  exact hUU S hD hSL hM3 hsep hRM4 h12 h10' hnn P hGeo hPm cc' cE' RX γ hcc'0.le (min_le_right _ _)
    (min_le_right _ _) hγ.le hHf' hHL hHV hHr h0f' h0L h0V h0r hTf' hTL hTV (fun i => (hTr i).1)
    (fun i => (hTr i).2) hTfac hHread h0read m n Yc κp hMw hn hmn hκp hδM hlog hr hγE

end WalkFamilies
end CoreLean
