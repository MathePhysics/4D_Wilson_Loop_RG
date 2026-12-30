module

public import CoreLean.ParamFinalJ
public import CoreLean.CubeRepCharts
public import CoreLean.RetainedPropagatorCorollary
public import CoreLean.LAStepChart
public import CoreLean.NearGraph

@[expose] public section

/-! # The families of `prop:parameter-field` at the walk sequence of a step

The proof of `prop:localised-action` applies `prop:parameter-field` to the walk sequence of the old sequence (the old
sequence with the block size `M_w`), with the localisation domains of `π_n`, i.e. with `m = m_M`.
* `ParamFamilies` : the content of part (i) of `parameter_field` for the families `tKH`, `tKH0`, `tKGt` at one sequence.
* `step_families` : at the walk sequence of a step the families have (i), and (ii)–(viii) with the localisation and the
  monotonicity, for every block size `M ≥ M₀`; the conditions of `parameter_field` on the sizes are lower bounds on `M`. -/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity SequenceOperators Transports
  Filter Topology CompressedInverse ConcretePairing SFBounds RetainedUnit RetainedSmallField

variable {N : ℕ} [NeZero N]

/-- **Part (i) of `prop:parameter-field`** for the explicit families of `H`, `H₀`, and `G̃` at the sequence `S`. -/
def ParamFamilies {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
    {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
    {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)] {RW RX : ℕ} (hRW : 2 ≤ RW) (hRXW : RX ≤ RW)
    (β γ γb aw ccube cE B δ : ℝ) : Prop :=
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
      ∀ Φ, good Φ → gtD hG D Φ = retainedSecondProjectedGreen hG ΩD Φ.U Φ.J)

/-! ### Smaller local domains -/

section Mono

variable {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

theorem admissible_mono_dom {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ}
    {ccube cE c' cE' γ β : ℝ} (hc : c' ≤ ccube) (hE : cE' ≤ cE) {Y : Set (Site (SequenceAverages.N0 S))} {Φ : Quad S N}
    (h : Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G c' cE' RX γ β) Y Φ) :
    Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) Y Φ :=
  fun q r hq hr hY => QXT_sub G hc hE le_rfl RX β q r (h q r hq hr hY)

variable {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} [Fact (S.IsWide ΩD)] {RW RX : ℕ} {m n : ℕ}
  {Yc : Set (Tor (ellT S.L S.mT))} {κp β B δ θ ccube cE c' cE' γ : ℝ} {IH I0 IT : Type} {ωH : IH → RWalk hD RW}
  {KH : IH → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  {ω0 : I0 → RWalk hD RW}
  {K0 : I0 → Quad S N → (LBond S → Matrix (Fin N) (Fin N) ℂ) →L[ℂ] Form1 N (SequenceAverages.N0 S)}
  {ωT : IT → RWalk hD RW}
  {KT : IT → Quad S N → (Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) ×
    Form1 N (SequenceAverages.N0 S)) →L[ℂ] Form1 N (SequenceAverages.N0 S)} {c₁₂ C₁₉ a₃ a₅ : ℝ}

theorem PFConclusions.mono_dom (hc : c' ≤ ccube) (hE : cE' ≤ cE)
    (h : PFConclusions hG m n Yc κp β B δ θ ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅) :
    PFConclusions hG m n Yc κp β B δ θ c' cE' γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅ := by
  intro σ hσ U t v hv hs hadm ht
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨h71, h72, h73, h74, h75⟩, h8⟩ := h σ hσ U t v hv hs (admissible_mono_dom hc hE hadm) ht
  exact ⟨h1, h2, h3, fun C U' t' v' hv' hs' hadm' => h4 C U' t' v' hv' hs' (admissible_mono_dom hc hE hadm'), h5,
    fun u hu hu' hadm' => h6 u hu hu' (admissible_mono_dom hc hE hadm'),
    ⟨h71, h72, h73, fun C U' t' v' hv' hs' hadm' => h74 C U' t' v' hv' hs' (admissible_mono_dom hc hE hadm'),
      fun u hu hu' hadm' => h75 u hu hu' (admissible_mono_dom hc hE hadm')⟩, h8⟩

theorem PFLocalisation.mono_dom (hc : c' ≤ ccube) (hE : cE' ≤ cE)
    (h : PFLocalisation hG m n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅) :
    PFLocalisation hG m n Yc κp β c' cE' γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅ :=
  fun Yl hYl hYc σ₀ hσ₀ U v hv hs hadm => h Yl hYl hYc σ₀ hσ₀ U v hv hs (admissible_mono_dom hc hE hadm)

theorem PFMono.mono_dom (hc : c' ≤ ccube) (hE : cE' ≤ cE)
    (h : PFMono hG m n Yc κp β ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅) :
    PFMono hG m n Yc κp β c' cE' γ RX ωH KH ω0 K0 ωT KT c₁₂ a₃ a₅ :=
  fun σ₀ hσ₀ U v hv hs hadm => h σ₀ hσ₀ U v hv hs (admissible_mono_dom hc hE hadm)

theorem ParamFamilies.mono_dom {e m' : ℕ} {hme : m' + 1 ≤ e} {heM : e + 1 ≤ S.mM} {hRW : 2 ≤ RW} {hRXW : RX ≤ RW}
    {γb aw : ℝ} (hc : c' ≤ ccube) (hE : cE' ≤ cE)
    (h : ParamFamilies hG S hme heM hD hRW hRXW β γ γb aw ccube cE B δ) :
    ParamFamilies hG S hme heM hD hRW hRXW β γ γb aw c' cE' B δ := by
  unfold ParamFamilies at h ⊢
  obtain ⟨bH, b0, bT, ⟨h1, h2, h3, h4, h5, h6, h7⟩, ⟨g1, g2, g3, g4, g5, g6, g7⟩, ⟨k1, k2, k3, k4, k5, k6, k7⟩⟩ := h
  have hsub : ∀ q r, QXT (hM := hM) (hR := hR) (N := N) G c' cE' RX γ β q r ⊆
      QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q r := fun q r => QXT_sub G hc hE le_rfl RX β q r
  exact ⟨bH, b0, bT,
    ⟨h1.mono hsub, h2, h3, h4, h5, fun Φ hΦ => h6 Φ ⟨admissible_mono_dom hc hE hΦ.1, hΦ.2⟩,
      fun Φ hΦ => h7 Φ ⟨admissible_mono_dom hc hE hΦ.1, hΦ.2⟩⟩,
    ⟨g1.mono hsub, g2, g3, g4, g5, g6, fun Φ hΦ => g7 Φ ⟨admissible_mono_dom hc hE hΦ.1, hΦ.2⟩⟩,
    ⟨k1.mono hsub, k2, k3, k4, k5, fun Φ hΦ => k6 Φ ⟨admissible_mono_dom hc hE hΦ.1, hΦ.2⟩,
      fun Φ hΦ => k7 Φ ⟨admissible_mono_dom hc hE hΦ.1, hΦ.2⟩⟩⟩

end Mono

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The families of `prop:parameter-field` at the walk sequence of a step** (see the module documentation). -/
theorem step_families {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) (β : ℝ)
    (hβ0 : 0 < β) (hβ1 : β < 1) (RW RX : ℕ) (hRW : 2 ≤ RW) (hRX : 32 * R₀.L ≤ RX) (hRXW : RX ≤ RW) (cu : ℝ) (hcu : 0 < cu)
    (mlow : ℕ) :
    ∃ (m' e mw₀ : ℕ) (hme : m' + 1 ≤ e) (aw ccube cE γb δ : ℝ), mlow ≤ m' ∧ e = m' + 2 ∧ 0 < aw ∧ 0 < ccube ∧ ccube ≤ cu ∧ 0 < cE ∧
      cE ≤ ccube ∧ 0 < γb ∧ 0 < δ ∧
    ∀ mw : ℕ, mw₀ ≤ mw → ∃ (M₀ B γ₀ c₁₂ C₁₉ : ℝ) (R3 R5 : ℝ → ℝ), 0 < B ∧ 0 < γ₀ ∧ 0 < c₁₂ ∧ 0 ≤ C₁₉ ∧
      (∀ κp, 0 < R3 κp ∧ 0 < R5 κp) ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∀ (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 10 * S.L ^ S.mM < S.L ^ S.mT → M₀ ≤ (S.L : ℝ) ^ S.mM →
    ∀ (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (ΩD : Set (Tor (ellT (TT).L (TT).mT)))
      [Fact (S.IsWide ΩD)], (∀ hM hR, GridDirichlet (TT) hM hR ΩD) →
    ∃ (hM : 12 ≤ (TT).L ^ (TT).mM) (hR : 12 * (TT).L ≤ (TT).R) (heM : e + 1 ≤ (TT).mM)
      (hD : GridDirichlet (TT) hM hR ΩD),
      27 * ((20 + 2 * RW) * S.L) ≤ (TT).R ∧
      ParamFamilies hG (TT) hme heM hD hRW hRXW β γ γb aw ccube cE B δ ∧
      ∀ κp : ℝ, 0 ≤ κp → 2 ^ 14 * κp ≤ δ * (S.L : ℝ) ^ S.mM → γ * Real.exp (112 * κp) ≤ c₁₂ →
      ∀ Yc : Set (Tor (ellT (TT).L (TT).mT)),
        PFConclusions hG S.mM n Yc κp β B δ (δ / 4) ccube cE γ RX (trip3W (tωP hD RW hRW) (walkZ hD RW) (tωM hD hRW hRXW))
          (tKH hme heM hD G hG hRW hRXW γb) (trip3W (tωG hD hRW) (walkZ hD RW) (tωY hD hRW hRXW))
          (tKH0 hme heM hD G hG hRW hRXW γb) (tωGt hD hRW hRXW)
          (tKGt hme heM hD G hG hRW hRXW γb) c₁₂ C₁₉ (R3 κp) (R5 κp) ∧
        PFLocalisation hG S.mM n Yc κp β ccube cE γ RX (trip3W (tωP hD RW hRW) (walkZ hD RW) (tωM hD hRW hRXW))
          (tKH hme heM hD G hG hRW hRXW γb) (trip3W (tωG hD hRW) (walkZ hD RW) (tωY hD hRW hRXW))
          (tKH0 hme heM hD G hG hRW hRXW γb) (tωGt hD hRW hRXW)
          (tKGt hme heM hD G hG hRW hRXW γb) c₁₂ (R3 κp) (R5 κp) ∧
        PFMono hG S.mM n Yc κp β ccube cE γ RX (trip3W (tωP hD RW hRW) (walkZ hD RW) (tωM hD hRW hRXW))
          (tKH hme heM hD G hG hRW hRXW γb) (trip3W (tωG hD hRW) (walkZ hD RW) (tωY hD hRW hRXW))
          (tKH0 hme heM hD G hG hRW hRXW γb) (tωGt hD hRW hRXW)
          (tKGt hme heM hD G hG hRW hRXW γb) c₁₂ (R3 κp) (R5 κp) := by
  obtain ⟨P₀, -⟩ := retained_propagator_corollary G hGc hG hconn R₀.L R₀.three_le_L (c₄ := 1) one_pos
  obtain ⟨m₀, e₀, mw1, aw, ccube, cE, γb, δ, haw, hcc, hcE, hcEc, hγb, hδ, H⟩ :=
    parameter_field hG hGc hconn R₀ h28 β hβ0 hβ1 RW hRW
  obtain ⟨m', e, hme, hm'm, hee, he, hml⟩ : ∃ m' e : ℕ, m' + 1 ≤ e ∧ m₀ ≤ m' ∧ e₀ ≤ e ∧ e = m' + 2 ∧ mlow ≤ m' :=
    ⟨max (max m₀ e₀) mlow, max (max m₀ e₀) mlow + 2, by omega, by omega, by omega, rfl, by omega⟩
  refine ⟨m', e, max mw1 (max (e + 1) P₀.size.m₁), hme, aw, min ccube cu, min cE (min ccube cu), γb, δ, hml, he, haw,
    lt_min hcc hcu, min_le_right _ _, lt_min hcE (lt_min hcc hcu), min_le_right _ _, hγb, hδ,
    fun mw hmw₀ => ?_⟩
  obtain ⟨B, γ₀, c₁₂, C₁₉, R3, R5, hB, hγ₀, hc₁₂, hC₁₉, hR35, H⟩ := H mw
  -- the lower bounds on `M`
  have hLw : (0 : ℝ) < (R₀.L : ℝ) ^ mw := pow_pos (by exact_mod_cast R₀.Lpos) _
  refine ⟨max (((27 * ((20 + 2 * RW) * R₀.L) + P₀.size.R_sf : ℕ) : ℝ) * (R₀.L : ℝ) ^ mw)
    (max (max 1 (max (4 * (R₀.L : ℝ) ^ 2) (R₀.toContSeq.r1 (1 / 2) (1 / 2))))
      (max (R₀.toContSeq.r1 (1 / 2) (δ / 4))
        (max (4 * 3 * Real.log R₀.L / (δ / 2)) (R₀.toContSeq.r1 (1 / 4) (δ / 2))))),
    B, γ₀, c₁₂, C₁₉, R3, R5, hB, hγ₀, hc₁₂, hC₁₉, hR35, ?_⟩
  intro γ hγ hγ₀' S n hSL hnk h10 hM₀ hmw' hC ΩD hWD hDc
  have hmwS : mw ≤ S.mM := hmw'
  have hLp := S.Lpos
  have hL28 : 28 ≤ S.L := hSL ▸ h28
  simp only [max_le_iff] at hmw₀
  obtain ⟨hw1, ⟨hw2, hw3⟩⟩ := hmw₀
  have hr1 : ∀ a b : ℝ, R₀.toContSeq.r1 a b = (TT).toContSeq.r1 a b := fun a b => by
    change max 1 ((16 * Real.log (R₀.L : ℝ) + 4) / (a * b)) = max 1 ((16 * Real.log (S.L : ℝ) + 4) / (a * b))
    rw [hSL]
  obtain ⟨g1, g'⟩ := max_le_iff.1 hM₀
  obtain ⟨g2, g'⟩ := max_le_iff.1 g'
  obtain ⟨g3, g'⟩ := max_le_iff.1 g'
  obtain ⟨g4, g5⟩ := max_le_iff.1 g'
  have hLr : (R₀.L : ℝ) = (S.L : ℝ) := by rw [hSL]
  rw [hr1, hLr] at g2
  rw [hr1] at g3 g5
  rw [hLr] at g4
  have g1 : (27 * ((20 + 2 * RW) * S.L) + P₀.size.R_sf) * S.L ^ mw ≤ S.L ^ S.mM := by
    rw [hLr] at g1
    have e1 : 27 * ((20 + 2 * RW) * S.L) = 27 * ((20 + 2 * RW) * R₀.L) := by rw [hSL]
    rw [e1]
    exact_mod_cast g1
  -- `M = L^{m_M − m_w}M_w`, the separation `R L^{m_M − m_w}` of the walk sequence, and `R M ≥ M`
  have hsplit : S.L ^ S.mM = S.L ^ (S.mM - mw) * S.L ^ mw := by rw [← pow_add, Nat.sub_add_cancel hmwS]
  have hRT : 27 * ((20 + 2 * RW) * S.L) + P₀.size.R_sf ≤ (TT).R := by
    have h1 : (27 * ((20 + 2 * RW) * S.L) + P₀.size.R_sf) * S.L ^ mw ≤ S.L ^ (S.mM - mw) * S.L ^ mw := by
      rw [← hsplit]; exact g1
    exact (Nat.le_of_mul_le_mul_right h1 (pow_pos hLp _)).trans (Nat.le_mul_of_pos_left _ S.one_le_R)
  have hRM : (S.L : ℝ) ^ S.mM ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ) := by
    have h1 : S.L ^ S.mM ≤ (S.R * S.L ^ (S.mM - mw)) * S.L ^ mw := by
      rw [mul_assoc, ← hsplit]; exact Nat.le_mul_of_pos_left _ S.one_le_R
    exact_mod_cast h1
  have h20 : (20 + 2 * RW) * S.L ≤ 27 * ((20 + 2 * RW) * S.L) := Nat.le_mul_of_pos_left _ (by norm_num)
  have h21 : 21 * S.L ≤ (20 + 2 * RW) * S.L := Nat.mul_le_mul_right _ (by omega)
  have hR27 : 27 * ((20 + 2 * RW) * S.L) ≤ (TT).R := (Nat.le_add_right _ _).trans hRT
  have hM : 12 ≤ (TT).L ^ (TT).mM := by
    change 12 ≤ S.L ^ mw
    exact (show 12 ≤ S.L by omega).trans (Nat.le_self_pow (by omega) _)
  have hR : 12 * (TT).L ≤ (TT).R := by
    change 12 * S.L ≤ _
    omega
  have heM : e + 1 ≤ (TT).mM := hw2
  have hmwM : S.L ^ mw ≤ S.L ^ S.mM := Nat.pow_le_pow_right hLp hmwS
  have h10w : 10 * S.L ^ mw < S.L ^ S.mT := lt_of_le_of_lt (Nat.mul_le_mul_left _ hmwM) h10
  have hmT : 2 ≤ S.mT := by
    by_contra hcon
    have h1 : S.L ^ S.mT ≤ S.L ^ mw := Nat.pow_le_pow_right hLp (by omega)
    omega
  have hD : GridDirichlet (TT) hM hR ΩD := hDc hM hR
  obtain ⟨bH, b0, bT, hKH, hK0, hKT, hrest⟩ := H γ hγ hγ₀' (TT) hSL rfl hM hR hme heM
    h10w (by omega) hm'm hee hw1
    (by
      rw [he, Nat.add_sub_cancel_left]
      change 21 * R₀.L ≤ S.L ^ 2
      rw [← hSL, pow_two]
      exact Nat.mul_le_mul_right _ (by omega))
    (level_size_all (TT) hmT) (by
      have h1 : 21 * S.L * S.L ^ mw ≤ (TT).R * S.L ^ mw := Nat.mul_le_mul_right _ (h21.trans (h20.trans hR27))
      exact_mod_cast h1) hR27 RX (hSL ▸ hRX) hRXW hD
  refine ⟨hM, hR, heM, hD, hR27, ?_, fun κp hκp hκδ hγκ Yc => ?_⟩
  · refine ParamFamilies.mono_dom (min_le_left _ _) (min_le_left _ _) (ccube := ccube) (cE := cE) ?_
    unfold ParamFamilies
    refine ⟨bH, b0, bT, ?_, ?_, ?_⟩
    · exact hKH
    · exact hK0
    · exact hKT
  obtain ⟨P, hP1, hP2⟩ : ∃ P : RetainedPropagatorCorollaryParameters S.L, P.size.m₁ = P₀.size.m₁ ∧
      P.size.R_sf = P₀.size.R_sf := by rw [hSL]; exact ⟨P₀, rfl, rfl⟩
  have hGeo : RetainedTripleSetGeometry (S := TT) (Set.univ : Set (Tor (ellT (TT).L (TT).mT))) P 1 1 (δ / 4) :=
    ⟨Or.inl rfl, hP2 ▸ (Nat.le_add_left _ _).trans hRT, g2.trans hRM, g3.trans hRM, by
      have h1 : 16 ≤ S.L ^ S.mT := by
        have : 28 ≤ S.L ^ S.mT := hL28.trans (Nat.le_self_pow (by omega) _)
        omega
      have h2 : (16 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast h1
      change (16 : ℝ) ≤ 2 * (S.L : ℝ) ^ S.mT
      linarith only [h2], Or.inl (hP1 ▸ hw3)⟩
  have hlog : 4 * 3 * Real.log S.L ≤ δ / 2 * (S.L : ℝ) ^ S.mM := by
    rw [div_le_iff₀ (by linarith only [hδ])] at g4
    linarith only [g4]
  obtain ⟨k1, k2, k3, -⟩ := hrest P hGeo (hP1 ▸ hw3) S.mM n Yc κp (by
      change (20 + 2 * RW) * S.L * S.L ^ mw ≤ S.L ^ S.mM
      have h1 : (20 + 2 * RW) * S.L ≤ 27 * ((20 + 2 * RW) * S.L) + P₀.size.R_sf := h20.trans (Nat.le_add_right _ _)
      exact (Nat.mul_le_mul_right _ h1).trans g1)
    (by change (if n + 1 ≤ n then S.Ω (n + 1) else ∅) = ∅; rw [ite_eq_right (by omega)])
    (Nat.add_le_add S.mM_le hnk.le) hκp hκδ
    (hlog.trans (mul_le_mul_of_nonneg_left hRM (by linarith only [hδ]))) (g5.trans hRM) hγκ
  exact ⟨k1.mono_dom (min_le_left _ _) (min_le_left _ _), k2.mono_dom (min_le_left _ _) (min_le_left _ _),
    k3.mono_dom (min_le_left _ _) (min_le_left _ _)⟩

end WalkFamilies
end CoreLean
