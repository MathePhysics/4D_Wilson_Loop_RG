module

public import CoreLean.SecondEntry19
public import CoreLean.LAIIFC24
public import CoreLean.LAIIFC10
public import CoreLean.LAIIFC23
public import CoreLean.LAIIFC26
public import CoreLean.LAIIFC27

@[expose] public section

/-! # The functions of the constituents of the first two kinds along a family of pairs, at the fields of the lifts

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy": the hypothesis `h₁` of
`VspaceDef_family_analyticAt_h3` (`h1_family`). For a holomorphic family `q(t)` of pairs on `Z` with representatives
`(U, A'(t))` of one real part and the forms `K(t)`, `ψ(t)`, `p(t)` of the second entries, `Y^∼ ⊂ Z` with cubes of side
`> a₀`, a constituent `𝔠` of `F₁₂(Y)` and a lift `Y₀ ∖ Ĉ_𝔠`, `Ĉ_𝔠 ⊂ Y₀ ⊂ Y`:
* the quadruple `q₁(t₀)` is admissible on `Y(σ) ⊂ Y` (`hadm₀`, `ySigma_sub_cells`);
* a constituent of the second kind is `𝖪_𝔠 = KAction(e^{ia₀A'(t)}U; 𝓗)` (`pairConfig_eq_expMul`), entire in
  `(A', 𝓗)` (`KAction_expMul_analyticAt`);
* for a constituent of the first kind, `τ = (j, X, z)`, the bonds of `X ⊂ Y` are interior bonds of `Z`
  (`bond_interior_of_tilde`), so the restrictions `q(t)|_X` have holomorphic coordinates
  (`restrictPair_coords_analyticAt`) and representatives `(U|_X, A'(t)|_X)` of `𝔘^c_j(X; ½α₀, ½α₁)`
  (`direct_terms_iii_rep`). The quadruples `w` near `q₁(t₀)` have forms with the bounds of `lem:step-field`(iii) at
  `1/88` on `X` (at `q₁(t₀)` they hold at `α₁/2 < 1/88`, `pairRep_form_bounds`; the strict bounds are an open
  condition, `isOpen_formBounds`), and `KDirect_fieldQ_family_analyticAt` applies with `h = 6η`.
* `pairConfig_eq_expMul`, `h1_family`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

set_option hygiene false in
local notation "Q4" => Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
  Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))

omit [NeZero N] in
/-- **The configuration of a representative `(U, A')` is `e^{ia₀A'}U`** on the torus. -/
theorem pairConfig_eq_expMul (S : SeqDom) {Z : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S Z)
    (U : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (A' : RetainedSmallField.XBonds S Z → Mat)
    (hrep : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b) :
    RetainedSmallField.pairConfig S q = CoreLean.expMul ((SequenceAverages.a0 S : ℝ) : ℂ)
      (RetainedSmallField.formValue S Z A') (supportedConfigValue S (RetainedSmallField.fineSet S Z) U) := by
  funext μ x
  show supportedConfigValue S (RetainedSmallField.fineSet S Z) q.1 μ x = _
  unfold CoreLean.expMul RetainedSmallField.formValue supportedConfigValue
  by_cases hb : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S Z)
  · simp only [dif_pos hb]
    rw [hrep]
  · simp only [dif_neg hb, smul_zero, expU_zero, mul_one]

/-- **The functions of the constituents of the first two kinds along a family, at the fields of nearby quadruples**
(see the module documentation). -/
theorem h1_family (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ)
    (hrM : 0 < rM) :
    ∃ a₆ c₁₅ cq Cb : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < cq ∧ 0 ≤ Cb ∧
    ∀ (S : SeqDom) (hSh : hS S = h) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
    {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} (hD : GridDirichlet (TT) hM hR ΩD) [Fact (S.IsWide ΩD)] {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (g : ℝ) (hn : n < S.k) (hlev : ∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) (hR2 : 2 * S.L ≤ (TT).R)
    (hRMr : 2 * (S.L : ℝ) ≤ (((TT).R * S.L ^ mw : ℕ) : ℝ)) (hML : S.L ^ (3 : ℕ) ≤ S.L ^ mw) (hR8 : 8 ≤ S.R)
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n)
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ
      ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (h𝔔 : ∀ q, QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β q 0 ⊆ QSmall G cq 9 q)
    (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    -- the setting and the old terms
    (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hMQ : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hRS : 27 ≤ S.R)
    (hΩ2 : S.Ω (n + 2) = ∅) (hML2 : S.L ^ 2 ≤ S.L ^ S.mM) (hβd0 : 0 ≤ Q.βd) (hmc : Q.mc ≤ S.mM)
    (OD : RetainedSmallField.OldTermData S n) (T₀ : Finset (RetainedSmallField.OldTerm S))
    (hT₀ : ∀ τ, τ ∈ T₀ ↔ τ.Mem OD) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a₆) (hα₁a : α₁ ≤ a₆) (hα₁44 : α₁ < 1 / 44)
    (T' : ∀ j : ℕ, RetainedSmallField.OldFamily (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T' j).E)
    {η : ℝ} (hη : 0 < η) (hηc : 6 * η ≤ c₁₅ * min α₀ α₁ / 3) (hββ : β = Q.βd)
    -- the inputs of `fieldQ_fieldBounds_real`
    (hC₁₉ : 0 ≤ C₁₉) (hLT : 2 ≤ (TT).L) (h27T : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT)) (hNm : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    (hRMS : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
    -- the cubes of `Y` and the set `Z`
    {sz : ℝ} {Mz : ℕ} (hsz : 0 < sz) (hMz : 0 < Mz) (hpz : ellT S.L S.mT = Mz * sz)
    (haz' : SequenceAverages.a0 S < sz) (hYc : RetainedSmallField.IsCubeUnion S sz (centreYc S n mw hmw' hC Y))
    (Z : Set (Tor (ellT S.L S.mT))) (hYZt : RetainedSmallField.tilde S sz (centreYc S n mw hmw' hC Y) ⊆ Z)
    (hZc : RetainedSmallField.IsCubeUnion S (RetainedSmallField.gridSide S (S.L ^ S.mM) (n + 1)) Z)
    -- the family of pairs and their representatives
    {αl₀ αl₁ : ℝ} (hαl₀ : 0 ≤ αl₀) (hαl₁ : 0 ≤ αl₁) (h6l : 6 * αl₀ ≤ S.L * α₀) (h2l : 2 * αl₁ ≤ S.L * α₁)
    {Ep : Type} [NormedAddCommGroup Ep] [NormedSpace ℂ Ep] [FiniteDimensional ℂ Ep]
    (qf : Ep → RetainedSmallField.PairOn (N := N) S Z) {Vp : Set Ep} (hVp : IsOpen Vp)
    (cf : ∀ t ∈ Vp, SpaceChoice hG S n Q hn hmc hRS (centreYc S n mw hmw' hC Y) (qf t) αl₀ αl₁)
    (Ux : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (A'f : Ep → RetainedSmallField.XBonds S Z → Mat)
    (Kf : Ep → Form2 N (SequenceAverages.N0 S)) (ψf : Ep → Form0 N (SequenceAverages.N0 S))
    (pf : Ep → Form1 N (SequenceAverages.N0 S))
    (hcU : ∀ t (ht : t ∈ Vp), (cf t ht).Ux = Ux) (hcK : ∀ t (ht : t ∈ Vp), (cf t ht).K = Kf t)
    (hcψ : ∀ t (ht : t ∈ Vp), (cf t ht).ψ = ψf t) (hcp : ∀ t (ht : t ∈ Vp), (cf t ht).p = pf t)
    (hrep : ∀ t ∈ Vp, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * Ux b)
    -- the restrictions to the domains of the terms treated directly are arguments
    (hargX : ∀ t ∈ Vp, ∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD → hatCells S n mw hmw' hC hmn X ⊆ Y →
      (RetainedSmallField.restrictPairTo S Z X (qf t), RetainedSmallField.restrictRealTo S Z X Ux) ∈ (T' j).dom.arg X)
    (hmem : ∀ t ∈ Vp, ((RetainedSmallField.formValue S Z (A'f t), Kf t, ψf t,
      (repQuad S n mw hmw' hC (qf t) Ux (Kf t) (ψf t) (pf t)).p) : Q4) ∈ lieCQuadSub (S := TT) G hG)
    {t₀ : Ep} (ht₀ : t₀ ∈ Vp) (hcA : (cf t₀ ht₀).A'X = A'f t₀)
    (hAn : ∀ t ∈ Vp, AnalyticAt ℂ A'f t ∧ AnalyticAt ℂ Kf t ∧ AnalyticAt ℂ ψf t ∧ AnalyticAt ℂ pf t)
    (hadm₀ : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) (repQuad S n mw hmw' hC (qf t₀) Ux (Kf t₀) (ψf t₀) (pf t₀)))
    -- the functions `A` and the rows
    (A₀ : Form1 N (nn (hS S) S.mT S.k n)) {r₁ : ℝ} (hr₁0 : 0 ≤ r₁)
    (hr₁a : (1 + 2 * Lr (hS S) ^ 3 * Cb) * r₁ ≤ a7 (hS S) rM)
    (hr₁s : Real.exp (112 * κ₁) * WalkFamilies.rowF hG (hS S) rM Cb r₁ ≤ c₁₂)
    (hηB : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) *
      WalkFamilies.rowF hG (hS S) rM Cb r₁ ≤ η)
    (hA₀r : ‖(g : ℂ) • A₀‖ < r₁)
    (K₁₂ : Finset (RetainedSmallField.ConsIdx S n)) (hK12 : ∀ i ∈ K₁₂, i ∈ GridMaps.WGrid.F12 S n mw hmw' hC hmn OD T₀ Y),
    ∀ i (σ : Finset (Tor (ellT (TT).L (TT).mT))), i ∈ K₁₂ →
      ∀ Y₀ : Finset (Tor (ellT (TT).L (TT).mT)), Y₀ ⊆ Y → (consCc S n mw hmw' hC hmn) i ⊆ Y₀ →
        σ = Y₀ \ (consCc S n mw hmw' hC hmn) i →
      ∃ O : Set (lieCQuadSub (S := TT) G hG × Form1 N (nn (hS S) S.mT S.k n)), IsOpen O ∧
        (⟨_, hmem t₀ ht₀⟩, A₀) ∈ O ∧
        (GoodQ S n mw hmw' hC hD (RW := RW) hmn G ccube cE RX γ β g r₁) ((consCc S n mw hmw' hC hmn) i) σ
          (repQuad S n mw hmw' hC (qf t₀) Ux (Kf t₀) (ψf t₀) (pf t₀)) A₀ ∧
        ∀ t ∈ Vp, ∀ (w : lieCQuadSub (S := TT) G hG) (A : Form1 N (nn (hS S) S.mT S.k n)), (w, A) ∈ O →
          (GoodQ S n mw hmw' hC hD (RW := RW) hmn G ccube cE RX γ β g r₁) ((consCc S n mw hmw' hC hmn) i) σ
            (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Q4)) A →
          ∀ s ∈ (DiscQ S n mw hmw' hC hmn κ₁) ((consCc S n mw hmw' hC hmn) i) σ,
            AnalyticAt ℂ (fun q' : (Ep × Form1 N (nn (hS S) S.mT S.k n)) × Form1 N (SequenceAverages.N0 (TT)) =>
              (RetainedSmallField.consKfP hG Q OD E βo cZ
                (fun X => RetainedSmallField.restrictPairTo S Z X (qf q'.1.1))
                (RetainedSmallField.pairConfig S (qf q'.1.1)) (fun _ _ => 0) (fun _ _ _ => 1)) i q'.2)
              ((t, A), (fldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g)
                ((consCc S n mw hmw' hC hmn) i) σ
                (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Q4)) A s) := by
  obtain ⟨a₆', c₁₅', ha₆', hc₁₅', hDT', -⟩ := RetainedSmallField.cor_direct_terms G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆c, c₁₅c, ha₆c, hc₁₅c, hDC'⟩ := RetainedSmallField.directTermsCut G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆, ha₆, hle1, hle2⟩ : ∃ a₆, 0 < a₆ ∧ a₆ ≤ a₆' ∧ a₆ ≤ a₆c :=
    ⟨min a₆' a₆c, lt_min ha₆' ha₆c, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨c₁₅, hc₁₅, hle3, hle4⟩ : ∃ c₁₅, 0 < c₁₅ ∧ c₁₅ ≤ c₁₅' ∧ c₁₅ ≤ c₁₅c :=
    ⟨min c₁₅' c₁₅c, lt_min hc₁₅' hc₁₅c, min_le_left _ _, min_le_right _ _⟩
  have hDT := hDT'.mono hle1 hle3 hc₁₅
  have hDC := hDC'.mono hle2 hle4
  obtain ⟨cζ, hcζ, hTG⟩ := RetainedSmallField.term_geometry_v
  obtain ⟨cq, Cb, hcq, hCb, HR⟩ := WalkFamilies.rows_quad_data G hGc hN h h28 rM hrM
  refine ⟨a₆, c₁₅, cq, Cb, ha₆, hc₁₅, hcq, hCb, ?_⟩
  intro S hSh n mw hmw' hC hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g hn hlev hR2 hRMr hML hR8 hcO hbO
    κ₁ β B δ θ ccube cE γ RX c₁₂ C₁₉ hPF h𝔔 Y Q hSL hSame hϱ hMQ hRS hΩ2 hML2 hβd0 hmc OD T₀ hT₀ E βo cZ
    α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hα₁44 T' hET η hη hηc hββ hC₁₉ hLT h27T hθ hr hc1 hL9 hβ0 hβ1 hN4 hNm hRMS hRMT
    sz Mz hsz hMz hpz haz' hYc Z hYZt hZc αl₀ αl₁ hαl₀ hαl₁ h6l h2l Ep _ _ _ qf Vp hVp cf Ux A'f Kf ψf pf hcU hcK hcψ
    hcp hrep hargX hmem t₀ ht₀ hcA hAn hadm₀ A₀ r₁ hr₁0 hr₁a hr₁s hηB hA₀r K₁₂ hK12 i σ hi Y₀ hY₀Y hCi hσ
  subst hσ
  -- the admissibility at `t₀` on `Y(σ) ⊂ Y₀ ⊂ Y`
  have hYZ : centreYc S n mw hmw' hC Y ⊆ Z := fun x hx => hYZt (Or.inl hx)
  have hY₀c : centreYc S n mw hmw' hC Y₀ ⊆ centreYc S n mw hmw' hC Y := fun x hx => by
    obtain ⟨c, hc', hxc⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨c, hY₀Y hc', hxc⟩
  have hYs := (GridMaps.ySigma_sub_cells (T := TT) S.mM n hCi ((GridMaps.finT_liftF_sub (T := TT)
    (σ₀ := centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i))
    (σ := Y₀ \ consCc S n mw hmw' hC hmn i)).trans Finset.sdiff_subset)).trans (Set.preimage_mono hY₀c)
  have hgood₀ : (GoodQ S n mw hmw' hC hD (RW := RW) hmn G ccube cE RX γ β g r₁) ((consCc S n mw hmw' hC hmn) i)
      (Y₀ \ consCc S n mw hmw' hC hmn i) (repQuad S n mw hmw' hC (qf t₀) Ux (Kf t₀) (ψf t₀) (pf t₀)) A₀ :=
    ⟨GridMaps.admissible_mono hadm₀ hYs, hA₀r⟩
  -- the constituent
  obtain ⟨hk1, hsubY⟩ := Finset.mem_filter.1 (hK12 i hi)
  obtain ⟨hk12, -⟩ := Finset.mem_filter.1 hk1
  obtain ⟨⟨τ, ii⟩, hmemτ, rfl⟩ := Finset.mem_map.1 hk12
  have hτT : τ ∈ T₀ := (Finset.mem_filter.1 (Finset.mem_product.1 hmemτ).1).1
  cases τ with
  | pair j z =>
    -- the second kind: `𝖪_𝔠 = KAction(e^{ia₀A'(t)}U; 𝓗)`
    refine ⟨univ, isOpen_univ, mem_univ _, hgood₀, fun t ht w A _ _ s _ => ?_⟩
    have hKA := RetainedSmallField.KAction_expMul_analyticAt (βo j) (OD.φ j) j z ii
      (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux)
      (RetainedSmallField.formValue S Z (A'f t), (fldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g)
        ((consCc S n mw hmw' hC hmn) (Sum.inl (.pair j z, ii))) (Y₀ \ consCc S n mw hmw' hC hmn (Sum.inl (.pair j z, ii)))
        (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Q4)) A s)
    have hin : AnalyticAt ℂ (fun q' : (Ep × Form1 N (nn (hS S) S.mT S.k n)) × Form1 N (SequenceAverages.N0 (TT)) =>
        (RetainedSmallField.formValue S Z (A'f q'.1.1), q'.2))
        ((t, A), (fldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g)
          ((consCc S n mw hmw' hC hmn) (Sum.inl (.pair j z, ii))) (Y₀ \ consCc S n mw hmw' hC hmn (Sum.inl (.pair j z, ii)))
          (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Q4)) A s) :=
      ((((PairTerms.formValueL S Z).analyticAt _).comp ((hAn t ht).1.comp (analyticAt_fst.comp analyticAt_fst)))).prod
        analyticAt_snd
    refine (hKA.comp_of_eq hin rfl).congr ?_
    have hnb : ∀ᶠ q' in 𝓝 ((t, A), (fldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g)
          ((consCc S n mw hmw' hC hmn) (Sum.inl (.pair j z, ii))) (Y₀ \ consCc S n mw hmw' hC hmn (Sum.inl (.pair j z, ii)))
          (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Q4)) A s),
        q'.1.1 ∈ Vp :=
      (continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds (hVp.mem_nhds ht)
    filter_upwards [hnb] with q' hq'
    show RetainedSmallField.KAction (βo j) (OD.φ j) j z ii (CoreLean.expMul ((SequenceAverages.a0 S : ℝ) : ℂ)
        (RetainedSmallField.formValue S Z (A'f q'.1.1)) (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux)) q'.2 =
      RetainedSmallField.KAction (βo j) (OD.φ j) j z ii (RetainedSmallField.pairConfig S (qf q'.1.1)) q'.2
    rw [pairConfig_eq_expMul S (qf q'.1.1) Ux (A'f q'.1.1) (hrep _ hq')]
  | triple j X z =>
  have hτ' := (hT₀ _).1 hτT
  obtain ⟨hj1, hjn, hzZ, hXl, hzX, hXΛ⟩ := (hT₀ _).1 hτT
  have hsubX : hatCells S n mw hmw' hC hmn X ⊆ Y := hsubY
  have hn1 : n + 1 ≤ S.k := hn
  have hjk : j ≤ S.k := by omega
  -- `X ⊂ X̂ ⊂ Y`, and the bonds of `X` are interior bonds of `Z`
  have hXc : RetainedSmallField.IsCubeUnion (TT) (piSide (S := TT) S.mM j) X := by
    have h0 := hXl.isCubeUnion
    rw [GridMaps.gridSide_eq_piSide] at h0
    exact h0
  have hmono : centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn X) ⊆ centreYc S n mw hmw' hC Y := fun x hx => by
    obtain ⟨c, hc', hxc⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨c, hsubX hc', hxc⟩
  have hXY : X ⊆ centreYc S n mw hmw' hC Y := fun y hy =>
    hmono (cubeUnion_sub_centre_hat_le S n mw hmw' hC hmn hjn hXc hy)
  have hXZ : X ⊆ Z := hXY.trans hYZ
  have hint : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ →
      RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Z) μ x := fun μ x hx =>
    RetainedSmallField.bond_interior_of_tilde S hsz hMz hpz haz' hYc hYZt ⟨hXY hx.1, hXY hx.2⟩
  -- the representatives of the restrictions, with the real part `U|_X`
  have hrepX : ∀ t (ht : t ∈ Vp), (T' j).dom.ArgRep X
      (RetainedSmallField.restrictPairTo S Z X (qf t)) (RetainedSmallField.restrictRealTo S Z X Ux)
      (RetainedSmallField.restrictFormTo S Z X (cf t ht).A'X) := fun t ht => by
    have hr := (cf t ht).rep
    rw [hcU t ht] at hr
    exact ⟨RetainedSmallField.direct_terms_iii_rep (Q := Q) hjn hn1 hXZ hZc hαl₀ hαl₁ h6l h2l hr, hargX t ht j X z ((hT₀ _).1 hτT) hsubX⟩
  have hUU : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ →
      supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux μ x = supportedConfigValue S
        (RetainedSmallField.fineSet S X) (RetainedSmallField.restrictRealTo S Z X Ux) μ x := fun μ x hx =>
    (support_config_value_on S (RetainedSmallField.fineSet S X)
      (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) μ x hx).symm
  have hUG : ∀ μ x, supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux μ x ∈ G.carrier := fun μ x => by
    have hr := (cf t₀ ht₀).rep.real_mem
    rw [hcU t₀ ht₀] at hr
    unfold supportedConfigValue
    split_ifs with hb
    · exact hr _
    · exact G.carrier.one_mem
  -- the second entries at the bonds of `X`, and the coordinates of the restrictions
  have hJ : ∀ t ∈ Vp, ∀ μ x, RetainedSmallField.IsInteriorBond S (RetainedSmallField.fineSet S Z) μ x →
      RetainedSmallField.formValue S Z (qf t).2 μ x =
        Ds2 (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (Kf t) μ x +
          D0 (aC S) (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (ψf t) μ x + pf t μ x :=
    fun t ht μ x hb => by
      have h1 := (cf t ht).div.eq μ x hb
      rw [hcU t ht, hcK t ht, hcψ t ht, hcp t ht] at h1
      exact h1
  have hqf : ∀ e ∈ (Prod.fst ⁻¹' Vp : Set (Ep × Form1 N (nn (hS S) S.mT S.k n))), DifferentiableAt ℂ
      (fun e' : Ep × Form1 N (nn (hS S) S.mT S.k n) =>
        RetainedSmallField.pairCoords S (RetainedSmallField.cutSecond S X (RetainedSmallField.restrictPairTo S Z X (qf e'.1)))) e := fun e he => by
    obtain ⟨hA1', hK1', hψ1', hp1'⟩ := hAn e.1 he
    have H := restrictPair_coords_analyticAt S qf Ux A'f Kf ψf pf
      (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) hVp hrep hJ hint he hA1' hK1' hψ1' hp1'
    have H1 := (H.comp analyticAt_fst).differentiableAt (x := e)
    exact RetainedSmallField.cutSecond_coords_differentiableAt S _
      (fun b => differentiableAt_pi.1 H1.fst b) (fun b _ => differentiableAt_pi.1 H1.snd b)
  -- the domains of the term
  have hj : ∀ x ∈ RetainedSmallField.fineSet (TT) X,
      j ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x := fun x hx => by
    have h1 := le_sc_walk S n mw hmw' hC hjn (x := x) ((OD.Λ_sub j hj1 hjn).2 (hXΛ hx))
    exact ⟨h1, le_trans hj1 h1⟩
  have hN4j : 4 * ((TT).L ^ j + 2) < SequenceAverages.N0 (TT) := by
    have := Nat.pow_le_pow_right (TT).Lpos hjn; omega
  have hN2j : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S := by
    have := Nat.pow_le_pow_right S.Lpos hjn; omega
  have hζ : RetainedSmallField.ZetaBounds S X j cζ (RetainedSmallField.zetaSite ii) := by
    by_cases hii : ∃ x, S.ef x ∈ OD.Λ j ∧ RetainedSmallField.seqZeta S n ii (S.ef x) ≠ 0
    · exact (hTG S n hn1 hRS hΩ2 hML2 OD (.triple j X z) hτ' ii hii).2 X
    · push Not at hii
      exact RetainedSmallField.ZetaBounds.of_vanish hcζ.le fun x hx => hii x (hXΛ hx)
  -- the bounds of the form at `q₁(t₀)`: `α₁/2 < 1/88`
  have hAX₀ : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ →
      RetainedSmallField.formValue S Z (A'f t₀) μ x =
        RetainedSmallField.formValue S X (RetainedSmallField.restrictFormTo S Z X (cf t₀ ht₀).A'X) μ x :=
    fun μ x hx => by
      rw [hcA]
      exact (RetainedSmallField.formValue_on S (RetainedSmallField.restrictFormTo S Z X (A'f t₀)) (μ := μ) (x := x)
        hx).symm
  obtain ⟨hB1, hB2⟩ := pairRep_form_bounds S (hrepX t₀ ht₀).rep hUU hAX₀
  have hα2 : α₁ / 2 < 1 / 88 := by linarith only [hα₁44]
  -- the open set of quadruples: the bounds at `1/88` on `X`
  have hO := isOpen_formBounds (fun p : lieCQuadSub (S := TT) G hG × Form1 N (nn (hS S) S.mT S.k n) => ((p.1 : Q4)).1)
    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)) ((SequenceAverages.a0 S : ℝ) : ℂ)
    (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (RetainedSmallField.fineSet S X) (sp S.L S.k j)
    (1 / 88)
  refine ⟨_, hO, ⟨fun μ y hy => (hB1 μ y hy.1 hy.2).trans_lt hα2,
    fun μ κ y hy => (hB2 μ κ y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2).trans_lt hα2⟩, hgood₀, ?_⟩
  intro t ht w A hwO hGood s hs
  set Cc := hatCells S n mw hmw' hC hmn X with hCc
  set σL := liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y₀ \ Cc) with hσL
  have hrs := restrLift_liftExt σL s
  have hs' := norm_liftExt_lt σL (Real.exp_pos κ₁) hs
  -- the rows of the quadruple: small, in the layer `n`
  have hgA : ‖(g : ℂ) • A‖ ≤ r₁ := hGood.2.le
  have hK0 : 0 ≤ 1 + 2 * Lr (hS S) ^ 3 * Cb := by have := (Lr_pos (hS S)).le; positivity
  have hA1r : (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM :=
    (mul_le_mul_of_nonneg_left hgA hK0).trans hr₁a
  have hZ := (HR S hSh hn mw hmw' hC hD hlev hR2 hRMr hML hR8 _ h𝔔
    (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Q4) hGood.1 cset bset hcO hG g).1 A hA1r
  have hrowF := WalkFamilies.rowF_mono hG (hS S) hrM hCb (norm_nonneg _) hgA
  have hZr := hZ.trans hrowF
  have h𝔟s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) (finT σL))
      (fun _ => 1) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc) (finT σL))
        (rowsQ S n mw hmw' hC hG cset bset rM g
          (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Q4)) A)) ≤ c₁₂ :=
    (mul_le_mul_of_nonneg_left hZr (Real.exp_pos _).le).trans hr₁s
  have hBb0 : 0 ≤ WalkFamilies.rowF hG (hS S) rM Cb r₁ := by
    have := WalkFamilies.rowF_mono hG (hS S) hrM hCb le_rfl hr₁0
    refine le_trans (le_of_eq ?_) this
    simp [WalkFamilies.rowF]
  have hA := KDirect_fieldQ_family_analyticAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc cset bset rM g
    (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Q4) A (hPF Cc) w.2.1 w.2.2 σL hGood.1 h𝔟s hC₁₉
    hLT h27T hθ hr (fun c h => rowsQ_support S n mw hmw' hC hn hRMS hRMT hG cset bset hcO hbO rM g _ _ c h) hBb0
    (fun c => (layerNorm_ge _ _ c).trans hZr) hc1 hL9 hβ0 hN4j hj hηB hβ1 hDT hDC Q hSL hSame hϱ hMQ hjk hα₀.le hα₁.le
    hα₀a hα₁a (T' j) hXl ⟨(OD.Zs_sub j hzZ).1, hzX⟩ (by linarith only [hη] : (0 : ℝ) < 6 * η) hcζ.le hηc ii hζ
    (fun e : Ep × Form1 N (nn (hS S) S.mT S.k n) => RetainedSmallField.restrictPairTo S Z X (qf e.1))
    (hVp.preimage continuous_fst) hqf (Urep := RetainedSmallField.restrictRealTo S Z X Ux)
    (fun e he => ⟨_, hrepX e.1 he⟩) (by norm_num : (0 : ℝ) ≤ 1 / 88) le_rfl
    (fun μ y hy hy' => (hwO.1 μ y ⟨hy, hy'⟩).le) (fun μ κ y h1 h2 h3 h4 => (hwO.2 μ κ y ⟨h1, h2, h3, h4⟩).le)
    hN2j hβd0 hββ hUG hUU (by linarith only [hη] : 2 * η < 6 * η) (liftExt σL s) hs'
    (show (t, A) ∈ (Prod.fst ⁻¹' Vp : Set (Ep × Form1 N (nn (hS S) S.mT S.k n))) from ht)
  have hfld : (fldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g) Cc (Y₀ \ Cc)
      (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Q4)) A s =
      fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc σL cset bset rM g
        (Quad.move (supportedConfigValue S (RetainedSmallField.fineSet S Z) Ux) (w : Q4)) A (liftExt σL s) := by
    unfold fldQ fieldQ
    rw [hrs]
    rfl
  rw [← hfld] at hA
  refine hA.congr (Filter.Eventually.of_forall fun q' => ?_)
  show _ = RetainedSmallField.KDirect (n := n) hG (E j) z ii _ _
  rw [hET j]

end RetainedUnit
end CoreLean
