module

public import CoreLean.LAIIFC28
public import CoreLean.LALayerCrit

@[expose] public section

/-! BALABAN_CORE.tex, `prop:localised-action`(vi), "the holomorphy … as in (ii)": the constituents of the first two kinds of
the potential of a layer pair, at the step. Along a holomorphic family of pairs `r(t)` on `Y` with the data `(U, A'(t), K(t),
ψ(t), p(t))` of one gauge field on `Y^♯`, the function of an old term `τ` with `Ĉ_τ ⊂ Y₀ ⊂ Y` is holomorphic in the parameter
and in the field at every field of the walk construction. For a term `(j, X, z)` treated directly the restriction to `X` has
the representative `(U|_X, A'(t)|_X)` of `𝔘^c_j(X; ½β₀, ½β₁)` (`layer_terms`), and its second entry is given by the forms at
the interior bonds of `X` only; the term does not read the others (`KDirect_fieldQ_family_analyticAt` with
`DirectTermsCut`).
* `layer_h1`. -/

set_option linter.unusedVariables false

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField Filter Topology

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀
set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw' hC
set_option hygiene false in
local notation "Yc" => centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)
set_option hygiene false in
set_option quotPrecheck false in
local notation "Q4" => Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
  Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))
set_option hygiene false in
local notation "wH" => trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt O.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb

set_option hygiene false in
local notation "Ux" => restrictSupport 𝒢.S (fineSet 𝒢.S Yc) U
set_option hygiene false in
local notation "Uc" => supportedConfigValue 𝒢.S (fineSet 𝒢.S Yc) (restrictSupport 𝒢.S (fineSet 𝒢.S Yc) U)

/-- `pairConfig_family_analyticAt` from the components of the form (so that no finiteness instance of the bond set enters). -/
theorem pairConfig_family_analyticAt_comp (S : SeqDom) {Z : Set (Tor (ellT S.L S.mT))} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (qf : E → PairOn (N := N) S Z) (U : SupportedConfig S (fineSet S Z) N) (A'f : E → XBonds S Z → Mat)
    {t₀ : E} (hrep : ∀ᶠ t in 𝓝 t₀, ∀ b, (qf t).1 b = expU ((Complex.I * aC S) • A'f t b) * U b)
    (hA : ∀ b, AnalyticAt ℂ (fun t => A'f t b) t₀) :
    ∀ μ x, AnalyticAt ℂ (fun t => ((pairConfig S (qf t) μ x : GLN) : Mat)) t₀ :=
  (CoreLean.RetainedUnit.pairConfig_family_analyticAt S qf U A'f hrep (AnalyticAt.pi hA)).1

/-- **The constituents of the first two kinds of a layer pair are holomorphic along a family of pairs with one gauge
field.** -/
theorem layer_h1 {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ cs' a₆ c₁₅ cq Cb : ℝ, 0 < cs' ∧ 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < cq ∧ 0 ≤ Cb ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
      {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢.S m k.1)}
      {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ cs c : ℝ}
      (H : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
      (W : LayerNums hG hGc hconn R₀ hR₀ P₀ hP₀ 𝒢.S 𝒢.Q mw F.RW cs mm γ cΓ αp₀ αp₁ c),
      cs ≤ cs' → cQ ≤ cq → 0 < am → am ≤ a₆ → am < 1 / 44 → mm ≤ 1 → F.ccube ≤ 1 / 256 →
    ∀ {ρ : RefNumbers} {E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) (η : ℝ), 0 < η → 6 * η ≤ c₁₅ * mm / 3 →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (Y : Set 𝒢.Tr) (hY : IsLocDomain 𝒢.S n Y)
      -- the family of pairs with one gauge field and its data
      {Ep : Type} [NormedAddCommGroup Ep] [NormedSpace ℂ Ep] [FiniteDimensional ℂ Ep]
      (rf : Ep → PairOn (N := N) 𝒢.S Y) {Vp : Set Ep} (hVp : IsOpen Vp) (hrl : ∀ t ∈ Vp, ∀ b, (rf t).2 b ∈ G.lieC)
      (cf : ∀ t ∈ Vp, LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y) (restrictPairTo 𝒢.S Y Yc (rf t)))
      (U : Config N (SequenceAverages.N0 𝒢.S)) (A'f : Ep → XBonds 𝒢.S Yc → Mat)
      (Kf : Ep → Form2 N (SequenceAverages.N0 𝒢.S)) (ψf : Ep → Form0 N (SequenceAverages.N0 𝒢.S))
      (pf : Ep → Form1 N (SequenceAverages.N0 𝒢.S))
      (hcU : ∀ t (ht : t ∈ Vp), (cf t ht).U = U)
      (hcA : ∀ t (ht : t ∈ Vp), ∀ b : XBonds 𝒢.S Yc, (cf t ht).A' b.val.1 b.val.2 = A'f t b)
      (hcK : ∀ t (ht : t ∈ Vp), (cf t ht).K = Kf t) (hcψ : ∀ t (ht : t ∈ Vp), (cf t ht).ψ = ψf t)
      (hcp : ∀ t (ht : t ∈ Vp), (cf t ht).p = pf t)
      (hargs : ∀ t ∈ Vp, PairArgs 𝒢.OD 𝒞.T Yc (restrictPairTo 𝒢.S Y Yc (rf t)) Ux)
      (hmem : ∀ t ∈ Vp, ((formValue 𝒢.S Yc (A'f t), Kf t, ψf t,
        (repQuad 𝒢.S n mw hmw' hC (restrictPairTo 𝒢.S Y Yc (rf t)) Ux (Kf t) (ψf t) (pf t)).p) : Q4) ∈
          lieCQuadSub (S := TT) G hG)
      {t₀ : Ep} (ht₀ : t₀ ∈ Vp)
      (hAn : ∀ t ∈ Vp, AnalyticAt ℂ A'f t ∧ AnalyticAt ℂ Kf t ∧ AnalyticAt ℂ ψf t ∧ AnalyticAt ℂ pf t)
      (hadm₀ : WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
        ((TT).ef ⁻¹' Yc) (repQuad 𝒢.S n mw hmw' hC (restrictPairTo 𝒢.S Y Yc (rf t₀)) Ux (Kf t₀) (ψf t₀) (pf t₀)))
      -- the function `A` and the rows
      (A₀ : 𝒢.Fld) {r₁ : ℝ} (hr0 : 0 ≤ r₁) (hra : (1 + 2 * Lr (hS 𝒢.S) ^ 3 * Cb) * r₁ ≤ a7 (hS 𝒢.S) rM)
      (hrs : Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) * WalkFamilies.rowF hG (hS 𝒢.S) rM Cb r₁ ≤ c₁₂)
      (hηB' : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) * Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) *
        WalkFamilies.rowF hG (hS 𝒢.S) rM Cb r₁ ≤ η)
      (hA₀r : ‖((𝒞.g : ℝ) : ℂ) • A₀‖ < r₁),
    ∀ i (σ : Finset (Tor (ellT (TT).L (TT).mT))),
      i ∈ consK12 𝒢.OD (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset →
      ∀ Y₀ : Finset (Tor (ellT (TT).L (TT).mT)), Y₀ ⊆ cellsOf 𝒢.S n hmn Y → consCc 𝒢.S n mw hmw' hC hmn i ⊆ Y₀ →
        σ = Y₀ \ consCc 𝒢.S n mw hmw' hC hmn i →
      ∃ OO : Set (lieCQuadSub (S := TT) G hG × 𝒢.Fld), IsOpen OO ∧ (⟨_, hmem t₀ ht₀⟩, A₀) ∈ OO ∧
        (GoodQ 𝒢.S n mw hmw' hC O.hD (RW := F.RW) hmn G F.ccube F.cE F.RX γ F.β 𝒞.g r₁) (consCc 𝒢.S n mw hmw' hC hmn i) σ
          (repQuad 𝒢.S n mw hmw' hC (restrictPairTo 𝒢.S Y Yc (rf t₀)) Ux (Kf t₀) (ψf t₀) (pf t₀)) A₀ ∧
        ∀ t ∈ Vp, ∀ (w : lieCQuadSub (S := TT) G hG) (A : 𝒢.Fld), (w, A) ∈ OO →
          (GoodQ 𝒢.S n mw hmw' hC O.hD (RW := F.RW) hmn G F.ccube F.cE F.RX γ F.β 𝒞.g r₁) (consCc 𝒢.S n mw hmw' hC hmn i) σ
            (Quad.move Uc (w : Q4)) A →
          ∀ s ∈ (DiscQ 𝒢.S n mw hmw' hC hmn (2 ^ (10 : ℕ) * κ + 1 / 2)) (consCc 𝒢.S n mw hmw' hC hmn i) σ,
            AnalyticAt ℂ (fun q' : (Ep × 𝒢.Fld) × Form1 N (SequenceAverages.N0 (TT)) =>
              (consKfP hG 𝒢.Q 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ
                (fun X => restrictPairTo 𝒢.S Yc X (restrictPairTo 𝒢.S Y Yc (rf q'.1.1)))
                (pairConfig 𝒢.S (restrictPairTo 𝒢.S Y Yc (rf q'.1.1))) (fun _ _ => 0) (fun _ _ _ => 1)) i q'.2)
              ((t, A), (fldQ 𝒢.S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM 𝒞.g)
                (consCc 𝒢.S n mw hmw' hC hmn i) σ (Quad.move Uc (w : Q4)) A s) := by
  refine Classical.byContradiction fun hcon => ?_
  obtain ⟨a₆', c₁₅', ha₆', hc₁₅', hDT', -⟩ := cor_direct_terms G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆c, c₁₅c, ha₆c, hc₁₅c, hDC'⟩ := directTermsCut G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆, ha₆, hle1, hle2⟩ : ∃ a₆, 0 < a₆ ∧ a₆ ≤ a₆' ∧ a₆ ≤ a₆c :=
    ⟨min a₆' a₆c, lt_min ha₆' ha₆c, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨c₁₅, hc₁₅, hle3, hle4⟩ : ∃ c₁₅, 0 < c₁₅ ∧ c₁₅ ≤ c₁₅' ∧ c₁₅ ≤ c₁₅c :=
    ⟨min c₁₅' c₁₅c, lt_min hc₁₅' hc₁₅c, min_le_left _ _, min_le_right _ _⟩
  have hDT := hDT'.mono hle1 hle3 hc₁₅
  have hDC := hDC'.mono hle2 hle4
  obtain ⟨cζ, hcζ, hTG⟩ := term_geometry_v
  obtain ⟨cq, Cb, hcq, hCb, HR⟩ := WalkFamilies.rows_quad_data G hGc hN (hS R₀) h28 rM hrM
  obtain ⟨cs', hcs', HLT⟩ := layer_terms G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM hSize hBox
  refine hcon ⟨cs', a₆, c₁₅, cq, Cb, hcs', ha₆, hc₁₅, hcq, hCb, ?_⟩
  clear hcon
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 F mw hmw' hC hj γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ ΩD hWD O gp CS δ₀ cQ crl cΓ c₁₁
    cdp am α₀ α₁ cs c H W hcs hcQ ham0 ham ham44 hmm1 hF256 ρ E₀ 𝒞 hE₀ η hη hη6 hmc hRS hmn Y hY Ep _ _ _ rf Vp hVp hrl cf U
    A'f Kf ψf pf hcU hcA hcK hcψ hcp hargs hmem t₀ ht₀ hAn hadm₀ A₀ r₁ hr0 hra hrs hηB' hA₀r i σ hi Y₀ hY₀Y hCi hσ
  subst hσ
  refine Classical.byContradiction fun hcon => ?_
  have hsz := H.sizes
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hL28 : 28 ≤ 𝒢.S.L := hSL ▸ hR₀
  have hΩ2 : 𝒢.S.Ω (n + 2) = ∅ := 𝒢.step.empty (n + 2) (by omega)
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  have hcO := fun c hc => (O.σ_c c).1 hc
  have hbO := fun b hb => (O.σ_b b).1 hb
  have hmm : 0 < mm := H.min_eq ▸ lt_min H.α₀_pos H.α₁_pos
  have hmin : min (min α₀ am) (min α₁ am) = mm := by
    rw [min_min_min_comm, min_self, H.min_eq, min_eq_left H.mm_le]
  -- the pairs of the family and their representatives on `Y^♯`
  have hrep : ∀ t ∈ Vp, ∀ b, (restrictPairTo 𝒢.S Y Yc (rf t)).1 b = expU ((Complex.I * aC 𝒢.S) • A'f t b) * (Ux) b :=
    fun t ht b => by
      have h := (cf t ht).hq1 b
      rw [hcU t ht, hcA t ht b] at h
      exact h
  -- the admissibility at `t₀` on `Y(σ) ⊂ Y₀ ⊂ Y`
  have hY₀c : centreYc 𝒢.S n mw hmw' hC Y₀ ⊆ Yc := fun x hx => by
    obtain ⟨c, hc', hxc⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨c, hY₀Y hc', hxc⟩
  have hYs := (GridMaps.ySigma_sub_cells (T := TT) 𝒢.S.mM n hCi ((GridMaps.finT_liftF_sub (T := TT)
    (σ₀ := centreSigma0 𝒢.S n mw hmw' hC hmn (consCc 𝒢.S n mw hmw' hC hmn i))
    (σ := Y₀ \ consCc 𝒢.S n mw hmw' hC hmn i)).trans Finset.sdiff_subset)).trans (Set.preimage_mono hY₀c)
  have hgood₀ : (GoodQ 𝒢.S n mw hmw' hC O.hD (RW := F.RW) hmn G F.ccube F.cE F.RX γ F.β 𝒞.g r₁)
      (consCc 𝒢.S n mw hmw' hC hmn i) (Y₀ \ consCc 𝒢.S n mw hmw' hC hmn i)
      (repQuad 𝒢.S n mw hmw' hC (restrictPairTo 𝒢.S Y Yc (rf t₀)) Ux (Kf t₀) (ψf t₀) (pf t₀)) A₀ :=
    ⟨GridMaps.admissible_mono hadm₀ hYs, hA₀r⟩
  -- the constituent
  obtain ⟨⟨τ, ii⟩, hmemτ, e⟩ := Finset.mem_map.1 hi
  subst e
  have hτ' : τ.Mem 𝒢.OD := (Set.Finite.mem_toFinset _).1 (Finset.mem_filter.1 (Finset.mem_product.1 hmemτ).1).1
  cases τ with
  | pair j z =>
    -- the second kind: `𝖪_𝔠 = KAction(e^{ia₀A'(t)}U; 𝓗)`
    refine hcon ⟨univ, isOpen_univ, mem_univ _, hgood₀, fun t ht w A _ _ s _ => ?_⟩
    clear hcon
    have hfin : ∀ X₀ : Form1 N (SequenceAverages.N0 (TT)), AnalyticAt ℂ
        (fun q' : (Ep × 𝒢.Fld) × Form1 N (SequenceAverages.N0 (TT)) => KAction (𝒞.cutβ j) (𝒢.OD.φ j) j z ii
          (pairConfig 𝒢.S (restrictPairTo 𝒢.S Y Yc (rf q'.1.1))) q'.2) ((t, A), X₀) := fun X₀ => by
      have hKA := KAction_expMul_analyticAt (𝒞.cutβ j) (𝒢.OD.φ j) j z ii Uc (formValue 𝒢.S Yc (A'f t), X₀)
      have hin : AnalyticAt ℂ (fun q' : (Ep × 𝒢.Fld) × Form1 N (SequenceAverages.N0 (TT)) =>
          (formValue 𝒢.S Yc (A'f q'.1.1), q'.2)) ((t, A), X₀) :=
        ((((PairTerms.formValueL 𝒢.S Yc).analyticAt _).comp ((hAn t ht).1.comp (analyticAt_fst.comp analyticAt_fst)))).prod
          analyticAt_snd
      have hnb : ∀ᶠ q' in 𝓝 (((t, A), X₀) : (Ep × 𝒢.Fld) × Form1 N (SequenceAverages.N0 (TT))), q'.1.1 ∈ Vp :=
        (continuous_fst.comp continuous_fst).continuousAt.preimage_mem_nhds (hVp.mem_nhds ht)
      refine (hKA.comp_of_eq hin rfl).congr ?_
      filter_upwards [hnb] with q' hq'
      show KAction (𝒞.cutβ j) (𝒢.OD.φ j) j z ii (CoreLean.expMul ((SequenceAverages.a0 𝒢.S : ℝ) : ℂ)
          (formValue 𝒢.S Yc (A'f q'.1.1)) Uc) q'.2 = _
      rw [pairConfig_eq_expMul 𝒢.S (restrictPairTo 𝒢.S Y Yc (rf q'.1.1)) Ux (A'f q'.1.1) (hrep _ hq')]
    exact hfin _
  | triple j X z =>
  obtain ⟨hj1, hjn, hzZ, hXl, hzX, hXΛ⟩ := id hτ'
  have hsubX : hatCells 𝒢.S n mw hmw' hC hmn X ⊆ cellsOf 𝒢.S n hmn Y := fun x hx => hY₀Y (hCi hx)
  have hn1 : n + 1 ≤ 𝒢.S.k := hj
  have hjk : j ≤ 𝒢.S.k := by omega
  -- the representatives of the restrictions, with the real part `U|_X`
  have hmA : mm ≤ min α₀ am := hmin ▸ min_le_left _ _
  have hmB : mm ≤ min α₁ am := hmin ▸ min_le_right _ _
  have hTm : ∀ t (ht : t ∈ Vp), X ⊆ Yc ∧ PairSpaceRep 𝒢.Q j X (min α₀ am / 2) (min α₁ am / 2) (min α₀ am / 2)
      (restrictPairTo 𝒢.S Yc X (restrictPairTo 𝒢.S Y Yc (rf t))) (restrictRealTo 𝒢.S Yc X Ux)
      (restrictFormTo 𝒢.S Yc X (A'f t)) := fun t ht => by
    obtain ⟨-, -, -, -, h1, -⟩ := HLT H W hcs hmm hmm1 hF256 hmc hRS hmn hY (rf t) (hrl t ht) (cf t ht) _ _ hmA hmB
    have h := h1 j X z hτ' hsubX
    rw [hcU t ht, show (fun b : XBonds 𝒢.S Yc => (cf t ht).A' b.val.1 b.val.2) = A'f t from funext (hcA t ht)] at h
    exact h
  have hXY : X ⊆ Yc := (hTm t₀ ht₀).1
  have hrepX := fun t ht => (hTm t ht).2
  have hargX := fun t ht => (hargs t ht).hat hmn j X z hτ' hsubX
  have hUU : ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet 𝒢.S X) μ →
      Uc μ x = supportedConfigValue 𝒢.S (fineSet 𝒢.S X) (restrictRealTo 𝒢.S Yc X Ux) μ x := fun μ x hx =>
    (support_config_value_on 𝒢.S (fineSet 𝒢.S X) Uc μ x hx).symm
  have hUG' : ∀ μ x, U μ x ∈ G.carrier := hcU t₀ ht₀ ▸ (cf t₀ ht₀).hU
  have hUG : ∀ μ x, (Uc) μ x ∈ G.carrier := fun μ x => by
    unfold supportedConfigValue
    split_ifs with hb
    · exact hUG' _ _
    · exact G.carrier.one_mem
  -- the second entries at the interior bonds, and the coordinates of the restrictions cut off
  have hXW : fineSet 𝒢.S X ⊆ fineSet 𝒢.S (Yc ∩ latSupport 𝒢.S 𝒢.Wp) := fun y hy => ⟨hXY hy, ef_mem_latSupport.2
    (𝒢.nearP y _ (𝒢.S.Ω_anti hj1 ((𝒢.OD.Λ_sub j hj1 hjn).2 (hXΛ hy))) (by rw [dist_self]; exact (gridSide_pos 𝒢.S 𝒢.S.mM 1).le))⟩
  have hJ : ∀ t ∈ Vp, ∀ μ x, IsInteriorBond 𝒢.S (fineSet 𝒢.S (Yc ∩ latSupport 𝒢.S 𝒢.Wp)) μ x →
      formValue 𝒢.S Yc (restrictPairTo 𝒢.S Y Yc (rf t)).2 μ x =
        Ds2 (aC 𝒢.S) U (Kf t) μ x + D0 (aC 𝒢.S) U (ψf t) μ x + pf t μ x := fun t ht μ x hb => by
    have h1 := (cf t ht).hJ μ x hb
    rw [hcU t ht, hcK t ht, hcψ t ht, hcp t ht] at h1
    exact (dite_eq_left (⟨hb.1.1.1, hb.1.2.1⟩ : _ ∧ _)).trans
      (((cf t ht).hq2 ⟨(μ, x), ⟨hb.1.1.1, hb.1.2.1⟩⟩).trans h1)
  have hqf : ∀ e ∈ (Prod.fst ⁻¹' Vp : Set (Ep × 𝒢.Fld)), DifferentiableAt ℂ
      (fun e' : Ep × 𝒢.Fld => pairCoords 𝒢.S (cutSecond 𝒢.S X (restrictPairTo 𝒢.S Yc X (restrictPairTo 𝒢.S Y Yc (rf e'.1))))) e :=
    fun e he => by
    obtain ⟨hA1', hK1', hψ1', hp1'⟩ := hAn e.1 he
    have hV1 := pairConfig_family_analyticAt_comp 𝒢.S (fun t => restrictPairTo 𝒢.S Y Yc (rf t)) Ux A'f
      (Filter.eventually_of_mem (hVp.mem_nhds he) hrep) (analyticAt_pi_iff.1 hA1')
    refine cutSecond_coords_differentiableAt 𝒢.S (fun e' : Ep × 𝒢.Fld => restrictPairTo 𝒢.S Yc X (restrictPairTo 𝒢.S Y Yc (rf e'.1)))
      (fun b => ((hV1 b.val.1 b.val.2).comp analyticAt_fst).differentiableAt (x := e)) fun b hb => ?_
    have hb' := CoreLean.RetainedSmallField.interior_mono 𝒢.S hXW hb
    have hK' : ∀ μ ν x, AnalyticAt ℂ (fun t => Kf t μ ν x) e.1 := fun μ ν x =>
      (analyticAt_pi_iff.1 ((analyticAt_pi_iff.1 ((analyticAt_pi_iff.1 hK1') μ)) ν)) x
    have hψ' : ∀ x, AnalyticAt ℂ (fun t => ψf t x) e.1 := fun x => (analyticAt_pi_iff.1 hψ1') x
    have hp' : ∀ μ x, AnalyticAt ℂ (fun t => pf t μ x) e.1 := fun μ x =>
      (analyticAt_pi_iff.1 ((analyticAt_pi_iff.1 hp1') μ)) x
    have hU0 : ∀ μ x, AnalyticAt ℂ (fun _ : Ep => ((U μ x : GLN) : Mat)) e.1 := fun _ _ => analyticAt_const
    have hU0i : ∀ μ x, AnalyticAt ℂ (fun _ : Ep => (((U μ x)⁻¹ : GLN) : Mat)) e.1 := fun _ _ => analyticAt_const
    have h2 : AnalyticAt ℂ (fun t => (restrictPairTo 𝒢.S Yc X (restrictPairTo 𝒢.S Y Yc (rf t))).2 b) e.1 := by
      refine (((Ds2_family_analyticAt (aC 𝒢.S) (fun _ => U) hU0 hU0i Kf hK' b.val.1 b.val.2).add
        (D0_family_analyticAt (aC 𝒢.S) (fun _ => U) hU0 hU0i ψf hψ' b.val.1 b.val.2)).add (hp' b.val.1 b.val.2)).congr
        (Filter.eventually_of_mem (hVp.mem_nhds he) fun t ht => ?_)
      show _ = formValue 𝒢.S Yc (restrictPairTo 𝒢.S Y Yc (rf t)).2 b.val.1 b.val.2
      rw [hJ t ht _ _ hb']
      rfl
    exact (h2.comp analyticAt_fst).differentiableAt (x := e)
  -- the domains of the term
  have hjX : ∀ x ∈ fineSet (TT) X, j ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x := fun x hx => by
    have h1 := le_sc_walk 𝒢.S n mw hmw' hC hjn (x := x) ((𝒢.OD.Λ_sub j hj1 hjn).2 (hXΛ hx))
    exact ⟨h1, le_trans hj1 h1⟩
  have hN4s : 4 * (𝒢.S.L ^ j + 2) < SequenceAverages.N0 𝒢.S := by
    have h1 := hsz.N4
    have h2 := Nat.pow_le_pow_right 𝒢.S.Lpos hjn
    omega
  have hN4j : 4 * ((TT).L ^ j + 2) < SequenceAverages.N0 (TT) := hN4s
  have hN2j : 2 * (𝒢.S.L ^ j + 2) < SequenceAverages.N0 𝒢.S := by omega
  have hζ : ZetaBounds 𝒢.S X j cζ (zetaSite ii) := by
    by_cases hii : ∃ x, 𝒢.S.ef x ∈ 𝒢.OD.Λ j ∧ seqZeta 𝒢.S n ii (𝒢.S.ef x) ≠ 0
    · exact (hTG 𝒢.S n hn1 hRS hΩ2 hsz.L2M 𝒢.OD (.triple j X z) hτ' ii hii).2 X
    · push Not at hii
      exact ZetaBounds.of_vanish hcζ.le fun x hx => hii x (hXΛ hx)
  -- the bounds of the form at `q₁(t₀)`: `β₁/2 < 1/88`
  have hAX₀ : ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet 𝒢.S X) μ →
      formValue 𝒢.S Yc (A'f t₀) μ x = formValue 𝒢.S X (restrictFormTo 𝒢.S Yc X (A'f t₀)) μ x := fun μ x hx =>
    (formValue_on 𝒢.S (restrictFormTo 𝒢.S Yc X (A'f t₀)) (μ := μ) (x := x) hx).symm
  obtain ⟨hB1, hB2⟩ := pairRep_form_bounds 𝒢.S (hrepX t₀ ht₀) hUU hAX₀
  have hα2 : min α₁ am / 2 < 1 / 88 := by have := min_le_right α₁ am; linarith only [ham44, this]
  -- the open set of quadruples: the bounds at `1/88` on `X`
  have hO := isOpen_formBounds (fun p : lieCQuadSub (S := TT) G hG × 𝒢.Fld => ((p.1 : Q4)).1)
    (continuous_fst.comp (continuous_subtype_val.comp continuous_fst)) ((SequenceAverages.a0 𝒢.S : ℝ) : ℂ)
    Uc (fineSet 𝒢.S X) (sp 𝒢.S.L 𝒢.S.k j) (1 / 88)
  refine hcon ⟨_, hO, ⟨fun μ y hy => (hB1 μ y hy.1 hy.2).trans_lt hα2,
    fun μ κ y hy => (hB2 μ κ y hy.1 hy.2.1 hy.2.2.1 hy.2.2.2).trans_lt hα2⟩, hgood₀, ?_⟩
  clear hcon
  intro t ht w A hwO hGood s hs
  set Cc := hatCells 𝒢.S n mw hmw' hC hmn X with hCc
  set σL := liftF (centreSigma0 𝒢.S n mw hmw' hC hmn Cc) (Y₀ \ Cc) with hσL
  have hrs' := restrLift_liftExt σL s
  have hs' := norm_liftExt_lt σL (Real.exp_pos (2 ^ (10 : ℕ) * κ + 1 / 2)) hs
  -- the rows of the quadruple: small, in the layer `n`
  have hgA : ‖((𝒞.g : ℝ) : ℂ) • A‖ ≤ r₁ := hGood.2.le
  have hK0 : 0 ≤ 1 + 2 * Lr (hS 𝒢.S) ^ 3 * Cb := by have := (Lr_pos (hS 𝒢.S)).le; positivity
  have hA1r : (1 + 2 * Lr (hS 𝒢.S) ^ 3 * Cb) * ‖((𝒞.g : ℝ) : ℂ) • A‖ ≤ a7 (hS 𝒢.S) rM :=
    (mul_le_mul_of_nonneg_left hgA hK0).trans hra
  have hZ := (HR 𝒢.S hSh hj mw hmw' hC O.hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) _
    (fun q => qXT_zero_sub (H.ccube_le.trans hcQ) q) Uc (w : Q4) hGood.1 O.σ.cset O.σ.bset hcO hG 𝒞.g).1 A hA1r
  have hrowF := WalkFamilies.rowF_mono hG (hS 𝒢.S) hrM hCb (norm_nonneg _) hgA
  have hZr := hZ.trans hrowF
  have h𝔟s : Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) * retainedTripleSetLayerNorm (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n mw hmw' hC Cc) (finT σL))
      (fun _ => 1) (rowsOf (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n mw hmw' hC Cc) (finT σL))
        (rowsQ 𝒢.S n mw hmw' hC hG O.σ.cset O.σ.bset rM 𝒞.g (Quad.move Uc (w : Q4)) A)) ≤ c₁₂ :=
    (mul_le_mul_of_nonneg_left hZr (Real.exp_pos _).le).trans hrs
  have hBb0 : 0 ≤ WalkFamilies.rowF hG (hS 𝒢.S) rM Cb r₁ := by
    have := WalkFamilies.rowF_mono hG (hS 𝒢.S) hrM hCb le_rfl hr0
    refine le_trans (le_of_eq ?_) this
    simp [WalkFamilies.rowF]
  have hA := KDirect_fieldQ_family_analyticAt 𝒢.S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn Cc O.σ.cset O.σ.bset rM 𝒞.g
    Uc (w : Q4) A (O.pf _) w.2.1 w.2.2 σL hGood.1 h𝔟s H.C₁₉_nonneg
    (show 2 ≤ 𝒢.S.L by omega) hsz.R27T hθ hsz.r12
    (fun c h => rowsQ_support 𝒢.S n mw hmw' hC hj hsz.RM2 hsz.RMT hG O.σ.cset O.σ.bset hcO hbO rM 𝒞.g _ _ c h) hBb0
    (fun c => (layerNorm_ge _ _ c).trans hZr) hsz.c1nn (show 9 ≤ 𝒢.S.L by omega) F.β_pos.le hN4j hjX hηB' F.β_lt.le hDT hDC
    𝒢.Q hSL 𝒢.numbers.P_eq H.ϱ_le H.M_ge hjk (lt_min H.α₀_pos ham0).le (lt_min H.α₁_pos ham0).le
    ((min_le_right _ _).trans ham) ((min_le_right _ _).trans ham)
    ((𝒞.cutT hE₀ j).mono (min_le_left α₀ am) (min_le_left α₁ am)) hXl ⟨(𝒢.OD.Zs_sub j hzZ).1, hzX⟩
    (by linarith only [hη] : (0 : ℝ) < 6 * η) hcζ.le (by rw [hmin]; exact hη6) ii hζ
    (fun e : Ep × 𝒢.Fld => restrictPairTo 𝒢.S Yc X (restrictPairTo 𝒢.S Y Yc (rf e.1)))
    (hVp.preimage continuous_fst) hqf (Urep := restrictRealTo 𝒢.S Yc X Ux)
    (fun e he => ⟨_, hrepX e.1 he, hargX e.1 he⟩) (by norm_num : (0 : ℝ) ≤ 1 / 88) le_rfl
    (fun μ y hy hy' => (hwO.1 μ y ⟨hy, hy'⟩).le) (fun μ κ y h1 h2 h3 h4 => (hwO.2 μ κ y ⟨h1, h2, h3, h4⟩).le)
    hN2j (H.βF ▸ F.β_pos.le) H.βF hUG hUU (by linarith only [hη] : 2 * η < 6 * η) (liftExt σL s) hs'
    (show (t, A) ∈ (Prod.fst ⁻¹' Vp : Set (Ep × 𝒢.Fld)) from ht)
  exact (congrArg (fun z' => AnalyticAt ℂ (fun q' : (Ep × 𝒢.Fld) × Form1 N (SequenceAverages.N0 (TT)) =>
      (consKfP hG 𝒢.Q 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ
        (fun X => restrictPairTo 𝒢.S Yc X (restrictPairTo 𝒢.S Y Yc (rf q'.1.1)))
        (pairConfig 𝒢.S (restrictPairTo 𝒢.S Y Yc (rf q'.1.1))) (fun _ _ => 0) (fun _ _ _ => 1))
        (.inl (.triple j X z, ii)) q'.2)
    ((t, A), (fldQ 𝒢.S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM 𝒞.g) Cc (Y₀ \ Cc)
      (Quad.move Uc (w : Q4)) A z')) hrs').mp hA

end RetainedUnit
end CoreLean
