module

public import CoreLean.PairTerms7
public import CoreLean.LAVIh
public import CoreLean.LAFirstGauge
public import CoreLean.LAConsKfGauge
public import CoreLean.LAKGaugeReal

@[expose] public section

/-! # The functions of the constituents at the transformed pair and the transformed fields of the lifts

BALABAN_CORE.tex, proof of `prop:localised-action`(ii) and (vi), the invariance of the third term: "the third by the
covariance of `𝔟` and `𝓗°` and the invariance of the functions `𝖪_𝔠`". For a constituent `𝔠` of the first two kinds
with `Ĉ_𝔠 ⊂ Y`, a representative `(U, A')` of the space of `Z ⊃ Y` as in `consKfP_analyticAt_F12_rep`, and a gauge
transformation `u` with values in `G`, the function `𝖪_𝔠` at the transformed pair `q^u` and at `Ad_u𝓗` equals that at
`q` and `𝓗` for every field `𝓗 = 𝓗°(p)` of the lift `σ = (Y ∖ Ĉ)`, `‖p‖ < e^{κ₁}` (`consKfP_fieldQ_gauge`):
* the functions of the pairs which are not constituents vanish (`consKfP_eq_zero`);
* the first kind: the restriction of `q^u` to `X` is the transform of that of `q` (`restrictPairTo_gaugePair`), the field
  has the bounds `eq:direct-field` of a size `h > 2η` with respect to the real part of the representative
  (`KDirect_fieldQ_analyticAt`, `FieldBounds.congr_config`), and `KDirect_gauge` (`cor:direct-terms`(i)) applies, or `KDirect_gauge_real` at a real pair;
* the second kind: the configuration on the bonds of the cube of the term is transformed (a hypothesis), and
  `KAction_congr_U_in`, `KAction_gauge` (`consKfP_gauge`).
`cons_layer_gauge`: the term of a constituent of the first two kinds at a quadruple `Ψ` which agrees with `Φ^u` on the
sites of `Y`, the transformed pair, and `Ad_uA`, equals that at `Φ`, `q`, and `A` (`cons_gauge` with the property "a
field of the lift", the functions reading the field on `X ⊂ X̂^♯ ⊂ Y^♯` or on the cube of an action term in `Y^♯`,
`KDirectP_formP`, `KAction_formP_sites`, and the configuration on the bonds of that cube transformed,
`actCube_sub_centre`, `pairConfig_gaugePair`).
* `consKfP_fieldQ_gauge`, `cons_layer_gauge`. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

omit [NeZero N] in
/-- `q^1 = q`. -/
theorem gaugePair_one {S : SeqDom} {X : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S X) :
    RetainedSmallField.gaugePair S (fun _ => (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)) q = q := by
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · show 1 * RetainedSmallField.pairConfig S q b.val.1 b.val.2 * (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)⁻¹ = q.1 b
    rw [one_mul, _root_.inv_one, mul_one]
    exact dite_eq_left b.2
  · show Ad (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) (RetainedSmallField.formValue S X q.2 b.val.1 b.val.2) = q.2 b
    rw [Ad_one]
    exact dite_eq_left b.2

theorem restrictPairTo_fst_mem {S : SeqDom} {Z Y : Set (Tor (ellT S.L S.mT))} {q : RetainedSmallField.PairOn (N := N) S Z}
    (h : ∀ b, q.1 b ∈ G.carrier) (b) : (RetainedSmallField.restrictPairTo S Z Y q).1 b ∈ G.carrier := by
  show RetainedSmallField.pairConfig S q b.val.1 b.val.2 ∈ G.carrier
  unfold RetainedSmallField.pairConfig supportedConfigValue
  split_ifs with hb
  · exact h _
  · exact G.carrier.one_mem

omit [NeZero N] in
theorem restrictPairTo_snd_mem {S : SeqDom} {Z Y : Set (Tor (ellT S.L S.mT))} {q : RetainedSmallField.PairOn (N := N) S Z} {M : Set Mat}
    (h0 : (0 : Mat) ∈ M) (h : ∀ b, q.2 b ∈ M) (b) : (RetainedSmallField.restrictPairTo S Z Y q).2 b ∈ M := by
  show RetainedSmallField.formValue S Z q.2 b.val.1 b.val.2 ∈ M
  unfold RetainedSmallField.formValue
  split_ifs with hb
  · exact h _
  · exact h0

/-- **The functions of the constituents at the transformed pair and fields** (see the module documentation). -/
theorem consKfP_fieldQ_gauge (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₁₅ : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧
    ∀ (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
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
    (rM g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (A : Form1 N (nn (hS S) S.mT S.k n)) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ
      ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadmY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) (Quad.move U v))
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    -- the rows of the constraint field
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n) {η Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η)
    -- the sizes of the lattices
    (hN4n : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT)) (hN2n : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    -- the setting
    (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM' : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hn : n + 1 ≤ S.k) (hR27 : 27 ≤ S.R)
    (hΩ2 : S.Ω (n + 2) = ∅) (hML : S.L ^ 2 ≤ S.L ^ S.mM) (hβd : 0 ≤ Q.βd) (hββ : β = Q.βd)
    (OD : RetainedSmallField.OldTermData S n) (T : Finset (RetainedSmallField.OldTerm S))
    (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    (Uc : Config N (SequenceAverages.N0 S))
    (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      Form1 N (SequenceAverages.N0 S))
    (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a₆) (hα₁a : α₁ ≤ a₆) (hα₁88 : α₁ / 2 ≤ 1 / 88)
    (T' : ∀ j : ℕ, RetainedSmallField.OldFamily (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T' j).E)
    {h : ℝ} (hh : 0 < h) (hhα : h ≤ c₁₅ * min α₀ α₁ / 3) (hηh : 2 * η < h)
    -- the pair, the representatives of the spaces of the terms, and the quadruple
    {Zq : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S Zq)
    (Ux : SupportedConfig S (RetainedSmallField.fineSet S Zq) N) (A' : RetainedSmallField.XBonds S Zq → Mat)
    (hrepX : ∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD → hatCells S n mw hmw' hC hmn X ⊆ Y →
      X ⊆ Zq ∧ (T' j).dom.ArgRep X
        (RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.restrictRealTo S Zq X Ux)
        (RetainedSmallField.restrictFormTo S Zq X A'))
    (hUG : ∀ μ x, U μ x ∈ G.carrier)
    (hUZ : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S Zq) μ →
      U μ x = supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux μ x)
    (hAZ : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S Zq) μ →
      v.1 μ x = RetainedSmallField.formValue S Zq A' μ x),
    ∀ k, k ∈ RetainedSmallField.consK12 OD T → consCc S n mw hmw' hC hmn k ⊆ Y →
    ∀ (Cc : Finset (Tor (ellT (TT).L (TT).mT))), consCc S n mw hmw' hC hmn k = Cc →
      Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (S := TT)
        (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc)
          (finT (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc)))) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc)
          (finT (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc))))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂ →
      (∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC Cc)
          (finT (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc))))
          (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c‖ ≤ Bb) →
      ∀ p : centreSigma0 S n mw hmw' hC hmn Cc → ℂ, (∀ i, ‖p i‖ < Real.exp κ₁) →
      ∀ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.carrier) →
      -- the terms are invariant, or the transformation is trivial, or the pair is real
      ((∀ j, (T' j).IsInvariant) ∨ (∀ x, u x = 1) ∨ ∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD → hatCells S n mw hmw' hC hmn X ⊆ Y →
        RetainedSmallField.RealTransform Q j X α₀ α₁ (RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.restrictRealTo S Zq X Ux) u) →
      ∀ Uc' : Config N (SequenceAverages.N0 S), (∀ j z ii, k = Sum.inl (RetainedSmallField.OldTerm.pair j z, ii) →
        ∀ μ y, y ∈ DirectAction.cubeX S.L j z → y + unit _ μ ∈ DirectAction.cubeX S.L j z →
          Uc' μ y = (Uc.gauge u) μ y) →
      RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X
          (RetainedSmallField.gaugePair S u q)) Uc' hc Θc k (AdF1 u (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc
          (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc)) cset bset rM g (Quad.move U v) A p)) =
        RetainedSmallField.consKfP hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X q) Uc hc Θc k
          (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc
          (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc)) cset bset rM g (Quad.move U v) A p)       := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hDT, -⟩ := RetainedSmallField.cor_direct_terms G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨ar, cr, har, hcr, hKR⟩ := RetainedSmallField.KDirect_gauge_real G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cζ, hcζ, hTG⟩ := RetainedSmallField.term_geometry_v
  refine ⟨min a₆ ar, min c₁₅ cr, lt_min ha₆ har, lt_min hc₁₅ hcr, ?_⟩
  intro S n mw hmw' hC hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g U v A Y κ₁ β B δ θ ccube cE γ RX
    c₁₂ C₁₉ hPF hv hskew hadmY hC₁₉ hL h27 hθ hr hc1 hL9 hβ hβ1 hRM hRMT hcO hbO η Bb hBb0 hη hN4n hN2n Q hSL hSame hϱ hM' hn
    hR27 hΩ2 hML hβd hββ OD T hT E βo cZ Uc hc Θc α₀ α₁ E₀ κ hα₀ hα₁ hα₀m hα₁m hα₁88 T' hET h hh hhm hηh Zq q
    Ux A' hrepX hUG hUZ hAZ k hk12 hkY Cc hCc h𝔟k hBbk p hp u hu hinv Uc' hU
  subst hCc
  have hα₀a := hα₀m.trans (min_le_left _ _)
  have hα₁a := hα₁m.trans (min_le_left _ _)
  have hm0 : 0 ≤ min α₀ α₁ := (lt_min hα₀ hα₁).le
  have hhα : h ≤ c₁₅ * min α₀ α₁ / 3 := by
    have := mul_le_mul_of_nonneg_right (min_le_left c₁₅ cr) hm0; linarith only [this, hhm]
  have hhr : h ≤ cr * min α₀ α₁ / 3 := by
    have := mul_le_mul_of_nonneg_right (min_le_right c₁₅ cr) hm0; linarith only [this, hhm]
  have hle := AverageHolo.carrier_le_complexified G hGc hconn
  -- the functions of the pairs which are not constituents vanish
  by_cases hl : RetainedSmallField.ConsLive S n k
  swap
  · exact (RetainedSmallField.consKfP_eq_zero hG Q OD E βo cZ _ _ _ _ k hl _).trans
      (RetainedSmallField.consKfP_eq_zero hG Q OD E βo cZ _ _ _ _ k hl _).symm
  obtain ⟨⟨τ, i⟩, hmem, rfl⟩ := Finset.mem_map.1 hk12
  have hτT : τ ∈ T := (Finset.mem_filter.1 (Finset.mem_product.1 hmem).1).1
  have hlie := fieldQ_mem_lieC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn _ (liftF (centreSigma0 S n mw hmw' hC hmn
    (consCc S n mw hmw' hC hmn (Sum.inl (τ, i)))) (Y \ consCc S n mw hmw' hC hmn (Sum.inl (τ, i)))) cset bset rM g
    (Quad.move U v) A p
  -- the restriction of the transformed pair is the transform of the restriction
  have hX : ∀ j X z ii, (Sum.inl (τ, i) : RetainedSmallField.ConsIdx S n) =
      Sum.inl (RetainedSmallField.OldTerm.triple j X z, ii) →
      RetainedSmallField.restrictPairTo S Zq X (RetainedSmallField.gaugePair S u q) =
        RetainedSmallField.gaugePair S u (RetainedSmallField.restrictPairTo S Zq X q) := fun j X z ii h => by
    cases h
    obtain ⟨hXZ, -⟩ := hrepX j X z ((hT _).1 hτT) hkY
    exact RetainedSmallField.restrictPairTo_gaugePair hXZ q u
  have hXd : ∀ j X z ii, (Sum.inl (τ, i) : RetainedSmallField.ConsIdx S n) =
      Sum.inl (RetainedSmallField.OldTerm.triple j X z, ii) → ∀ H : Form1 N (SequenceAverages.N0 S),
      (∀ μ x, H μ x ∈ G.lieC) → H = (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn (Sum.inl (τ, i)))
          (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn (Sum.inl (τ, i))))
            (Y \ consCc S n mw hmw' hC hmn (Sum.inl (τ, i)))) cset bset rM g (Quad.move U v) A p) →
      RetainedSmallField.KDirect (n := n) hG (E j) z ii
          (RetainedSmallField.gaugePair S u (RetainedSmallField.restrictPairTo S Zq X q)) (AdF1 u H) =
        RetainedSmallField.KDirect (n := n) hG (E j) z ii (RetainedSmallField.restrictPairTo S Zq X q) H := by
    intro j X z ii h H hH hPH
    -- the first kind: `KDirect_gauge` at the field bounds of the lift (`KDirect_fieldQ_analyticAt`)
    cases h
    subst hPH
    have hτ' := (hT _).1 hτT
    obtain ⟨hj1, hjn, hzZ, hXl, hzX, hXΛ⟩ := (hT _).1 hτT
    have hsubX : hatCells S n mw hmw' hC hmn X ⊆ Y := hkY
    obtain ⟨hXZ, hq⟩ := hrepX j X z hτ' hsubX
    have hbX : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ →
        x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S Zq) μ := fun μ x hx => ⟨hXZ hx.1, hXZ hx.2⟩
    have hUU : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ →
        U μ x = supportedConfigValue S (RetainedSmallField.fineSet S X)
          (RetainedSmallField.restrictRealTo S Zq X Ux) μ x := fun μ x hx => by
      rw [hUZ μ x (hbX μ x hx)]
      exact (support_config_value_on S (RetainedSmallField.fineSet S X)
        (supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux) μ x hx).symm
    have hAX : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S X) μ →
        v.1 μ x = RetainedSmallField.formValue S X (RetainedSmallField.restrictFormTo S Zq X A') μ x :=
      fun μ x hx => by
        rw [hAZ μ x (hbX μ x hx)]
        exact (RetainedSmallField.formValue_on S (RetainedSmallField.restrictFormTo S Zq X A') (μ := μ) (x := x) hx).symm
    -- the scales of the walk sequence on `X ⊂ Λ_j ⊂ Ω_j`
    have hj : ∀ x ∈ RetainedSmallField.fineSet (TT) X,
        j ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x := fun x hx => by
      have h1 := le_sc_walk S n mw hmw' hC hjn (x := x) ((OD.Λ_sub j hj1 hjn).2 (hXΛ hx))
      exact ⟨h1, le_trans hj1 h1⟩
    have hN4 : 4 * ((TT).L ^ j + 2) < SequenceAverages.N0 (TT) := by
      have := Nat.pow_le_pow_right (TT).Lpos hjn; omega
    have hN2 : 2 * (S.L ^ j + 2) < SequenceAverages.N0 S := by
      have := Nat.pow_le_pow_right S.Lpos hjn; omega
    -- `ζ_□`
    have hζ : RetainedSmallField.ZetaBounds S X j cζ (RetainedSmallField.zetaSite i) := by
      by_cases hi : ∃ x, S.ef x ∈ OD.Λ j ∧ RetainedSmallField.seqZeta S n i (S.ef x) ≠ 0
      · exact (hTG S n hn hR27 hΩ2 hML OD (.triple j X z) hτ' i hi).2 X
      · push Not at hi
        exact RetainedSmallField.ZetaBounds.of_vanish hcζ.le fun x hx => hi x (hXΛ hx)
    -- the admissibility on `Y(σ) ⊂ Y`
    have hLY : finT (liftF (centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn X))
        (Y \ hatCells S n mw hmw' hC hmn X)) ⊆ Y :=
      (GridMaps.finT_liftF_sub (T := TT)
        (σ₀ := centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn X))
        (σ := Y \ hatCells S n mw hmw' hC hmn X)).trans Finset.sdiff_subset
    have hadm := GridMaps.admissible_mono hadmY (GridMaps.ySigma_sub_cells (T := TT) S.mM n hsubX hLY)
    have hA := KDirect_fieldQ_analyticAt S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
      (hatCells S n mw hmw' hC hmn X) cset bset rM g U v A (hPF _) hv hskew _ hadm h𝔟k hC₁₉ hL h27 hθ hr
      (fun c h => rowsQ_support S n mw hmw' hC hn hRM hRMT hG cset bset hcO hbO rM g _ _ c h)
      hBb0 hBbk hc1 hL9 hβ hN4 hj hη hβ1 hDT Q hSL hSame
      hϱ hM' (by omega) hα₀.le hα₁.le hα₀a hα₁a (T' j) hXl ⟨(OD.Zs_sub j hzZ).1, hzX⟩ hh hcζ.le hhα i hζ hq hα₁88
      hAX hN2 hβd hββ hUG hUU hηh p hp
    -- the bounds of the field with respect to the real part of the representative, of size `h > 2η`
    have hN4S : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S := hN4
    have hF := RetainedSmallField.FieldBounds.congr_config hN4S hUU hA.2.2
    have hF' : RetainedSmallField.FieldBounds S X j (supportedConfigValue S (RetainedSmallField.fineSet S X)
        (RetainedSmallField.restrictRealTo S Zq X Ux)) Q.βd h _ :=
      ⟨hF.sup.trans hηh.le, hF.grad.trans hηh.le, hF.holder.trans hηh.le⟩
    rw [hET j]
    rcases hinv with hinv | hu1 | hinv
    · exact RetainedSmallField.KDirect_gauge (n := n) hDT Q hSL hSame hϱ hM' (by omega) hα₀.le hα₁.le hα₀a hα₁a (T' j)
        hXl ⟨(OD.Zs_sub j hzZ).1, hzX⟩ hh hcζ.le hhα i hζ hq hH hF' (hinv j) u hu hN2
    · obtain rfl : u = fun _ => 1 := funext hu1
      exact congrArg₂ (RetainedSmallField.KDirect (n := n) hG (T' j).E z i) (gaugePair_one _)
        (funext fun μ => funext fun x => Ad_one _)
    · exact hKR S n Q hSL hSame hϱ hM' (by omega) hα₀.le hα₁.le (hα₀m.trans (min_le_right _ _)) (hα₁m.trans (min_le_right _ _)) (T' j)
        hXl ⟨(OD.Zs_sub j hzZ).1, hzX⟩ hh hcζ.le hhr i hζ hq hN2 hH hF' u hu (hinv j X z hτ' hsubX)
  exact RetainedSmallField.consKfP_gauge hG hle Q OD E βo cZ _ _ Uc Uc' hc Θc u hu (Sum.inl (τ, i))
    (fun m kk h => nomatch h) hX (fun H => H = (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn (Sum.inl (τ, i)))
      (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn (Sum.inl (τ, i))))
        (Y \ consCc S n mw hmw' hC hmn (Sum.inl (τ, i)))) cset bset rM g (Quad.move U v) A p)) hXd hU _ hlie rfl

/-- **The third term at a pair in the layers and at its transform** (see the module documentation). -/
theorem cons_layer_gauge (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (R₀ : SeqDom)
    (P₀ : RetainedSmallField.DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1)
    (rM : ℝ) (hrM : 0 < rM) :
    ∃ a₆ c₁₅ cr Cb : ℝ, 0 < a₆ ∧ 0 < c₁₅ ∧ 0 < cr ∧ 0 ≤ Cb ∧
    ∀ (S : SeqDom), hS S = h → ∀ (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)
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
    (g : ℝ) (U : Config N (SequenceAverages.N0 (TT)))
    (v : Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
      Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT)))
    (A : Form1 N (nn (hS S) S.mT S.k n)) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ
      ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (hv : LieCQuad G v) (hskew : ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x)
    (hadmY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) (Quad.move U v))
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β) (hβ1 : β ≤ 1)
    -- the rows of the constraint field
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hRMT : (TT).L ≤ (TT).R * (TT).L ^ (TT).mM)
    (hcO : ∀ c ∈ cset, c ∈ cO S n) (hbO : ∀ b ∈ bset, b ∈ bO S n) {η Bb : ℝ} (hBb0 : 0 ≤ Bb)
    (hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η)
    -- the sizes of the lattices
    (hN4n : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT)) (hN2n : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    -- the setting
    (Q : RetainedSmallField.PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
    (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM' : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hn : n + 1 ≤ S.k) (hR27 : 27 ≤ S.R)
    (hΩ2 : S.Ω (n + 2) = ∅) (hML : S.L ^ 2 ≤ S.L ^ S.mM) (hβd : 0 ≤ Q.βd) (hββ : β = Q.βd)
    (OD : RetainedSmallField.OldTermData S n) (T : Finset (RetainedSmallField.OldTerm S))
    (hT : ∀ τ, τ ∈ T ↔ τ.Mem OD) (E : ℕ → RetainedSmallField.TermFamily (N := N) S) (βo : ℕ → ℝ)
    (cZ : ∀ (τ : RetainedSmallField.OldTerm S) (hj : τ.scale ≤ S.k),
      RetainedSmallField.ZoneChart S Q (RetainedSmallField.box S n τ) τ.scale hj)
    {α₀ α₁ E₀ κ : ℝ} (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hα₀a : α₀ ≤ a₆) (hα₁a : α₁ ≤ a₆) (hα₁88 : α₁ / 2 ≤ 1 / 88)
    (T' : ∀ j : ℕ, RetainedSmallField.OldFamily (S := S) Q j α₀ α₁ E₀ κ) (hET : ∀ j, E j = (T' j).E)
    {h : ℝ} (hh : 0 < h) (hhα : h ≤ c₁₅ * min α₀ α₁ / 3) (hηh : 2 * η < h)
    -- the pair, the representatives of the spaces of the terms, and the quadruple
    {Zq : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S Zq)
    (Ux : SupportedConfig S (RetainedSmallField.fineSet S Zq) N) (A' : RetainedSmallField.XBonds S Zq → Mat)
    (hrepX : ∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD → hatCells S n mw hmw' hC hmn X ⊆ Y →
      X ⊆ Zq ∧ (T' j).dom.ArgRep X
        (RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.restrictRealTo S Zq X Ux)
        (RetainedSmallField.restrictFormTo S Zq X A'))
    (hUG : ∀ μ x, U μ x ∈ G.carrier)
    (hUZ : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S Zq) μ →
      U μ x = supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux μ x)
    (hAZ : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S Zq) μ →
      v.1 μ x = RetainedSmallField.formValue S Zq A' μ x),
    -- the setting of `rows_quad_gauge_C`
    n < S.k → (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (TT).R →
    2 * (S.L : ℝ) ≤ ((((TT).R * S.L ^ mw : ℕ) : ℝ)) → S.L ^ 3 ≤ S.L ^ mw → 8 ≤ S.R → 3 * S.L ≤ S.L ^ mw →
    (∀ q, (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) q 0 ⊆ QSmall G cr 9 q) → 0 < κ₁ → 0 ≤ c₁₂ → centreYc S n mw hmw' hC Y ⊆ Zq →
    -- the second quadruple, the transform of the first on the sites of `Y`
    ∀ (Ψ : Quad (TT) N) (u : Site (SequenceAverages.N0 (TT)) → (Matrix (Fin N) (Fin N) ℂ)ˣ), (∀ x, u x ∈ G.carrier) →
      ((∀ j, (T' j).IsInvariant) ∨ (∀ x, u x = 1) ∨ ∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD → hatCells S n mw hmw' hC hmn X ⊆ Y →
        RetainedSmallField.RealTransform Q j X α₀ α₁ (RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.restrictRealTo S Zq X Ux) u) →
      LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), Ψ.K, Ψ.ψ, Ψ.p) → (∀ μ ν x, Ψ.K μ ν x = -Ψ.K ν μ x) →
      Ψ.EqOn ((Quad.move U v).gauge u) ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y ∩ walkZone hD RW) →
      WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β) ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) Ψ →
    (∀ ν z, A ν z ∈ G.lieC) → (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM →
      Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖) ^ 2 ≤ a7 (hS S) rM →
    -- the rows on the sets of the constituents
    (∀ i ∈ RetainedSmallField.consK12 OD T, consCc S n mw hmw' hC hmn i ⊆ Y →
      16 * Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (S := (TT)) (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) (Y \ consCc S n mw hmw' hC hmn i)))) (fun _ => 1)
        (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) (Y \ consCc S n mw hmw' hC hmn i)))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)) ≤ c₁₂) →
    (∀ i ∈ RetainedSmallField.consK12 OD T, consCc S n mw hmw' hC hmn i ⊆ Y →
      ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) (Y \ consCc S n mw hmw' hC hmn i)))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A) c‖ ≤ Bb) →
    ∀ K₁₂ : Finset (RetainedSmallField.ConsIdx S n), K₁₂ ⊆ RetainedSmallField.consK12 OD T →
    ∀ i ∈ K₁₂, consCc S n mw hmw' hC hmn i ⊆ Y →
      consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM g Ψ
          (RetainedSmallField.consKfP (S := S) (n := n) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X (RetainedSmallField.gaugePair S u q))
          (RetainedSmallField.pairConfig S (RetainedSmallField.gaugePair S u q)) (fun _ _ => 0) (fun _ _ _ => 1) i) (Y \ consCc S n mw hmw' hC hmn i)
          (RelativeAverage.AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) =
        consTQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) cset bset rM g (Quad.move U v)
          (RetainedSmallField.consKfP (S := S) (n := n) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X q)
          (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1) i) (Y \ consCc S n mw hmw' hC hmn i) A := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, HF⟩ := consKfP_fieldQ_gauge hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cr, Cb, hcr, hCb, HC⟩ := cons_gauge G hGc hconn hN h h28 rM hrM
  refine ⟨a₆, c₁₅, cr, Cb, ha₆, hc₁₅, hcr, hCb, ?_⟩
  intro S hSh n mw hmw' hC hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset g U v A Y κ₁ β B δ θ ccube cE γ RX
    c₁₂ C₁₉ hPF hv hskew hadmY hC₁₉ hL h27 hθ hr hc1 hL9 hβ hβ1 hRM hRMT hcO hbO η Bb hBb0 hη hN4n hN2n Q hSL hSame hϱ hM' hn
    hR27 hΩ2 hML hβd hββ OD T hT E βo cZ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hα₁88 T' hET h' hh hhα hηh Zq q
    Ux A' hrepX hUG hUZ hAZ hk hlev hR2 hRMw hML3 hR8 h3L h𝔔 hκ hc₁₂ hYZ Ψ u hu hinv hvΨ hskΨ hEq hadmΨ hA hsA1 hsA2 hsm hBb
    K₁₂ hK i hi hCY
  have hi12 := hK hi
  -- the quadruple `Φ = (e^{ia₀v₁}U, v₂, v₃, v₄)`
  have hvΦ : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), (Quad.move U v).K, (Quad.move U v).ψ, (Quad.move U v).p) :=
    ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, hv.2.1, hv.2.2.1, hv.2.2.2⟩
  -- the set read by the function of the constituent lies in `Y^♯`
  have hCS : ∃ CS : Set (Tor (ellT (TT).L (TT).mT)), CS ⊆ centreYc S n mw hmw' hC Y ∧
      ∀ X : Form1 N (SequenceAverages.N0 (TT)), (RetainedSmallField.consKfP (S := S) (n := n) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X (RetainedSmallField.gaugePair S u q))
          (RetainedSmallField.pairConfig S (RetainedSmallField.gaugePair S u q)) (fun _ _ => 0) (fun _ _ _ => 1) i) (formP CS X) =
        (RetainedSmallField.consKfP (S := S) (n := n) hG Q OD E βo cZ (fun X => RetainedSmallField.restrictPairTo S Zq X (RetainedSmallField.gaugePair S u q))
          (RetainedSmallField.pairConfig S (RetainedSmallField.gaugePair S u q)) (fun _ _ => 0) (fun _ _ _ => 1) i) X := by
    obtain ⟨⟨τ, ii⟩, hmem, rfl⟩ := Finset.mem_map.1 hi12
    have hτT : τ ∈ T := (Finset.mem_filter.1 (Finset.mem_product.1 hmem).1).1
    cases τ with
    | triple j X z =>
      obtain ⟨-, hjn, -, hXl, -, -⟩ := (hT _).1 hτT
      have hXc : RetainedSmallField.IsCubeUnion (TT) (piSide (S := (TT)) S.mM j) X := by
        have h0 := hXl.isCubeUnion
        rw [GridMaps.gridSide_eq_piSide] at h0
        exact h0
      have hmono : centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn X) ⊆ centreYc S n mw hmw' hC Y :=
        fun x hx => by
          obtain ⟨c, hc', hxc⟩ := mem_iUnion₂.1 hx
          exact mem_iUnion₂.2 ⟨c, hCY hc', hxc⟩
      refine ⟨X, fun y hy => hmono (cubeUnion_sub_centre_hat_le S n mw hmw' hC hmn hjn hXc hy), fun H => ?_⟩
      exact RetainedSmallField.KDirectP_formP hG (E j) z ii _ (fun x hx => hx) H
    | pair j z =>
      have hcube := actCube_sub_centre S n mw hmw' hC hmn (Y := Y) (j := j) (z := z) hCY
      refine ⟨RetainedSmallField.actCube S j z, ?_, fun H => ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact hcube y hy
      · exact RetainedSmallField.KAction_formP_sites (βo j) (OD.φ j) j z ii _ (C := RetainedSmallField.actCube S j z)
          (fun y hy => Set.mem_image_of_mem _ hy) H
  obtain ⟨CS, hCSY, hK'⟩ := hCS
  -- the configuration of the transformed pair on the bonds of the cubes of the action terms
  have hU : ∀ j z ii, i = Sum.inl (RetainedSmallField.OldTerm.pair j z, ii) →
      ∀ μ y, y ∈ DirectAction.cubeX S.L j z → y + unit _ μ ∈ DirectAction.cubeX S.L j z →
        RetainedSmallField.pairConfig S (RetainedSmallField.gaugePair S u q) μ y =
          ((RetainedSmallField.pairConfig S q).gauge u) μ y := by
    intro j z ii hi' μ y hy hy'
    subst hi'
    have hcube := actCube_sub_centre S n mw hmw' hC hmn (Y := Y) (j := j) (z := z) hCY
    exact RetainedSmallField.pairConfig_gaugePair (S := S) q u (c := (μ, y)) ⟨hYZ (hcube y hy), hYZ (hcube _ hy')⟩
  refine HC S hSh hn mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn hlev hR2 hRMw hML3 hR8 h3L h𝔔 cset bset hcO g hκ hc₁₂
    (consCc S n mw hmw' hC hmn i) Y (Y \ consCc S n mw hmw' hC hmn i) hCY Finset.sdiff_subset (hPF _) (Quad.move U v) Ψ u hu hvΦ hskew hvΨ hskΨ
    (centreYc S n mw hmw' hC Y) subset_rfl hEq hadmY hadmΨ A hA hsA1 hsA2 (fun _ => hsm i hi12 hCY) hCSY _ _ hK'
    (fun H => ∃ p : centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i) → ℂ, (∀ c, ‖p c‖ < Real.exp κ₁) ∧ H = (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn (consCc S n mw hmw' hC hmn i) (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) (Y \ consCc S n mw hmw' hC hmn i))
        cset bset rM g (Quad.move U v) A p))
    (fun H hPH => ?_) (fun _ s hs => ⟨s, hs, rfl⟩)
  obtain ⟨p, hp, rfl⟩ := hPH
  exact HF S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g U v A Y hPF hv hskew hadmY hC₁₉ hL h27 hθ hr
    hc1 hL9 hβ hβ1 hRM hRMT hcO hbO hBb0 hη hN4n hN2n Q hSL hSame hϱ hM' hn hR27 hΩ2 hML hβd hββ OD T hT E βo cZ
    (RetainedSmallField.pairConfig S q) (fun _ _ => 0) (fun _ _ _ => 1) hα₀ hα₁ hα₀a hα₁a hα₁88 T' hET hh hhα hηh q Ux
    A' hrepX hUG hUZ hAZ i hi12 hCY _ rfl
    (by
      have h16 := hsm i hi12 hCY
      have h0 := mul_nonneg (Real.exp_pos (112 * κ₁)).le (retainedTripleSetLayerNorm_nonneg (S := (TT)) (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) (Y \ consCc S n mw hmw' hC hmn i)))) (fun _ => 1)
        (fun _ => zero_le_one) (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (consCc S n mw hmw' hC hmn i)) (finT (liftF (centreSigma0 S n mw hmw' hC hmn (consCc S n mw hmw' hC hmn i)) (Y \ consCc S n mw hmw' hC hmn i)))) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move U v) A)))
      rw [mul_assoc] at h16
      linarith only [h16, h0])
    (hBb i hi12 hCY) p hp u hu hinv _ hU

end RetainedUnit
end CoreLean
