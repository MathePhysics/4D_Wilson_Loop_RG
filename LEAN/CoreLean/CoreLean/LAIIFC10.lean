module

public import CoreLean.TermGeometry2
public import CoreLean.DT6
public import CoreLean.RemRowsSupport
public import CoreLean.RemRowsDecay
public import CoreLean.RemRowsAll
public import CoreLean.LAMovedIn
public import CoreLean.LAFieldCongr
public import CoreLean.LAIIFC9
public import CoreLean.LADirectBg
public import CoreLean.LAIVDirectP
public import CoreLean.LAConsMapK12
public import CoreLean.LASrcTransport
public import CoreLean.LAA2Lift
public import CoreLean.LAIIFC1
public import CoreLean.LAIIFC8
public import CoreLean.LAA2FieldQReal

@[expose] public section

/-! # The functions of the constituents of the first kind are holomorphic at the fields of the lifts

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the first two kinds" and "(ii): holomorphy": for
a constituent `𝔠 = (τ, □)` of the first kind with `Ĉ_𝔠 ⊂ Y`, `τ = (j, X, z)`, and a representative `(U, A')` of the
space `𝔘^c_{n+1}(Z; α'₀, α'₁)` with `Y ⊂ Z`, the function `𝖪_𝔠 ∘ P` at the restriction of the pair to `X` is holomorphic
at the field `𝓗°(p)` of the lift `σ = (Y ∖ Ĉ)` for every `p` in the polydisc of radius `e^{κ₁}`
(`consKfP_analyticAt_F12`); at a real representative it is moreover continuous in a parameter of the old terms and the
field (`ParamCont`, `prop:localised-action`(iv); `KDirect_paramCont` at the field bounds of `KDirect_fieldQ_analyticAt`).
The inputs of `KDirect_fieldQ_analyticAt`:
* the restriction is represented by `(U|_X, A'|_X)` in `𝔘^c_j(X; ½α₀, ½α₁)`: a hypothesis of
  `consKfP_analyticAt_F12_rep`, which holds at the representatives of the space of `Z` by `direct_terms_iii_rep`,
  `X ⊂ X̂ ⊂ Y ⊂ Z` (`cubeUnion_sub_centre_hat_le`), and at the pairs in the layers of `prop:localised-action`(vi) by
  `regular_membership`;
* the domains of the term (`IsLocDomain`, `z ∈ T_j ∩ X`, `X ⊂ Λ_j ⊂ Ω_j`, so the scales of the walk sequence on `X` are
  at least `j`, `le_sc_walk`) from the membership of `τ`;
* `ζ_□` with the bounds of `lem:term-geometry`(v) where it does not vanish on `Λ_j`, trivially otherwise
  (`term_geometry_v`, `ZetaBounds.of_vanish`);
* `cor:direct-terms`(i) (`cor_direct_terms`), the regular terms `T_j`;
* the admissibility on `Y(σ) ⊂ Y` (`ySigma_sub_cells`), the rows in the layer `n` with sizes at most their layer norm
  (`rowsQ_support`, `layerNorm_ge`, `tripleLayerNorm_rowsOf_le`).
The constituents of the second kind are excluded, as in `VpairQ_grid_crit3`.
The conclusions contain the values and the bounds of the fields of the constituents of the first kind at the lifts.
* `consKfP_analyticAt_F12_rep`, `consKfP_analyticAt_F12`. -/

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

/-- **The functions of the constituents of the first kind are holomorphic at the fields of the lifts**, at a pair whose
restrictions to the domains of the terms are representatives of their spaces (see the module documentation). -/
theorem consKfP_analyticAt_F12_rep (hG : G.LieInput) (hGc : IsClosed G.mats)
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
    ∀ k (hk : k ∈ GridMaps.WGrid.F12 S n mw hmw' hC hmn OD T Y),
      (∀ j z i, k ≠ Sum.inl (RetainedSmallField.OldTerm.pair j z, i)) →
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
      AnalyticAt ℂ ((RetainedSmallField.consKfP hG Q OD E βo cZ
          (fun X => RetainedSmallField.restrictPairTo S Zq X q) Uc hc Θc) k)
        (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc
          (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc)) cset bset rM g (Quad.move U v) A p) ∧
      (RetainedSmallField.RealCont q (fun j => (T' j).dom) E₀ κ
          (fun E' β' H => RetainedSmallField.consKfP hG Q OD E' β' cZ
            (fun X => RetainedSmallField.restrictPairTo S Zq X q) Uc hc Θc k H)
          (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc
            (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc)) cset bset rM g (Quad.move U v) A p)) ∧
      (∀ j X z i, k = Sum.inl (RetainedSmallField.OldTerm.triple j X z, i) →
        RetainedSmallField.KMoved hG (T' j).dom i (RetainedSmallField.restrictPairTo S Zq X q)
          (RetainedSmallField.formProj hG (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc
            (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc)) cset bset rM g (Quad.move U v) A p)) ∧
        (∀ μ x, fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc
          (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc)) cset bset rM g (Quad.move U v) A p μ x ∈ G.lieC) ∧
        RetainedSmallField.FieldBounds S X j U Q.βd (2 * η) (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc
          (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc)) cset bset rM g (Quad.move U v) A p)) := by
  obtain ⟨a₆₁, c₁₅₁, ha₆₁, hc₁₅₁, hDT, -⟩ := RetainedSmallField.cor_direct_terms G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨a₆₂, c₁₅₂, ha₆₂, hc₁₅₂, hDP⟩ := RetainedSmallField.KDirect_paramCont G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cζ, hcζ, hTG⟩ := RetainedSmallField.term_geometry_v
  obtain ⟨a₆₃, c₁₅₃, ha₆₃, hc₁₅₃, hKM⟩ := RetainedSmallField.kMoved_of_bounds G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min (min a₆₁ a₆₂) a₆₃, min (min c₁₅₁ c₁₅₂) c₁₅₃, lt_min (lt_min ha₆₁ ha₆₂) ha₆₃,
    lt_min (lt_min hc₁₅₁ hc₁₅₂) hc₁₅₃, ?_⟩
  intro S n mw hmw' hC hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g U v A Y κ₁ β B δ θ ccube cE γ RX
    c₁₂ C₁₉ hPF hv hskew hadmY hC₁₉ hL h27 hθ hr hc1 hL9 hβ hβ1 hRM hRMT hcO hbO η Bb hBb0 hη hN4n hN2n Q hSL hSame hϱ hM' hn
    hR27 hΩ2 hML hβd hββ OD T hT E βo cZ Uc hc Θc α₀ α₁ E₀ κ hα₀ hα₁ hα₀m hα₁m hα₁88 T' hET h hh hhαm hηh Zq q
    Ux A' hrepX hUG hUZ hAZ k hk hnp Cc hCc h𝔟k hBbk p hp
  subst hCc
  -- the two sets of constants
  have hm0 : 0 ≤ min α₀ α₁ := le_min hα₀.le hα₁.le
  have hα₀n : α₀ ≤ a₆₃ := hα₀m.trans (min_le_right _ _)
  have hα₁n : α₁ ≤ a₆₃ := hα₁m.trans (min_le_right _ _)
  have hhαn : h ≤ c₁₅₃ * min α₀ α₁ / 3 :=
    hhαm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_right _ _) hm0) (by norm_num))
  replace hα₀m := hα₀m.trans (min_le_left _ _)
  replace hα₁m := hα₁m.trans (min_le_left _ _)
  replace hhαm := hhαm.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0) (by norm_num))
  have hα₀a : α₀ ≤ a₆₁ := hα₀m.trans (min_le_left _ _)
  have hα₁a : α₁ ≤ a₆₁ := hα₁m.trans (min_le_left _ _)
  have hhα : h ≤ c₁₅₁ * min α₀ α₁ / 3 :=
    hhαm.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hm0) (by norm_num))
  have hηc : 2 * η < c₁₅₂ * min α₀ α₁ := by
    have h1 : min c₁₅₁ c₁₅₂ * min α₀ α₁ ≤ c₁₅₂ * min α₀ α₁ := mul_le_mul_of_nonneg_right (min_le_right _ _) hm0
    have h2 : 0 < c₁₅₂ * min α₀ α₁ := mul_pos hc₁₅₂ (lt_min hα₀ hα₁)
    linarith only [hηh, hhαm, h1, h2]
  obtain ⟨hk1, hsubY⟩ := Finset.mem_filter.1 hk
  obtain ⟨hk12, -⟩ := Finset.mem_filter.1 hk1
  obtain ⟨⟨τ, i⟩, hmem, rfl⟩ := Finset.mem_map.1 hk12
  have hτT : τ ∈ T := (Finset.mem_filter.1 (Finset.mem_product.1 hmem).1).1
  cases τ with
  | pair j z => exact absurd rfl (hnp j z i)
  | triple j X z =>
  have hτ' := (hT _).1 hτT
  obtain ⟨hj1, hjn, hzZ, hXl, hzX, hXΛ⟩ := (hT _).1 hτT
  have hsubX : hatCells S n mw hmw' hC hmn X ⊆ Y := hsubY
  -- the restriction of the pair is a representative of the space of the term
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
    hϱ hM' (by omega) hα₀.le hα₁.le hα₀a hα₁a (T' j) hXl ⟨(OD.Zs_sub j hzZ).1, hzX⟩ hh hcζ.le hhα i hζ hq hα₁88 hAX
    hN2 hβd hββ hUG hUU hηh p hp
  refine ⟨?_, ?_, fun j' X' z' i' he => ?_⟩
  · show AnalyticAt ℂ (fun H => RetainedSmallField.KDirect (n := n) hG (E j) z i
      (RetainedSmallField.restrictPairTo S Zq X q) (RetainedSmallField.formProj hG H)) _
    rw [hET j]
    exact hA.1
  · -- the linearity, and the continuity in a parameter at a real pair (`KDirect_paramCont` at the field bounds of the lift)
    have hR := hDP S Q hSL hSame hϱ hM' (by omega) hα₀ hα₁ (hα₀m.trans (min_le_right _ _))
      (hα₁m.trans (min_le_right _ _)) (fun j => (T' j).dom) hXl ⟨(OD.Zs_sub j hzZ).1, hzX⟩ i hq hβd hN2 hN4 hUU hηc hA.2.1
      hA.2.2 (E₀ := E₀) (κ := κ)
    refine ⟨fun hq₁ hq₂ => ?_, hR.2⟩
    have hqX₁ : ∀ b, (RetainedSmallField.restrictPairTo S Zq X q).1 b ∈ G.carrier := fun b => by
      show supportedConfigValue S (RetainedSmallField.fineSet S Zq) q.1 b.val.1 b.val.2 ∈ G.carrier
      unfold supportedConfigValue
      split_ifs
      · exact hq₁ _
      · exact G.carrier.one_mem
    have hqX₂ : ∀ b, (RetainedSmallField.restrictPairTo S Zq X q).2 b ∈ G.lie := fun b => by
      show RetainedSmallField.formValue S Zq q.2 b.val.1 b.val.2 ∈ G.lie
      unfold RetainedSmallField.formValue
      split_ifs
      · exact hq₂ _
      · exact G.zero_mem_lie
    exact hR.1 hqX₁ hqX₂
  · -- the moved pairs lie in the space of the term (`kMoved_of_bounds` at the field bounds of the lift)
    cases he
    exact ⟨hKM S n Q hSL hSame hϱ hM' (by omega) hα₀.le hα₁.le hα₀n hα₁n (T' j) hXl
      ⟨(OD.Zs_sub j hzZ).1, hzX⟩ hh hcζ.le hhαn i hζ hq hN2 hN4 hUU hηh.le hA.2.1 hA.2.2, hA.2.1, hA.2.2⟩

/-- **The functions of the constituents of the first kind are holomorphic at the fields of the lifts** (see the module
documentation). -/
theorem consKfP_analyticAt_F12 (hG : G.LieInput) (hGc : IsClosed G.mats)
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
    -- the representative of the space of `Z ⊃ Y` and the quadruple
    {Zq : Set (Tor (ellT S.L S.mT))} (hZq : RetainedSmallField.IsCubeUnion S
      (RetainedSmallField.gridSide S (S.L ^ S.mM) (n + 1)) Zq)
    (hYZ : centreYc S n mw hmw' hC Y ⊆ Zq) (q : RetainedSmallField.PairOn (N := N) S Zq)
    (Ux : SupportedConfig S (RetainedSmallField.fineSet S Zq) N) (A' : RetainedSmallField.XBonds S Zq → Mat)
    {α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁') (h6 : 6 * α₀' ≤ S.L * α₀) (h2 : 2 * α₁' ≤ S.L * α₁)
    (hrep : RetainedSmallField.PairSpaceRep Q (n + 1) Zq α₀' α₁' α₀' q Ux A')
    -- the restrictions to the domains of the terms treated directly are arguments
    (harg : ∀ j X z, (RetainedSmallField.OldTerm.triple j X z).Mem OD → hatCells S n mw hmw' hC hmn X ⊆ Y →
      (RetainedSmallField.restrictPairTo S Zq X q, RetainedSmallField.restrictRealTo S Zq X Ux) ∈ (T' j).dom.arg X)
    (hUG : ∀ μ x, U μ x ∈ G.carrier)
    (hUZ : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S Zq) μ →
      U μ x = supportedConfigValue S (RetainedSmallField.fineSet S Zq) Ux μ x)
    (hAZ : ∀ μ x, x ∈ SequenceOperators.bondsOf (RetainedSmallField.fineSet S Zq) μ →
      v.1 μ x = RetainedSmallField.formValue S Zq A' μ x),
    ∀ k (hk : k ∈ GridMaps.WGrid.F12 S n mw hmw' hC hmn OD T Y),
      (∀ j z i, k ≠ Sum.inl (RetainedSmallField.OldTerm.pair j z, i)) →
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
      AnalyticAt ℂ ((RetainedSmallField.consKfP hG Q OD E βo cZ
          (fun X => RetainedSmallField.restrictPairTo S Zq X q) Uc hc Θc) k)
        (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc
          (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc)) cset bset rM g (Quad.move U v) A p) ∧
      (RetainedSmallField.RealCont q (fun j => (T' j).dom) E₀ κ
          (fun E' β' H => RetainedSmallField.consKfP hG Q OD E' β' cZ
            (fun X => RetainedSmallField.restrictPairTo S Zq X q) Uc hc Θc k H)
          (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc
            (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc)) cset bset rM g (Quad.move U v) A p)) ∧
      (∀ j X z i, k = Sum.inl (RetainedSmallField.OldTerm.triple j X z, i) →
        RetainedSmallField.KMoved hG (T' j).dom i (RetainedSmallField.restrictPairTo S Zq X q)
          (RetainedSmallField.formProj hG (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc
            (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc)) cset bset rM g (Quad.move U v) A p)) ∧
        (∀ μ x, fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc
          (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc)) cset bset rM g (Quad.move U v) A p μ x ∈ G.lieC) ∧
        RetainedSmallField.FieldBounds S X j U Q.βd (2 * η) (fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn Cc
          (liftF (centreSigma0 S n mw hmw' hC hmn Cc) (Y \ Cc)) cset bset rM g (Quad.move U v) A p)) := by
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hF⟩ := consKfP_analyticAt_F12_rep hG hGc hconn R₀ P₀ hP₀
  refine ⟨a₆, c₁₅, ha₆, hc₁₅, ?_⟩
  intro S n mw hmw' hC hM hR ΩD hD hWD RW IH I0 IT ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g U v A Y κ₁ β B δ θ ccube cE γ RX
    c₁₂ C₁₉ hPF hv hskew hadmY hC₁₉ hL h27 hθ hr hc1 hL9 hβ hβ1 hRM hRMT hcO hbO η Bb hBb0 hη hN4n hN2n Q hSL hSame hϱ hM' hn
    hR27 hΩ2 hML hβd hββ OD T hT E βo cZ Uc hc Θc α₀ α₁ E₀ κ hα₀ hα₁ hα₀m hα₁m hα₁88 T' hET h hh hhαm hηh Zq hZq hYZ q
    Ux A' α₀' α₁' hα₀' hα₁' h6 h2 hrep harg hUG hUZ hAZ
  refine hF S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hmn cset bset rM g U v A Y hPF hv hskew hadmY hC₁₉ hL h27 hθ hr
    hc1 hL9 hβ hβ1 hRM hRMT hcO hbO hBb0 hη hN4n hN2n Q hSL hSame hϱ hM' hn hR27 hΩ2 hML hβd hββ OD T hT E βo cZ Uc hc
    Θc hα₀ hα₁ hα₀m hα₁m hα₁88 T' hET hh hhαm hηh q Ux A' (fun j X z hτ hsubX => ?_) hUG hUZ hAZ
  have hA := harg j X z hτ hsubX
  obtain ⟨-, hjn, -, hXl, -, -⟩ := hτ
  -- `X ⊂ X̂ ⊂ Y ⊂ Z`
  have hXc : RetainedSmallField.IsCubeUnion (TT) (piSide (S := TT) S.mM j) X := by
    have h0 := hXl.isCubeUnion
    rw [GridMaps.gridSide_eq_piSide] at h0
    exact h0
  have hmono : centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn X) ⊆ centreYc S n mw hmw' hC Y := fun x hx => by
    obtain ⟨c, hc', hxc⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨c, hsubX hc', hxc⟩
  have hXZ : X ⊆ Zq := fun y hy => hYZ (hmono (cubeUnion_sub_centre_hat_le S n mw hmw' hC hmn hjn hXc hy))
  exact ⟨hXZ, RetainedSmallField.direct_terms_iii_rep (Q := Q) hjn hn hXZ hZq hα₀' hα₁' h6 h2 hrep, hA⟩

end RetainedUnit
end CoreLean
