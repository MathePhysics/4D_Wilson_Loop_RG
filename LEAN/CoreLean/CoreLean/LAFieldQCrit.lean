module

public import CoreLean.LAFieldQBounds
public import CoreLean.LACritDefs
public import CoreLean.LAFourthGeom

@[expose] public section

/-! # The fields at the critical quadruple on the cubes of the fourth term

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "let `l = n + 1` and the pair
be the critical pair `q^Y` [...] by Lemma `lem:step-field`(ii), with `i = l − 1` and `S = □^{∼4}`, the field `𝓗`
satisfies `eq:cube-field`". `crit_fieldBounds`: at the critical quadruple `(𝐔^Y, 0, 0, p)`, for a step cube with
`□₀ ⊂ Y^{∼−2}` and a lift whose set `Y(σ)` lies in `Y^{∼−2}`, the field `fieldQ` has its values in `𝔤^c` and the bounds
`eq:cube-field` on `□^{∼4}` at the configuration of the restriction of the critical pair to `□₀`: `fieldQ_fieldBounds`
with `X = □^{∼4}`, `i = n`, the transports of `𝐔^Y` along the short paths of `Y^{∼−1}` bounded by `2`
(`lem:domain-pair-admissible`), and the configuration of the restriction equal to `𝐔^Y` on the bonds of `□₀ ⊃ □^{∼4}`.
`crit_fieldBounds_lvl` is the same for a good cube of any level `m ⩽ n` (`i = m`), with the sites of `□^{∼4}` in
`Y^{∼−1}` and of scales at least `m`: this is the form used for the cubes of all the sets `𝒢_l` at the critical pair of
`Y` in the layers (`prop:localised-action`(vi)); `crit_fieldBounds` is its instance at `m = n`.
* `crit_fieldBounds_lvl`, `crit_fieldBounds`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC

/-- **The fields at the critical quadruple on the cubes of the fourth term, at every level** (see the module
documentation). -/
theorem crit_fieldBounds_lvl {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (hn : n < S.k) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ
      ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (UY : Config N (SequenceAverages.N0 (TT))) (hJ : ∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC)
    (hadmY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
      ⟨UY, 0, 0, critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY⟩)
    (AT : Form1 N (nn (hS S) S.mT S.k n))
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β)
    (hN : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
    {Bb η : ℝ} (hBb0 : 0 ≤ Bb) (hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η)
    (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ S m) // RetainedSmallField.IsGood S m k})
    (hk0 : ∀ x ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1),
      (TT).ef x ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y))
    (hjm : ∀ x ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1),
      (m : ℕ) ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
    (hAdm : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', b.site ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1) ∧
        b.plus ∈ RetainedSmallField.fineSet (TT) (RetainedSmallField.cube4 S m k.1)) →
      γ'.length ≤ (TT).L ^ (m : ℕ) → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖)
    (σ' : Finset (centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1))))
    (hYs : YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)))
      (finT σ') ⊆ (TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
    (h𝔟s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC
        (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1))) (finT σ')) (fun _ => 1)
      (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)))
        (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
          (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
          critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT)) ≤ c₁₂)
    (hlayer : ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC
        (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1))) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
          (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
          critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    (hBb : ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC
        (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1))) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
          (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
          critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT) c‖ ≤ Bb)
    (s : centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)) → ℂ)
    (hs : ∀ c, ‖s c‖ < Real.exp κ₁) :
    let H := fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
      (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S m k.1)) σ' cset bset rM g
      (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
        (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT s
    (∀ μ x, H μ x ∈ G.lieC) ∧
      RetainedSmallField.FieldBounds S (RetainedSmallField.cube4 S m k.1) m
        (RetainedSmallField.pairConfig S (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S m k.1) UY
          (current (aC S) hG UY))) β η H := by
  intro H
  have hmk : (m : ℕ) ≤ S.k := (Nat.lt_succ_iff.1 m.2).trans hn.le
  have h40 := RetainedSmallField.cube4_sub_cube0 S hmk k.1
  have hpow : (TT).L ^ (m : ℕ) ≤ (TT).L ^ n := Nat.pow_le_pow_right (TT).Lpos (Nat.lt_succ_iff.1 m.2)
  have hNm : 4 * (TT).L ^ (m : ℕ) < SequenceAverages.N0 (TT) := lt_of_le_of_lt (Nat.mul_le_mul_left 4 hpow) hN
  have hN4m : 4 * ((TT).L ^ (m : ℕ) + 2) < SequenceAverages.N0 (TT) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hpow 2)) hN4
  have hv : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
      (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY) :=
    ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun _ _ _ => (G.lieCSubmodule hG).zero_mem,
      fun _ => (G.lieCSubmodule hG).zero_mem, fun μ x => by
        show critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY μ x ∈ G.lieC
        unfold critP
        split_ifs
        · exact hJ μ x
        · exact (G.lieCSubmodule hG).zero_mem⟩
  have hU : (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
      (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)).U = UY := by
    rw [critQuad_move]
  have hadm := hadmY.mono hYs
  rw [← critQuad_move] at hadm
  obtain ⟨hl, hF⟩ := fieldQ_fieldBounds S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn _ cset bset rM g UY _ AT
    (X := RetainedSmallField.cube4 S m k.1) (i := m)
    (Ub := RetainedSmallField.pairConfig S (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S m k.1) UY
      (current (aC S) hG UY)))
    (hPF _) hv (fun _ _ _ => by simp) σ' hadm h𝔟s hC₁₉ hL h27 hθ hr hlayer hBb0 hBb hc1 hL9 hβ hNm hN4m hjm
    (fun γ' hγ hlen Z => by
      rw [hU]
      exact hAdm γ' hγ hlen Z)
    hη (fun μ x hx => by
      rw [hU]
      have hb : (μ, x) ∈ supportBondSet S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) :=
        ⟨h40 hx.1, h40 hx.2⟩
      exact (RetainedSmallField.configValue_on S
        (restrictSupport S (RetainedSmallField.fineSet S (RetainedSmallField.cube0 S m k.1)) UY) hb).symm)
    s hs
  exact ⟨hl, ⟨hF.sup, hF.grad, hF.holder⟩⟩

/-- **The fields at the critical quadruple on the cubes of the fourth term** (see the module documentation). -/
theorem crit_fieldBounds {hM : 12 ≤ (TT).L ^ (TT).mM} {hR : 12 * (TT).L ≤ (TT).R}
    (hD : GridDirichlet (TT) hM hR (Set.univ : Set (Tor (ellT (TT).L (TT).mT)))) {RW : ℕ}
    {IH I0 IT : Type} (ωH : IH → RWalk hD RW)
    (KH : IH → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ω0 : I0 → RWalk hD RW)
    (K0 : I0 → Quad (TT) N → (LBond (TT) → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (ωT : IT → RWalk hD RW)
    (KT : IT → Quad (TT) N → (Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) ×
      Form1 N (SequenceAverages.N0 (TT))) →L[ℂ] Form1 N (SequenceAverages.N0 (TT)))
    (a₃ a₅ : ℝ) (hG : G.LieInput) (hmn : S.mM + n ≤ (TT).mT + (TT).k)
    (cset : Finset (Fin 4 × CoarseL (hS S) S.mT S.k n)) (bset : Finset (Fin 4 × FineL (hS S) S.mT S.k n))
    (rM g : ℝ) (hn : n < S.k) (Y : Finset (Tor (ellT (TT).L (TT).mT)))
    {κ₁ β B δ θ ccube cE γ : ℝ} {RX : ℕ} {c₁₂ C₁₉ : ℝ}
    (hPF : ∀ C : Finset (Tor (ellT (TT).L (TT).mT)), PFConclusions hG S.mM n (centreYc S n mw hmw' hC C) κ₁ β B δ θ
      ccube cE γ RX ωH KH ω0 K0 ωT KT c₁₂ C₁₉ a₃ a₅)
    (UY : Config N (SequenceAverages.N0 (TT))) (hJ : ∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC)
    (hadmY : WalkFamilies.Admissible hD RW (QXT (hM := hM) (hR := hR) (N := N) G ccube cE RX γ β)
      ((TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
      ⟨UY, 0, 0, critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY⟩)
    (AT : Form1 N (nn (hS S) S.mT S.k n))
    (hC₁₉ : 0 ≤ C₁₉) (hL : 2 ≤ (TT).L) (h27 : 27 ≤ (TT).R) (hθ : 0 < θ)
    (hr : (TT).toContSeq.r1 (1 / 2) (θ / 2) ≤ (((TT).R * (TT).L ^ (TT).mM : ℕ) : ℝ))
    (hc1 : 0 ≤ (TT).toContSeq.c1 (1 / 2) (θ / 2)) (hL9 : 9 ≤ (TT).L) (hβ : 0 ≤ β)
    (hN : 4 * (TT).L ^ n < SequenceAverages.N0 (TT)) (hN4 : 4 * ((TT).L ^ n + 2) < SequenceAverages.N0 (TT))
    (hjY : ∀ x : Site (SequenceAverages.N0 (TT)), (TT).ef x ∈ centreYc S n mw hmw' hC Y →
      n ≤ ((TT).toDomSeq).sc x ∧ 1 ≤ ((TT).toDomSeq).sc x)
    (hAdY : ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', (TT).ef b.site ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y) ∧
        (TT).ef b.plus ∈ RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y)) →
      γ'.length ≤ (TT).L ^ n → ∀ Z : Mat, ‖Ad (UY.hol γ') Z‖ ≤ 2 * ‖Z‖)
    {Bb η : ℝ} (hBb0 : 0 ≤ Bb) (hη : 20 * C₁₉ * (TT).toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κ₁) * Bb ≤ η)
    (k : {k : Fin 4 → Fin (StepCubes.stepQ S (Fin.last n)) // RetainedSmallField.IsGood S (Fin.last n) k})
    (hk0 : RetainedSmallField.cube0 S n k.1 ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
    (σ' : Finset (centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1))))
    (hYs : YSigma (S := TT) S.mM n (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1)))
      (finT σ') ⊆ (TT).ef ⁻¹' RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y))
    (h𝔟s : Real.exp (112 * κ₁) * retainedTripleSetLayerNorm (ZSigma hD S.mM n (centreYc S n mw hmw' hC
        (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1))) (finT σ')) (fun _ => 1)
      (rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1)))
        (finT σ')) (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
          (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
          critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT)) ≤ c₁₂)
    (hlayer : ∀ c, rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC
        (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1))) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
          (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
          critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT) c ≠ 0 →
        c.val.scale = n ∧ ((TT).toDomSeq).sc (layerInitialCenter c.val).1 = n)
    (hBb : ∀ c, c.val.ac * ‖rowsOf (ZSigma hD S.mM n (centreYc S n mw hmw' hC
        (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1))) (finT σ'))
        (rowsQ S n mw hmw' hC hG cset bset rM g (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))),
          (0 : Form2 N (SequenceAverages.N0 (TT))), (0 : Form0 N (SequenceAverages.N0 (TT))),
          critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT) c‖ ≤ Bb)
    (s : centreSigma0 S n mw hmw' hC hmn (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1)) → ℂ)
    (hs : ∀ c, ‖s c‖ < Real.exp κ₁) :
    let H := fieldQ S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn
      (hatCells S n mw hmw' hC hmn (RetainedSmallField.cube0 S n k.1)) σ' cset bset rM g
      (Quad.move UY ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
        (0 : Form0 N (SequenceAverages.N0 (TT))), critP (TT) hG ((TT).ef ⁻¹' centreYc S n mw hmw' hC Y) UY)) AT s
    (∀ μ x, H μ x ∈ G.lieC) ∧
      RetainedSmallField.FieldBounds S (RetainedSmallField.cube4 S n k.1) n
        (RetainedSmallField.pairConfig S (RetainedSmallField.restrictPair S (RetainedSmallField.cube0 S n k.1) UY
          (current (aC S) hG UY))) β η H := by
  have hYsub := tildeNeg_two_sub_walk S n mw hmw' hC hmn (centreYc S n mw hmw' hC Y)
  have h40 := RetainedSmallField.cube4_sub_cube0 S hn.le k.1
  have h21 : RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 2 (centreYc S n mw hmw' hC Y) ⊆
      RetainedSmallField.tildeNeg (TT) (piSide (S := TT) S.mM n) 1 (centreYc S n mw hmw' hC Y) :=
    RetainedSmallField.cubeCompl_anti (TT)
      (RetainedSmallField.tildeIter_mono (TT) (piSide (S := TT) S.mM n) _ (show 1 ≤ 2 by norm_num))
  exact crit_fieldBounds_lvl S n mw hmw' hC hD ωH KH ω0 K0 ωT KT a₃ a₅ hG hmn cset bset rM g hn Y hPF UY hJ hadmY AT
    hC₁₉ hL h27 hθ hr hc1 hL9 hβ hN hN4 hBb0 hη (Fin.last n) k
    (fun x hx => h21 (hk0 (h40 hx))) (fun x hx => hjY x (hYsub (hk0 (h40 hx))))
    (fun γ' hγ hlen Z => hAdY γ' (fun b hb => ⟨h21 (hk0 (h40 (hγ b hb).1)), h21 (hk0 (h40 (hγ b hb).2))⟩)
      (by simpa using hlen) Z) σ' hYs h𝔟s hlayer hBb s hs

end RetainedUnit
end CoreLean
