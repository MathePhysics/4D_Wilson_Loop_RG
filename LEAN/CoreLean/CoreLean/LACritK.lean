module

public import CoreLean.LACubeZeta
public import CoreLean.LAConsKinds
public import CoreLean.LAKCubeCrit
public import CoreLean.LACubeDataCrit

@[expose] public section

/-! # The function of a constituent of the third kind at a critical pair

BALABAN_CORE.tex, `def:constituents`(iii) at the critical pair `q^Y` of a representative of `prop:localised-action`(ii)
and the proof of (ii): "For a cube `□` with `□₀ ⊂ Y^{∼−2}` the two restrictions to `□₀` are representatives of the same
set [...], and Lemma `lem:cube-terms`(v), with `u = v`, shows that `𝖪_□` takes the same value at both."

* `critK`: `𝖪_□` at the restriction to `□₀` of a critical pair `(𝐔^Y, J(𝐔^Y))`, with the real part `U₀` and the form
  `𝓗|_{□₀}`, formed with a gauge `g` of the cube, read at the projection of the field onto `𝔤^c`.
* `critK_formP`: it reads the field on any set containing `□^{∼4}` (`KCubeP_formP`).
* `critK_v`: at a second critical pair whose restriction is `gaugePair v` of the first, with `v ∈ G^c` and
  `v(x_□) = e^{iμ}`, `‖μ‖ ⩽ 1/8`, `critK'(Ad_v𝓗) = critK(𝓗)` for every field `𝓗` with values in `𝔤^c` and the bounds
  `eq:cube-field` (`KCube_rep_v_field` at the data of the cube at the first critical pair, `critPair_eq_cubeMkPair`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`𝖪_□` at the restriction of a critical pair to `□₀`** (see the module documentation). -/
def critK {hG : G.LieInput} {S : SeqDom} {n : ℕ} (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj) {hm : (m : ℕ) + 1 ≤ S.k}
    {α₀ α₁ : ℝ} (g : CubeGauge Q m hm k.1 α₀ α₁ (baseSite S m k.1)) (UY U₀ : Config N (SequenceAverages.N0 S))
    (F : Form1 N (SequenceAverages.N0 S)) (H : Form1 N (SequenceAverages.N0 S)) : ℂ :=
  KCube Q OD E β m k cZ
    (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀)
      (restrictForm S (cube0 S m k.1) F))
    (cubeTheta g (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY))
      (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F))
    (formProj hG H)

/-- **`critK` reads the field on any set containing `□^{∼4}`.** -/
theorem critK_formP {hG : G.LieInput} {S : SeqDom} {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅)
    (hL : 15 ≤ S.L) (Q : PairSetting hG S) (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj) {hm : (m : ℕ) + 1 ≤ S.k}
    {α₀ α₁ : ℝ} (g : CubeGauge Q m hm k.1 α₀ α₁ (baseSite S m k.1)) (UY U₀ : Config N (SequenceAverages.N0 S))
    (F : Form1 N (SequenceAverages.N0 S)) {C : Set (Tor (ellT S.L S.mT))}
    (hC : ∀ x, S.ef x ∈ cube4 S m k.1 → S.ef x ∈ C) (H : Form1 N (SequenceAverages.N0 S)) :
    critK Q OD E β m k cZ g UY U₀ F (WalkFamilies.formP C H) = critK Q OD E β m k cZ g UY U₀ F H :=
  KCubeP_formP hn hR hΩ hL Q OD E β m k cZ _ _ hC H

/-- **`critK` at a second critical pair whose restriction is the transform of the first** (see the module
documentation). -/
theorem critK_v (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
      (hM6 : 6 ≤ S.L ^ S.mM) {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hL : 15 ≤ S.L)
      (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      (m : Fin (n + 1)) (hm : (m : ℕ) + 1 ≤ S.k) (hm1 : 1 ≤ (m : ℕ)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
      (c : CubeChart Q m hm k.1) {α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁')
      (hsm : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀) (C₁₇ : ℝ) (g : CubeGauge Q m hm k.1 α₀' α₁' (baseSite S m k.1))
      (hgw : ∀ q U A', g.w q U A' = c.w q U) (hC₁₇ : 0 ≤ C₁₇)
      (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1)
      (hdec : ∀ q U A', CubePairRep Q (m + 1) hm (cube0 S m k.1) α₀' α₁' q U A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S m k.1), g.w q U A' x = wr x * wc x ∧
            ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')))
      (U₀ UY : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S))
      (hUY : UY = AverageHolo.moveC U₀ (aC S • F))
      (hq : CubePairRep Q (m + 1) hm (cube0 S m k.1) α₀' α₁' (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F))
      (hh1 : sp S.L S.k (m + 1) * sup1On S (cube4 S m k.1) (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀')
      (hh2 : sp S.L S.k (m + 1) ^ 2 * supGradOn S (cube4 S m k.1) (fun _ _ => 1) (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀')
      (hh3 : sp S.L S.k (m + 1) ^ 2 * holderGradOn S (cube4 S m k.1) (m + 1) (fun _ _ => 1) Q.βd (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀')
      (hland : landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k.1)) (fun _ _ => 1)
        (fun _ => 1) (g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀')
      (hgauge : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ →
        (pairConfig S (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY))).gauge (cubeTheta g (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F)) μ x = expU ((Complex.I * aC S) • g.h (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F) μ x))
      {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : ∀ j : ℕ, RegularTerms (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T j).E) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S m k.1) m (pairConfig S (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY))) Q.βd η H →
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 → 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁ →
    ∀ (v : Site (SequenceAverages.N0 S) → Matˣ) (U₀' UY' : Config N (SequenceAverages.N0 S))
      (F' : Form1 N (SequenceAverages.N0 S)), (∀ x, v x ∈ G.complexified) →
      restrictPair S (cube0 S m k.1) UY' (current (aC S) hG UY') = gaugePair S v (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) →
      CubePairRep Q (m + 1) hm (cube0 S m k.1) α₀' α₁' (gaugePair S v (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)))
        (restrictSupport S (fineSet S (cube0 S m k.1)) U₀') (restrictForm S (cube0 S m k.1) F') →
    GoodConst G (v (baseSite S m k.1)) →
      critK Q OD E β m k cZ g UY' U₀' F' (AdF1 v H) = critK Q OD E β m k cZ g UY U₀ F H := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hV⟩ := KCube_rep_v_field G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨cζ, -, hZ⟩ := seqZeta_cubeZetaHyp
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, ?_⟩
  intro S Q hSL hSame hϱ hM hβd h10 hM6 n hn hR hΩ hL OD E β cZ m hm hm1 k c α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16
    hdec U₀ UY F hUY hq hh1 hh2 hh3 hland hgauge α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET H η hη hHl hH hC1 hC2 v U₀' UY' F'
    hv hpair hq' hgc
  subst hUY
  have e := critPair_eq_cubeMkPair S m k.1 U₀ F (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F)))
  rw [e] at hq hh1 hh2 hh3 hland hgauge hH hpair hq'
  let D : CubeTermsData hG R₀ P₀ c₀ :=
    { S := S, Q := Q, hSL := hSL, hSame := hSame, hϱ := hϱ, hM := hM, hβd := hβd, h10 := h10, hM6 := hM6,
      m := m, hm := hm, hm1 := hm1, k := k.1, c := c, cζ := cζ,
      ζ := zetaSite (S := S) (n := n) (some ⟨m, k⟩), hζ := hZ S n (by omega) hM6 m k,
      α₀' := α₀', α₁' := α₁', hα₀' := hα₀', hα₁' := hα₁', hsm := hsm, C₁₇ := C₁₇, g := g, hgw := hgw,
      hC₁₇ := hC₁₇, h16 := h16, hdec := hdec,
      U := restrictSupport S (fineSet S (cube0 S m k.1)) U₀,
      J := restrictForm S (cube0 S m k.1) (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F))),
      A' := restrictForm S (cube0 S m k.1) F, hq := hq,
      hh1 := hh1, hh2 := hh2, hh3 := hh3, hland := hland, hgauge := hgauge,
      H := H, η := η, hη := hη, hHl := hHl, hH := hH }
  unfold critK
  rw [hpair, e]
  exact hV D hn hR hΩ hL OD m.isLt k.2 rfl E β cZ hα₀ hα₁ hα₀a hα₁a T hET H η hη hHl hH hC1 hC2 v _ _ hv hq' hgc

/-- **`critK` at the critical pairs of two charts** (see the module documentation). -/
theorem critK_charts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb)
      (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hβd : Q.βd ≤ Q.P.βb) (h10 : 10 * S.L ^ S.mM < S.L ^ S.mT)
      (hM6 : 6 ≤ S.L ^ S.mM) {n : ℕ} (hn : n + 1 ≤ S.k) (hR : 27 ≤ S.R) (hΩ : S.Ω (n + 2) = ∅) (hL : 15 ≤ S.L)
      (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      (m : Fin (n + 1)) (hm : (m : ℕ) + 1 ≤ S.k) (hm1 : 1 ≤ (m : ℕ)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
      (c : CubeChart Q m hm k.1) {α₀' α₁' : ℝ} (hα₀' : 0 ≤ α₀') (hα₁' : 0 ≤ α₁')
      (hsm : (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀) (C₁₇ : ℝ) (g : CubeGauge Q m hm k.1 α₀' α₁' (baseSite S m k.1))
      (hgw : ∀ q U A', g.w q U A' = c.w q U) (hC₁₇ : 0 ≤ C₁₇)
      (h16 : 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1)
      (hdec : ∀ q U A', CubePairRep Q (m + 1) hm (cube0 S m k.1) α₀' α₁' q U A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S m k.1), g.w q U A' x = wr x * wc x ∧
            ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')))
      (U₀ UY : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S))
      (hUY : UY = AverageHolo.moveC U₀ (aC S • F))
      (hq : CubePairRep Q (m + 1) hm (cube0 S m k.1) α₀' α₁' (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F))
      (hb : ∀ q U' A', CubePairRep Q (m + 1) hm (cube0 S m k.1) α₀' α₁' q U' A' →
        sp S.L S.k (m + 1) * sup1On S (cube4 S m k.1) (g.h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        sp S.L S.k (m + 1) ^ 2 * supGradOn S (cube4 S m k.1) (fun _ _ => 1) (g.h q U' A') ≤
          C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        sp S.L S.k (m + 1) ^ 2 * holderGradOn S (cube4 S m k.1) (m + 1) (fun _ _ => 1) Q.βd (g.h q U' A') ≤
          C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k.1)) (fun _ _ => 1)
          (fun _ => 1) (g.h q U' A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' ∧
        ((∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
            (∀ y : BPt (derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k.1)), g' (crd S 0 y.val.2) = 1) ∧
            ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ →
              cubeDerived Q m hm k.1 q U' μ x = (pairConfig S q).gauge g' μ x) →
          ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ →
            (pairConfig S q).gauge (cubeTheta g q U' A') μ x = expU ((Complex.I * aC S) • g.h q U' A' μ x)))
      (hder : ∃ g' : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
        (∀ y : BPt (derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k.1)), g' (crd S 0 y.val.2) = 1) ∧
        ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ →
          derivedMinimiser S hG Q.P Q.mc (m + 1) hm Q.mc_le Q.m₁_le (cube0 S m k.1) U₀ UY μ x = (UY.gauge g') μ x)
      {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : ∀ j : ℕ, RegularTerms (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T j).E) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S m k.1) m (pairConfig S (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY))) Q.βd η H →
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 → 1 ≤ (S.L : ℝ) ^ OD.Nt * min α₀ α₁ →
    ∀ (v : Site (SequenceAverages.N0 S) → Matˣ) (U₀' UY' : Config N (SequenceAverages.N0 S))
      (F' : Form1 N (SequenceAverages.N0 S)), (∀ x, v x ∈ G.complexified) →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ → UY' μ x = (UY.gauge v) μ x) →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ →
        current (aC S) hG UY' μ x = Ad (v x) (current (aC S) hG UY μ x)) →
      CubePairRep Q (m + 1) hm (cube0 S m k.1) α₀' α₁' (restrictPair S (cube0 S m k.1) UY' (current (aC S) hG UY'))
        (restrictSupport S (fineSet S (cube0 S m k.1)) U₀') (restrictForm S (cube0 S m k.1) F') →
    GoodConst G (v (baseSite S m k.1)) →
      critK Q OD E β m k cZ g UY' U₀' F' (AdF1 v H) = critK Q OD E β m k cZ g UY U₀ F H := by
  obtain ⟨c₀, a, Cct, hc₀, ha, hCct, hV⟩ := critK_v G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₀, a, Cct, hc₀, ha, hCct, ?_⟩
  intro S Q hSL hSame hϱ hM hβd h10 hM6 n hn hR hΩ hL OD E β cZ m hm hm1 k c α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16
    hdec U₀ UY F hUY hq hb hder α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T hET H η hη hHl hH hC1 hC2 v U₀' UY' F' hv hcrit hcur hq'
    hgc
  have hpair := restrictPair_gauge_eq (X := cube0 S m k.1) hcrit hcur
  obtain ⟨h1, h2, h3, h4, hg⟩ := hb _ _ _ hq
  rw [hpair] at hq'
  exact hV S Q hSL hSame hϱ hM hβd h10 hM6 hn hR hΩ hL OD E β cZ m hm hm1 k c hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16 hdec
    U₀ UY F hUY hq h1 h2 h3 h4 (hg (critPair_derived Q m hm k.1 U₀ UY _ hder)) hα₀ hα₁ hα₀a hα₁a T hET H η hη hHl hH
    hC1 hC2 v U₀' UY' F' hv hpair hq' hgc

end RetainedSmallField
end CoreLean
