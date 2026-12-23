import CoreLean.LACubeBg
import CoreLean.LACritKFamily
import CoreLean.LAKCube20

/-! # The constituents of the third kind at a critical pair: the bound

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "The constituents of the third kind": "let `l = n + 1` and the
pair be the critical pair `q^Y` […] its configuration is `e^{ia₀𝔥}` in the covariant gauge of the cube […] the field
`𝓗` satisfies `eq:cube-field` for the cubes at scale `l − 1` with `η_□`", and then `eq:constituent-cube`.
`critK_bound`: for a gauge of the cube of `prop:cube-gauge` (`IsCubeGaugeOf`, which gives the chart with `g.w = c.w` and
the decomposition `w = w_rw_c`) and the data of the cube at the restriction of the critical pair
`(𝐔^Y, J(𝐔^Y))`, `𝐔^Y = e^{ia₀F}U₀` (`CritCubeData`: the representative and the bounds `eq:cube-gauge` of `𝔥`), the
data of the cube (`CubeTermsData`) are those of the restriction, written with `cubeMkPair` (`critPair_eq_cubeMkPair`),
with `A' = F|_{□₀}` and the field `𝓗`, which has its values in `𝔤^c` (so that `critK` reads it unprojected,
`formProj_of_mem`); `KCube_bound` gives `eq:constituent-cube` at the size `η` of the bounds `eq:cube-field` of `𝓗` at
the configuration of the restriction. This is `KCube_background` at the critical pair. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **`eq:constituent-cube` at a critical pair** (see the module documentation). -/
theorem critK_bound (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p) (hδp : 0 < δp)
    (hCt : 0 < Ct) (hCs : 1 ≤ Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (c₀ a C C₂₀ c₁₅ CM : ℝ) (pns : ℕ), 0 < c₀ ∧ 0 < a ∧ 0 < C ∧ 0 < C₂₀ ∧ 0 < c₁₅ ∧ 0 < CM ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      Q.βd = β → β ≤ P₀.βb → 6 ≤ S.L ^ S.mM →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k), 27 ≤ S.R → S.Ω (n + 2) = ∅ → 15 ≤ S.L →
    ∀ (OD : OldTermData S n) (m : Fin (n + 1)) (hm : (m : ℕ) + 1 ≤ S.k), 1 ≤ (m : ℕ) →
    ∀ (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) {α₀' α₁' : ℝ} (C₁₇ : ℝ), 0 ≤ α₀' → 0 ≤ α₁' → 0 ≤ C₁₇ →
      (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1 →
    ∀ (gk : CubeGauge Q m hm k.1 α₀' α₁' (baseSite S m k.1)), IsCubeGaugeOf Q m hm k.1 C₁₇ gk →
    ∀ (U₀ UY : Config N (SequenceAverages.N0 S)) (F : Form1 N (SequenceAverages.N0 S)),
      UY = AverageHolo.moveC U₀ (aC S • F) → CritCubeData Q m hm k C₁₇ gk U₀ UY F →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S m k.1) m (pairConfig S (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)))
        Q.βd η H →
    ∀ (E : ℕ → TermFamily (N := N) S) (βw : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      (c₀' : ∀ j (hj : j ≤ S.k), ZoneChart S Q (cube0 S m k.1) j hj)
      (c_u : ∀ j (hj : j ≤ S.k), ZoneChart S Q univ j hj),
      C ≤ (S.L : ℝ) ^ S.mM → 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
      (∀ j ≤ (m : ℕ), 32 * (ngR S m j * sp S.L S.k j) ≤ ellT S.L S.mT) →
      (∀ j ≤ (m : ℕ), 3 * stepSide S m + sp S.L S.k j ≤ ellT S.L S.mT / 2) →
    ∀ {α₀ α₁ E₀ κ Bβ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a → 0 < E₀ → 0 ≤ Bβ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ (T : ∀ j : ℕ, RegularTerms (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T j).E) →
    ∀ (βj ℓr : ℕ → ℝ),
      (∀ j (hj : j ≤ S.k), Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q hj (c_u j hj) (T j) (βj j) (ℓr j)) →
      (∀ j, 32 * (ngR S m j * sp S.L S.k j) ≤ ℓr j) → (∀ j, βw j = (N : ℝ) * βj j) →
      (∀ j, 1 ≤ j → j + OD.Nt ≤ (m : ℕ) → |βw j| ≤ Bβ) →
      C * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 →
      (∀ j, 1 ≤ j → j + OD.Nt ≤ (m : ℕ) →
        C * (sp S.L S.k j / sp S.L S.k m) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁) →
      (S.L : ℝ) ^ OD.Nt ≤ S.L / min α₀ α₁ →
      ‖critK Q OD E βw m k cZ gk UY U₀ F H‖ ≤
        C * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((S.L : ℝ) ^ S.mM) ^ pns * E₀ * η *
            (1 / (1 - ((S.L : ℝ) ^ β)⁻¹)) +
          scaleW κ C C₂₀ (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) *
            (E₀ + Bβ * (1600 * (c₁₅ * min α₀ α₁) ^ 2)) * η * (1 / (1 - ((S.L : ℝ))⁻¹)) +
          C / min α₀ α₁ * (E₀ + Bβ * (1600 * (c₁₅ * min α₀ α₁) ^ 2)) * η *
            (tailC * (10 ^ 4 * ((S.L : ℝ) ^ S.mM) ^ 4 * ((S.L : ℝ) / min α₀ α₁) ^ 4)) := by
  obtain ⟨cζ, hcζ, hZ⟩ := seqZeta_cubeZetaHyp
  obtain ⟨c₀, a, C, C₂₀, c₁₅, CM, pns, hc₀, ha, hC, hC₂₀, hc₁₅, hCM, hK⟩ :=
    KCube_bound G hG hGc hconn hN R₀ hL11 P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol β hβ0 hβ1 cζ hcζ.le
  refine ⟨c₀, a, C, C₂₀, c₁₅, CM, pns, hc₀, ha, hC, hC₂₀, hc₁₅, hCM,
    fun S Q hSL hSame hϱ hM h10 hβd hβb hM6 n hn hR hΩ hL OD m hm hm1 k α₀' α₁' C₁₇ hα₀' hα₁' hC₁₇ hsm h16 gk hgk
      U₀ UY F hUY hcd H η hη hHl hH E βw cZ c₀' c_u hCM_M hδM hℓ hsmall α₀ α₁ E₀ κ Bβ hα₀ hα₁ hα₀a hα₁a hE₀ hBβp
      hκ hCM' T hET βj ℓr hRef hℓr hβw hBβ hC1 hC2 hNt => ?_⟩
  obtain ⟨c, hgwh, hdec, -⟩ := hgk
  obtain ⟨hq, hh1, hh2, hh3, hland, hgauge⟩ := hcd
  have hβP : Q.P.βb = P₀.βb := hSame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hβdb : Q.βd ≤ P₀.βb := hβd ▸ hβb
  subst hUY
  -- the restriction of the critical pair is `cubeMkPair` with `A' = F|_{□₀}`
  have e := critPair_eq_cubeMkPair S m k.1 U₀ F (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F)))
  rw [e] at hq hh1 hh2 hh3 hland hgauge hH
  let D : CubeTermsData hG R₀ P₀ c₀ :=
    { S := S, Q := Q, hSL := hSL, hSame := hSame, hϱ := hϱ, hM := hM, hβd := hβP ▸ hβdb, h10 := h10, hM6 := hM6,
      m := m, hm := hm, hm1 := hm1, k := k.1, c := c, cζ := cζ,
      ζ := zetaSite (S := S) (n := n) (some ⟨m, k⟩), hζ := hZ S n (by omega) hM6 m k,
      α₀' := α₀', α₁' := α₁', hα₀' := hα₀', hα₁' := hα₁', hsm := hsm, C₁₇ := C₁₇, g := gk,
      hgw := fun q U A' => (hgwh q U A').1, hC₁₇ := hC₁₇, h16 := h16, hdec := hdec,
      U := restrictSupport S (fineSet S (cube0 S m k.1)) U₀,
      J := restrictForm S (cube0 S m k.1) (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F))),
      A' := restrictForm S (cube0 S m k.1) F, hq := hq,
      hh1 := hh1, hh2 := hh2, hh3 := hh3, hland := hland, hgauge := hgauge,
      H := H, η := η, hη := hη, hHl := hHl, hH := hH }
  unfold critK
  rw [e, formProj_of_mem hG hHl]
  exact hK D hβd rfl hn hR hΩ hL OD m.isLt k.2 rfl E βw cZ c₀' c_u hCM_M hδM hℓ hsmall hα₀ hα₁ hα₀a hα₁a hE₀ hBβp
    hκ hCM' T hET βj ℓr hRef hℓr hβw hBβ hC1 hC2 hNt

end RetainedSmallField
end CoreLean
