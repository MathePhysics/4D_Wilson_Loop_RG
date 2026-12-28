module

public import CoreLean.ActionChartFacts
public import CoreLean.GridFam
public import CoreLean.LAFieldConfig
public import CoreLean.LACubeZeta
public import CoreLean.LACubeDataBg
public import CoreLean.LACubeScale7

@[expose] public section

/-! # The constituents of the third kind at the background

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind": "Let `□ ∈ 𝒢_l` with
`2 ⩽ l ⩽ n + 1` and `ζ_□ ≢ 0`, and let the pair be the background […]. In the first case the restriction of the pair to
`□₀` is a representative of the set of Definition `def:cube-gauge` for the cubes at scale `l − 1` with the radii
`ᾱ₀ = ᾱ₁ = B₃ε₁` (Lemma `lem:background-cubes`) […], and in both its configuration is `e^{ia₀𝔥}` in the covariant gauge
of the cube. […] the field `𝓗` satisfies `eq:cube-field` for the cubes at scale `l − 1` with `η_□`", and then
`eq:constituent-cube`.

* `FieldBounds.cubePair`: the bounds `eq:cube-field` of a field on `□^{∼4}` at the background `U` are those at the
  configuration of the pair `(U|_{□₀}, J)`, which is `U` on the bonds of `□₀ ⊃ □^{∼4}` (`FieldBounds.congr_config`).
* `KCube_background`: the gauge of the cube at the background (`cube_data_background`) is chosen before the field; for
  every field `𝓗` with `eq:cube-field` at `η` the data of the cube (`CubeTermsData`) are those of the background with
  `A' = 0`, the function `ζ_□` of the partition (`seqZeta_cubeZetaHyp`), and `𝓗`, and `KCube_bound` gives
  `eq:constituent-cube` at `η`. With `η = η_□` from `fieldBounds_cube` this is the step of the core. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The bounds of a field at the background are those at the pair of the cube** (see the module documentation). -/
theorem FieldBounds.cubePair {S : SeqDom} {m : ℕ} (hm : m ≤ S.k) (k : Fin 4 → Fin (stepQ S m)) {j : ℕ}
    {U : Config N (SequenceAverages.N0 S)} {J : XBonds S (cube0 S m k) → Mat} {β h : ℝ}
    {H : Form1 N (SequenceAverages.N0 S)} (hN : 4 * (S.L ^ j + 2) < SequenceAverages.N0 S)
    (hF : FieldBounds S (cube4 S m k) j U β h H) :
    FieldBounds S (cube4 S m k) j
      (pairConfig S (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U) J)) β h H := by
  rw [cubeMkPair_zero]
  refine hF.congr_config hN fun μ x hx => ?_
  have hsub : ∀ y, y ∈ fineSet S (cube4 S m k) → y ∈ fineSet S (cube0 S m k) :=
    fun y hy => cube4_sub_cube0 S hm k hy
  have hx0 : (μ, x) ∈ supportBondSet S (fineSet S (cube0 S m k)) := ⟨hsub x hx.1, hsub _ hx.2⟩
  exact (configValue_on S (restrictSupport S (fineSet S (cube0 S m k)) U) hx0).symm


/-- **The gauge of a cube at the background** (the conclusion of `cube_data_background`): the chart `c` and the gauge `g`
of the cube with `g.w = c.w`, the decomposition `w = w_rw_c`, the representative `(U|_{□₀}, J(U)|_{□₀})` with `A' = 0`,
the bounds `eq:cube-gauge` of `𝔥` on `□^{∼4}`, `U^Θ = e^{ia₀𝔥}` on the bonds of `□₀`, `Θ ∈ G`, and `𝔥 ∈ 𝔤`. -/
structure BgCube {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (U : Config N (SequenceAverages.N0 S)) (αb C₁₇ : ℝ) (m : ℕ) (hm : m + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S m))
    (c : CubeChart Q m hm k) (g : CubeGauge Q m hm k αb αb (baseSite S m k)) : Prop where
  gw : ∀ q U' A', g.w q U' A' = c.w q U'
  dec : ∀ q U' A', CubePairRep Q (m + 1) hm (cube0 S m k) αb αb q U' A' →
    ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
      ∀ x ∈ fineSet S (cube0 S m k), g.w q U' A' x = wr x * wc x ∧
        ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))
  rep : CubePairRep Q (m + 1) hm (cube0 S m k) αb αb
    (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
      (restrictForm S (cube0 S m k) (current (aC S) hG U)))
    (restrictSupport S (fineSet S (cube0 S m k)) U) 0
  h1 : sp S.L S.k (m + 1) * sup1On S (cube4 S m k)
      (g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
        (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0) ≤
    C₁₇ * (S.L : ℝ) ^ S.mM * αb
  h2 : sp S.L S.k (m + 1) ^ 2 * supGradOn S (cube4 S m k) (fun _ _ => 1)
      (g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
        (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0) ≤
    C₁₇ * (S.L : ℝ) ^ S.mM * αb
  h3 : sp S.L S.k (m + 1) ^ 2 * holderGradOn S (cube4 S m k) (m + 1) (fun _ _ => 1) Q.βd
      (g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
        (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0) ≤
    C₁₇ * (S.L : ℝ) ^ S.mM * αb
  land : landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k)) (fun _ _ => 1)
      (fun _ => 1) (g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
        (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0) ≤
    C₁₇ * (S.L : ℝ) ^ S.mM * αb
  gauge : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k)) μ →
    (pairConfig S (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
        (restrictForm S (cube0 S m k) (current (aC S) hG U)))).gauge
      (cubeTheta g (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
        (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0)
      μ x =
    expU ((Complex.I * aC S) • g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
        (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0
      μ x)
  theta : ∀ x, cubeTheta g (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
        (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0 x ∈
      G.carrier
  lie : ∀ μ y, g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
        (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0 μ y ∈
      G.lie

/-- **The gauges of the cubes at the background exist** (`cube_data_background`). -/
theorem bgCube_exists (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₁₁ C₁₇ cbg : ℝ, 0 < c₁₁ ∧ 0 < C₁₇ ∧ 0 < cbg ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      2 * S.L ≤ S.R * S.L ^ S.mM → 0 ≤ Q.βd → Q.βd ≤ P₀.βb →
    ∀ {W : Set (Site (SequenceAverages.N0 S))}, SupportCollar S W →
    ∀ (U : Config N (SequenceAverages.N0 S)), (∀ μ x, U μ x ∈ G.carrier) →
      RetainedBaseFieldBounds (S := S) hG W U Q.P.aV0 → CriticalField S hG U →
    ∀ αb : ℝ, 0 < αb → RetainedBaseFieldBounds (S := S) hG W U αb →
      (S.L : ℝ) ^ S.mM * (αb + αb) ≤ cbg → αb ≤ cbg → (S.L : ℝ) ^ 2 * αb ≤ cbg →
      (S.L : ℝ) ^ 2 * (Q.P.B₃ * (2 * αb)) ≤ cbg → Q.P.C_d' * (2 * αb) ≤ Q.P.aV1' → 2 * αb ≤ Q.P.aV1 →
      (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₁₁ → C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb)) ≤ 1 / 2 →
    ∀ (m : ℕ) (hn : m + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S m)), IsGood S m k →
    ∃ (c : CubeChart Q m hn k) (g : CubeGauge Q m hn k αb αb (baseSite S m k)), BgCube Q U αb C₁₇ m hn k c g := by
  obtain ⟨c₁₁, C₁₇, cbg, hc₁₁, hC₁₇, hcbg, hBG⟩ := cube_data_background G hG hGc hconn hN R₀ hL11 P₀ hP₀
  refine ⟨c₁₁, C₁₇, cbg, hc₁₁, hC₁₇, hcbg, fun S Q hSL hSame hϱ hM h10 hRM hβd0 hβdb W hW U hUG hreg hcrit αb hαb hregα
    hb1 hb2 hb3 hb4 hb5 hb6 hc11 hc17 m hn k hgood => ?_⟩
  obtain ⟨c, g, hgw, hdec, hq, hh1, hh2, hh3, hland, hgauge, hΘ, h𝔥⟩ := hBG S Q hSL hSame hϱ hM h10 hRM hβd0 hβdb hW U hUG
    hreg hcrit αb hαb hregα hb1 hb2 hb3 hb4 hb5 hb6 hc11 hc17 m hn k hgood
  exact ⟨c, g, ⟨hgw, hdec, hq, hh1, hh2, hh3, hland, hgauge, hΘ, h𝔥⟩⟩

open Classical in
/-- **`eq:constituent-cube` at the background** (see the module documentation), for a gauge of the cube with the
properties `BgCube`. -/
theorem KCube_background (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p) (hδp : 0 < δp)
    (hCt : 0 < Ct) (hCs : 1 ≤ Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) :
    ∃ (c₀ a C C₂₀ c₁₅ CM : ℝ) (pns : ℕ), 0 < c₀ ∧ 0 < a ∧ 0 < C ∧ 0 < C₂₀ ∧ 0 < c₁₅ ∧ 0 < CM ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → 10 * S.L ^ S.mM < S.L ^ S.mT →
      Q.βd = β → β ≤ P₀.βb → 6 ≤ S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)) (αb C₁₇ : ℝ), 0 < αb → 0 ≤ C₁₇ →
      (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₀ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))) ≤ 1 →
    ∀ (m : ℕ) (hm : m + 1 ≤ S.k), 1 ≤ m → ∀ (k : Fin 4 → Fin (stepQ S m)) (hgood : IsGood S m k)
      (c : CubeChart Q m hm k) (g : CubeGauge Q m hm k αb αb (baseSite S m k)), BgCube Q U αb C₁₇ m hm k c g →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      4 * (S.L ^ m + 2) < SequenceAverages.N0 S → FieldBounds S (cube4 S m k) m U Q.βd η H →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k), 27 ≤ S.R → S.Ω (n + 2) = ∅ → 15 ≤ S.L →
    ∀ (OD : OldTermData S n) (hDm : m < n + 1)
      (E : ℕ → TermFamily (N := N) S) (βw : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      (c₀' : ∀ j (hj : j ≤ S.k), ZoneChart S Q (cube0 S m k) j hj)
      (c_u : ∀ j (hj : j ≤ S.k), ZoneChart S Q univ j hj),
      C ≤ (S.L : ℝ) ^ S.mM → 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
      (∀ j ≤ m, 32 * (ngR S m j * sp S.L S.k j) ≤ ellT S.L S.mT) →
      (∀ j ≤ m, 3 * stepSide S m + sp S.L S.k j ≤ ellT S.L S.mT / 2) →
    ∀ {α₀ α₁ E₀ κ Bβ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a → 0 < E₀ → 0 ≤ Bβ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ (T : ∀ j : ℕ, OldFamily (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T j).E) →
    ∀ (βj ℓr : ℕ → ℝ),
      (∀ j (hj : j ≤ S.k), Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q hj (c_u j hj) (T j) (βj j) (ℓr j)) →
      (∀ j, 32 * (ngR S m j * sp S.L S.k j) ≤ ℓr j) → (∀ j, βw j = (N : ℝ) * βj j) →
      (∀ j, 1 ≤ j → j + OD.Nt ≤ m → |βw j| ≤ Bβ) →
      C * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ 1 →
      (∀ j, 1 ≤ j → j + OD.Nt ≤ m →
        C * (sp S.L S.k j / sp S.L S.k m) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ min α₀ α₁) →
      (S.L : ℝ) ^ OD.Nt ≤ S.L / min α₀ α₁ →
      ‖KCube Q OD E βw ⟨m, hDm⟩ ⟨k, hgood⟩ cZ
          (g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0)
          (cubeTheta g (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0)
          H‖ ≤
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
    fun S Q hSL hSame hϱ hM h10 hβd hβb hM6 U αb C₁₇ hαb hC₁₇ hsm h16 m hm hm1 k hgood c g hB
      H η hη hHl hN4 hF n hn hR hΩ hL OD hDm E βw cZ c₀' c_u hCM_M hδM hℓ hsmall α₀ α₁ E₀ κ Bβ hα₀ hα₁
      hα₀a hα₁a hE₀ hBβp hκ hCM' T hET βj ℓr hRef hℓr hβw hBβ hC1 hC2 hNt => ?_⟩
  have hβP : Q.P.βb = P₀.βb := hSame.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hβdb : Q.βd ≤ P₀.βb := hβd ▸ hβb
  let D : CubeTermsData hG R₀ P₀ c₀ :=
    { S := S, Q := Q, hSL := hSL, hSame := hSame, hϱ := hϱ, hM := hM, hβd := hβP ▸ hβdb, h10 := h10, hM6 := hM6,
      m := m, hm := hm, hm1 := hm1, k := k, c := c, cζ := cζ,
      ζ := zetaSite (S := S) (n := n) (some ⟨⟨m, hDm⟩, ⟨k, hgood⟩⟩),
      hζ := hZ S n (by omega) hM6 ⟨m, hDm⟩ ⟨k, hgood⟩,
      α₀' := αb, α₁' := αb, hα₀' := hαb.le, hα₁' := hαb.le, hsm := hsm, C₁₇ := C₁₇, g := g, hgw := hB.gw,
      hC₁₇ := hC₁₇, h16 := h16, hdec := hB.dec,
      U := restrictSupport S (fineSet S (cube0 S m k)) U,
      J := restrictForm S (cube0 S m k) (current (aC S) hG U), A' := 0, hq := hB.rep,
      hh1 := hB.h1, hh2 := hB.h2, hh3 := hB.h3, hland := hB.land, hgauge := hB.gauge,
      H := H, η := η, hη := hη, hHl := hHl,
      hH := FieldBounds.cubePair (by omega) k (by omega) hF }
  exact hK D hβd rfl hn hR hΩ hL OD hDm hgood rfl E βw cZ c₀' c_u hCM_M hδM hℓ hsmall hα₀ hα₁ hα₀a hα₁a hE₀ hBβp
    hκ hCM' T hET βj ℓr hRef hℓr hβw hBβ hC1 hC2 hNt

end RetainedSmallField
end CoreLean
