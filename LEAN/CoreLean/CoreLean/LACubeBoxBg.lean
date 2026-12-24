module

public import CoreLean.BoxDivision2
public import CoreLean.BoxDivision3
public import CoreLean.LACubeReal
public import CoreLean.LACubeBg

@[expose] public section

/-! # The term of a box in the gauge of a cube at the background

BALABAN_CORE.tex, proof of `prop:localised-action`(i): "In `eq:box-division` the term of an index `□` vanishes unless `□`
is a cube of some `𝒢_l` whose function does not vanish at some site of `Z_τ`, and then it is `w_τ𝖼^{Z_τ}_τ` in the
gauge of `□`, by `eq:cube-box-real` and Lemma `lem:term-geometry`(iv)."

`cube_box_identity_bg`: for a cube with a gauge `BgCube` at the background `U` and a real field `𝓗` with the bounds
`eq:cube-field` on `□^{∼4}`, the data of the cube (`CubeTermsData`) are built as in `KCube_background`, and
`cube_terms_box_real` gives `𝖼^Z = ∫₀¹∂_r F^Z(e^{ia₀(t + rζ_□)𝓗}𝐔|_Z)|₀ dt` at the configuration `𝐔` of the pair of the
cube; this configuration is `U` on the bonds of `□₀ ⊃ Z` (`configValue_on`), and `F^Z` reads the bonds of `Z` only
(`boxF_congr`, with the invariance `invReal_term`), so the same holds with `U` in the place of `𝐔`: the summand of
`box_division_term` of the index `□` at the background. -/

open Set
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`eq:cube-box-real` at the background** (see the module documentation). -/
theorem cube_box_identity_bg (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct rB c' : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < rB ∧ 0 < c' ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
      (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM), 10 * S.L ^ S.mM < S.L ^ S.mT →
      Q.βd ≤ Q.P.βb → 6 ≤ S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)) (αb C₁₇ : ℝ), 0 < αb → 0 ≤ C₁₇ →
      (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₀ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))) ≤ 1 →
    ∀ (m : ℕ) (hm : m + 1 ≤ S.k), 1 ≤ m → ∀ (k : Fin 4 → Fin (stepQ S m)) (hgood : IsGood S m k)
      (c : CubeChart Q m hm k) (g : CubeGauge Q m hm k αb αb (baseSite S m k)), BgCube Q U αb C₁₇ m hm k c g →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lie) →
      4 * (S.L ^ m + 2) < SequenceAverages.N0 S → FieldBounds S (cube4 S m k) m U Q.βd η H →
    ∀ {n : ℕ} (hDm : m < n + 1), n ≤ S.k →
    ∀ {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ m) {m' : ℕ} (_ : j ≤ m') (_ : m' ≤ m)
      {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m') Z → Z ⊆ cube4 S m k →
    ∀ (cZ : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hm))) {X : Set (Tor (ellT S.L S.mT))},
      IsLocDomain S j X → (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m' / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ 1 →
      Cct * (sp S.L S.k j / sp S.L S.k m) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ min α₀ α₁ →
    ∀ rZ : ℝ, Cct * (sp S.L S.k j / sp S.L S.k m) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) < rZ → rZ ≤ rB →
      rZ ≤ c' * min α₀ α₁ →
      boxInt Q Z (hjn.trans (Nat.le_of_succ_le hm)) (nearTerm cZ T.E X z)
          (g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0)
          (cubeAp S m k (cubeTheta g (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0) H)
          (cubeFieldA S (cubeTheta g (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0)
            (zetaSite (S := S) (n := n) (some ⟨⟨m, hDm⟩, ⟨k, hgood⟩⟩)) H) =
        ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF Q Z j (hjn.trans (Nat.le_of_succ_le hm)) rZ
          (nearTerm cZ T.E X z) (expMul (aC S) (fun ν y =>
            ((t + r * zetaSite (S := S) (n := n) (some ⟨⟨m, hDm⟩, ⟨k, hgood⟩⟩) y : ℝ) : ℂ) • H ν y) U)) 0 := by
  obtain ⟨cζ, hcζ, hZζ⟩ := seqZeta_cubeZetaHyp
  obtain ⟨c₀, a, Cct, rB, c', hc₀, ha, hCct, hrB, hc', hBR⟩ :=
    cube_terms_box_real G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨aI, cI, rI, haI, hcI, hrI, hIT⟩ := invReal_term G hG hGc hconn R₀ P₀ hP₀
  refine ⟨c₀, min a aI, Cct, min rB rI, min c' cI, hc₀, lt_min ha haI, hCct, lt_min hrB hrI, lt_min hc' hcI,
    fun S Q hSL hSame hϱ hM h10 hβd hM6 U αb C₁₇ hαb hC₁₇ hsm h16 m hm hm1 k hgood c g hB H η hη hHr hN4 hF n hDm hnk
      j hj1 hjn m' hjm hmm Z hZm hZ4 cZ X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz hC1 hC2 rZ hrZ1 hrZ2
      hrZ3 => ?_⟩
  have hmin : 0 ≤ min α₀ α₁ := (lt_min hα₀ hα₁).le
  let D : CubeTermsData hG R₀ P₀ c₀ :=
    { S := S, Q := Q, hSL := hSL, hSame := hSame, hϱ := hϱ, hM := hM, hβd := hβd, h10 := h10, hM6 := hM6,
      m := m, hm := hm, hm1 := hm1, k := k, c := c, cζ := cζ,
      ζ := zetaSite (S := S) (n := n) (some ⟨⟨m, hDm⟩, ⟨k, hgood⟩⟩),
      hζ := hZζ S n hnk hM6 ⟨m, hDm⟩ ⟨k, hgood⟩,
      α₀' := αb, α₁' := αb, hα₀' := hαb.le, hα₁' := hαb.le, hsm := hsm, C₁₇ := C₁₇, g := g, hgw := hB.gw,
      hC₁₇ := hC₁₇, h16 := h16, hdec := hB.dec,
      U := restrictSupport S (fineSet S (cube0 S m k)) U,
      J := restrictForm S (cube0 S m k) (current (aC S) hG U), A' := 0, hq := hB.rep,
      hh1 := hB.h1, hh2 := hB.h2, hh3 := hB.h3, hland := hB.land, hgauge := hB.gauge,
      H := H, η := η, hη := hη, hHl := fun μ x => G.lie_subset_lieC (hHr μ x),
      hH := FieldBounds.cubePair (by omega) k (by omega) hF }
  obtain ⟨-, hid⟩ := hBR D (fun _ => G.zero_mem_lie) hHr hj1 hjn hjm hmm hZm hZ4 cZ hXl hfarX hα₀ hα₁
    (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T z hz hC1 hC2 rZ hrZ1
    (hrZ2.trans (min_le_left _ _)) (hrZ3.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmin))
  refine hid.trans ?_
  -- `F^Z` reads the bonds of `Z`, where the configuration of the pair is `U`
  have hmk : m' ≤ S.k := by omega
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z := isCubeUnion_lower S hmk (by omega) hZm
  have hinv := (hIT S Q hSL hSame hϱ hM hβd (n := m') hmk hj1 (by omega) hZj cZ hXl hfarX hα₀ hα₁
    (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) T z hz).mono
    (le_min (hrZ2.trans (min_le_right _ _)) (hrZ3.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmin)))
  obtain ⟨hcol, hRM, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1
    (hjn.trans (Nat.le_of_succ_le hm)) hZj
  have hsub04 := cube4_sub_cube0 S (Nat.le_of_succ_le hm) k
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine congrArg (fun F : ℝ → ℂ => deriv F 0) (funext fun r => ?_)
  refine boxF_congr hinv hcol hRM fun b hb => ?_
  have hb0 : (b.1, b.2) ∈ supportBondSet S (fineSet S (cube0 S m k)) :=
    ⟨hsub04 (hZ4 hb.1), hsub04 (hZ4 hb.2)⟩
  show expU _ * pairConfig S (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
      (restrictForm S (cube0 S m k) (current (aC S) hG U))) b.1 b.2 = expU _ * U b.1 b.2
  rw [cubeMkPair_zero]
  exact congrArg _ (configValue_on S (restrictSupport S (fineSet S (cube0 S m k)) U) hb0)

/-- **`eq:cube-box-real` at the background, for an action term** (see the module documentation). -/
theorem cube_box_identity_bg_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct rB : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < rB ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L) (hSame : Q.P.SameNumbers P₀)
      (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM), 10 * S.L ^ S.mM < S.L ^ S.mT →
      Q.βd ≤ Q.P.βb → 6 ≤ S.L ^ S.mM →
    ∀ (U : Config N (SequenceAverages.N0 S)) (αb C₁₇ : ℝ), 0 < αb → 0 ≤ C₁₇ →
      (S.L : ℝ) ^ S.mM * (αb + αb) ≤ c₀ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (αb + αb))) ≤ 1 →
    ∀ (m : ℕ) (hm : m + 1 ≤ S.k), 1 ≤ m → ∀ (k : Fin 4 → Fin (stepQ S m)) (hgood : IsGood S m k)
      (c : CubeChart Q m hm k) (g : CubeGauge Q m hm k αb αb (baseSite S m k)), BgCube Q U αb C₁₇ m hm k c g →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lie) →
      4 * (S.L ^ m + 2) < SequenceAverages.N0 S → FieldBounds S (cube4 S m k) m U Q.βd η H →
    ∀ {n : ℕ} (hDm : m < n + 1), n ≤ S.k →
    ∀ {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ m) {m' : ℕ} (_ : j ≤ m') (_ : m' ≤ m)
      {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m') Z → Z ⊆ cube4 S m k →
    ∀ (cZ : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hm))) (z : Site (SequenceAverages.N0 S)),
      (∀ p ∈ actSet S j z, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m' / 2 ≤ dist p w) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ 1 →
      Cct * (sp S.L S.k j / sp S.L S.k m) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ min α₀ α₁ →
    ∀ rZ : ℝ, Cct * (sp S.L S.k j / sp S.L S.k m) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) < rZ → rZ ≤ rB →
      boxInt Q Z (hjn.trans (Nat.le_of_succ_le hm)) (fun B => actionW (hBase S.L j z) (zoneE cZ (dataL hG _ B)))
          (g.h (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0)
          (cubeAp S m k (cubeTheta g (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0) H)
          (cubeFieldA S (cubeTheta g (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
            (restrictForm S (cube0 S m k) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k)) U) 0)
            (zetaSite (S := S) (n := n) (some ⟨⟨m, hDm⟩, ⟨k, hgood⟩⟩)) H) =
        ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF Q Z j (hjn.trans (Nat.le_of_succ_le hm)) rZ
          (fun B => actionW (hBase S.L j z) (zoneE cZ (dataL hG _ B))) (expMul (aC S) (fun ν y =>
            ((t + r * zetaSite (S := S) (n := n) (some ⟨⟨m, hDm⟩, ⟨k, hgood⟩⟩) y : ℝ) : ℂ) • H ν y) U)) 0 := by
  obtain ⟨cζ, hcζ, hZζ⟩ := seqZeta_cubeZetaHyp
  obtain ⟨c₀, a, Cct, rB, hc₀, ha, hCct, hrB, hBR⟩ :=
    cube_terms_box_real_action G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨r₃, hr₃, hAI⟩ := invReal_action G hG hGc hconn R₀ P₀ hP₀
  have hCd := P₀.one_le_C_d
  have hCd' := P₀.C_d'_pos
  have haV1' := P₀.aV1'_pos
  refine ⟨c₀, a, Cct, min rB (min r₃ (P₀.C_d * (P₀.aV1' / P₀.C_d'))), hc₀, ha, hCct,
    lt_min hrB (lt_min hr₃ (by positivity)),
    fun S Q hSL hSame hϱ hM h10 hβd hM6 U αb C₁₇ hαb hC₁₇ hsm h16 m hm hm1 k hgood c g hB H η hη hHr hN4 hF n hDm hnk
      j hj1 hjn m' hjm hmm Z hZm hZ4 cZ z hfar α₀ α₁ hα₀ hα₁ hα₀a hα₁a hC1 hC2 rZ hrZ1 hrZ2 => ?_⟩
  let D : CubeTermsData hG R₀ P₀ c₀ :=
    { S := S, Q := Q, hSL := hSL, hSame := hSame, hϱ := hϱ, hM := hM, hβd := hβd, h10 := h10, hM6 := hM6,
      m := m, hm := hm, hm1 := hm1, k := k, c := c, cζ := cζ,
      ζ := zetaSite (S := S) (n := n) (some ⟨⟨m, hDm⟩, ⟨k, hgood⟩⟩),
      hζ := hZζ S n hnk hM6 ⟨m, hDm⟩ ⟨k, hgood⟩,
      α₀' := αb, α₁' := αb, hα₀' := hαb.le, hα₁' := hαb.le, hsm := hsm, C₁₇ := C₁₇, g := g, hgw := hB.gw,
      hC₁₇ := hC₁₇, h16 := h16, hdec := hB.dec,
      U := restrictSupport S (fineSet S (cube0 S m k)) U,
      J := restrictForm S (cube0 S m k) (current (aC S) hG U), A' := 0, hq := hB.rep,
      hh1 := hB.h1, hh2 := hB.h2, hh3 := hB.h3, hland := hB.land, hgauge := hB.gauge,
      H := H, η := η, hη := hη, hHl := fun μ x => G.lie_subset_lieC (hHr μ x),
      hH := FieldBounds.cubePair (by omega) k (by omega) hF }
  obtain ⟨-, hid⟩ := hBR D (fun _ => G.zero_mem_lie) hHr hj1 hjn hjm hmm hZm hZ4 cZ z hfar hα₀ hα₁ hα₀a hα₁a hC1 hC2
    rZ hrZ1 (hrZ2.trans (min_le_left _ _))
  refine hid.trans ?_
  -- `F^Z` reads the bonds of `Z`, where the configuration of the pair is `U`
  have hmk : m' ≤ S.k := by omega
  have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z := isCubeUnion_lower S hmk (by omega) hZm
  have hCdQ : Q.P.C_d * cubeEps S Q = P₀.C_d * (P₀.aV1' / P₀.C_d') := by
    unfold cubeEps
    rw [hSame.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.1, hSame.2.2.2.2.2.2.2.2.2.1]
  have hinv := (hAI S Q hSL hSame hϱ hM hj1 (hjn.trans (Nat.le_of_succ_le hm)) hZj cZ (hBase S.L j z)
    (corner_of_far S z hfar)).mono
      (le_min (hrZ2.trans ((min_le_right _ _).trans (min_le_left _ _)))
        (by rw [hCdQ]; exact hrZ2.trans ((min_le_right _ _).trans (min_le_right _ _))))
  obtain ⟨hcol, hRM, -⟩ := zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hj1
    (hjn.trans (Nat.le_of_succ_le hm)) hZj
  have hsub04 := cube4_sub_cube0 S (Nat.le_of_succ_le hm) k
  refine intervalIntegral.integral_congr fun t _ => ?_
  refine congrArg (fun F : ℝ → ℂ => deriv F 0) (funext fun r => ?_)
  refine boxF_congr hinv hcol hRM fun b hb => ?_
  have hb0 : (b.1, b.2) ∈ supportBondSet S (fineSet S (cube0 S m k)) :=
    ⟨hsub04 (hZ4 hb.1), hsub04 (hZ4 hb.2)⟩
  show expU _ * pairConfig S (cubeMkPair m k 0 (restrictSupport S (fineSet S (cube0 S m k)) U)
      (restrictForm S (cube0 S m k) (current (aC S) hG U))) b.1 b.2 = expU _ * U b.1 b.2
  rw [cubeMkPair_zero]
  exact congrArg _ (configValue_on S (restrictSupport S (fineSet S (cube0 S m k)) U) hb0)

end RetainedSmallField
end CoreLean
