module

public import CoreLean.CubeReal3
public import CoreLean.CubeAsm2

@[expose] public section

/-! # `lem:cube-terms`(ii) at a representative

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`(ii): "If `𝐔` is a gauge field and `𝓗` has its values in `𝔤`, then for
`t ∈ [0, 1]` and real `τ` with `|τ| ⩽ 1` the gauge field `e^{ia₀(t + τζ_□)𝓗}𝐔` on the bonds of `Z` is small on `Z` in
the gauge `Θ`, and `𝖼^Z_𝖥 = ∫₀¹ ∂/∂τ F^Z(e^{ia₀(t + τζ_□)𝓗}𝐔|_Z)|_{τ=0} dt` (`eq:cube-box-real`)."

`cube_terms_ii` (for a term), `cube_terms_ii_action` (for an action term): in the setting of `cube_terms_i`, for a gauge
field `𝐔 = e^{ia₀A'}U` (`A'` with values in `𝔤`) and `𝓗` with values in `𝔤`: `Θ` and `𝔥` are real
(`lem:covariant-gauge`(i), `CubeGauge.real`), and `cube_real_small`, `cube_box_real` give the smallness in the gauge `Θ`
and the identity, with the radius `r_Z` of `F^Z` in `(C_cth(η + γ₀), min(r_B, c'𝗆)]`.
* `cube_terms_ii`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:cube-terms`(ii) at a representative, for a term** (see the module documentation). -/
theorem cube_terms_ii (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct rB c' : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < rB ∧ 0 < c' ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → 10 * S.L ^ S.mM < S.L ^ S.mT → 6 ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k), 1 ≤ n →
    ∀ (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k) {cζ : ℝ}
      (ζ : Site (SequenceAverages.N0 S) → ℝ), CubeZetaHyp S n k cζ ζ → ∀ {α₀' α₁' : ℝ}, 0 ≤ α₀' → 0 ≤ α₁' →
      (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀ →
    ∀ (C₁₇ : ℝ) (g : CubeGauge Q n hn k α₀' α₁' (baseSite S n k)), (∀ q U A', g.w q U A' = c.w q U) →
      0 ≤ C₁₇ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1 →
      (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' q U A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S n k), g.w q U A' x = wr x * wc x ∧
            ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) →
    ∀ (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J A' : XBonds S (cube0 S n k) → Mat),
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' (cubeMkPair n k A' U J) U A' → (∀ b, A' b ∈ G.lie) →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) (g.h (cubeMkPair n k A' U J) U A') ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S (cubeMkPair n k A' U J)).gauge (cubeTheta g (cubeMkPair n k A' U J) U A') μ x =
          expU ((Complex.I * aC S) • g.h (cubeMkPair n k A' U J) U A' μ x)) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lie) →
      FieldBounds S (cube4 S n k) n (pairConfig S (cubeMkPair n k A' U J)) Q.βd η H →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube4 S n k →
    ∀ (cZ : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hn))) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 →
      Cct * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁ →
    ∀ rZ : ℝ, Cct * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') < rZ → rZ ≤ rB →
      rZ ≤ c' * min α₀ α₁ →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ τ : ℝ, |τ| ≤ 1 →
        SmallInGauge Q Z j (hjn.trans (Nat.le_of_succ_le hn)) rZ
          (expMul (aC S) (fun ν y => ((t + τ * ζ y : ℝ) : ℂ) • H ν y) (pairConfig S (cubeMkPair n k A' U J)))
          (cubeTheta g (cubeMkPair n k A' U J) U A')
          (boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) (g.h (cubeMkPair n k A' U J) U A')
            ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H +
              (τ : ℂ) • cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H))) ∧
      boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm cZ T.E X z) (g.h (cubeMkPair n k A' U J) U A')
          (cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H)
          (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H) =
        ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF Q Z j (hjn.trans (Nat.le_of_succ_le hn)) rZ (nearTerm cZ T.E X z)
          (expMul (aC S) (fun ν y => ((t + r * ζ y : ℝ) : ℂ) • H ν y)
            (pairConfig S (cubeMkPair n k A' U J)))) 0 := by
  classical
  obtain ⟨c₀S, Ccu, hc₀S, hCcu, hSet⟩ := cube_terms_setting G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨cCG, hcCG, hCG⟩ := covariant_gauge_statement G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨Cr, hCr, hRS⟩ := cube_real_small G hG hGc R₀ P₀ hP₀
  obtain ⟨aR, CR, rB, c', haR, hCR, hrB, hc', hBR⟩ := cube_box_real G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min c₀S cCG, aR, Cr + CR, rB, c', lt_min hc₀S hcCG, haR, by positivity, hrB, hc', ?_⟩
  intro S Q hSL hSame hϱ hM hβd h10 hM6 n hn hn1 k c cζ ζ hζ α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16 hdec U J A' hq hA'r
    hh1 hh2 hgauge H η hη hHr hH j hj1 hjn m hjm hmn Z hZm hZ4 cZ X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz
    hC1 hC2 rZ hrZ hrZB hrZc
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set γ₀ := C₁₇ * (S.L : ℝ) ^ S.mM * α₀' with hγ₀def
  have hγ₀ : 0 ≤ γ₀ := by positivity
  have hαγ : 0 < η + γ₀ := by positivity
  have hr0 : 0 ≤ sp S.L S.k j / sp S.L S.k n * (η + γ₀) := by positivity
  -- the setting
  obtain ⟨hΘC, hΘK, -, -⟩ := hSet S Q hSL hSame hϱ hM h10 hM6 n hn hn1 k c hα₀' hα₁' (hsm.trans (min_le_left _ _))
    C₁₇ g hgw hC₁₇ h16 hdec _ U A' hq hh1 hh2 (fun μ x hx => hgauge μ x hx) H η hH
  have hhalf : C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')) ≤ 1 / 2 := by linarith only [h16, hC₁₇]
  have hCGk := hCG S Q hSL hSame hϱ hM h10 n hn hα₀' hα₁' (hsm.trans (min_le_right _ _)) k C₁₇ g hC₁₇ hhalf hdec
  have hΘG : ∀ x, cubeTheta g (cubeMkPair n k A' U J) U A' x ∈ G.carrier := hCGk.2.1 _ U A' hq hA'r
  have hhr : ∀ μ x, g.h (cubeMkPair n k A' U J) U A' μ x ∈ G.lie := (g.real _ U A' hq hA'r).2
  have hHs : sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η := hH.sup
  have hsub := cube4_sub_cube0 S (Nat.le_of_succ_le hn) k
  have hU4 : ∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ →
      (pairConfig S (cubeMkPair n k A' U J)).gauge (cubeTheta g (cubeMkPair n k A' U J) U A') μ x =
        expU ((Complex.I * aC S) • g.h (cubeMkPair n k A' U J) U A' μ x) := fun μ x hx =>
    hgauge μ x ⟨hsub hx.1, hsub hx.2⟩
  have hCr1 : Cr * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith only [hCR] : Cr ≤ Cr + CR) hαγ.le).trans hC1
  have hCrr : Cr * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) < rZ := by
    have := mul_le_mul_of_nonneg_right (by linarith only [hCR] : Cr ≤ Cr + CR) hr0
    linarith only [this, hrZ]
  have hCR1 : CR * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith only [hCr] : CR ≤ Cr + CR) hαγ.le).trans hC1
  have hCR2 : CR * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) ≤ min α₀ α₁ := by
    have := mul_le_mul_of_nonneg_right (by linarith only [hCr] : CR ≤ Cr + CR) hr0
    nlinarith only [this, hC2]
  have hCRr : CR * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) < rZ := by
    have := mul_le_mul_of_nonneg_right (by linarith only [hCr] : CR ≤ Cr + CR) hr0
    linarith only [this, hrZ]
  refine ⟨fun t ht τ hτ => ?_, ?_⟩
  · exact hRS S Q hSL hSame hϱ hM hM6 hn k ζ hζ hj1 hjn hjm hmn hZm hZ4 _ hΘG hΘC hΘK _ H hhr hHr _ hU4 hη hγ₀ hh1 hHs
      hCr1 rZ hCrr t ht τ hτ
  · exact hBR S Q hSL hSame hϱ hM hβd hM6 hn k ζ hζ hj1 hjn hjm hmn hZm hZ4 cZ hXl hfarX hα₀ hα₁ hα₀a hα₁a T z hz _ hΘG
      hΘC hΘK _ H hhr hHr _ hU4 hη hγ₀ hh1 hHs hCR1 hCR2 rZ hCRr hrZB hrZc

/-- **`lem:cube-terms`(ii) at a representative, for an action term** (see the module documentation). -/
theorem cube_terms_ii_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct rB : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < rB ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → 10 * S.L ^ S.mM < S.L ^ S.mT → 6 ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k), 1 ≤ n →
    ∀ (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k) {cζ : ℝ}
      (ζ : Site (SequenceAverages.N0 S) → ℝ), CubeZetaHyp S n k cζ ζ → ∀ {α₀' α₁' : ℝ}, 0 ≤ α₀' → 0 ≤ α₁' →
      (S.L : ℝ) ^ S.mM * (α₀' + α₁') ≤ c₀ →
    ∀ (C₁₇ : ℝ) (g : CubeGauge Q n hn k α₀' α₁' (baseSite S n k)), (∀ q U A', g.w q U A' = c.w q U) →
      0 ≤ C₁₇ → 16 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) ≤ 1 →
      (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' q U A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S n k), g.w q U A' x = wr x * wc x ∧
            ‖((wc x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁'))) →
    ∀ (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J A' : XBonds S (cube0 S n k) → Mat),
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' (cubeMkPair n k A' U J) U A' → (∀ b, A' b ∈ G.lie) →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) (g.h (cubeMkPair n k A' U J) U A') ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S (cubeMkPair n k A' U J)).gauge (cubeTheta g (cubeMkPair n k A' U J) U A') μ x =
          expU ((Complex.I * aC S) • g.h (cubeMkPair n k A' U J) U A' μ x)) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lie) →
      FieldBounds S (cube4 S n k) n (pairConfig S (cubeMkPair n k A' U J)) Q.βd η H →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube4 S n k →
    ∀ (cZ : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hn))) (z : Site (SequenceAverages.N0 S)),
      (∀ p ∈ actSet S j z, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist p w) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 →
      Cct * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁ →
    ∀ rZ : ℝ, Cct * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') < rZ → rZ ≤ rB →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ τ : ℝ, |τ| ≤ 1 →
        SmallInGauge Q Z j (hjn.trans (Nat.le_of_succ_le hn)) rZ
          (expMul (aC S) (fun ν y => ((t + τ * ζ y : ℝ) : ℂ) • H ν y) (pairConfig S (cubeMkPair n k A' U J)))
          (cubeTheta g (cubeMkPair n k A' U J) U A')
          (boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) (g.h (cubeMkPair n k A' U J) U A')
            ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H +
              (τ : ℂ) • cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H))) ∧
      boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE cZ (dataL hG _ B))) (g.h (cubeMkPair n k A' U J) U A')
          (cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H)
          (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H) =
        ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => boxF Q Z j (hjn.trans (Nat.le_of_succ_le hn)) rZ
          (fun B => actionW (hBase S.L j z) (zoneE cZ (dataL hG _ B)))
          (expMul (aC S) (fun ν y => ((t + r * ζ y : ℝ) : ℂ) • H ν y)
            (pairConfig S (cubeMkPair n k A' U J)))) 0 := by
  classical
  obtain ⟨c₀S, Ccu, hc₀S, hCcu, hSet⟩ := cube_terms_setting G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨cCG, hcCG, hCG⟩ := covariant_gauge_statement G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨Cr, hCr, hRS⟩ := cube_real_small G hG hGc R₀ P₀ hP₀
  obtain ⟨aR, CR, rB, haR, hCR, hrB, hBR⟩ := cube_box_real_action G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min c₀S cCG, aR, Cr + CR, rB, lt_min hc₀S hcCG, haR, by positivity, hrB, ?_⟩
  intro S Q hSL hSame hϱ hM hβd h10 hM6 n hn hn1 k c cζ ζ hζ α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16 hdec U J A' hq hA'r
    hh1 hh2 hgauge H η hη hHr hH j hj1 hjn m hjm hmn Z hZm hZ4 cZ z hfarX α₀ α₁ hα₀ hα₁ hα₀a hα₁a
    hC1 hC2 rZ hrZ hrZB
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set γ₀ := C₁₇ * (S.L : ℝ) ^ S.mM * α₀' with hγ₀def
  have hγ₀ : 0 ≤ γ₀ := by positivity
  have hαγ : 0 < η + γ₀ := by positivity
  have hr0 : 0 ≤ sp S.L S.k j / sp S.L S.k n * (η + γ₀) := by positivity
  -- the setting
  obtain ⟨hΘC, hΘK, -, -⟩ := hSet S Q hSL hSame hϱ hM h10 hM6 n hn hn1 k c hα₀' hα₁' (hsm.trans (min_le_left _ _))
    C₁₇ g hgw hC₁₇ h16 hdec _ U A' hq hh1 hh2 (fun μ x hx => hgauge μ x hx) H η hH
  have hhalf : C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')) ≤ 1 / 2 := by linarith only [h16, hC₁₇]
  have hCGk := hCG S Q hSL hSame hϱ hM h10 n hn hα₀' hα₁' (hsm.trans (min_le_right _ _)) k C₁₇ g hC₁₇ hhalf hdec
  have hΘG : ∀ x, cubeTheta g (cubeMkPair n k A' U J) U A' x ∈ G.carrier := hCGk.2.1 _ U A' hq hA'r
  have hhr : ∀ μ x, g.h (cubeMkPair n k A' U J) U A' μ x ∈ G.lie := (g.real _ U A' hq hA'r).2
  have hHs : sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η := hH.sup
  have hsub := cube4_sub_cube0 S (Nat.le_of_succ_le hn) k
  have hU4 : ∀ μ x, x ∈ bondsOf (fineSet S (cube4 S n k)) μ →
      (pairConfig S (cubeMkPair n k A' U J)).gauge (cubeTheta g (cubeMkPair n k A' U J) U A') μ x =
        expU ((Complex.I * aC S) • g.h (cubeMkPair n k A' U J) U A' μ x) := fun μ x hx =>
    hgauge μ x ⟨hsub hx.1, hsub hx.2⟩
  have hCr1 : Cr * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith only [hCR] : Cr ≤ Cr + CR) hαγ.le).trans hC1
  have hCrr : Cr * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) < rZ := by
    have := mul_le_mul_of_nonneg_right (by linarith only [hCR] : Cr ≤ Cr + CR) hr0
    linarith only [this, hrZ]
  have hCR1 : CR * (η + γ₀) ≤ 1 := (mul_le_mul_of_nonneg_right (by linarith only [hCr] : CR ≤ Cr + CR) hαγ.le).trans hC1
  have hCR2 : CR * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) ≤ min α₀ α₁ := by
    have := mul_le_mul_of_nonneg_right (by linarith only [hCr] : CR ≤ Cr + CR) hr0
    nlinarith only [this, hC2]
  have hCRr : CR * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) < rZ := by
    have := mul_le_mul_of_nonneg_right (by linarith only [hCr] : CR ≤ Cr + CR) hr0
    linarith only [this, hrZ]
  refine ⟨fun t ht τ hτ => ?_, ?_⟩
  · exact hRS S Q hSL hSame hϱ hM hM6 hn k ζ hζ hj1 hjn hjm hmn hZm hZ4 _ hΘG hΘC hΘK _ H hhr hHr _ hU4 hη hγ₀ hh1 hHs
      hCr1 rZ hCrr t ht τ hτ
  · exact hBR S Q hSL hSame hϱ hM hβd hM6 hn k ζ hζ hj1 hjn hjm hmn hZm hZ4 cZ z hfarX hα₀ hα₁ hα₀a hα₁a _ hΘG
      hΘC hΘK _ H hhr hHr _ hU4 hη hγ₀ hh1 hHs hCR1 hCR2 rZ hCRr hrZB

end RetainedSmallField
end CoreLean

end
