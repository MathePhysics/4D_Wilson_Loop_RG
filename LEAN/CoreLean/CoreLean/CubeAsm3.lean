module

public import CoreLean.CubeTerms3
public import CoreLean.CubeTerms5
public import CoreLean.CubeTerms6
public import CoreLean.CubeAsm2

@[expose] public section

/-! # `lem:cube-terms`(i) at a representative

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`(i): "`𝖼^Z_𝖥` is defined, it is a holomorphic function of `𝓗` and of
the form `A'` of the representative at a fixed real part, and … `|𝖼^Z_𝖥| ⩽ (C_ct/𝗆)S_𝖥hηe^{−δ₆max{0, d/a_j − 3}}`
(`eq:cube-box-term`); it vanishes if `ζ_□` vanishes at the sites of `Z`."

`cube_terms_i` (for a term), `cube_terms_i_action` (for an action term): in the setting of `cube_terms_setting`, with
`Θ = cubeTheta g q U A'`, `𝔥 = g.h q U A'`, `γ₀ = C₁₇Mα'₀` (the bound of `𝔥` of `eq:cube-gauge`, so that `η + γ₀` is
the core's `α_* = η + Mα'₀` up to the constant `C₁₇`), and `q = (e^{ia₀A'}U, J)`:
* the bound `eq:cube-box-term` (`cube_box_term`), with the distance in `ℓ^∞` from the sites where `ζ_□ ≠ 0` and `3/2`
  in place of `3`;
* the vanishing (`boxInt_vanish`);
* the holomorphy of `(𝓗, A'') ↦ 𝖼^Z_𝖥` at `(𝓗, A')`, the representative `(e^{ia₀A''}U, J)` (`cube_box_holo`,
  `cube_fields_differentiableAt`, `lem:covariant-gauge`(i) for `Θ`, `CubeGauge.holo` for `𝔥`).
* `cube_terms_i`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:cube-terms`(i) at a representative, for a term** (see the module documentation). -/
theorem cube_terms_i (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧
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
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' (cubeMkPair n k A' U J) U A' →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) (g.h (cubeMkPair n k A' U J) U A') ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S (cubeMkPair n k A' U J)).gauge (cubeTheta g (cubeMkPair n k A' U J) U A') μ x =
          expU ((Complex.I * aC S) • g.h (cubeMkPair n k A' U J) U A' μ x)) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S n k) n (pairConfig S (cubeMkPair n k A' U J)) Q.βd η H →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube4 S n k →
    ∀ (cZ : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hn))) {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X →
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist z w) →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 →
      Cct * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁ →
      -- the bound
      (∀ d : ℝ, (∀ x, ζ x ≠ 0 → ∀ y ∈ X, d ≤ dist (S.ef x) y) →
        ‖boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm cZ T.E X z) (g.h (cubeMkPair n k A' U J) U A')
            (cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H)‖ ≤
          Cct / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * (sp S.L S.k j / sp S.L S.k n) * η *
            Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2))) ∧
      -- the vanishing
      ((∀ x, S.ef x ∈ Z → ζ x = 0) →
        boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm cZ T.E X z) (g.h (cubeMkPair n k A' U J) U A')
            (cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H) = 0) ∧
      -- the holomorphy in `𝓗` and `A'`
      DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × (XBonds S (cube0 S n k) → Mat) =>
        boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm cZ T.E X z) (g.h (cubeMkPair n k p.2 U J) U p.2)
          (cubeAp S n k (cubeTheta g (cubeMkPair n k p.2 U J) U p.2) p.1)
          (cubeFieldA S (cubeTheta g (cubeMkPair n k p.2 U J) U p.2) ζ p.1)) (H, A') ∧
      -- the data along the segment lie in a polydisc on which the box functions of all terms are holomorphic
      ∃ r : ℝ, 0 < r ∧
        (∀ T' : OldFamily (S := S) Q j α₀ α₁ E₀ κ, ∀ B, ‖B‖ < r → AnalyticAt ℂ (nearTerm cZ T'.E X z) B ∧
          ‖nearTerm cZ T'.E X z B‖ ≤ E₀ * Real.exp (-κ * linearSize S j X)) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) => boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) p.1 p.2)
            (g.h (cubeMkPair n k A' U J) U A', (t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H) ∧
          ‖projL hG (boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) (g.h (cubeMkPair n k A' U J) U A') ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H))‖ < r := by
  classical
  obtain ⟨c₀S, Ccu, hc₀S, hCcu, hSet⟩ := cube_terms_setting G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨cCG, hcCG, hCG⟩ := covariant_gauge_statement G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨aT, CT, haT, hCT, hBT⟩ := cube_box_term G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨aH, CH, haH, hCH, hBH⟩ := cube_box_holo G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨aF, c₂₀F, C₂₀F, cF, rF, haF, hc₂₀F, -, -, -, hBF⟩ := box_function_term G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min c₀S cCG, min (min aT aH) aF, CT + CH, lt_min hc₀S hcCG, lt_min (lt_min haT haH) haF, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd h10 hM6 n hn hn1 k c cζ ζ hζ α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16 hdec U J A' hq hh1 hh2
    hgauge H η hη hHl hH j hj1 hjn m hjm hmn Z hZm hZ4 cZ X hXl hfarX α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz hC1 hC2
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hmk : m ≤ S.k := hmn.trans hnk
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  set γ₀ := C₁₇ * (S.L : ℝ) ^ S.mM * α₀' with hγ₀def
  have hγ₀ : 0 ≤ γ₀ := by positivity
  have hαγ : 0 < η + γ₀ := by positivity
  -- the setting
  obtain ⟨hΘC, hΘK, -, -⟩ := hSet S Q hSL hSame hϱ hM h10 hM6 n hn hn1 k c hα₀' hα₁' (hsm.trans (min_le_left _ _))
    C₁₇ g hgw hC₁₇ h16 hdec _ U A' hq hh1 hh2 hgauge H η hH
  have hhl : ∀ μ x, g.h (cubeMkPair n k A' U J) U A' μ x ∈ G.lieC := g.lie _ U A' hq
  have hHs : sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η := hH.sup
  -- the constants
  have hsplit : ∀ {C : ℝ}, 0 ≤ C → C ≤ CT + CH → C * (η + γ₀) ≤ 1 ∧
      C * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) ≤ min α₀ α₁ := fun {C} h0 h1 =>
    ⟨(mul_le_mul_of_nonneg_right h1 hαγ.le).trans hC1, by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ sp S.L S.k j / sp S.L S.k n * (η + γ₀))
      nlinarith only [this, hC2]⟩
  have hT := hsplit hCT.le (by linarith only [hCH])
  have hHc := hsplit hCH.le (by linarith only [hCT])
  refine ⟨fun d hd => ?_, fun hz0 => ?_, ?_, ?_⟩
  · -- the bound
    have hb := hBT S Q hSL hSame hϱ hM hβd hM6 hn k ζ hζ hj1 hjn hjm hmn hZm hZ4 cZ hXl hfarX hα₀ hα₁
      (hα₀a.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _))) T z hz _ hΘC hΘK _ H hhl hHl hη hγ₀ hh1 hHs
      hT.1 hT.2 d hd
    refine hb.trans ?_
    have hZj : IsCubeUnion S (gridSide S (S.L ^ S.mM) (j - 1)) Z := isCubeUnion_lower S hmk (by omega) hZm
    obtain ⟨hhol, -⟩ := hBF S Q hSL hSame hϱ hM hβd hmk hj1 hjm hZj cZ hXl hfarX hα₀ hα₁
      (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) T z hz
    have hE : 0 ≤ E₀ * Real.exp (-κ * linearSize S j X) :=
      (norm_nonneg _).trans (hhol 0 (by rw [norm_zero]; positivity)).2
    have hX0 : 0 ≤ E₀ * Real.exp (-κ * linearSize S j X) * (sp S.L S.k j / sp S.L S.k n) * η *
        Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) / min α₀ α₁ := by positivity
    have e1 : CT / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * (sp S.L S.k j / sp S.L S.k n) * η *
        Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) =
        CT * (E₀ * Real.exp (-κ * linearSize S j X) * (sp S.L S.k j / sp S.L S.k n) * η *
          Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) / min α₀ α₁) := by ring
    have e2 : (CT + CH) / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * (sp S.L S.k j / sp S.L S.k n) * η *
        Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) =
        (CT + CH) * (E₀ * Real.exp (-κ * linearSize S j X) * (sp S.L S.k j / sp S.L S.k n) * η *
          Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) / min α₀ α₁) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by linarith only [hCH]) hX0
  · -- the vanishing
    refine boxInt_vanish Q Z _ _ _ _ _ fun μ x hx => ?_
    show Ad (cubeTheta g (cubeMkPair n k A' U J) U A' x) (((ζ x : ℝ) : ℂ) • H μ x) = 0
    rw [hz0 x hx.1, Complex.ofReal_zero, zero_smul]
    simp [Ad]
  · -- the holomorphy
    have hhalf : C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')) ≤ 1 / 2 := by linarith only [h16, hC₁₇]
    have hCGk := hCG S Q hSL hSame hϱ hM h10 n hn hα₀' hα₁' (hsm.trans (min_le_right _ _)) k C₁₇ g hC₁₇ hhalf hdec
    have hΘd : ∀ x, DifferentiableAt ℂ
        (fun A'' => ((cubeTheta g (cubeMkPair n k A'' U J) U A'' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) A' :=
      hCGk.1 U J A' hq
    obtain ⟨O, hO, hmem, -, hhO⟩ := g.holo U J
    have hhd : ∀ μ y, DifferentiableAt ℂ (fun A'' => g.h (cubeMkPair n k A'' U J) U A'' μ y) A' := fun μ y =>
      (hhO μ y).differentiableAt (hO.mem_nhds (hmem A' hq))
    have hF := cube_fields_differentiableAt S n k (fun A'' => cubeTheta g (cubeMkPair n k A'' U J) U A'')
      (fun A'' => g.h (cubeMkPair n k A'' U J) U A'') ζ H A' hΘd hhd
    have hB := (hBH S Q hSL hSame hϱ hM hβd hM6 hn k hj1 hjn hjm hmn hZm hZ4 cZ hXl hfarX hα₀ hα₁
      (hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))) T z hz _ hΘC hΘK _ H hhl hHl hη hγ₀ hh1 hHs
      hHc.1 hHc.2).1 (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H)
    exact DifferentiableAt.comp (H, A') hB hF
  · -- the data along the segment
    exact (hBH S Q hSL hSame hϱ hM hβd hM6 hn k hj1 hjn hjm hmn hZm hZ4 cZ hXl hfarX hα₀ hα₁
      (hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))) T z hz _ hΘC hΘK _ H hhl hHl hη hγ₀ hh1 hHs
      hHc.1 hHc.2).2

/-- **`lem:cube-terms`(i) at a representative, for an action term** (see the module documentation). -/
theorem cube_terms_i_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ a c₁₅ Cct : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < c₁₅ ∧ 0 < Cct ∧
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
      CubePairRep Q (n + 1) hn (cube0 S n k) α₀' α₁' (cubeMkPair n k A' U J) U A' →
      sp S.L S.k (n + 1) * sup1On S (cube4 S n k) (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      sp S.L S.k (n + 1) ^ 2 * supGradOn S (cube4 S n k) (fun _ _ => 1) (g.h (cubeMkPair n k A' U J) U A') ≤
        C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S (cubeMkPair n k A' U J)).gauge (cubeTheta g (cubeMkPair n k A' U J) U A') μ x =
          expU ((Complex.I * aC S) • g.h (cubeMkPair n k A' U J) U A' μ x)) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S n k) n (pairConfig S (cubeMkPair n k A' U J)) Q.βd η H →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n) {m : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
      IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube4 S n k →
    ∀ (cZ : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hn))) (z : Site (SequenceAverages.N0 S)),
      (∀ p ∈ actSet S j z, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist p w) →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 →
      Cct * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁ →
      -- the bound
      (∀ d : ℝ, (∀ x, ζ x ≠ 0 → ∀ y ∈ actSet S j z, d ≤ dist (S.ef x) y) →
        ‖boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE cZ (dataL hG _ B))) (g.h (cubeMkPair n k A' U J) U A')
            (cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H)‖ ≤
          Cct / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * (sp S.L S.k j / sp S.L S.k n) * η *
            Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2))) ∧
      -- the vanishing
      ((∀ x, S.ef x ∈ Z → ζ x = 0) →
        boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE cZ (dataL hG _ B))) (g.h (cubeMkPair n k A' U J) U A')
            (cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H) = 0) ∧
      -- the holomorphy in `𝓗` and `A'`
      DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × (XBonds S (cube0 S n k) → Mat) =>
        boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE cZ (dataL hG _ B))) (g.h (cubeMkPair n k p.2 U J) U p.2)
          (cubeAp S n k (cubeTheta g (cubeMkPair n k p.2 U J) U p.2) p.1)
          (cubeFieldA S (cubeTheta g (cubeMkPair n k p.2 U J) U p.2) ζ p.1)) (H, A') ∧
      -- the data along the segment lie in a polydisc on which the box function is holomorphic
      ∃ r : ℝ, 0 < r ∧
        (∀ B, ‖B‖ < r → AnalyticAt ℂ (fun B => actionW (hBase S.L j z) (zoneE cZ (dataL hG _ B))) B) ∧
        ∀ t ∈ Icc (0 : ℝ) 1, AnalyticAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) => boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) p.1 p.2)
            (g.h (cubeMkPair n k A' U J) U A', (t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H) ∧
          ‖projL hG (boxB Q Z j (hjn.trans (Nat.le_of_succ_le hn)) (g.h (cubeMkPair n k A' U J) U A') ((t : ℂ) • cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H))‖ < r := by
  classical
  obtain ⟨c₀S, Ccu, hc₀S, hCcu, hSet⟩ := cube_terms_setting G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨cCG, hcCG, hCG⟩ := covariant_gauge_statement G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨aT, c₁₅, CT, haT, hc₁₅, hCT, hBT⟩ := cube_box_term_action G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨aH, CH, haH, hCH, hBH⟩ := cube_box_holo_action G hG hGc hconn R₀ P₀ hP₀
  refine ⟨min c₀S cCG, min (min aT aH) aT, c₁₅, CT + CH, lt_min hc₀S hcCG, lt_min (lt_min haT haH) haT, hc₁₅,
    by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd h10 hM6 n hn hn1 k c cζ ζ hζ α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16 hdec U J A' hq hh1 hh2
    hgauge H η hη hHl hH j hj1 hjn m hjm hmn Z hZm hZ4 cZ z hfarX α₀ α₁ hα₀ hα₁ hα₀a hα₁a hC1 hC2
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hmk : m ≤ S.k := hmn.trans hnk
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
  set γ₀ := C₁₇ * (S.L : ℝ) ^ S.mM * α₀' with hγ₀def
  have hγ₀ : 0 ≤ γ₀ := by positivity
  have hαγ : 0 < η + γ₀ := by positivity
  -- the setting
  obtain ⟨hΘC, hΘK, -, -⟩ := hSet S Q hSL hSame hϱ hM h10 hM6 n hn hn1 k c hα₀' hα₁' (hsm.trans (min_le_left _ _))
    C₁₇ g hgw hC₁₇ h16 hdec _ U A' hq hh1 hh2 hgauge H η hH
  have hhl : ∀ μ x, g.h (cubeMkPair n k A' U J) U A' μ x ∈ G.lieC := g.lie _ U A' hq
  have hHs : sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η := hH.sup
  -- the constants
  have hsplit : ∀ {C : ℝ}, 0 ≤ C → C ≤ CT + CH → C * (η + γ₀) ≤ 1 ∧
      C * (sp S.L S.k j / sp S.L S.k n) * (η + γ₀) ≤ min α₀ α₁ := fun {C} h0 h1 =>
    ⟨(mul_le_mul_of_nonneg_right h1 hαγ.le).trans hC1, by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ sp S.L S.k j / sp S.L S.k n * (η + γ₀))
      nlinarith only [this, hC2]⟩
  have hT := hsplit hCT.le (by linarith only [hCH])
  have hHc := hsplit hCH.le (by linarith only [hCT])
  refine ⟨fun d hd => ?_, fun hz0 => ?_, ?_, ?_⟩
  · -- the bound
    have hb := hBT S Q hSL hSame hϱ hM hβd hM6 hn k ζ hζ hj1 hjn hjm hmn hZm hZ4 cZ z hfarX hα₀ hα₁
      (hα₀a.trans ((min_le_left _ _).trans (min_le_left _ _)))
      (hα₁a.trans ((min_le_left _ _).trans (min_le_left _ _))) _ hΘC hΘK _ H hhl hHl hη hγ₀ hh1 hHs
      hT.1 hT.2 d hd
    refine hb.trans ?_
    have hE : 0 ≤ (1600 * (c₁₅ * min α₀ α₁) ^ 2) := by positivity
    have hX0 : 0 ≤ 1600 * (c₁₅ * min α₀ α₁) ^ 2 * (sp S.L S.k j / sp S.L S.k n) * η *
        Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) / min α₀ α₁ := by positivity
    have e1 : CT / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * (sp S.L S.k j / sp S.L S.k n) * η *
        Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) =
        CT * (1600 * (c₁₅ * min α₀ α₁) ^ 2 * (sp S.L S.k j / sp S.L S.k n) * η *
          Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) / min α₀ α₁) := by ring
    have e2 : (CT + CH) / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * (sp S.L S.k j / sp S.L S.k n) * η *
        Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) =
        (CT + CH) * (1600 * (c₁₅ * min α₀ α₁) ^ 2 * (sp S.L S.k j / sp S.L S.k n) * η *
          Real.exp (-(P₀.δ / 2) * max 0 (d / sp S.L S.k j - 3 / 2)) / min α₀ α₁) := by ring
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right (by linarith only [hCH]) hX0
  · -- the vanishing
    refine boxInt_vanish Q Z _ _ _ _ _ fun μ x hx => ?_
    show Ad (cubeTheta g (cubeMkPair n k A' U J) U A' x) (((ζ x : ℝ) : ℂ) • H μ x) = 0
    rw [hz0 x hx.1, Complex.ofReal_zero, zero_smul]
    simp [Ad]
  · -- the holomorphy
    have hhalf : C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')) ≤ 1 / 2 := by linarith only [h16, hC₁₇]
    have hCGk := hCG S Q hSL hSame hϱ hM h10 n hn hα₀' hα₁' (hsm.trans (min_le_right _ _)) k C₁₇ g hC₁₇ hhalf hdec
    have hΘd : ∀ x, DifferentiableAt ℂ
        (fun A'' => ((cubeTheta g (cubeMkPair n k A'' U J) U A'' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) A' :=
      hCGk.1 U J A' hq
    obtain ⟨O, hO, hmem, -, hhO⟩ := g.holo U J
    have hhd : ∀ μ y, DifferentiableAt ℂ (fun A'' => g.h (cubeMkPair n k A'' U J) U A'' μ y) A' := fun μ y =>
      (hhO μ y).differentiableAt (hO.mem_nhds (hmem A' hq))
    have hF := cube_fields_differentiableAt S n k (fun A'' => cubeTheta g (cubeMkPair n k A'' U J) U A'')
      (fun A'' => g.h (cubeMkPair n k A'' U J) U A'') ζ H A' hΘd hhd
    have hB := (hBH S Q hSL hSame hϱ hM hβd hM6 hn k hj1 hjn hjm hmn hZm hZ4 cZ z hfarX hα₀ hα₁
      (hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))) _ hΘC hΘK _ H hhl hHl hη hγ₀ hh1 hHs
      hHc.1 hHc.2).1 (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H)
    exact DifferentiableAt.comp (H, A') hB hF
  · -- the data along the segment
    exact (hBH S Q hSL hSame hϱ hM hβd hM6 hn k hj1 hjn hjm hmn hZm hZ4 cZ z hfarX hα₀ hα₁
      (hα₀a.trans ((min_le_left _ _).trans (min_le_right _ _)))
      (hα₁a.trans ((min_le_left _ _).trans (min_le_right _ _))) _ hΘC hΘK _ H hhl hHl hη hγ₀ hh1 hHs
      hHc.1 hHc.2).2

end RetainedSmallField
end CoreLean

end
