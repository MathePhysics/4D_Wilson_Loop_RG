module

public import CoreLean.CubeTerms6
public import CoreLean.CubeNear3
public import CoreLean.CubeAsm4

@[expose] public section

/-! # `lem:cube-terms`(iii) at a representative

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`(iii): "Let `Z ⊂ □^{∼3}`. Then `𝗇_𝖥` is defined and holomorphic in `𝓗`
and `A'`, `|𝗇_𝖥| ⩽ (C_ct/𝗆)S_𝖥ηe^{−δ₆max{0, d₀/a_j − 3}}`, `|𝖼^Z_𝖥 − 𝗇_𝖥| ⩽ C_ct(1 + C₂₀/𝗆)²S_𝖥ηe^{−δ₆Ma_m/(4a_j)}`
… and the first bound holds for every `X` and `𝖥` as in Lemma `lem:box-function` for the box `□₀` with `X ⊂ □^{∼3}`."

`cube_terms_iii` (for a term): in the setting of `cube_terms_i` with the weighted norm `‖𝔥‖_{∞,*} ⩽ γ₀` of
`eq:cube-gauge` and `Q.βd = β`, with `𝗇_𝖥 = boxInt` for the box `□₀` (chart `c₀`), `𝐀₁ = Ad_Θ(ζ̃_□𝓗)`,
`δ𝐀 = Ad_Θ(ζ_□𝓗)`: the holomorphy of `𝗇_𝖥` in `(𝓗, A')` (`cube_near_term`, `cube_fields2_differentiableAt`), the first
bound for every `X ⊂ □^{∼3}` (`cube_near_term`, with `α = C_cuη` of `cube_terms_setting`), and the second bound
for the boxes `Z ⊂ □^{∼3}` (`cube_near_diff`, with `𝐀' = 𝐀₁` at the bonds of `Z`, `cubeAp_eq_outer`); the rates are
those of `cube_near_term` and `box_terms_iii` (`3/2` for `3`, `Ma_m/(8a_j)` for `Ma_m/(4a_j)`).
* `cube_fields2_differentiableAt`, `cube_terms_iii`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The fields `(𝔥, Ad_Θ(ζ₁𝓗), Ad_Θ(ζ₂𝓗))` are holomorphic in `(𝓗, A')`.** -/
theorem cube_fields2_differentiableAt (S : SeqDom) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (Θf : V → Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hf : V → Form1 N (SequenceAverages.N0 S))
    (ζ₁ ζ₂ : Site (SequenceAverages.N0 S) → ℝ) (H₀ : Form1 N (SequenceAverages.N0 S)) (A'₀ : V)
    (hΘ : ∀ x, DifferentiableAt ℂ (fun A' => ((Θf A' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) A'₀)
    (hh : ∀ μ y, DifferentiableAt ℂ (fun A' => hf A' μ y) A'₀) :
    DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × V =>
      (hf p.2, cubeFieldA S (Θf p.2) ζ₁ p.1, cubeFieldA S (Θf p.2) ζ₂ p.1)) (H₀, A'₀) := by
  have hΘ' : ∀ x, DifferentiableAt ℂ
      (fun p : Form1 N (SequenceAverages.N0 S) × V => ((Θf p.2 x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)) (H₀, A'₀) :=
    fun x => DifferentiableAt.comp (g := fun A' => ((Θf A' x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat))
      (f := fun p : Form1 N (SequenceAverages.N0 S) × V => p.2) (H₀, A'₀) (hΘ x) differentiableAt_snd
  have hH : ∀ μ y, DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × V => p.1 μ y) (H₀, A'₀) :=
    fun μ y => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site (SequenceAverages.N0 S) => Mat) y).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => Site (SequenceAverages.N0 S) → Mat) μ).comp
        (ContinuousLinearMap.fst ℂ (Form1 N (SequenceAverages.N0 S)) V))).differentiableAt
  have hcut : ∀ ζ : Site (SequenceAverages.N0 S) → ℝ, DifferentiableAt ℂ
      (fun p : Form1 N (SequenceAverages.N0 S) × V => cubeFieldA S (Θf p.2) ζ p.1) (H₀, A'₀) := fun ζ =>
    differentiableAt_pi.2 fun μ => differentiableAt_pi.2 fun y => by
      show DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × V =>
        Ad (Θf p.2 y) (((ζ y : ℝ) : ℂ) • p.1 μ y)) (H₀, A'₀)
      exact differentiableAt_Ad _ _ _ (hΘ' y) ((differentiableAt_const (((ζ y : ℝ) : ℂ))).smul (hH μ y))
  refine DifferentiableAt.prodMk ?_ (DifferentiableAt.prodMk (hcut ζ₁) (hcut ζ₂))
  refine differentiableAt_pi.2 fun μ => differentiableAt_pi.2 fun y => ?_
  exact DifferentiableAt.comp (g := fun A' => hf A' μ y)
    (f := fun p : Form1 N (SequenceAverages.N0 S) × V => p.2) (H₀, A'₀) (hh μ y) differentiableAt_snd

/-- **`lem:cube-terms`(iii) at a representative, for a term** (see the module documentation). -/
theorem cube_terms_iii (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β : ℝ) (cζ : ℝ)
    (hcζ : 0 ≤ cζ) :
    ∃ c₀ a Cct Cn Cd CM C₂₀ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < Cct ∧ 0 < Cn ∧ 0 < Cd ∧ 0 < CM ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → Q.βd = β → 10 * S.L ^ S.mM < S.L ^ S.mT →
      6 ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k), 1 ≤ n →
    ∀ (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k)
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
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S (cubeMkPair n k A' U J)).gauge (cubeTheta g (cubeMkPair n k A' U J) U A') μ x =
          expU ((Complex.I * aC S) • g.h (cubeMkPair n k A' U J) U A' μ x)) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S n k) n (pairConfig S (cubeMkPair n k A' U J)) Q.βd η H →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n)
      (c' : ZoneChart S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
      {X : Set (Tor (ellT S.L S.mT))}, IsLocDomain S j X → X ⊆ cube3 S n k →
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 →
      Cct * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁ →
      -- the holomorphy of `𝗇_𝖥` in `𝓗` and `A'`
      DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × (XBonds S (cube0 S n k) → Mat) =>
        boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm c' T.E X z)
          (g.h (cubeMkPair n k p.2 U J) U p.2)
          (cubeFieldA S (cubeTheta g (cubeMkPair n k p.2 U J) U p.2) (outerZeta S n k) p.1)
          (cubeFieldA S (cubeTheta g (cubeMkPair n k p.2 U J) U p.2) ζ p.1)) (H, A') ∧
      -- the first bound
      (∀ d₀ : ℝ, (∀ x, ζ x ≠ 0 → ∀ y ∈ X, d₀ ≤ dist (S.ef x) y) →
        ‖boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm c' T.E X z)
            (g.h (cubeMkPair n k A' U J) U A')
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H)‖ ≤
          Cn / min α₀ α₁ * (E₀ * Real.exp (-κ * linearSize S j X)) * η *
            Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2))) ∧
      -- the second bound
      (∀ {m : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
        IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube3 S n k →
        ∀ (cZ : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hn))),
          (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist z w) →
        ‖boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm cZ T.E X z) (g.h (cubeMkPair n k A' U J) U A')
            (cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H) -
          boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm c' T.E X z)
            (g.h (cubeMkPair n k A' U J) U A')
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H)‖ ≤
          Cd * (1 + C₂₀ / min α₀ α₁) ^ 2 * (E₀ * Real.exp (-κ * linearSize S j X)) *
            Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) * η) := by
  classical
  obtain ⟨c₀S, Ccu0, hc₀S, hCcu0, hSet⟩ := cube_terms_setting G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨Ccu, hCcudef⟩ : ∃ C : ℝ, C = Ccu0 * (1 + cζ) := ⟨_, rfl⟩
  have hCcu : 0 < Ccu := by rw [hCcudef]; positivity
  obtain ⟨cCG, hcCG, hCG⟩ := covariant_gauge_statement G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨aN, CnN, CMN, haN, hCnN, hCMN, hNT⟩ := cube_near_term G hG hGc hconn R₀ P₀ hP₀ β
  obtain ⟨aD, CdD, CMD, C₂₀, haD, hCdD, hCMD, hC₂₀, hND⟩ := cube_near_diff G hG hGc hconn R₀ P₀ hP₀ β
  refine ⟨min c₀S cCG, min aN aD, (CnN + CdD) * (Ccu + 1), CnN * Ccu, CdD * Ccu, CMN + CMD, C₂₀,
    lt_min hc₀S hcCG, lt_min haN haD, by positivity, by positivity, by positivity, by positivity, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hββ h10 hM6 n hn hn1 k c ζ hζ α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16 hdec U J A' hq
    hh1 hh2 hland hgauge H η hη hHl hH j hj1 hjn c' X hXl hX3 α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz hMc hδM hC1 hC2
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set γ₀ := C₁₇ * (S.L : ℝ) ^ S.mM * α₀' with hγ₀def
  have hγ₀ : 0 ≤ γ₀ := by positivity
  have hαγ : 0 < η + γ₀ := by positivity
  have hr0 : 0 ≤ sp S.L S.k j / sp S.L S.k n * (η + γ₀) := by positivity
  -- the setting
  obtain ⟨hΘC, hΘK, hBsζ, hBo0⟩ := hSet S Q hSL hSame hϱ hM h10 hM6 n hn hn1 k c hα₀' hα₁'
    (hsm.trans (min_le_left _ _)) C₁₇ g hgw hC₁₇ h16 hdec _ U A' hq hh1 hh2 hgauge H η hH
  have hBs := hBsζ cζ ζ hcζ hζ
  rw [← hCcudef] at hBs
  have hBo := hBo0.of_le (show Ccu0 * η ≤ Ccu * η by
    rw [hCcudef]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hCcu0, hcζ]) hη.le)
  have hhl : ∀ μ x, g.h (cubeMkPair n k A' U J) U A' μ x ∈ G.lieC := g.lie _ U A' hq
  have hHs : sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η := hH.sup
  obtain ⟨-, hδl, hAl, -, -, -⟩ := cube_fields hG hnk k hζ hΘC hΘK hHl hHs hM6 hjn
  rw [hββ] at hBs hBo
  -- the conditions with `α = C_cuη`
  have hα : 0 < Ccu * η := by positivity
  have hcond : ∀ {C : ℝ}, 0 ≤ C → C * (Ccu + 1) ≤ (CnN + CdD) * (Ccu + 1) →
      C * (Ccu * η + γ₀) ≤ 1 ∧ C * (sp S.L S.k j / sp S.L S.k n) * (Ccu * η + γ₀) ≤ min α₀ α₁ := by
    intro C hC0 hC
    have e1 : C * (Ccu * η + γ₀) ≤ C * (Ccu + 1) * (η + γ₀) := by
      have h0 : 0 ≤ C * (Ccu * γ₀ + η) := mul_nonneg hC0 (by positivity)
      have e : C * (Ccu + 1) * (η + γ₀) = C * (Ccu * η + γ₀) + C * (Ccu * γ₀ + η) := by ring
      linarith only [h0, e]
    have e2 : C * (Ccu + 1) * (η + γ₀) ≤ (CnN + CdD) * (Ccu + 1) * (η + γ₀) :=
      mul_le_mul_of_nonneg_right hC hαγ.le
    refine ⟨by linarith only [e1, e2, hC1], ?_⟩
    have e3 : C * (sp S.L S.k j / sp S.L S.k n) * (Ccu * η + γ₀) ≤
        C * (Ccu + 1) * (sp S.L S.k j / sp S.L S.k n * (η + γ₀)) := by
      have := mul_le_mul_of_nonneg_left (by nlinarith only [hCcu, hη, hγ₀] : Ccu * η + γ₀ ≤ (Ccu + 1) * (η + γ₀))
        (mul_nonneg hC0 (div_nonneg hspj.le hspn.le))
      nlinarith only [this]
    have e4 := mul_le_mul_of_nonneg_right hC hr0
    nlinarith only [e3, e4, hC2]
  have hCN := hcond hCnN.le (by nlinarith only [hCdD, hCcu])
  have hCD := hcond hCdD.le (by nlinarith only [hCnN, hCcu])
  have hMN : CMN * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ := by
    have := Real.exp_pos (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM)
    nlinarith only [hMc, this, hCMD]
  have hMD : CMD * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ := by
    have := Real.exp_pos (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM)
    nlinarith only [hMc, this, hCMN]
  have hNTk := fun d₀ hd₀ => hNT S Q hSL hSame hϱ hM hβd hn k hj1 hjn c' hXl hX3 hα₀ hα₁
    (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) T z hz hMN hδM _ _ _ hAl hδl hhl hα hγ₀
    hBo.sup hBo.grad hBo.holder hBs.sup hBs.grad hBs.holder hland hh1 hCN.1 hCN.2 d₀ hd₀
  have hvac : ∀ μ x, (∃ y ∈ X, dist (S.ef x) y < 0) →
      cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H μ x = 0 :=
    fun μ x ⟨y, _, hy⟩ => absurd hy (not_lt.2 dist_nonneg)
  refine ⟨?_, fun d₀ hd₀ => ?_, fun {m} hjm hmn Z hZm hZ3 cZ hfarX => ?_⟩
  · -- the holomorphy
    have hhalf : C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')) ≤ 1 / 2 := by linarith only [h16, hC₁₇]
    have hCGk := hCG S Q hSL hSame hϱ hM h10 n hn hα₀' hα₁' (hsm.trans (min_le_right _ _)) k C₁₇ g hC₁₇ hhalf hdec
    have hΘd := hCGk.1 U J A' hq
    obtain ⟨O, hO, hmem, -, hhO⟩ := g.holo U J
    have hhd : ∀ μ y, DifferentiableAt ℂ (fun A'' => g.h (cubeMkPair n k A'' U J) U A'' μ y) A' := fun μ y =>
      (hhO μ y).differentiableAt (hO.mem_nhds (hmem A' hq))
    have hF := cube_fields2_differentiableAt S (fun A'' => cubeTheta g (cubeMkPair n k A'' U J) U A'')
      (fun A'' => g.h (cubeMkPair n k A'' U J) U A'') (outerZeta S n k) ζ H A' hΘd hhd
    exact DifferentiableAt.comp (H, A') (hNTk 0 (hvac)).1 hF
  · -- the first bound
    have hd₀' : ∀ μ x, (∃ y ∈ X, dist (S.ef x) y < d₀) →
        cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H μ x = 0 := by
      intro μ x ⟨y, hy, hxy⟩
      have hz0 : ζ x = 0 := by
        by_contra hne
        have := hd₀ x hne y hy
        linarith only [this, hxy]
      show Ad (cubeTheta g (cubeMkPair n k A' U J) U A' x) (((ζ x : ℝ) : ℂ) • H μ x) = 0
      rw [hz0, Complex.ofReal_zero, zero_smul]
      simp [Ad]
    refine (hNTk d₀ hd₀').2.trans (le_of_eq ?_)
    ring
  · -- the second bound
    have h34 : cube3 S n k ⊆ cube4 S n k := tildeIter_mono S _ _ (by norm_num)
    have hAA : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
        cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H μ x =
          cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H μ x := fun μ x hx =>
      cubeAp_eq_outer S hnk k _ H h34 μ x ⟨hZ3 hx.1, hZ3 hx.2⟩
    refine (hND S Q hSL hSame hϱ hM hβd hn k hj1 hjn hjm hmn hZm hZ3 cZ c' hXl hfarX hα₀ hα₁
      (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) T z hz hMD hδM _ _ _ _ hAA hAl hδl hhl hα hγ₀
      hBo.sup hBo.grad hBo.holder hBs.sup hBs.grad hBs.holder hland hh1 hCD.1 hCD.2).trans (le_of_eq ?_)
    ring

/-- **`lem:cube-terms`(iii) at a representative, for an action term** (see the module documentation). -/
theorem cube_terms_iii_action (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (β : ℝ) (cζ : ℝ)
    (hcζ : 0 ≤ cζ) :
    ∃ c₀ a c₁₅ c₁₅' Cct Cn Cd CM C₂₀ : ℝ, 0 < c₀ ∧ 0 < a ∧ 0 < c₁₅ ∧ 0 < c₁₅' ∧ 0 < Cct ∧ 0 < Cn ∧ 0 < Cd ∧
      0 < CM ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb → Q.βd = β → 10 * S.L ^ S.mM < S.L ^ S.mT →
      6 ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k), 1 ≤ n →
    ∀ (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k)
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
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S (cubeMkPair n k A' U J)).gauge (cubeTheta g (cubeMkPair n k A' U J) U A') μ x =
          expU ((Complex.I * aC S) • g.h (cubeMkPair n k A' U J) U A' μ x)) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S n k) n (pairConfig S (cubeMkPair n k A' U J)) Q.βd η H →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n)
      (c' : ZoneChart S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
      (z : Site (SequenceAverages.N0 S)), actSet S j z ⊆ cube3 S n k →
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
      1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
      Cct * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 →
      Cct * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁ →
      -- the holomorphy of `𝗇_𝖥` in `𝓗` and `A'`
      DifferentiableAt ℂ (fun p : Form1 N (SequenceAverages.N0 S) × (XBonds S (cube0 S n k) → Mat) =>
        boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B)))
          (g.h (cubeMkPair n k p.2 U J) U p.2)
          (cubeFieldA S (cubeTheta g (cubeMkPair n k p.2 U J) U p.2) (outerZeta S n k) p.1)
          (cubeFieldA S (cubeTheta g (cubeMkPair n k p.2 U J) U p.2) ζ p.1)) (H, A') ∧
      -- the first bound
      (∀ d₀ : ℝ, (∀ x, ζ x ≠ 0 → ∀ y ∈ actSet S j z, d₀ ≤ dist (S.ef x) y) →
        ‖boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B)))
            (g.h (cubeMkPair n k A' U J) U A')
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H)‖ ≤
          Cn / min α₀ α₁ * (1600 * (c₁₅ * min α₀ α₁) ^ 2) * η *
            Real.exp (-(P₀.δ / 2) * max 0 (d₀ / sp S.L S.k j - 3 / 2))) ∧
      -- the second bound
      (∀ {m : ℕ} (hjm : j ≤ m) (hmn : m ≤ n) {Z : Set (Tor (ellT S.L S.mT))},
        IsCubeUnion S (gridSide S (S.L ^ S.mM) m) Z → Z ⊆ cube3 S n k →
        ∀ (cZ : ZoneChart S Q Z j (hjn.trans (Nat.le_of_succ_le hn))),
          (∀ p ∈ actSet S j z, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) m / 2 ≤ dist p w) →
        ‖boxInt Q Z (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE cZ (dataL hG _ B))) (g.h (cubeMkPair n k A' U J) U A')
            (cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H) -
          boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (fun B => actionW (hBase S.L j z) (zoneE c' (dataL hG _ B)))
            (g.h (cubeMkPair n k A' U J) U A')
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H)‖ ≤
          Cd * (1 + C₂₀ / min α₀ α₁) ^ 2 * (1600 * (c₁₅' * min α₀ α₁) ^ 2) *
            Real.exp (-(P₀.δ / 2) * (gridSide S (S.L ^ S.mM) m / (8 * sp S.L S.k j))) * η) := by
  classical
  obtain ⟨c₀S, Ccu0, hc₀S, hCcu0, hSet⟩ := cube_terms_setting G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨Ccu, hCcudef⟩ : ∃ C : ℝ, C = Ccu0 * (1 + cζ) := ⟨_, rfl⟩
  have hCcu : 0 < Ccu := by rw [hCcudef]; positivity
  obtain ⟨cCG, hcCG, hCG⟩ := covariant_gauge_statement G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨aN, c₁₅, CnN, CMN, haN, hc₁₅, hCnN, hCMN, hNT⟩ := cube_near_term_action G hG hGc hconn R₀ P₀ hP₀ β
  obtain ⟨aD, c₁₅', CdD, CMD, C₂₀, haD, hc₁₅', hCdD, hCMD, hC₂₀, hND⟩ :=
    cube_near_diff_action G hG hGc hconn R₀ P₀ hP₀ β
  refine ⟨min c₀S cCG, min aN aD, c₁₅, c₁₅', (CnN + CdD) * (Ccu + 1), CnN * Ccu, CdD * Ccu, CMN + CMD, C₂₀,
    lt_min hc₀S hcCG, lt_min haN haD, hc₁₅, hc₁₅', by positivity, by positivity, by positivity, by positivity, hC₂₀,
    ?_⟩
  intro S Q hSL hSame hϱ hM hβd hββ h10 hM6 n hn hn1 k c ζ hζ α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16 hdec U J A' hq
    hh1 hh2 hland hgauge H η hη hHl hH j hj1 hjn c' z hX3 α₀ α₁ hα₀ hα₁ hα₀a hα₁a hMc hδM hC1 hC2
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set γ₀ := C₁₇ * (S.L : ℝ) ^ S.mM * α₀' with hγ₀def
  have hγ₀ : 0 ≤ γ₀ := by positivity
  have hαγ : 0 < η + γ₀ := by positivity
  have hr0 : 0 ≤ sp S.L S.k j / sp S.L S.k n * (η + γ₀) := by positivity
  -- the setting
  obtain ⟨hΘC, hΘK, hBsζ, hBo0⟩ := hSet S Q hSL hSame hϱ hM h10 hM6 n hn hn1 k c hα₀' hα₁'
    (hsm.trans (min_le_left _ _)) C₁₇ g hgw hC₁₇ h16 hdec _ U A' hq hh1 hh2 hgauge H η hH
  have hBs := hBsζ cζ ζ hcζ hζ
  rw [← hCcudef] at hBs
  have hBo := hBo0.of_le (show Ccu0 * η ≤ Ccu * η by
    rw [hCcudef]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hCcu0, hcζ]) hη.le)
  have hhl : ∀ μ x, g.h (cubeMkPair n k A' U J) U A' μ x ∈ G.lieC := g.lie _ U A' hq
  have hHs : sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η := hH.sup
  obtain ⟨-, hδl, hAl, -, -, -⟩ := cube_fields hG hnk k hζ hΘC hΘK hHl hHs hM6 hjn
  rw [hββ] at hBs hBo
  -- the conditions with `α = C_cuη`
  have hα : 0 < Ccu * η := by positivity
  have hcond : ∀ {C : ℝ}, 0 ≤ C → C * (Ccu + 1) ≤ (CnN + CdD) * (Ccu + 1) →
      C * (Ccu * η + γ₀) ≤ 1 ∧ C * (sp S.L S.k j / sp S.L S.k n) * (Ccu * η + γ₀) ≤ min α₀ α₁ := by
    intro C hC0 hC
    have e1 : C * (Ccu * η + γ₀) ≤ C * (Ccu + 1) * (η + γ₀) := by
      have h0 : 0 ≤ C * (Ccu * γ₀ + η) := mul_nonneg hC0 (by positivity)
      have e : C * (Ccu + 1) * (η + γ₀) = C * (Ccu * η + γ₀) + C * (Ccu * γ₀ + η) := by ring
      linarith only [h0, e]
    have e2 : C * (Ccu + 1) * (η + γ₀) ≤ (CnN + CdD) * (Ccu + 1) * (η + γ₀) :=
      mul_le_mul_of_nonneg_right hC hαγ.le
    refine ⟨by linarith only [e1, e2, hC1], ?_⟩
    have e3 : C * (sp S.L S.k j / sp S.L S.k n) * (Ccu * η + γ₀) ≤
        C * (Ccu + 1) * (sp S.L S.k j / sp S.L S.k n * (η + γ₀)) := by
      have := mul_le_mul_of_nonneg_left (by nlinarith only [hCcu, hη, hγ₀] : Ccu * η + γ₀ ≤ (Ccu + 1) * (η + γ₀))
        (mul_nonneg hC0 (div_nonneg hspj.le hspn.le))
      nlinarith only [this]
    have e4 := mul_le_mul_of_nonneg_right hC hr0
    nlinarith only [e3, e4, hC2]
  have hCN := hcond hCnN.le (by nlinarith only [hCdD, hCcu])
  have hCD := hcond hCdD.le (by nlinarith only [hCnN, hCcu])
  have hMN : CMN * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ := by
    have := Real.exp_pos (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM)
    nlinarith only [hMc, this, hCMD]
  have hMD : CMD * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ := by
    have := Real.exp_pos (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM)
    nlinarith only [hMc, this, hCMN]
  have hNTk := fun d₀ hd₀ => hNT S Q hSL hSame hϱ hM hβd hn k hj1 hjn c' z hX3 hα₀ hα₁
    (hα₀a.trans (min_le_left _ _)) (hα₁a.trans (min_le_left _ _)) hMN hδM _ _ _ hAl hδl hhl hα hγ₀
    hBo.sup hBo.grad hBo.holder hBs.sup hBs.grad hBs.holder hland hh1 hCN.1 hCN.2 d₀ hd₀
  have hvac : ∀ μ x, (∃ y ∈ actSet S j z, dist (S.ef x) y < 0) →
      cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H μ x = 0 :=
    fun μ x ⟨y, _, hy⟩ => absurd hy (not_lt.2 dist_nonneg)
  refine ⟨?_, fun d₀ hd₀ => ?_, fun {m} hjm hmn Z hZm hZ3 cZ hfarX => ?_⟩
  · -- the holomorphy
    have hhalf : C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀' + α₁')) ≤ 1 / 2 := by linarith only [h16, hC₁₇]
    have hCGk := hCG S Q hSL hSame hϱ hM h10 n hn hα₀' hα₁' (hsm.trans (min_le_right _ _)) k C₁₇ g hC₁₇ hhalf hdec
    have hΘd := hCGk.1 U J A' hq
    obtain ⟨O, hO, hmem, -, hhO⟩ := g.holo U J
    have hhd : ∀ μ y, DifferentiableAt ℂ (fun A'' => g.h (cubeMkPair n k A'' U J) U A'' μ y) A' := fun μ y =>
      (hhO μ y).differentiableAt (hO.mem_nhds (hmem A' hq))
    have hF := cube_fields2_differentiableAt S (fun A'' => cubeTheta g (cubeMkPair n k A'' U J) U A'')
      (fun A'' => g.h (cubeMkPair n k A'' U J) U A'') (outerZeta S n k) ζ H A' hΘd hhd
    exact DifferentiableAt.comp (H, A') (hNTk 0 (hvac)).1 hF
  · -- the first bound
    have hd₀' : ∀ μ x, (∃ y ∈ actSet S j z, dist (S.ef x) y < d₀) →
        cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H μ x = 0 := by
      intro μ x ⟨y, hy, hxy⟩
      have hz0 : ζ x = 0 := by
        by_contra hne
        have := hd₀ x hne y hy
        linarith only [this, hxy]
      show Ad (cubeTheta g (cubeMkPair n k A' U J) U A' x) (((ζ x : ℝ) : ℂ) • H μ x) = 0
      rw [hz0, Complex.ofReal_zero, zero_smul]
      simp [Ad]
    refine (hNTk d₀ hd₀').2.trans (le_of_eq ?_)
    ring
  · -- the second bound
    have h34 : cube3 S n k ⊆ cube4 S n k := tildeIter_mono S _ _ (by norm_num)
    have hAA : ∀ μ x, x ∈ bondsOf (fineSet S Z) μ →
        cubeAp S n k (cubeTheta g (cubeMkPair n k A' U J) U A') H μ x =
          cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H μ x := fun μ x hx =>
      cubeAp_eq_outer S hnk k _ H h34 μ x ⟨hZ3 hx.1, hZ3 hx.2⟩
    refine (hND S Q hSL hSame hϱ hM hβd hn k hj1 hjn hjm hmn hZm hZ3 cZ c' z hfarX hα₀ hα₁
      (hα₀a.trans (min_le_right _ _)) (hα₁a.trans (min_le_right _ _)) hMD hδM _ _ _ _ hAA hAl hδl hhl hα hγ₀
      hBo.sup hBo.grad hBo.holder hBs.sup hBs.grad hBs.holder hland hh1 hCD.1 hCD.2).trans (le_of_eq ?_)
    ring

end RetainedSmallField
end CoreLean

end
