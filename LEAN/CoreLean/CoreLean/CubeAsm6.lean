module

public import CoreLean.CubeNearFn2
public import CoreLean.CubeAsm5

@[expose] public section

/-! # `lem:cube-terms`(iv) at a representative

BALABAN_CORE.tex (`959793639893`), `lem:cube-terms`(iv): "Let moreover `𝔤` be simple, let `32Ma_n ⩽ ℓ_𝕋` and `η > 0` …
and let `𝐄`, `β_j`, and `Φ_□` be as in Lemma `lem:near-function`. Then, with the sum of the numbers `𝗇_𝖥` over the terms
of `eq:near-function`, those of the action multiplied by `−β_j`,
`N_{□,j} ≔ ∫₀¹ DΦ_□(B(𝐀_t))[DB(𝐀_t)[δ𝐀]] dt = Σ𝗇_𝖥`, `|N_{□,j}| ⩽ C_ct(1 + C₂₀/𝗆)⁶M^{p_ns}E₀ηh^{β_d}`."

`cube_terms_iv`: in the setting of `cube_terms_iii` and of `near_part_space` (with its action coefficient `Nβ_j`), with
`𝐀₀ = Ad_Θ(ζ̃_□𝓗)` and `δ𝐀 = Ad_Θ(ζ_□𝓗)`: the identity and the bound of `cube_near_function`, with the numbers
`α₂ = α'₂ = C_cuη` of `cube_terms_setting`; `δ𝐀` vanishes off the support of `ζ_□` (`cubeZeta_support`,
`norm_sub_cornerPt_le`).
* `cube_terms_iv`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative
  RetainedNear

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:cube-terms`(iv) at a representative** (see the module documentation). -/
theorem cube_terms_iv (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom)
    (hL11 : 11 ≤ R₀.L) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    (hsimple : SimpleLie hG) {a₆p C₂₀p δp Ct Cs : ℝ} (ha₆p : 0 < a₆p) (hC₂₀p : 0 < C₂₀p) (hδp : 0 < δp)
    (hCt : 0 < Ct) (hCs : 1 ≤ Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ a₆p C₂₀p δp Ct)
    (β : ℝ) (hβ0 : 0 < β) (hβ1 : β ≤ 1) (cζ : ℝ) (hcζ : 0 ≤ cζ) :
    ∃ (c₀ Cns : ℝ) (pns : ℕ) (a₆ C₂₀ CM : ℝ), 0 < c₀ ∧ 0 < Cns ∧ 0 < a₆ ∧ 0 < C₂₀ ∧ 0 < CM ∧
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
      sp S.L S.k (n + 1) ^ 2 * holderGradOn S (cube4 S n k) (n + 1) (fun _ _ => 1) β
        (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      landauFieldNorm (S := derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (fun _ _ => 1)
        (fun _ => 1) (g.h (cubeMkPair n k A' U J) U A') ≤ C₁₇ * (S.L : ℝ) ^ S.mM * α₀' →
      (∀ μ x, x ∈ bondsOf (fineSet S (cube0 S n k)) μ →
        (pairConfig S (cubeMkPair n k A' U J)).gauge (cubeTheta g (cubeMkPair n k A' U J) U A') μ x =
          expU ((Complex.I * aC S) • g.h (cubeMkPair n k A' U J) U A' μ x)) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S n k) n (pairConfig S (cubeMkPair n k A' U J)) Q.βd η H →
    ∀ {j : ℕ} (_ : 1 ≤ j) (hjn : j ≤ n)
      (c₀' : ZoneChart S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
      (c_u : ZoneChart S Q univ j (hjn.trans (Nat.le_of_succ_le hn))),
      Cns ≤ (S.L : ℝ) ^ S.mM → 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
    ∀ (_ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT),
    ∀ {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ → 0 < E₀ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ (T : OldFamily (S := S) Q j α₀ α₁ E₀ κ) (βj ℓr : ℝ),
      Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q (hjn.trans (Nat.le_of_succ_le hn)) c_u T βj ℓr →
      32 * (ngR S n j * sp S.L S.k j) ≤ ℓr →
      Cns * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ 1 →
      Cns * (sp S.L S.k j / sp S.L S.k n) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * α₀') ≤ min α₀ α₁ →
      (∫ t in (0 : ℝ)..1, fderiv ℂ (nearFunction c₀' T.E ((N : ℝ) * βj))
          (projL hG (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) (g.h (cubeMkPair n k A' U J) U A')
            ((t : ℂ) • cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H)))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))
            (g.h (cubeMkPair n k A' U J) U A'))
            ((t : ℂ) • cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H)))) =
        ∑ p : {p // p ∈ nfPairs S (hjn.trans (Nat.le_of_succ_le hn)) n k},
          boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) (nearTerm c₀' T.E p.1.1 p.1.2)
            (g.h (cubeMkPair n k A' U J) U A')
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H) +
        ∑ z : {z // z ∈ zBox S n k j}, -(((N : ℝ) * βj : ℝ) : ℂ) *
          boxInt Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn))
            (fun B => actionW (hBase S.L j z.1) (zoneE c₀' (dataL hG _ B))) (g.h (cubeMkPair n k A' U J) U A')
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H) ∧
      ‖∫ t in (0 : ℝ)..1, fderiv ℂ (nearFunction c₀' T.E ((N : ℝ) * βj))
          (projL hG (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)) (g.h (cubeMkPair n k A' U J) U A')
            ((t : ℂ) • cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H)))
          (projL hG (fderiv ℂ (boxB Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))
            (g.h (cubeMkPair n k A' U J) U A'))
            ((t : ℂ) • cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') (outerZeta S n k) H)
            (cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H)))‖ ≤
        Cns * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((S.L : ℝ) ^ S.mM) ^ pns * E₀ * η *
          (sp S.L S.k j / sp S.L S.k n) ^ β := by
  classical
  obtain ⟨c₀S, Ccu0, hc₀S, hCcu0, hSet⟩ := cube_terms_setting G hG hGc hconn hN R₀ hL11 P₀ hP₀
  obtain ⟨Ccu, hCcudef⟩ : ∃ C : ℝ, C = Ccu0 * (1 + cζ) := ⟨_, rfl⟩
  have hCcu : 0 < Ccu := by rw [hCcudef]; positivity
  obtain ⟨Cnf, pns, a₆, C₂₀, CM, hCnf, ha₆, hC₂₀, hCM, hNF⟩ :=
    cube_near_function G hG hGc hconn R₀ P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol β hβ0 hβ1
  refine ⟨c₀S, Cnf * (Ccu + 1), pns, a₆, C₂₀, CM, hc₀S, by positivity, ha₆, hC₂₀, hCM, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hββ h10 hM6 n hn hn1 k c ζ hζ α₀' α₁' hα₀' hα₁' hsm C₁₇ g hgw hC₁₇ h16 hdec U J A' hq
    hh1 hh2 hh3 hland hgauge H η hη hHl hH j hj1 hjn c₀' c_u hCns hδM hℓ α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a hE₀ hκ hCMc
    T βj ℓr hRef hℓr hC1 hC2
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set γ₀ := C₁₇ * (S.L : ℝ) ^ S.mM * α₀' with hγ₀def
  have hγ₀ : 0 ≤ γ₀ := by positivity
  have hαγ : 0 < η + γ₀ := by positivity
  have hr0 : 0 ≤ sp S.L S.k j / sp S.L S.k n * (η + γ₀) := by positivity
  obtain ⟨hΘC, hΘK, hBsζ, hBo0⟩ := hSet S Q hSL hSame hϱ hM h10 hM6 n hn hn1 k c hα₀' hα₁' hsm
    C₁₇ g hgw hC₁₇ h16 hdec _ U A' hq hh1 hh2 hgauge H η hH
  have hBs := hBsζ cζ ζ hcζ hζ
  rw [← hCcudef] at hBs
  have hBo := hBo0.of_le (show Ccu0 * η ≤ Ccu * η by
    rw [hCcudef]
    exact mul_le_mul_of_nonneg_right (by nlinarith only [hCcu0, hcζ]) hη.le)
  have hhl : ∀ μ x, g.h (cubeMkPair n k A' U J) U A' μ x ∈ G.lieC := g.lie _ U A' hq
  have hHs : sp S.L S.k n * sup1On S (cube4 S n k) H ≤ η := hH.sup
  obtain ⟨-, hδl, hAl, -, -, -⟩ := cube_fields hG hnk k hζ hΘC hΘK hHl hHs hM6 hjn
  rw [hββ] at hBs hBo
  -- the conditions with `α₂ = C_cuη`
  have hα : 0 < Ccu * η := by positivity
  have hCnfle : Cnf ≤ Cnf * (Ccu + 1) := le_mul_of_one_le_right hCnf.le (by linarith only [hCcu])
  have e1 : Cnf * (Ccu * η + γ₀) ≤ Cnf * (Ccu + 1) * (η + γ₀) := by
    have h0 : 0 ≤ Cnf * (Ccu * γ₀ + η) := mul_nonneg hCnf.le (by positivity)
    have e : Cnf * (Ccu + 1) * (η + γ₀) = Cnf * (Ccu * η + γ₀) + Cnf * (Ccu * γ₀ + η) := by ring
    linarith only [h0, e]
  have hc1 : Cnf * (Ccu * η + γ₀) ≤ 1 := e1.trans hC1
  have hc2 : Cnf * (sp S.L S.k j / sp S.L S.k n) * (Ccu * η + γ₀) ≤ min α₀ α₁ := by
    have := mul_le_mul_of_nonneg_left e1 (div_nonneg hspj.le hspn.le)
    nlinarith only [this, hC2]
  -- the support of `δ𝐀`
  have hsupp : ∀ μ x, 2 / 3 * stepSide S n < ‖S.ef x - cornerPt S n k‖ →
      cubeFieldA S (cubeTheta g (cubeMkPair n k A' U J) U A') ζ H μ x = 0 := by
    intro μ x hx
    have hz0 : ζ x = 0 := by
      by_contra hne
      have hs := stepSide_pos S n
      have hsup := cubeZeta_support (ellT S.L S.mT) (stepSide S n) hs k (S.ef x) (hζ.supp x hne)
      have := norm_sub_cornerPt_le S k (S.ef x) (by positivity : (0 : ℝ) ≤ 2 / 3 * stepSide S n)
        fun ν => (hsup ν).le
      linarith only [this, hx]
    show Ad (cubeTheta g (cubeMkPair n k A' U J) U A' x) (((ζ x : ℝ) : ℂ) • H μ x) = 0
    rw [hz0, Complex.ofReal_zero, zero_smul]
    simp [Ad]
  have hCnf' : Cnf ≤ (S.L : ℝ) ^ S.mM := hCnfle.trans hCns
  obtain ⟨hid, hbd⟩ := hNF S Q hSL hSame hϱ hM hβd hn k hj1 hjn c₀' c_u hCnf' hδM hℓ hα₀ hα₁ hα₀a hα₁a hE₀ hκ hCMc
    T βj ℓr hRef hℓr _ _ _ hAl hδl hhl hα le_rfl hγ₀ hBo.sup hBo.grad hBo.holder hBs.sup hBs.grad hBs.holder
    hh1 hh2 hh3 hland hsupp hc1 hc2
  refine ⟨hid, hbd.trans ?_⟩
  have hX : 0 ≤ (1 + C₂₀ / min α₀ α₁) ^ 6 * ((S.L : ℝ) ^ S.mM) ^ pns * E₀ * η *
      (sp S.L S.k j / sp S.L S.k n) ^ β := by
    have := Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ sp S.L S.k j / sp S.L S.k n) β
    have hmn0 : 0 < min α₀ α₁ := lt_min hα₀ hα₁
    positivity
  have e1 : Cnf * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((S.L : ℝ) ^ S.mM) ^ pns * E₀ * (Ccu * η) *
      (sp S.L S.k j / sp S.L S.k n) ^ β = (Cnf * Ccu) * ((1 + C₂₀ / min α₀ α₁) ^ 6 * ((S.L : ℝ) ^ S.mM) ^ pns * E₀ *
        η * (sp S.L S.k j / sp S.L S.k n) ^ β) := by ring
  have e2 : Cnf * (Ccu + 1) * (1 + C₂₀ / min α₀ α₁) ^ 6 * ((S.L : ℝ) ^ S.mM) ^ pns * E₀ * η *
      (sp S.L S.k j / sp S.L S.k n) ^ β = (Cnf * (Ccu + 1)) * ((1 + C₂₀ / min α₀ α₁) ^ 6 *
        ((S.L : ℝ) ^ S.mM) ^ pns * E₀ * η * (sp S.L S.k j / sp S.L S.k n) ^ β) := by ring
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hCnf]) hX

end RetainedSmallField
end CoreLean

end
