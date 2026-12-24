module

public import CoreLean.LALocalI

@[expose] public section

/-! # The constituents of the third kind at the background: `eq:constituent-cube`

BALABAN_CORE.tex, proof of `prop:localised-action`(iii), "the constituents of the third kind": at the background `U`, with
the gauges of the good cubes chosen before the field (`bgHc`, `bgΘc`), the function of the constituent of a good cube
`□ ∈ 𝒢_m`, `m ⩾ 1`, at a field `𝓗` with the bounds `eq:cube-field` of a size `0 < η ⩽ η₁` is at most `F_c·η`
(`eq:constituent-cube`), with the number `F_c` of `KCube_background` (its right side divided by `η`).

`cube_bound_bg`: `KCube_background` for every good cube of the step, with its conditions on the size stated once at
`η₁` (they are monotone in `η`) and with `|β_j| ⩽ B_β` for `1 ⩽ j ⩽ n`.
* `cubeFc`, `cube_bound_bg`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

/-- **The number `F_c` of `eq:constituent-cube`**: the right side of `KCube_background` divided by `η`. -/
def cubeFc (C C₂₀ c₁₅ mα δ L LM β κ E₀ Bβ : ℝ) (pns : ℕ) : ℝ :=
  C * (1 + C₂₀ / mα) ^ 6 * LM ^ pns * E₀ * (1 / (1 - (L ^ β)⁻¹)) +
    scaleW κ C C₂₀ mα δ L LM * (E₀ + Bβ * (1600 * (c₁₅ * mα) ^ 2)) * (1 / (1 - L⁻¹)) +
    C / mα * (E₀ + Bβ * (1600 * (c₁₅ * mα) ^ 2)) * (tailC * (10 ^ 4 * LM ^ 4 * (L / mα) ^ 4))

/-- **`eq:constituent-cube` at the background** (see the module documentation). -/
theorem cube_bound_bg (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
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
    ∀ {n : ℕ} (hj : n < S.k), 27 ≤ S.R → S.Ω (n + 2) = ∅ → 15 ≤ S.L →
      4 * (S.L ^ n + 2) < SequenceAverages.N0 S →
    ∀ (cc : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
        CubeChart Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1)
      (gg : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}),
        CubeGauge Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 αb αb (baseSite S m k.1)),
      (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), 1 ≤ (m : ℕ) →
        BgCube Q U αb C₁₇ m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (cc m k) (gg m k)) →
    ∀ (OD : OldTermData S n) (E : ℕ → TermFamily (N := N) S) (βw : ℕ → ℝ)
      (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
      (_ : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}) j (hj : j ≤ S.k),
        ZoneChart S Q (cube0 S m k.1) j hj)
      (c_u : ∀ j (hj : j ≤ S.k), ZoneChart S Q univ j hj),
      C ≤ (S.L : ℝ) ^ S.mM → 1 ≤ P₀.δ / 4 * (S.L : ℝ) ^ S.mM →
      (∀ m : Fin (n + 1), ∀ j ≤ (m : ℕ), 32 * (ngR S m j * sp S.L S.k j) ≤ ellT S.L S.mT) →
      (∀ m : Fin (n + 1), ∀ j ≤ (m : ℕ), 3 * stepSide S m + sp S.L S.k j ≤ ellT S.L S.mT / 2) →
    ∀ {α₀ α₁ E₀ κ Bβ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a → α₁ ≤ a → 0 < E₀ → 0 ≤ Bβ →
      2 ^ 9 * (6 * Real.log 2 + 1) + 3 ≤ κ →
      CM * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
    ∀ (T : ∀ j : ℕ, RegularTerms (S := S) Q j α₀ α₁ E₀ κ), (∀ j, E j = (T j).E) →
    ∀ (βj ℓr : ℕ → ℝ),
      (∀ j (hj : j ≤ S.k), Cover.IsRefCoefficient a₆p C₂₀p δp Ct Cs S Q hj (c_u j hj) (T j) (βj j) (ℓr j)) →
      (∀ m : Fin (n + 1), ∀ j, 32 * (ngR S m j * sp S.L S.k j) ≤ ℓr j) → (∀ j, βw j = (N : ℝ) * βj j) →
      (∀ j, 1 ≤ j → j ≤ n → |βw j| ≤ Bβ) →
    ∀ η₁ : ℝ, C * (η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ 1 →
      (∀ m : Fin (n + 1), ∀ j, 1 ≤ j → j + OD.Nt ≤ (m : ℕ) →
        C * (sp S.L S.k j / sp S.L S.k m) * (η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ min α₀ α₁) →
      (S.L : ℝ) ^ OD.Nt ≤ S.L / min α₀ α₁ →
    ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k}), 1 ≤ (m : ℕ) →
    ∀ (H : Form1 N (SequenceAverages.N0 S)) (η : ℝ), 0 < η → η ≤ η₁ → (∀ μ x, H μ x ∈ G.lieC) →
      FieldBounds S (cube4 S m k.1) m U Q.βd η H →
      ‖consKf hG Q OD E βw cZ U (RetainedUnit.bgHc Q (Nat.succ_le_of_lt hj) gg U)
          (RetainedUnit.bgΘc Q (Nat.succ_le_of_lt hj) gg U) (Sum.inr ⟨m, k⟩) H‖ ≤
        cubeFc C C₂₀ c₁₅ (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) β κ E₀ Bβ pns * η := by
  obtain ⟨c₀, a, C, C₂₀, c₁₅, CM, pns, hc₀, ha, hC, hC₂₀, hc₁₅, hCM, hKC⟩ :=
    KCube_background G hG hGc hconn hN R₀ hL11 P₀ hP₀ hsimple ha₆p hC₂₀p hδp hCt hCs hPol β hβ0 hβ1
  refine ⟨c₀, a, C, C₂₀, c₁₅, CM, pns, hc₀, ha, hC, hC₂₀, hc₁₅, hCM, ?_⟩
  intro S Q hSL hSame hϱ hMQ h10 hββ hβb hM6 U αb C₁₇ hαb hC₁₇ hsm h16 n hj hRS hΩ hLS hN4 cc gg hBg OD E βw cZ c₀'
    c_u hCL hδ h32 h3 α₀ α₁ E₀ κ Bβ hα₀ hα₁ hα₀a hα₁a hE₀ hBβ0 hκ hCMe T hET βj ℓr hRef hℓr hβw hBβ η₁ hCη hCη' hLNt
    m k hm1 H η hη hηη hH hFB
  have hn : n + 1 ≤ S.k := Nat.succ_le_of_lt hj
  have hmn : (m : ℕ) ≤ n := Nat.lt_succ_iff.1 m.2
  have hNm : 4 * (S.L ^ (m : ℕ) + 2) < SequenceAverages.N0 S := by
    have : S.L ^ (m : ℕ) ≤ S.L ^ n := Nat.pow_le_pow_right S.Lpos hmn
    omega
  -- the conditions on the size at `η ⩽ η₁`
  have hγ : 0 ≤ C₁₇ * (S.L : ℝ) ^ S.mM * αb := by have := S.Lpos; positivity
  have hle : C * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ C * (η₁ + C₁₇ * (S.L : ℝ) ^ S.mM * αb) :=
    mul_le_mul_of_nonneg_left (by linarith only [hηη]) hC.le
  have hle' : ∀ j, 1 ≤ j → j + OD.Nt ≤ (m : ℕ) →
      C * (sp S.L S.k j / sp S.L S.k m) * (η + C₁₇ * (S.L : ℝ) ^ S.mM * αb) ≤ min α₀ α₁ := fun j h1 h2 => by
    have hsp : 0 ≤ C * (sp S.L S.k j / sp S.L S.k m) :=
      mul_nonneg hC.le (div_nonneg (Lattices.sp_pos S.Lpos j).le (Lattices.sp_pos S.Lpos m).le)
    exact (mul_le_mul_of_nonneg_left (by linarith only [hηη]) hsp).trans (hCη' m j h1 h2)
  have hb := hKC S Q hSL hSame hϱ hMQ h10 hββ hβb hM6 U αb C₁₇ hαb hC₁₇ hsm h16 m
    (Nat.lt_of_lt_of_le m.2 hn) hm1 k.1 k.2 (cc m k) (gg m k) (hBg m k hm1) H η hη hH hNm hFB hn hRS hΩ hLS OD m.2 E
    βw cZ (c₀' m k) c_u hCL hδ (h32 m) (h3 m) hα₀ hα₁ hα₀a hα₁a hE₀ hBβ0 hκ hCMe T hET βj ℓr hRef (hℓr m) hβw
    (fun j h1 h2 => hBβ j h1 (by omega)) (hle.trans hCη) hle' hLNt
  have hP : formProj hG H = H := formProj_of_mem hG hH
  calc ‖consKf hG Q OD E βw cZ U (RetainedUnit.bgHc Q hn gg U) (RetainedUnit.bgΘc Q hn gg U) (Sum.inr ⟨m, k⟩) H‖
      = ‖KCube Q OD E βw ⟨(m : ℕ), m.2⟩ ⟨k.1, k.2⟩ cZ
          ((gg m k).h (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U)
            (restrictForm S (cube0 S m k.1) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k.1)) U) 0)
          (cubeTheta (gg m k) (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U)
            (restrictForm S (cube0 S m k.1) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k.1)) U) 0)
          H‖ := by
        show ‖KCube Q OD E βw m k cZ _ _ (formProj hG H)‖ = _
        rw [hP]; rfl
    _ ≤ _ := hb
    _ = cubeFc C C₂₀ c₁₅ (min α₀ α₁) P₀.δ (S.L : ℝ) ((S.L : ℝ) ^ S.mM) β κ E₀ Bβ pns * η := by
        unfold cubeFc; ring

end RetainedSmallField
end CoreLean

end
