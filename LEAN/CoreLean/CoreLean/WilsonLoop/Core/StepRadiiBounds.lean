module

public import CoreLean.WilsonLoop.Core.FinerGauge
public import CoreLean.WilsonLoop.Core.RangedFieldBounds
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentsIn
public import CoreLean.WilsonLoop.Core.AdmissibleParams
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

@[expose] public section

/-!
# The radii of the expansions of a step

`lem:step-radii` (Core, `BALABAN_CORE.tex`). The step from the order `n` to the order `n + 1` has the threshold `ε^f` of its potentials
and the number `η̄₀ = C_ηε^f`; the radius of its expansions is `r_s = ρ_{2,n}/(2^{10}L³η̄₀)`, and `t_* = ½ρ_{2,n}`.

* `exists_fieldNums`: the source `𝔟(q; A)` is at most `C_𝔟‖gA‖` at the admissible quadruples, so that the hypotheses `FieldNums` hold.
* `stepCη`: the number `C_η = 60C₁₉c₁(½, δ₅)e^{112κ₁}C_𝔟`; `three_mul_η₀_lt`: `3η₀ < η̄₀` for `‖gA‖ < ε^f`.
* `stepExpansionRadius`: the number `r_s` (`eq:step-radius`); `stepExpansionRadius_conditions`:
  `lem:step-radii`(i), `eq:step-radii-conditions`.
* `exists_gamma_step_radii`: `lem:step-radii`(ii), the hypothesis `eq:step-radii` for a small `γ`.
-/

open scoped Classical Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The size of the source -/

/-- **The source is at most `C_𝔟‖gA‖`** at the admissible quadruples and for `‖gA‖ ≤ r_*`, in the unit of the bonds of the rows. So the
hypotheses `FieldNums` hold with `B_𝔟 = C_𝔟‖gA‖`. -/
theorem exists_fieldNums (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1)
    (rM : ℝ) (hrM : 0 < rM) :
    ∃ c Cb rs : ℝ, 0 < c ∧ 0 < Cb ∧ 0 < rs ∧ ∀ {S : SeqDom} {n : ℕ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
      {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
      {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
      {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq S n mw hmw' hC).L (WalkFamilies.walkSeq S n mw hmw' hC).mT))} [Fact (S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw' hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw' hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 27 ≤ S.R →
      (∀ q, QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β q 0 ⊆ QSmall G c 9 q) →
      0 ≤ C₁₉ → 27 ≤ (walkSeq S n mw hmw' hC).R → 0 < F.δ → 0 ≤ F.β →
      (walkSeq S n mw hmw' hC).toContSeq.r1 (1 / 2) (F.δ / 4 / 2) ≤
        (((walkSeq S n mw hmw' hC).R * (walkSeq S n mw hmw' hC).L ^ (walkSeq S n mw hmw' hC).mM : ℕ) : ℝ) →
      9 ≤ S.L → 4 * S.L ^ n < SequenceAverages.N0 S → 2 * S.L ≤ S.R * S.L ^ S.mM →
      (walkSeq S n mw hmw' hC).L ≤ (walkSeq S n mw hmw' hC).R * (walkSeq S n mw hmw' hC).L ^ (walkSeq S n mw hmw' hC).mM →
      ∀ (U₁ : Config N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)))
        (v : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)))
        (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)), ‖(g : ℂ) • A‖ ≤ rs →
          FieldNums O (Quad.move U₁ v) g A (Cb * ‖(g : ℂ) • A‖) := by
  obtain ⟨c, Cb, hc, hCb, hR⟩ := rows_quad_data G hGc hN h h28 rM hrM
  have hL0 : 0 ≤ Lr h := (Lr_pos h).le
  have hCul : 0 ≤ Cul h rM := by unfold Cul; positivity
  have hK : 0 < 1 + 2 * Lr h ^ 3 * Cb := by positivity
  have ha7 : 0 < a7 h rM := a7_pos hrM
  set P := ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ with hP
  have hP0 : 0 ≤ P := norm_nonneg _
  set K := 1 + 2 * Lr h ^ 3 * Cb with hKd
  have hC0 : 0 ≤ P * (K + 2 * Lr h ^ 3 * (Cul h rM * (a7 h rM * K))) := by positivity
  refine ⟨c, P * (K + 2 * Lr h ^ 3 * (Cul h rM * (a7 h rM * K))) + 1, a7 h rM / K, hc, by linarith only [hC0], div_pos ha7 hK,
    fun {S n F hj mw hmw' hC Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ ΩD} _ O hSh hlev hR2 hRM hML hR8 h𝔔 hC19 hR27 hδ hβ hr1 hL9 hN0 hRM2 hRMT
      U₁ v g A hA => ?_⟩
  subst hSh
  have hKA : K * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM := by rw [mul_comm]; exact (le_div_iff₀ hK).1 hA
  have hKA0 : 0 ≤ K * ‖(g : ℂ) • A‖ := mul_nonneg hK.le (norm_nonneg _)
  refine ⟨hC19, hR27, hδ, hβ, hr1, (c1_pos _ (by norm_num) (by positivity)).le, hL9, hN0, hRM2, hRMT,
    mul_nonneg (by linarith only [hC0]) (norm_nonneg _), fun X Z hadm c' => (layerNorm_ge _ _ c').trans ?_⟩
  rw [← YSigma_gcells X Z] at hadm
  refine ((hR S rfl hj mw hmw' hC O.hD hlev hR2 hRM hML (by omega) _ h𝔔 U₁ v hadm O.σ.cset O.σ.bset
    (fun c hc => (O.σ_c c).1 hc) hG g).1 A hKA).trans ?_
  have h1 : (K * ‖(g : ℂ) • A‖) ^ 2 ≤ a7 (hS S) rM * K * ‖(g : ℂ) • A‖ := by
    rw [sq]; exact (mul_le_mul_of_nonneg_right hKA hKA0).trans_eq (by ring)
  have h2 := mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hCul)
    (show 0 ≤ 2 * Lr (hS S) ^ 3 by positivity)) (K * ‖(g : ℂ) • A‖)) hP0
  refine h2.trans (le_of_eq_of_le (b := P * (K + 2 * Lr (hS S) ^ 3 * (Cul (hS S) rM * (a7 (hS S) rM * K))) * ‖(g : ℂ) • A‖)
    (by ring) (mul_le_mul_of_nonneg_right (by linarith only) (norm_nonneg _)))

/-! ### The conditions on the radii -/

section Radii

variable {S : SeqDom} {n mw : ℕ}

/-- The number `C_η = 60C₁₉c₁(½, δ₅)e^{112κ₁}C_𝔟`. -/
def stepCη (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) (F : WalkNums) (κp C₁₉ Cb : ℝ) : ℝ :=
  3 * FieldNums.η₀ hmw' hC F κp C₁₉ Cb

theorem stepCη_pos {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {F : WalkNums} {κp C₁₉ Cb : ℝ}
    (hδ : 0 < F.δ) (h19 : 0 < C₁₉) (hCb : 0 < Cb) : 0 < stepCη hmw' hC F κp C₁₉ Cb := by
  have h1 : 0 < (walkSeq S n mw hmw' hC).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) := c1_pos _ (by norm_num) (by positivity)
  unfold stepCη FieldNums.η₀
  positivity

/-- **`3η₀ < η̄₀ = C_ηε^f`** for the number `η₀` of the data `B_𝔟 = C_𝔟‖gA‖` with `‖gA‖ < ε^f`. -/
theorem three_mul_η₀_lt {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {F : WalkNums} {κp C₁₉ Cb a εf : ℝ}
    (hδ : 0 < F.δ) (h19 : 0 < C₁₉) (hCb : 0 < Cb) (ha : a < εf) :
    3 * FieldNums.η₀ hmw' hC F κp C₁₉ (Cb * a) < stepCη hmw' hC F κp C₁₉ Cb * εf := by
  refine lt_of_eq_of_lt (b := stepCη hmw' hC F κp C₁₉ Cb * a) ?_ (mul_lt_mul_of_pos_left ha (stepCη_pos hδ h19 hCb))
  unfold stepCη FieldNums.η₀
  ring

/-- **The radius `r_s = ρ_{2,n}/(2^{10}L³η̄₀)`** (`eq:step-radius`). -/
def stepExpansionRadius (L : ℕ) (ρ₂ ηb : ℝ) : ℝ := ρ₂ / (2 ^ 10 * (L : ℝ) ^ 3 * ηb)

/-- **`lem:step-radii`(i)** (`eq:step-radii-conditions`): the conditions on the radii if `2⁵L³η̄₀ ≤ ρ_{2,n}` and `3η₀ < η̄₀`, with
`t_* = ½ρ_{2,n}` and `t_A + t_J ≤ ½ρ_{2,n}`. -/
theorem stepExpansionRadius_conditions {L : ℕ} (hL : 1 ≤ L) {ρ₂ ηb η₀ tA tJ : ℝ}
    (hη₀ : 0 ≤ η₀) (hη : 3 * η₀ < ηb)
    (hρ : 2 ^ 5 * (L : ℝ) ^ 3 * ηb ≤ ρ₂) (ht : tA + tJ ≤ 1 / 2 * ρ₂) :
    0 < stepExpansionRadius L ρ₂ ηb ∧ 3 * (L : ℝ) ^ 3 * (1 + 76 * stepExpansionRadius L ρ₂ ηb) * η₀
        < 1 / 3 * ρ₂ ∧ 4 * η₀ < 1 / 2 * ρ₂ ∧
      tA + tJ + 2 * η₀ < ρ₂ ∧ (1 + stepExpansionRadius L ρ₂ ηb) * η₀ < 1 / 16 * ρ₂ := by
  have hηb : 0 < ηb := by linarith only [hη₀, hη]
  have hL3 : (1 : ℝ) ≤ (L : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hL)
  have hL0 : (0 : ℝ) < (L : ℝ) ^ 3 := by linarith only [hL3]
  have h1 : ηb ≤ (L : ℝ) ^ 3 * ηb := le_mul_of_one_le_left hηb.le hL3
  have hρ0 : 0 < ρ₂ := by linarith only [hρ, h1, hηb]
  have hr : 0 < stepExpansionRadius L ρ₂ ηb := div_pos hρ0 (by positivity)
  have hrη : 2 ^ 10 * ((L : ℝ) ^ 3 * (stepExpansionRadius L ρ₂ ηb * ηb)) = ρ₂ := by
    unfold stepExpansionRadius; field_simp
  have h2 : stepExpansionRadius L ρ₂ ηb * η₀ ≤ stepExpansionRadius L ρ₂ ηb * ηb :=
      mul_le_mul_of_nonneg_left (by linarith only [hη, hη₀]) hr.le
  have h3 := mul_le_mul_of_nonneg_left h2 hL0.le
  have h4 : (L : ℝ) ^ 3 * η₀ ≤ (L : ℝ) ^ 3 * ηb := mul_le_mul_of_nonneg_left (by linarith only [hη, hη₀]) hL0.le
  have h5 : stepExpansionRadius L ρ₂ ηb * ηb ≤ (L : ℝ) ^ 3 * (stepExpansionRadius L ρ₂ ηb * ηb) :=
      le_mul_of_one_le_left (by positivity) hL3
  refine ⟨hr, ?_, by linarith only [hη, h1, hρ, hρ0], by linarith only [hη, h1, hρ, hρ0, ht], ?_⟩
  · have e : 3 * (L : ℝ) ^ 3 * (1 + 76 * stepExpansionRadius L ρ₂ ηb) * η₀ =
        3 * ((L : ℝ) ^ 3 * η₀) + 228 * ((L : ℝ) ^ 3 * (stepExpansionRadius L ρ₂ ηb * η₀)) := by ring
    rw [e]; linarith only [h3, h4, hrη, hρ, hρ0]
  · rw [add_mul, one_mul]; linarith only [h2, h5, hrη, hη, hη₀, h1, hρ, hρ0]

end Radii

/-! ### The radii for small `γ` -/

/-- **`lem:step-radii`(ii)**: if `p₀ < q₀`, there is a number `γ₅ > 0`, which depends on the constants other than `γ`, such that
`2⁵L³η̄₀ ≤ ρ_{2,n}` (`eq:step-radii`) for every step of every admissible system of parameters with `γ ≤ γ₅`. Here `η̄₀ = C_ηε^f` with
`ε^f = max{(5/3)ϑ_n, πC₁₂ε_n}`, and `ρ_{2,n} = cα_{0,n}`. -/
theorem exists_gamma_step_radii (D : ThresholdData) (hpq : D.p₀ < D.q₀) (L : ℕ) {Cη C₁₂ c : ℝ} (hCη : 0 ≤ Cη) (hC₁₂ : 0 ≤ C₁₂)
    (hc : 0 < c) :
    ∃ γ₅ : ℝ, 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ → ∀ {s : StepNumbers} {C : CubeSystem}, C.L = L →
      s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → ∀ n ≤ C.k,
        2 ^ 5 * (L : ℝ) ^ 3 * (Cη * max (5 / 3 * s.ϑ n) (Real.pi * C₁₂ * s.ε n)) ≤ c * s.α₀ n := by
  set Kf := Cη * max (5 / 3 * D.A₁) (Real.pi * C₁₂ * D.A₀) with hKf
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  have hKf0 : 0 ≤ Kf := mul_nonneg hCη (le_max_of_le_left (by positivity))
  have hcC : 0 < c * D.Cα₀ := mul_pos hc D.Cα₀_pos
  set q := 2 ^ 5 * (L : ℝ) ^ 3 * Kf / (c * D.Cα₀) with hq
  have hq0 : 0 ≤ q := by positivity
  have hd : 0 < D.q₀ - D.p₀ := sub_pos.2 hpq
  set X := 1 + q ^ (1 / (D.q₀ - D.p₀)) with hX
  have hX0 : 0 ≤ q ^ (1 / (D.q₀ - D.p₀)) := Real.rpow_nonneg hq0 _
  refine ⟨Real.exp (-(X / 2)), Real.exp_pos _, fun γ hγ hγ5 {s C} hL hs n hn => ?_⟩
  -- `x = log ĝ_n^{-2} ≥ X`
  have hx : X ≤ logInv (s.ĝ n) := by
    refine le_trans ?_ (hs.logInv_ge hn)
    show X ≤ logInv γ
    have := Real.log_le_log hγ hγ5
    rw [Real.log_exp] at this
    rw [logInv_eq]; linarith only [this]
  have hx0 : 0 < logInv (s.ĝ n) := by linarith only [hx, hX0]
  have hg := hs.ĝ_pos n hn
  have h1 : q ≤ logInv (s.ĝ n) ^ (D.q₀ - D.p₀) := by
    have h2 := Real.rpow_le_rpow hX0 (show q ^ (1 / (D.q₀ - D.p₀)) ≤ logInv (s.ĝ n) by linarith only [hx]) hd.le
    rwa [← Real.rpow_mul hq0, one_div_mul_cancel hd.ne', Real.rpow_one] at h2
  have h2 : 2 ^ 5 * (L : ℝ) ^ 3 * Kf ≤ c * D.Cα₀ * logInv (s.ĝ n) ^ (D.q₀ - D.p₀) := by
    rw [hq, div_le_iff₀ hcC] at h1; linarith only [h1]
  have e : logInv (s.ĝ n) ^ D.q₀ = logInv (s.ĝ n) ^ (D.q₀ - D.p₀) * logInv (s.ĝ n) ^ D.p₀ := by
    rw [← Real.rpow_add hx0, sub_add_cancel]
  have hp : 0 ≤ s.ĝ n * logInv (s.ĝ n) ^ D.p₀ := mul_nonneg hg.le (Real.rpow_nonneg hx0.le _)
  have hε : s.ε n = D.A₀ * (s.ĝ n * logInv (s.ĝ n) ^ D.p₀) := by rw [← mul_assoc]; exact hs.ε_eq n hn
  have hϑ : s.ϑ n = D.A₁ * (s.ĝ n * logInv (s.ĝ n) ^ D.p₀) := by
    have h3 : s.ϑ n = D.A₁ / D.A₀ * s.ε n := hs.ϑ_eq n hn
    rw [h3, hε]; field_simp
  have hα : s.α₀ n = D.Cα₀ * logInv (s.ĝ n) ^ (D.q₀ - D.p₀) * (s.ĝ n * logInv (s.ĝ n) ^ D.p₀) := by
    have h3 : s.α₀ n = D.Cα₀ * s.ĝ n * logInv (s.ĝ n) ^ D.q₀ := hs.α₀_eq n hn
    rw [h3, e]; ring
  have hm : max (5 / 3 * s.ϑ n) (Real.pi * C₁₂ * s.ε n) =
      max (5 / 3 * D.A₁) (Real.pi * C₁₂ * D.A₀) * (s.ĝ n * logInv (s.ĝ n) ^ D.p₀) := by
    rw [hε, hϑ, max_mul_of_nonneg _ _ hp]
    exact congrArg₂ max (by ring) (by ring)
  have h3 := mul_le_mul_of_nonneg_right h2 hp
  rw [hm, hα]
  linarith only [h3]

end CoreLean.WilsonLoop

end
