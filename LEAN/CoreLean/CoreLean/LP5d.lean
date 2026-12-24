module

public import CoreLean.LP5c

@[expose] public section

/-! # `lem:layer-pair`(v), LP5d: `lem:derived-real-part` for two charts

The steps "two continuations" and "the value at `B'`" of the proof of `lem:derived-real-part`. On the layer bonds of the
support let `β(B'')(c) = Ψ(B''(c), R(c))` (`0` on the other layer bonds). The maps `B'' ↦ U'(B'')` and `B'' ↦ U(β(B''))`
are holomorphic at the points of `𝔤^c` with `‖B''‖_∞ < 2ρ` (LP5b, `analyticOnNhd_psi`) and agree at the real points
(LP5c); so they agree on that set (`retained_background_extend_real_lie_identity`, which is `lem:real-points`(i)). At
`B'' = B'`, `β(B') = B` (`derived_beta_at`), so that `U'(B') = U(B)` on the bonds of the support.
* `derivedBeta`, `derivedBeta_norm`, `derivedBeta_lieC`, `derivedBeta_analyticAt`, `derived_real_part_chart`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `β(B'')(c) = Ψ(B''(c), R(c))` on a set `L` of layer bonds, `0` elsewhere. -/
def derivedBeta {ι : Type*} (L : Set ι) (R B'' : ι → Mat) : ι → Mat := by
  classical
  exact fun c => if c ∈ L then psi (B'' c) (R c) else 0

theorem derivedBeta_norm {ι : Type*} [Fintype ι] (L : Set ι) {R B'' : ι → Mat} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ ≤ 1 / 64) (hR : ∀ c, ‖R c‖ ≤ 3 * ρ) (hB'' : ‖B''‖ ≤ 2 * ρ) : ‖derivedBeta L R B''‖ ≤ 8 * ρ := by
  classical
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c => ?_
  unfold derivedBeta
  split_ifs
  · exact (derived_beta (hR c) ((norm_le_pi_norm B'' c).trans hB'') hρ).2
  · rw [norm_zero]; positivity

theorem derivedBeta_lieC {ι : Type*} [Fintype ι] (hG : G.LieInput) (L : Set ι) {R B'' : ι → Mat} {ρ : ℝ}
    (hρ : ρ ≤ 1 / 64) (hR : ∀ c, ‖R c‖ ≤ 3 * ρ) (hRl : ∀ c, R c ∈ G.lieC) (hB'' : ‖B''‖ ≤ 2 * ρ)
    (hB''l : ∀ c, B'' c ∈ G.lieC) (c : ι) : derivedBeta L R B'' c ∈ G.lieC := by
  classical
  unfold derivedBeta
  split_ifs
  · refine psi_mem hG (hB''l c) (hRl c) ?_
    have := (norm_le_pi_norm B'' c).trans hB''
    linarith only [this, hR c, hρ]
  · exact (G.lieCSubmodule hG).zero_mem

theorem derivedBeta_lie {ι : Type*} [Fintype ι] (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (L : Set ι) {R B'' : ι → Mat} {ρ : ℝ}, ρ ≤ c₀ → (∀ c, ‖R c‖ ≤ 3 * ρ) →
      (∀ c, R c ∈ G.lie) → ‖B''‖ ≤ 2 * ρ → (∀ c, B'' c ∈ G.lie) → ∀ c, derivedBeta L R B'' c ∈ G.lie := by
  classical
  have hLI := GaugeGroup.lieInput_of_isClosed hGc
  obtain ⟨c, hc, hmem⟩ := GroupMean.psi_mem_lie G hGc
  refine ⟨c / 3, by positivity, fun L R B'' ρ hρ hR hRl hB'' hB''l c' => ?_⟩
  unfold derivedBeta
  split_ifs
  · have h1 : ‖B'' c'‖ ≤ c := by
      have := (norm_le_pi_norm B'' c').trans hB''
      have : 0 ≤ ρ := by linarith only [norm_nonneg (R c'), hR c']
      linarith
    have h2 : ‖-R c'‖ ≤ c := by
      rw [norm_neg]
      linarith only [hR c', hρ]
    have := hmem (B'' c') (-R c') (hB''l c') ((G.lieSubmodule hLI).neg_mem (hRl c')) h1 h2
    rwa [neg_neg] at this
  · exact (G.lieSubmodule hLI).zero_mem

theorem psi_comp_analyticAt {ι : Type*} [Fintype ι] (c : ι) (Rc : Mat) (B'' : ι → Mat)
    (h : ‖B'' c‖ + ‖Rc‖ < Real.log 2) : AnalyticAt ℂ (fun X : ι → Mat => psi (X c) Rc) B'' := by
  have hp : AnalyticAt ℂ (fun w : Mat × Mat => psi w.1 w.2) (B'' c, Rc) := analyticOnNhd_psi _ h
  have h1 : AnalyticAt ℂ (fun X : ι → Mat => X c) B'' := analyticAt_pi_iff.1 analyticAt_id c
  have hl : AnalyticAt ℂ (fun X : ι → Mat => (X c, Rc)) B'' := h1.prod analyticAt_const
  exact AnalyticAt.comp (g := fun w : Mat × Mat => psi w.1 w.2) (f := fun X : ι → Mat => (X c, Rc)) hp hl

theorem derivedBeta_analyticAt {ι : Type*} [Fintype ι] (L : Set ι) {R B'' : ι → Mat}
    (h : ∀ c, ‖B'' c‖ + ‖R c‖ < Real.log 2) : AnalyticAt ℂ (derivedBeta L R) B'' := by
  classical
  rw [analyticAt_pi_iff]
  intro c
  unfold derivedBeta
  by_cases hc : c ∈ L
  · simp only [if_pos hc]
    exact psi_comp_analyticAt c (R c) B'' (h c)
  · simp only [if_neg hc]
    exact analyticAt_const

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- **`lem:derived-real-part` for two charts** (see the module documentation). -/
theorem derived_real_part_chart (hGc : IsClosed G.mats) {U U' V : SupportedConfig T Yf N}
    (d : SupportChart hG Q P hm Y U V) (d' : SupportChart hG Q P hm Y U' V) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ 1 / 64) (R : LBond T → Mat) (hR : ∀ c, ‖R c‖ ≤ 3 * ρ) (hRl : ∀ c, R c ∈ G.lie)
    (hB : ‖supportDeviation hG Q P hm Y U V‖ ≤ ρ) (hB' : ‖supportDeviation hG Q P hm Y U' V‖ ≤ ρ)
    (hB'l : ∀ c, supportDeviation hG Q P hm Y U' V c ∈ G.lieC)
    (hER : ∀ c ∈ retainedLayerBonds T ((T).ef '' Yf),
      NormedSpace.exp (Complex.I • supportDeviation hG Q P hm Y U' V c) * NormedSpace.exp (Complex.I • R c) =
        NormedSpace.exp (Complex.I • supportDeviation hG Q P hm Y U V c))
    (h8 : 8 * ρ < P.C_d * d.ε₁) (h2 : 2 * ρ ≤ P.C_d * d'.ε₁)
    (hReal : ∀ B'' : LBond T → Mat, (∀ c, B'' c ∈ G.lie) → ‖B''‖ < 2 * ρ →
      restrictSupport T Yf (d'.moved B'') =
        restrictSupport T Yf (d.moved (derivedBeta (retainedLayerBonds T ((T).ef '' Yf)) R B''))) :
    restrictSupport T Yf (d'.moved (supportDeviation hG Q P hm Y U' V)) =
      restrictSupport T Yf (d.moved (supportDeviation hG Q P hm Y U V)) := by
  classical
  set Lb := retainedLayerBonds T ((T).ef '' Yf) with hLb
  set B := supportDeviation hG Q P hm Y U V with hBdef
  set B' := supportDeviation hG Q P hm Y U' V with hB'def
  let F : (LBond T → Mat) → (supportBondSet T Yf → Mat) := fun B'' b =>
    ((d'.moved B'' b.val.1 b.val.2 : Matˣ) : Mat)
  let H : (LBond T → Mat) → (supportBondSet T Yf → Mat) := fun B'' b =>
    ((d.moved (derivedBeta Lb R B'') b.val.1 b.val.2 : Matˣ) : Mat)
  have hl2 := log_two_gt_eighth
  have hRlC : ∀ c, R c ∈ G.lieC := fun c => GaugeGroup.lie_subset_lieC (hRl c)
  have hF : ∀ B'' : LBond T → Mat, ‖B''‖ < 2 * ρ → (∀ c, B'' c ∈ G.lieC) → AnalyticAt ℂ F B'' := by
    intro B'' hn hl
    rw [analyticAt_pi_iff]
    intro b
    exact chart_moved_analyticAt d' B'' (lt_of_lt_of_le hn h2) hl b.val.1 b.val.2
  have hH : ∀ B'' : LBond T → Mat, ‖B''‖ < 2 * ρ → (∀ c, B'' c ∈ G.lieC) → AnalyticAt ℂ H B'' := by
    intro B'' hn hl
    have hβn : ‖derivedBeta Lb R B''‖ ≤ 8 * ρ := derivedBeta_norm Lb hρ0.le hρ hR hn.le
    have hβl := derivedBeta_lieC hG Lb hρ hR hRlC hn.le hl
    have hβa : AnalyticAt ℂ (derivedBeta Lb R) B'' := by
      refine derivedBeta_analyticAt Lb fun c => ?_
      have := (norm_le_pi_norm B'' c).trans hn.le
      linarith only [this, hR c, hρ, hl2]
    rw [analyticAt_pi_iff]
    intro b
    exact (chart_moved_analyticAt d (derivedBeta Lb R B'') (lt_of_le_of_lt hβn h8) hβl b.val.1 b.val.2).comp_of_eq
      hβa rfl
  have hFH := retained_background_extend_real_lie_identity (S := T) hG hGc (r := 2 * ρ) (by positivity) F H hF hH
    (fun B'' hn hr => by
      have h := hReal B'' hr hn
      funext b
      exact congrArg (fun v : Matˣ => (v : Mat)) (congrFun h b))
    B' (by linarith only [hB', hρ0]) hB'l
  -- `β(B') = B`
  have hβB : derivedBeta Lb R B' = B := by
    funext c
    unfold derivedBeta
    by_cases hc : c ∈ Lb
    · rw [if_pos hc]
      exact derived_beta_at ((norm_le_pi_norm B c).trans hB) ((norm_le_pi_norm B' c).trans hB') (hR c) hρ
        (hER c hc)
    · rw [if_neg hc, hBdef]
      unfold supportDeviation
      rw [if_neg hc]
  funext b
  apply Units.ext
  have h := congrFun hFH b
  simp only [F, H, hβB] at h
  exact h

end RetainedSmallField
end CoreLean

end
