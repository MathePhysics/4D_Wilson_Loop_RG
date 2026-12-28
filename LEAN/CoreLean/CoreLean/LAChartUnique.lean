module

public import CoreLean.P3B20
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # Two inner charts at the same trivial base have the same comparison solution

BALABAN_CORE.tex, `thm:critical`(ii): a real form `A` with `RD^*A = 0`, `‖A‖_{∞,*} ⩽ a₅`, and `e^{ia₀A}U₀` critical is
`𝓗(𝖷(A))`. In the core the background field `𝓗(𝔟_B)` of a cube and of a box is a canonical object; in CoreLean a chart
of `□₀` (`CubeChart`) or of a box (`ZoneChart`) carries chosen inner maps `(D, F₀)`, and with them the uniqueness clause
of `thm:critical`(ii) for these maps (the field `cov`, `RetainedSupportInnerCovariance`). This file shows that the
choice does not matter: two inner charts at the trivial base on the same domain, with the same data, have the same
comparison solution `φ(B) = A₀(ν(B))` on the polydisc of the `𝔤^c`-valued data.

* `comparison_unique_real`: at a real `B` with `‖B‖ < r` and `B₆‖B‖ ⩽ a₅`, the form `φ₁(B)` satisfies every hypothesis
  of the uniqueness clause of the second chart's conclusion: it lies in the domain and is real, it is in the Landau gauge
  (`retained_critical_supported_gauge_eq`), its norm is at most `B₆‖B‖ ⩽ a₅` (the inner bound), and its move is critical
  on the support (the real phase of the first chart and `retained_support_critical_iff`, the support having its collar,
  `retained_nested_wide_margin`). So `φ₁(B) = A₀²(Qφ₁(B))`, and `Qφ₁(B) = ν(B)` by the rows of the first chart; the
  right side is `φ₂(B)` by the definition of the comparison solution.
* `eq_lieC_of_small_ball`: two functions holomorphic at the `𝔤^c`-valued points of a ball, which agree at those points
  of a smaller ball about `0`, agree at all of them: on the subspace of the `𝔤^c`-valued data the ball is connected and
  the identity theorem applies.
* `comparison_unique`: the two comparison solutions agree at the `𝔤^c`-valued `B` with `‖B‖ < r`: at the real points of
  the smaller ball by `comparison_unique_real`, at the `𝔤^c`-valued points of that ball by
  `retained_background_extend_real_lie_identity`, and on the whole ball by `eq_lieC_of_small_ball`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages RelativeAverage
  RetainedVariational BlockPaths LatticePaths LevelsBridge PairConcrete SFBounds WalkLocal RetainedGauge AverageHolo
  BlockFormDirichlet

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **At a small real datum the two comparison solutions agree** (see the module documentation). -/
theorem comparison_unique_real {G : GaugeGroup N} (hG : G.LieInput) (T : SeqDom)
    (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM) (ΩD : Set (Tor (ellT T.L T.mT))) (hWide : T.IsWide ΩD)
    (V₀ : LBond T → GLN)
    (D₁ D₂ : Form1 N (SequenceAverages.N0 T) → retainedLayerBonds T ΩD → Mat)
    (F₁ F₂ F₂' : lieForms (n := SequenceAverages.N0 T) hG → Form1 N (SequenceAverages.N0 T))
    {α a₅ B₅ r δ βb B₆ B₆' : ℝ}
    (hC₂ : RetainedPlaquetteCriticalSupportedConclusion (S := T) hG ΩD oneC D₂ F₂ F₂' α a₅ B₅)
    (hInner₁ : RetainedSupportedInnerBackgroundAt (S := T) hG ΩD oneC V₀ D₁ F₁ r δ βb B₆ B₆')
    (hPhase₁ : RetainedSupportedInnerRealPhase (S := T) hG ΩD oneC V₀ D₁ F₁ r)
    (hRows₁ : ∀ B : LBond T → Mat, ‖B‖ < r → (∀ d, B d ∈ G.lie) →
      retainedLinearisingConstraint (S := T) ΩD oneC (retainedSupportedComparisonSolution hG ΩD oneC V₀ D₁ F₁ B) =
        retainedLayerRestrictL (S := T) ΩD (retainedBackgroundConstraint V₀ B))
    (B : LBond T → Mat) (hB : ‖B‖ < r) (hB₆ : B₆ * ‖B‖ ≤ a₅) (hreal : ∀ d, B d ∈ G.lie) :
    retainedSupportedComparisonSolution hG ΩD oneC V₀ D₁ F₁ B =
      retainedSupportedComparisonSolution hG ΩD oneC V₀ D₂ F₂ B := by
  set φ := retainedSupportedComparisonSolution hG ΩD oneC V₀ D₁ F₁ with hφdef
  obtain ⟨hP, hLG, hLie, hCrit⟩ := hPhase₁ B hB hreal
  -- the norm of `φ₁(B)`
  have hbound := (hInner₁.2 B (fun d => GaugeGroup.lie_subset_lieC (hreal d)) hB.le).2.2.2.1
  have hn1 := landauValueNorm_nonneg (S := T) (-3) (Ds2 (aC T) (oneC : Config N (SequenceAverages.N0 T))
    (D1 (aC T) oneC (φ B)))
  have hn2 := landauValueNorm_nonneg (S := T) (-3) (fun i => Lap (aC T) (oneC : Config N (SequenceAverages.N0 T))
    (φ B i))
  have hnorm : landauFieldNorm (S := T) (oneC : Config N (SequenceAverages.N0 T)) (fun _ => 1) (φ B) ≤ a₅ := by
    linarith only [hbound, hn1, hn2, hB₆]
  -- the Landau gauge of `φ₁(B)`
  have hRD0 : RsD T hG (fun _ => True) (fun W : GLN => LogM (W : Mat)) (oneC : Config N (SequenceAverages.N0 T)) 1
      (T.ef ⁻¹' ΩD) (retainedFluctuationDs hG ΩD oneC (φ B)) = 0 := by
    have he := retained_critical_supported_gauge_eq hG ΩD (oneC : Config N (SequenceAverages.N0 T)) (φ B) hP
    simp only [LinearMap.comp_apply] at he
    rw [he]
    simpa only [retainedFunctionalGauge, InLandauGauge, LinearMap.comp_apply, Ds1L_apply] using hLG
  have hRD : (RsD T hG (fun _ => True) (fun W : GLN => LogM (W : Mat)) (oneC : Config N (SequenceAverages.N0 T)) 1
      (T.ef ⁻¹' ΩD) ∘ₗ retainedFluctuationDs hG ΩD oneC) (φ B) = 0 := by
    rw [LinearMap.comp_apply]; exact hRD0
  -- the criticality on the support
  have hCrit' : SupportedCriticalField T hG (T.ef ⁻¹' ΩD)
      (restrictSupport T (T.ef ⁻¹' ΩD) (moveC oneC (aC T • φ B))) := by
    have hcol : SupportCollar T (T.ef ⁻¹' ΩD) := fun x y hy hx => retained_nested_wide_margin ΩD hWide y hy _ hx
    exact (retained_support_critical_iff T hG _ hcol hRM _).1 hCrit
  -- the uniqueness clause of the second chart
  have hU := hC₂.2.1 (φ B) hP hLie hRD hnorm hCrit'
  rw [hRows₁ B hB hreal] at hU
  exact hU

omit [NeZero N] in
/-- **The identity theorem on the `𝔤^c`-valued data, from a small ball to a ball** (see the module
documentation). -/
theorem eq_lieC_of_small_ball {G : GaugeGroup N} (hG : G.LieInput) {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {r ρ : ℝ} (hρ : 0 < ρ) (F H : (ι → Mat) → E)
    (hF : ∀ B : ι → Mat, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ F B)
    (hH : ∀ B : ι → Mat, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ H B)
    (hEq : ∀ B : ι → Mat, ‖B‖ < ρ → (∀ c, B c ∈ G.lieC) → F B = H B) :
    ∀ B : ι → Mat, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → F B = H B := by
  intro B hB hBl
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hB
  let V : Submodule ℂ (ι → Mat) := Submodule.pi Set.univ fun _ => GaugeGroup.lieCSubmodule hG
  have hmemV : ∀ v : V, ∀ c, (v : ι → Mat) c ∈ G.lieC := fun v c =>
    (GaugeGroup.mem_lieCSubmodule hG).1 ((Submodule.mem_pi.1 v.2) c (Set.mem_univ c))
  let f : V → E := fun v => F v
  let g : V → E := fun v => H v
  have hfa : AnalyticOnNhd ℂ f (Metric.ball (0 : V) r) := fun v hv => by
    have hv' : ‖(v : ι → Mat)‖ < r := by rw [mem_ball_zero_iff] at hv; exact hv
    exact (hF v hv' (hmemV v)).comp_of_eq (V.subtypeL.analyticAt v) rfl
  have hga : AnalyticOnNhd ℂ g (Metric.ball (0 : V) r) := fun v hv => by
    have hv' : ‖(v : ι → Mat)‖ < r := by rw [mem_ball_zero_iff] at hv; exact hv
    exact (hH v hv' (hmemV v)).comp_of_eq (V.subtypeL.analyticAt v) rfl
  have hfg : f =ᶠ[𝓝 (0 : V)] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : V) hρ] with v hv
    rw [mem_ball_zero_iff] at hv
    exact hEq v hv (hmemV v)
  have hBV : B ∈ V := Submodule.mem_pi.2 fun c _ => (GaugeGroup.mem_lieCSubmodule hG).2 (hBl c)
  have heq := hfa.eqOn_of_preconnected_of_eventuallyEq hga (convex_ball (0 : V) r).isPreconnected
    (Metric.mem_ball_self hr) hfg (x := ⟨B, hBV⟩) (by rw [mem_ball_zero_iff]; exact hB)
  exact heq

/-- **Two inner charts at the trivial base with the same data have the same comparison solution** on the polydisc
of the `𝔤^c`-valued data (see the module documentation). -/
theorem comparison_unique {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (T : SeqDom)
    (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM) (ΩD : Set (Tor (ellT T.L T.mT))) (hWide : T.IsWide ΩD)
    (V₀ : LBond T → GLN)
    (D₁ D₂ : Form1 N (SequenceAverages.N0 T) → retainedLayerBonds T ΩD → Mat)
    (F₁ F₂ F₂' : lieForms (n := SequenceAverages.N0 T) hG → Form1 N (SequenceAverages.N0 T))
    {α a₅ B₅ r δ βb B₆ B₆' δ' βb' B₆₂ B₆₂' : ℝ} (ha₅ : 0 < a₅)
    (hC₂ : RetainedPlaquetteCriticalSupportedConclusion (S := T) hG ΩD oneC D₂ F₂ F₂' α a₅ B₅)
    (hInner₁ : RetainedSupportedInnerBackgroundAt (S := T) hG ΩD oneC V₀ D₁ F₁ r δ βb B₆ B₆')
    (hInner₂ : RetainedSupportedInnerBackgroundAt (S := T) hG ΩD oneC V₀ D₂ F₂ r δ' βb' B₆₂ B₆₂')
    (hPhase₁ : RetainedSupportedInnerRealPhase (S := T) hG ΩD oneC V₀ D₁ F₁ r)
    (hRows₁ : ∀ B : LBond T → Mat, ‖B‖ < r → (∀ d, B d ∈ G.lie) →
      retainedLinearisingConstraint (S := T) ΩD oneC (retainedSupportedComparisonSolution hG ΩD oneC V₀ D₁ F₁ B) =
        retainedLayerRestrictL (S := T) ΩD (retainedBackgroundConstraint V₀ B))
    (B : LBond T → Mat) (hB : ‖B‖ < r) (hBl : ∀ d, B d ∈ G.lieC) :
    retainedSupportedComparisonSolution hG ΩD oneC V₀ D₁ F₁ B =
      retainedSupportedComparisonSolution hG ΩD oneC V₀ D₂ F₂ B := by
  have hr : 0 < r := lt_of_le_of_lt (norm_nonneg _) hB
  set ρ : ℝ := min r (a₅ / (|B₆| + 1)) with hρdef
  have hpos : 0 < |B₆| + 1 := by positivity
  have hρ : 0 < ρ := lt_min hr (div_pos ha₅ hpos)
  -- the analyticity of the two solutions at the `𝔤^c`-valued data of the ball
  have hA₁ : ∀ B' : LBond T → Mat, ‖B'‖ < r → (∀ d, B' d ∈ G.lieC) →
      AnalyticAt ℂ (retainedSupportedComparisonSolution hG ΩD oneC V₀ D₁ F₁) B' :=
    fun B' hB' hl => (hInner₁.2 B' hl hB'.le).1
  have hA₂ : ∀ B' : LBond T → Mat, ‖B'‖ < r → (∀ d, B' d ∈ G.lieC) →
      AnalyticAt ℂ (retainedSupportedComparisonSolution hG ΩD oneC V₀ D₂ F₂) B' :=
    fun B' hB' hl => (hInner₂.2 B' hl hB'.le).1
  -- the real data of the smaller ball
  have hreal : ∀ B' : LBond T → Mat, ‖B'‖ < ρ → (∀ d, B' d ∈ G.lie) →
      retainedSupportedComparisonSolution hG ΩD oneC V₀ D₁ F₁ B' =
        retainedSupportedComparisonSolution hG ΩD oneC V₀ D₂ F₂ B' := by
    intro B' hB' hl
    have h1 : ‖B'‖ < r := lt_of_lt_of_le hB' (min_le_left _ _)
    have h2 : ‖B'‖ < a₅ / (|B₆| + 1) := lt_of_lt_of_le hB' (min_le_right _ _)
    have e1 : B₆ * ‖B'‖ ≤ (|B₆| + 1) * ‖B'‖ :=
      mul_le_mul_of_nonneg_right ((le_abs_self B₆).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
    have e2 : (|B₆| + 1) * ‖B'‖ < (|B₆| + 1) * (a₅ / (|B₆| + 1)) := mul_lt_mul_of_pos_left h2 hpos
    rw [mul_div_cancel₀ _ hpos.ne'] at e2
    exact comparison_unique_real hG T hRM ΩD hWide V₀ D₁ D₂ F₁ F₂ F₂' hC₂ hInner₁ hPhase₁ hRows₁ B' h1
      (e1.trans e2.le) hl
  -- the `𝔤^c`-valued data of the smaller ball
  have hsmall := retained_background_extend_real_lie_identity (S := T) hG hGc hρ _ _
    (fun B' hB' hl => hA₁ B' (lt_of_lt_of_le hB' (min_le_left _ _)) hl)
    (fun B' hB' hl => hA₂ B' (lt_of_lt_of_le hB' (min_le_left _ _)) hl) hreal
  exact eq_lieC_of_small_ball hG hρ _ _ hA₁ hA₂ hsmall B hB hBl

end RetainedSmallField
end CoreLean

end
