import CoreLean.CubeCovGc

/-! # `prop:cube-gauge`, CG7c-d1: `𝓗(𝔟_{Ad_cB}) = Ad_c𝓗(𝔟_B)` at the trivial pair, `c ∈ G^c`

Proof of `prop:cube-gauge`, "The covariance (iii)": "At the trivial pair the functions of Theorem
`thm:background-field` satisfy `𝓗(𝔟_{Ad_cB}) = Ad_c𝓗(𝔟_B)` … for `B` and `Ad_cB` in their polydisc." The form
`𝓗(𝔟_B)` is the moved form `φ(B − B_ext) + H_ext(B)` (`retainedSupportMovedForm`): the comparison solution at the
inner data and the exterior form of the exterior data. The exterior data and the exterior form are read off `B`
bond by bond, so that they commute with `Ad_c` (`exteriorData_Ad`, `exteriorForm_Ad`), and the inner data
`B − B_ext` are `𝔤^c`-valued of norm at most `‖B‖` (`innerData_lieC`, `norm_innerData_le`). For `c ∈ G` the identity
follows from `comparison_Ad_lieC_of_mem` (`movedForm_Ad_of_mem`); for `c ∈ G^c` from `cov_complexified`, the moved
form being holomorphic on the ball (the moved minimiser) and `Ad` a holomorphic representation on the forms
(`movedForm_Ad`).
* `exteriorData_Ad`, `exteriorForm_Ad`, `innerData_lieC`, `norm_innerData_le`, `AdFormsCL`, `analyticAt_AdForms_expU`,
  `movedForm_Ad_of_mem`, `movedForm_Ad`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages RelativeAverage
  RetainedVariational BlockPaths LatticePaths LevelsBridge PairConcrete SFBounds WalkLocal RetainedGauge AverageHolo
  BlockFormDirichlet

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

section Exterior

variable {T : SeqDom} (W : Set (Site (SequenceAverages.N0 T))) (Ω : Set (Tor (ellT T.L T.mT)))

/-- The exterior data commute with `Ad_c`. -/
theorem exteriorData_Ad (c : GLN) (B : LBond T → Mat) :
    retainedSupportExteriorData W Ω (fun d => Ad c (B d)) = fun d => Ad c (retainedSupportExteriorData W Ω B d) := by
  funext d
  unfold retainedSupportExteriorData
  split_ifs <;> simp [Ad]

/-- The exterior form commutes with `Ad_c`. -/
theorem exteriorForm_Ad (hΩ : T.IsWide Ω) (c : GLN) (B : LBond T → Mat) :
    retainedSupportExteriorForm W Ω hΩ (fun d => Ad c (B d)) =
      AdF1 (fun _ => c) (retainedSupportExteriorForm W Ω hΩ B) := by
  funext i x
  simp only [retainedSupportExteriorForm, AdF1]
  split_ifs
  · rw [Ad_smul]
  · simp [Ad]

/-- The inner data are `𝔤^c`-valued. -/
theorem innerData_lieC {G : GaugeGroup N} (hG : G.LieInput) (B : LBond T → Mat) (hB : ∀ d, B d ∈ G.lieC) :
    ∀ d, (B - retainedSupportExteriorData W Ω B) d ∈ G.lieC := by
  intro d
  simp only [Pi.sub_apply, retainedSupportExteriorData]
  split_ifs
  · rw [sub_self]; exact (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.zero_mem _)
  · rw [sub_zero]; exact hB d

/-- The inner data have norm at most `‖B‖`. -/
theorem norm_innerData_le (B : LBond T → Mat) : ‖B - retainedSupportExteriorData W Ω B‖ ≤ ‖B‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun d => ?_
  simp only [Pi.sub_apply, retainedSupportExteriorData]
  split_ifs
  · rw [sub_self, norm_zero]; exact norm_nonneg _
  · rw [sub_zero]; exact norm_le_pi_norm B d

end Exterior

variable [NeZero N]

/-- `Ad_c` on `1`-forms, as a continuous linear map. -/
def AdFormsCL {n : ℕ} [NeZero n] (c : GLN) : Form1 N n →L[ℂ] Form1 N n :=
  LinearMap.toContinuousLinearMap (AdFormsL (N := N) (n := n) c)

theorem AdFormsCL_apply {n : ℕ} [NeZero n] (c : GLN) (A : Form1 N n) : AdFormsCL c A = AdF1 (fun _ => c) A := by
  rw [AdFormsCL, LinearMap.coe_toContinuousLinearMap']
  rfl

theorem AdFormsCL_one {n : ℕ} [NeZero n] : AdFormsCL (N := N) (n := n) 1 = ContinuousLinearMap.id ℂ _ := by
  ext1 A
  funext μ x
  simp [AdFormsCL_apply, AdF1]

theorem AdFormsCL_mul {n : ℕ} [NeZero n] (c d : GLN) :
    AdFormsCL (N := N) (n := n) (c * d) = (AdFormsCL c).comp (AdFormsCL d) := by
  ext1 A
  funext μ x
  simp only [ContinuousLinearMap.comp_apply, AdFormsCL_apply, AdF1]
  exact Ad_mul c d (A μ x)

/-- `M ↦ Ad_{e^M}A` is holomorphic on the forms. -/
theorem analyticAt_AdForms_expU {n : ℕ} [NeZero n] (A : Form1 N n) (M₀ : Mat) :
    AnalyticAt ℂ (fun M : Mat => AdFormsCL (expU M) A) M₀ :=
  AnalyticAt.pi fun μ => AnalyticAt.pi fun x => analyticAt_Ad_expU (A μ x) M₀


/-- **The moved form at the trivial pair commutes with `Ad_c`, `c ∈ G`, on the ball.** -/
theorem movedForm_Ad_of_mem {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (T : SeqDom)
    (hh : 1 ≤ hS T) (hn : ∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM)
    (hComplex : G.carrier ≤ G.complexified) (W : Set (Site (SequenceAverages.N0 T)))
    (ΩD : Set (Tor (ellT T.L T.mT))) (hWide : T.IsWide ΩD)
    {V₀ : LBond T → GLN} (hV₀ : ∀ b, V₀ b = 1)
    (D : Form1 N (SequenceAverages.N0 T) → retainedLayerBonds T ΩD → Mat)
    (F₀ F₁ : lieForms (n := SequenceAverages.N0 T) hG → Form1 N (SequenceAverages.N0 T))
    {α a₅ B₅ r δ βb B₆ B₆' : ℝ} (ha₅ : 0 < a₅) (hr : 0 < r)
    (hC : RetainedPlaquetteCriticalSupportedConclusion (S := T) hG ΩD oneC D F₀ F₁ α a₅ B₅)
    (hInner : RetainedSupportedInnerBackgroundAt (S := T) hG ΩD oneC V₀ D F₀ r δ βb B₆ B₆')
    (hPhase : RetainedSupportedInnerRealPhase (S := T) hG ΩD oneC V₀ D F₀ r)
    (hRows : ∀ B : LBond T → Mat, ‖B‖ < r → (∀ d, B d ∈ G.lie) →
      retainedLinearisingConstraint (S := T) ΩD oneC (retainedSupportedComparisonSolution hG ΩD oneC V₀ D F₀ B) =
        retainedLayerRestrictL (S := T) ΩD (retainedBackgroundConstraint V₀ B))
    {c : GLN} (hcG : c ∈ G.carrier) :
    ∀ B : LBond T → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < r →
      retainedSupportMovedForm hG W ΩD hWide oneC V₀ D F₀ (fun d => Ad c (B d)) =
        AdF1 (fun _ => c) (retainedSupportMovedForm hG W ΩD hWide oneC V₀ D F₀ B) := by
  intro B hB hBr
  have hcov := comparison_Ad_lieC_of_mem hG hGc T hh hn hRM hComplex ΩD hWide hV₀ D F₀ F₁ ha₅ hr hC hInner hPhase
    hRows hcG (B - retainedSupportExteriorData W ΩD B) (innerData_lieC W ΩD hG B hB)
    ((norm_innerData_le W ΩD B).trans_lt hBr)
  have e : (fun d => Ad c (B d)) - retainedSupportExteriorData W ΩD (fun d => Ad c (B d)) =
      fun d => Ad c ((B - retainedSupportExteriorData W ΩD B) d) := by
    rw [exteriorData_Ad]
    funext d
    simp only [Pi.sub_apply]
    rw [Ad_sub]
  unfold retainedSupportMovedForm
  rw [e, hcov, exteriorForm_Ad]
  funext μ x
  simp only [AdF1, Pi.add_apply]
  rw [Ad_add]

/-- **`𝓗(𝔟_{Ad_cB}) = Ad_c𝓗(𝔟_B)` at the trivial pair for `c ∈ G^c`**, for `B` and `Ad_cB` in the ball. -/
theorem movedForm_Ad {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (T : SeqDom)
    (hh : 1 ≤ hS T) (hn : ∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM)
    (hComplex : G.carrier ≤ G.complexified) (W : Set (Site (SequenceAverages.N0 T)))
    (ΩD : Set (Tor (ellT T.L T.mT))) (hWide : T.IsWide ΩD)
    {V₀ : LBond T → GLN} (hV₀ : ∀ b, V₀ b = 1)
    (D : Form1 N (SequenceAverages.N0 T) → retainedLayerBonds T ΩD → Mat)
    (F₀ F₁ : lieForms (n := SequenceAverages.N0 T) hG → Form1 N (SequenceAverages.N0 T))
    {α a₅ B₅ r δ βb B₆ B₆' aV0 Cmm : ℝ} (ha₅ : 0 < a₅) (hr : 0 < r)
    (hMove : RetainedSupportMovedMinimiserAt (S := T) hG W ΩD hWide oneC V₀ D F₀ r aV0 Cmm)
    (hC : RetainedPlaquetteCriticalSupportedConclusion (S := T) hG ΩD oneC D F₀ F₁ α a₅ B₅)
    (hInner : RetainedSupportedInnerBackgroundAt (S := T) hG ΩD oneC V₀ D F₀ r δ βb B₆ B₆')
    (hPhase : RetainedSupportedInnerRealPhase (S := T) hG ΩD oneC V₀ D F₀ r)
    (hRows : ∀ B : LBond T → Mat, ‖B‖ < r → (∀ d, B d ∈ G.lie) →
      retainedLinearisingConstraint (S := T) ΩD oneC (retainedSupportedComparisonSolution hG ΩD oneC V₀ D F₀ B) =
        retainedLayerRestrictL (S := T) ΩD (retainedBackgroundConstraint V₀ B)) :
    ∀ c ∈ G.complexified, ∀ B : LBond T → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < r → ‖(fun d => Ad c (B d))‖ < r →
      retainedSupportMovedForm hG W ΩD hWide oneC V₀ D F₀ (fun d => Ad c (B d)) =
        AdF1 (fun _ => c) (retainedSupportMovedForm hG W ΩD hWide oneC V₀ D F₀ B) :=
  cov_complexified hG (retainedSupportMovedForm hG W ΩD hWide oneC V₀ D F₀) (fun c => AdFormsCL c) hr
    (fun B hB hBr => (hMove.2.2 B hBr hB).1) AdFormsCL_one AdFormsCL_mul
    (fun A M₀ => analyticAt_AdForms_expU A M₀)
    (fun c hc B hB hBr => by
      rw [AdFormsCL_apply]
      exact movedForm_Ad_of_mem hG hGc T hh hn hRM hComplex W ΩD hWide hV₀ D F₀ F₁ ha₅ hr hC hInner
        hPhase hRows hc B hB hBr)

end RetainedSmallField
end CoreLean

end
