module

public import CoreLean.CubeCovH
public import CoreLean.RetainedAdmissiblePairComplete

@[expose] public section

/-! # `prop:cube-gauge`, CG7c-d2: `w_{Ad_cB} = cw_Bc^{−1}` at the trivial pair, `c ∈ G^c`

Proof of `prop:cube-gauge`, "The covariance (iii)": "At the trivial pair the functions of Theorem
`thm:background-field` satisfy … `w_{Ad_cB} = cw_Bc^{−1}` for `B` and `Ad_cB` in their polydisc." Here
`w_B = w″(e^{ia₀𝓗(𝔟_B)})` is the principal admissible transformation of the moved trivial configuration.
* *The germ for `c ∈ G`* (`movedTransformation_Ad_germ`): for `B` near `0` the form `H = 𝓗(𝔟_B)` is small (the moved
  form is continuous at `0` and vanishes there), and so is `Ad_cH = 𝓗(𝔟_{Ad_cB})` (`movedForm_Ad_of_mem`). On small
  `𝔤^c`-valued forms the principal transformation of `e^{ia₀H}` is the pair transformation at the trivial
  configuration with the moves `0` and `H` (`AdmissiblePairAt.principal`, `retained_admissible_pair`), which is
  covariant under `G`-valued transformations (`AdmissiblePairAt.covariant`); the trivial configuration is invariant
  under constant transformations.
* *The ball and `G^c`*: `cov_ball_of_real_germ` and `cov_complexified` with the representation `y ↦ Ad_c ∘ y` on the
  functions of the sites (`movedTransformation_Ad`).
* `AdRowsCL`, `AdRowsCL_one`, `AdRowsCL_mul`, `exists_spacing_bound`, `movedTransformation_Ad_germ`,
  `movedTransformation_Ad`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators MultiscaleAverages RelativeAverage
  RetainedVariational BlockPaths LatticePaths LevelsBridge PairConcrete SFBounds WalkLocal RetainedGauge AverageHolo
  BlockFormDirichlet RetainedAdmissiblePair

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- `Ad_c` on functions of a finite set, as a continuous linear map. -/
def AdRowsCL {ι : Type*} [Fintype ι] (c : GLN) : (ι → Mat) →L[ℂ] (ι → Mat) :=
  LinearMap.toContinuousLinearMap (AdRowsL (ι := ι) c)

theorem AdRowsCL_apply {ι : Type*} [Fintype ι] (c : GLN) (y : ι → Mat) : AdRowsCL c y = fun d => Ad c (y d) := by
  rw [AdRowsCL, LinearMap.coe_toContinuousLinearMap']
  rfl

theorem AdRowsCL_one {ι : Type*} [Fintype ι] : AdRowsCL (N := N) (ι := ι) 1 = ContinuousLinearMap.id ℂ _ := by
  ext1 y
  funext d
  simp [AdRowsCL_apply]

theorem AdRowsCL_mul {ι : Type*} [Fintype ι] (c d : GLN) :
    AdRowsCL (N := N) (ι := ι) (c * d) = (AdRowsCL c).comp (AdRowsCL d) := by
  ext1 y
  funext e
  simp only [ContinuousLinearMap.comp_apply, AdRowsCL_apply]
  exact Ad_mul c d (y e)

/-- The block spacings of the fine sites are bounded. -/
theorem exists_spacing_bound (T : SeqDom) : ∃ K : ℝ, 0 < K ∧ ∀ x, vectorBlockSpacing T x ≤ K := by
  classical
  refine ⟨∑ x, vectorBlockSpacing T x + 1, by
    have := Finset.sum_nonneg fun x (_ : x ∈ Finset.univ) => (vectorBlockSpacing_pos T x).le
    linarith, fun x => ?_⟩
  have := Finset.single_le_sum (f := fun x => vectorBlockSpacing T x)
    (fun x _ => (vectorBlockSpacing_pos T x).le) (Finset.mem_univ x)
  linarith

variable [NeZero N]

/-- **The germ of the covariance of the moved transformation for `c ∈ G`.** -/
theorem movedTransformation_Ad_germ {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (T : SeqDom)
    (hh : 1 ≤ hS T) (hL : 11 ≤ T.L) (hn : ∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l)
    (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM)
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
        retainedLayerRestrictL (S := T) ΩD (retainedBackgroundConstraint V₀ B))
    {c : GLN} (hcG : c ∈ G.carrier) :
    let 𝔥 := retainedSupportMovedForm hG W ΩD hWide oneC V₀ D F₀
    let Φ : (LBond T → Mat) → (Site (SequenceAverages.N0 T) → Mat) := fun B x =>
      (principalAdmissibleTransformation T .mean oneC (moveC oneC (aC T • 𝔥 B)) x : Mat)
    ∀ᶠ B in 𝓝 (0 : LBond T → Mat), (∀ d, B d ∈ G.lie) → Φ (fun d => Ad c (B d)) = AdRowsCL c (Φ B) := by
  intro 𝔥 Φ
  obtain ⟨c₄, c₄', cSmall, C₁, C₂, -, -, hcS, -, -, -, -, -, hPair⟩ := retained_admissible_pair G hGc (hS T) hh
  obtain ⟨K, hK, hKx⟩ := exists_spacing_bound T
  have hlieC0 : ∀ d : LBond T, (0 : LBond T → Mat) d ∈ G.lieC := fun _ =>
    (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.zero_mem _)
  -- the moved form is continuous at `0` and vanishes there
  have h𝔥0 : 𝔥 0 = 0 := hMove.1
  have h𝔥t : Tendsto 𝔥 (𝓝 0) (𝓝 0) := by
    have := ((hMove.2.2 0 (by rw [norm_zero]; exact hr) hlieC0).1).continuousAt.tendsto
    rw [show retainedSupportMovedForm hG W ΩD hWide oneC V₀ D F₀ 0 = 0 from hMove.1] at this
    exact this
  have hε : 0 < cSmall / 4 / K := by positivity
  filter_upwards [h𝔥t.eventually (Metric.ball_mem_nhds 0 hε), Metric.ball_mem_nhds (0 : LBond T → Mat) hr]
    with B hB hBr hreal
  rw [dist_zero_right] at hB
  rw [mem_ball_zero_iff] at hBr
  have hBC : ∀ d, B d ∈ G.lieC := fun d => GaugeGroup.lie_subset_lieC (hreal d)
  have hH := (hMove.2.2 B hBr hBC).2.1
  have hcov := movedForm_Ad_of_mem hG hGc T hh hn hRM hComplex W ΩD hWide hV₀ D F₀ F₁ ha₅ hr hC hInner hPhase hRows
    hcG B hBC hBr
  -- the two forms are small and `𝔤^c`-valued
  have hsmall : ∀ H : Form1 N (SequenceAverages.N0 T), ‖H‖ < cSmall / 4 / K →
      ∀ μ x, vectorBlockSpacing T x * ‖(0 : Form1 N (SequenceAverages.N0 T)) μ x‖ ≤ cSmall / 4 ∧
        vectorBlockSpacing T x * ‖H μ x‖ ≤ cSmall / 4 := by
    intro H hHn μ x
    refine ⟨by rw [Pi.zero_apply, Pi.zero_apply, norm_zero, mul_zero]; positivity, ?_⟩
    have h1 : ‖H μ x‖ ≤ ‖H‖ := (norm_le_pi_norm (H μ) x).trans (norm_le_pi_norm H μ)
    have h2 : K * ‖H‖ ≤ cSmall / 4 := by
      have := (lt_div_iff₀ hK).1 hHn
      linarith only [this]
    calc vectorBlockSpacing T x * ‖H μ x‖ ≤ K * ‖H‖ :=
          mul_le_mul (hKx x) h1 (norm_nonneg _) hK.le
      _ ≤ cSmall / 4 := h2
  have hAdn : ‖AdF1 (fun _ => c) (𝔥 B)‖ ≤ ‖𝔥 B‖ := by
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun μ => ?_
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun x => ?_
    exact (SmallPlaquettes.norm_Ad_unitary G hcG _).le.trans
      ((norm_le_pi_norm (𝔥 B μ) x).trans (norm_le_pi_norm (𝔥 B) μ))
  have hPairAt := fun (H : Form1 N (SequenceAverages.N0 T)) (hHl : ∀ μ x, H μ x ∈ G.lieC)
      (hHn : ‖H‖ < cSmall / 4 / K) =>
    (hPair T rfl hL (by exact_mod_cast hRM) oneC 0 H 0 le_rfl (by rw [mul_zero]; positivity)
      (fun _ _ => G.carrier.one_mem)
      (fun j _ μ ν x _ _ => by rw [plaq_oneC]; simp [hs, hs2, ntr])
      (fun μ x => ⟨(GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.zero_mem _), hHl μ x⟩)
      (hsmall H hHn)).1
  have hmove0 : moveC (oneC : Config N (SequenceAverages.N0 T)) (aC T • (0 : Form1 N (SequenceAverages.N0 T))) =
      oneC := by
    funext μ x; simp [moveC, oneC]
  have hP := hPairAt (𝔥 B) hH hB
  have hP' := hPairAt (AdF1 (fun _ => c) (𝔥 B)) (fun μ x => GaugeGroup.Ad_mem_lieC hG (hComplex hcG) (hH μ x))
    (hAdn.trans_lt hB)
  funext x
  have e1 := hP'.principal x
  have e2 := hP.principal x
  have e3 := (hP.covariant (fun _ => c) (fun _ => hcG)).2 x
  simp only [hmove0] at e1 e2
  rw [oneC_gauge_const] at e3
  have eg0 : gaugeForm T (fun _ => c) (0 : Form1 N (SequenceAverages.N0 T)) = 0 := by
    funext μ y; simp [gaugeForm, Ad]
  have egH : gaugeForm T (fun _ => c) (𝔥 B) = AdF1 (fun _ => c) (𝔥 B) := rfl
  rw [eg0, egH] at e3
  show (principalAdmissibleTransformation T .mean oneC (moveC oneC (aC T •
      retainedSupportMovedForm hG W ΩD hWide oneC V₀ D F₀ (fun d => Ad c (B d)))) x : Mat) =
    Ad c (principalAdmissibleTransformation T .mean oneC (moveC oneC (aC T •
      retainedSupportMovedForm hG W ΩD hWide oneC V₀ D F₀ B)) x : Mat)
  rw [hcov, e1, e3, e2]
  simp only [Ad, Units.val_mul]

/-- **`w_{Ad_cB} = cw_Bc^{−1}` at the trivial pair for `c ∈ G^c`**, for `B` and `Ad_cB` in the ball. -/
theorem movedTransformation_Ad {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (T : SeqDom)
    (hh : 1 ≤ hS T) (hL : 11 ≤ T.L) (hn : ∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l)
    (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM)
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
    let 𝔥 := retainedSupportMovedForm hG W ΩD hWide oneC V₀ D F₀
    ∀ c ∈ G.complexified, ∀ B : LBond T → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < r → ‖(fun d => Ad c (B d))‖ < r →
      ∀ x, principalAdmissibleTransformation T .mean oneC (moveC oneC (aC T • 𝔥 (fun d => Ad c (B d)))) x =
        c * principalAdmissibleTransformation T .mean oneC (moveC oneC (aC T • 𝔥 B)) x * c⁻¹ := by
  intro 𝔥 c hc B hB hBr hAr x
  let Φ : (LBond T → Mat) → (Site (SequenceAverages.N0 T) → Mat) := fun B x =>
    (principalAdmissibleTransformation T .mean oneC (moveC oneC (aC T • 𝔥 B)) x : Mat)
  have hΦ : ∀ B : LBond T → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < r → AnalyticAt ℂ Φ B := fun B hB hBr =>
    AnalyticAt.pi fun x => ((hMove.2.2 B hBr hB).2.2.1 x).1
  have hcovG : ∀ c ∈ G.carrier, ∀ B : LBond T → Mat, (∀ d, B d ∈ G.lieC) → ‖B‖ < r →
      Φ (fun d => Ad c (B d)) = AdRowsCL c (Φ B) := fun c hcG =>
    cov_ball_of_real_germ hG hcG (hComplex hcG) Φ (AdRowsCL c) hr hΦ
      (movedTransformation_Ad_germ hG hGc T hh hL hn hRM hComplex W ΩD hWide hV₀ D F₀ F₁ ha₅ hr hMove hC hInner
        hPhase hRows hcG)
  have h := cov_complexified hG Φ (fun c => AdRowsCL c) hr hΦ AdRowsCL_one AdRowsCL_mul
    (fun y M₀ => analyticAt_AdRows_expU y M₀) hcovG c hc B hB hBr hAr
  have hx := congrFun h x
  simp only [Φ, AdRowsCL_apply] at hx
  ext1
  rw [hx]
  simp only [Ad, Units.val_mul]

end RetainedSmallField
end CoreLean

end
