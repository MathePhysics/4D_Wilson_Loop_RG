module

public import CoreLean.CubeCovOne2
public import CoreLean.CubeCovNu
public import CoreLean.CubeCovQ

@[expose] public section

/-! # `prop:cube-gauge`, CG7c-b4: the comparison solution commutes with a constant transformation near `0`

Proof of `prop:cube-gauge`, "The covariance (iii)": "For `c ∈ G` this follows from Lemma `lem:problem-covariance`, the
operators at the trivial pair and the constraint field being covariant under constant transformations". At the trivial
background `id` with trivial data, let `φ = A₀ ∘ ν` be the comparison solution (the fixed-point solution `A₀` at the
background constraint `ν`). For a real `B` near `0` and `c ∈ G`, the form `A' = Ad_c φ(B)` satisfies every hypothesis
of the uniqueness clause of the critical reconstruction:
* `πA' = A'` and `A'` is real (`piF1_AdF1`, `Ad_mem_lie`, the real phase of `φ`);
* `R(D^*A') = Ad_c R(D^*φ(B)) = 0` (`RD_AdF1`, the Landau gauge of `φ(B)`, `retained_critical_supported_gauge_eq`);
* `‖A'‖_{∞,*} = ‖φ(B)‖_{∞,*} ≤ B₆‖B‖ ≤ a₅` (`landauFieldNorm_AdF1`, the inner background bound);
* `e^{ia₀A'}` is critical on the support: it is the transform by `c` of the critical `e^{ia₀φ(B)}`
  (`moveC_gauge`, `oneC_gauge_const`, `CriticalField.gauge_of_qGood1` with the cone conditions of
  `qGood1_moveC_small`, `φ` being continuous at `0` with `φ(0) = 0`), and the critical condition passes to the
  support by its collar (`retained_support_critical_iff`, `retained_nested_wide_margin`).
Hence `A' = A₀(QA')`, and `QA' = Ad_c Qφ(B) = Ad_c ν(B) = ν(Ad_cB)` (`linearisingConstraint_AdF1_germ`, the rows of
`φ`, `backgroundConstraint_Ad_germ`), so that `φ(Ad_cB) = Ad_cφ(B)`.
* `comparison_Ad_real_germ`. -/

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

/-- **The comparison solution at the trivial pair commutes with `Ad_c`, `c ∈ G`, at real data near `0`.** -/
theorem comparison_Ad_real_germ {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats) (T : SeqDom)
    (hh : 1 ≤ hS T) (hn : ∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l) (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM)
    (hComplex : G.carrier ≤ G.complexified)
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
    ∀ᶠ B in 𝓝 (0 : LBond T → Mat), (∀ d, B d ∈ G.lie) →
      retainedSupportedComparisonSolution hG ΩD oneC V₀ D F₀ (fun d => Ad c (B d)) =
        AdF1 (fun _ => c) (retainedSupportedComparisonSolution hG ΩD oneC V₀ D F₀ B) := by
  set φ := retainedSupportedComparisonSolution hG ΩD oneC V₀ D F₀ with hφdef
  have hcC : c ∈ G.complexified := hComplex hcG
  have hcU : IsU c := G.unitary c hcG
  have hlieC : ∀ {X : Mat}, X ∈ G.lie → ∀ z : ℂ, z • X ∈ G.lieC := fun hX z =>
    (GaugeGroup.mem_lieCSubmodule hG).1
      (Submodule.smul_mem _ z ((GaugeGroup.mem_lieCSubmodule hG).2 (GaugeGroup.lie_subset_lieC hX)))
  have h0lieC : ∀ d : LBond T, (0 : LBond T → Mat) d ∈ G.lieC := fun _ =>
    (GaugeGroup.mem_lieCSubmodule hG).1 (Submodule.zero_mem _)
  -- `φ` is continuous at `0` and vanishes there
  have hφ0 : φ 0 = 0 := hInner.1
  have hφc : ContinuousAt φ 0 :=
    (hInner.2 0 h0lieC (by rw [norm_zero]; exact hr.le)).1.continuousAt
  have hφt : Tendsto φ (𝓝 0) (𝓝 0) := by
    have := hφc.tendsto
    rwa [hφ0] at this
  obtain ⟨t, ht, hQG⟩ := qGood1_moveC_small hG hGc T hh hn
  -- the radius of the data
  have h1 : ∀ᶠ B in 𝓝 (0 : LBond T → Mat), ‖B‖ < r := by
    filter_upwards [Metric.ball_mem_nhds (0 : LBond T → Mat) hr] with B hB
    rwa [mem_ball_zero_iff] at hB
  -- the smallness of the norm of the solution
  have hρ : 0 < a₅ / (|B₆| + 1) := div_pos ha₅ (by positivity)
  have h2 : ∀ᶠ B in 𝓝 (0 : LBond T → Mat), B₆ * ‖B‖ ≤ a₅ := by
    filter_upwards [Metric.ball_mem_nhds (0 : LBond T → Mat) hρ] with B hB
    rw [mem_ball_zero_iff] at hB
    have hpos : 0 < |B₆| + 1 := by positivity
    have e1 : B₆ * ‖B‖ ≤ (|B₆| + 1) * ‖B‖ :=
      mul_le_mul_of_nonneg_right ((le_abs_self B₆).trans (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _)
    have e2 : (|B₆| + 1) * ‖B‖ < (|B₆| + 1) * (a₅ / (|B₆| + 1)) := mul_lt_mul_of_pos_left hB hpos
    rw [mul_div_cancel₀ _ hpos.ne'] at e2
    exact e1.trans e2.le
  -- the smallness of the moved form for the cone conditions
  have hsc : Tendsto (fun B => aC T • φ B) (𝓝 (0 : LBond T → Mat)) (𝓝 0) := by
    have := hφt.const_smul (aC T)
    rwa [smul_zero] at this
  have htL : 0 < t * ((T.L : ℝ) ^ T.k)⁻¹ :=
    mul_pos ht (inv_pos.2 (pow_pos (by exact_mod_cast T.Lpos) _))
  have h3 : ∀ᶠ B in 𝓝 (0 : LBond T → Mat), ‖aC T • φ B‖ < t * ((T.L : ℝ) ^ T.k)⁻¹ := by
    filter_upwards [hsc.eventually (Metric.ball_mem_nhds 0 htL)] with B hB
    rwa [dist_zero_right] at hB
  -- the constraint of the linearising chart commutes with `Ad_c` at `φ(B)`
  have h4 := hφt.eventually (linearisingConstraint_AdF1_germ T hn ΩD (Ad_le_two_of_mem hcG))
  filter_upwards [h1, h2, h3, h4, backgroundConstraint_Ad_germ T hV₀ hcU] with B hB1 hB2 hB3 hB4 hB5 hreal
  obtain ⟨hP, hLG, hLie, hCrit⟩ := hPhase B hB1 hreal
  have hbound := (hInner.2 B (fun d => GaugeGroup.lie_subset_lieC (hreal d)) hB1.le).2.2.2.1
  have hn1 := landauValueNorm_nonneg (S := T) (-3) (Ds2 (aC T) (oneC : Config N (SequenceAverages.N0 T))
    (D1 (aC T) oneC (φ B)))
  have hn2 := landauValueNorm_nonneg (S := T) (-3) (fun i => Lap (aC T) (oneC : Config N (SequenceAverages.N0 T))
    (φ B i))
  have hnorm : landauFieldNorm (S := T) (oneC : Config N (SequenceAverages.N0 T)) (fun _ => 1) (φ B) ≤ a₅ := by
    linarith only [hbound, hn1, hn2, hB2]
  -- the hypotheses of the uniqueness clause at `A' = Ad_cφ(B)`
  have hP' : piF1 hG (T.ef ⁻¹' ΩD) (AdF1 (fun _ => c) (φ B)) = AdF1 (fun _ => c) (φ B) := by
    rw [piF1_AdF1 hG _ hcC, hP]
  have hLie' : ∀ μ x, AdF1 (fun _ => c) (φ B) μ x ∈ G.lie := fun μ x => GaugeGroup.Ad_mem_lie hcG (hLie μ x)
  have hRD0 : RsD T hG (fun _ => True) (fun W : GLN => LogM (W : Mat)) (oneC : Config N (SequenceAverages.N0 T)) 1
      (T.ef ⁻¹' ΩD) (retainedFluctuationDs hG ΩD oneC (φ B)) = 0 := by
    have he := retained_critical_supported_gauge_eq hG ΩD (oneC : Config N (SequenceAverages.N0 T)) (φ B) hP
    simp only [LinearMap.comp_apply] at he
    rw [he]
    simpa only [retainedFunctionalGauge, InLandauGauge, LinearMap.comp_apply, Ds1L_apply] using hLG
  have hRD' : (RsD T hG (fun _ => True) (fun W : GLN => LogM (W : Mat)) (oneC : Config N (SequenceAverages.N0 T)) 1
      (T.ef ⁻¹' ΩD) ∘ₗ retainedFluctuationDs hG ΩD oneC) (AdF1 (fun _ => c) (φ B)) = 0 := by
    rw [LinearMap.comp_apply, RD_AdF1 hG T ΩD hcG hcC, hRD0]
    funext x
    simp [AdF0, Ad]
  have hn' : landauFieldNorm (S := T) (oneC : Config N (SequenceAverages.N0 T)) (fun _ => 1)
      (AdF1 (fun _ => c) (φ B)) ≤ a₅ := by
    rw [landauFieldNorm_AdF1 T hcG]; exact hnorm
  have hCrit' : SupportedCriticalField T hG (T.ef ⁻¹' ΩD)
      (restrictSupport T (T.ef ⁻¹' ΩD) (moveC oneC (aC T • AdF1 (fun _ => c) (φ B)))) := by
    have hcol : SupportCollar T (T.ef ⁻¹' ΩD) := fun x y hy hx => retained_nested_wide_margin ΩD hWide y hy _ hx
    refine (retained_support_critical_iff T hG _ hcol hRM _).1 ?_
    have hg := hCrit.gauge_of_qGood1 hComplex
      (hQG _ (fun μ x => by rw [Pi.smul_apply, Pi.smul_apply]; exact hlieC (hLie μ x) _) hB3) (fun _ => c)
      (fun _ => hcG)
    have e : (moveC oneC (aC T • φ B)).gauge (fun _ => c) = moveC oneC (aC T • AdF1 (fun _ => c) (φ B)) := by
      rw [← moveC_gauge, oneC_gauge_const]
      congr 1
      funext μ x
      simp only [AdF, AdF1, Pi.smul_apply]
      rw [Ad_smul]
    rwa [e] at hg
  have hU := hC.2.1 (AdF1 (fun _ => c) (φ B)) hP' hLie' hRD' hn' hCrit'
  rw [hB4, hRows B hB1 hreal] at hU
  have e2 : (fun b : retainedLayerBonds T ΩD =>
      Ad c (retainedLayerRestrictL (S := T) ΩD (retainedBackgroundConstraint V₀ B) b)) =
      fun b => retainedBackgroundConstraint V₀ (fun d => Ad c (B d)) b.val := by
    funext b
    rw [hB5]
    rfl
  rw [e2] at hU
  exact hU.symm

end RetainedSmallField
end CoreLean

end
