module

public import CoreLean.P3B20
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The comparison solutions of two inner charts related by a transport of forms

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the grid maps: "The gauge of a cube is formed from the
configuration on `□₀`, from the base site, and from the minimal sequence of `□₀` [...] so `𝖪_□` is carried." In the core
the background field `𝓗(𝔟_B)` of a cube is canonical, and its transport is the background field of the image cube. In
CoreLean the two settings carry independently chosen charts, and the identification rests on the uniqueness clause of
`thm:critical`(ii) for the chart of the second setting (the field `cov` of a chart, conjunct 2 of
`RetainedPlaquetteCriticalSupportedConclusion`), applied to the transport of the comparison solution of the first.

* `comparison_transport_real`: let `J` map the forms of the first setting to those of the second and carry, for the
  forms in the inner domain, the inner domain itself, the values in `𝔤`, the Landau condition `RD^*A = 0`, the norm
  `‖·‖_{∞,*}` (not increasing), and the criticality of the move on the support. Then at a real `B` with `‖B‖ < r` and
  `B₆‖B‖ ⩽ a₅`, and data `B'` of the second setting for which the constraint rows of `J(φ₁(B))` are those of `B'`, the
  transported solution `J(φ₁(B))` is the comparison solution `φ₂(B')` of the second chart. With `J` the identity this
  is `comparison_unique_real`. -/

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

/-- **The transport of the comparison solution of one chart is the comparison solution of the other** (see the
module documentation). -/
theorem comparison_transport_real {G : GaugeGroup N} (hG : G.LieInput) (T T' : SeqDom)
    (hRM : 2 * T.L ≤ T.R * T.L ^ T.mM) (ΩD : Set (Tor (ellT T.L T.mT))) (hWide : T.IsWide ΩD)
    (ΩD' : Set (Tor (ellT T'.L T'.mT))) (V₀ : LBond T → GLN) (V₀' : LBond T' → GLN)
    (D₁ : Form1 N (SequenceAverages.N0 T) → retainedLayerBonds T ΩD → Mat)
    (F₁ : lieForms (n := SequenceAverages.N0 T) hG → Form1 N (SequenceAverages.N0 T))
    (D₂ : Form1 N (SequenceAverages.N0 T') → retainedLayerBonds T' ΩD' → Mat)
    (F₂ F₂' : lieForms (n := SequenceAverages.N0 T') hG → Form1 N (SequenceAverages.N0 T'))
    {α a₅ B₅ r δ βb B₆ B₆' : ℝ}
    (hC₂ : RetainedPlaquetteCriticalSupportedConclusion (S := T') hG ΩD' oneC D₂ F₂ F₂' α a₅ B₅)
    (hInner₁ : RetainedSupportedInnerBackgroundAt (S := T) hG ΩD oneC V₀ D₁ F₁ r δ βb B₆ B₆')
    (hPhase₁ : RetainedSupportedInnerRealPhase (S := T) hG ΩD oneC V₀ D₁ F₁ r)
    (J : Form1 N (SequenceAverages.N0 T) → Form1 N (SequenceAverages.N0 T'))
    (hJP : ∀ A, piF1 hG (T.ef ⁻¹' ΩD) A = A → piF1 hG (T'.ef ⁻¹' ΩD') (J A) = J A)
    (hJreal : ∀ A : Form1 N (SequenceAverages.N0 T), (∀ μ x, A μ x ∈ G.lie) → ∀ μ x, J A μ x ∈ G.lie)
    (hJRD : ∀ A, piF1 hG (T.ef ⁻¹' ΩD) A = A →
      (RsD T hG (fun _ => True) (fun W : GLN => LogM (W : Mat)) (oneC : Config N (SequenceAverages.N0 T)) 1
        (T.ef ⁻¹' ΩD) ∘ₗ retainedFluctuationDs hG ΩD oneC) A = 0 →
      (RsD T' hG (fun _ => True) (fun W : GLN => LogM (W : Mat)) (oneC : Config N (SequenceAverages.N0 T')) 1
        (T'.ef ⁻¹' ΩD') ∘ₗ retainedFluctuationDs hG ΩD' oneC) (J A) = 0)
    (hJn : ∀ A, piF1 hG (T.ef ⁻¹' ΩD) A = A →
      landauFieldNorm (S := T') (oneC : Config N (SequenceAverages.N0 T')) (fun _ => 1) (J A) ≤
        landauFieldNorm (S := T) (oneC : Config N (SequenceAverages.N0 T)) (fun _ => 1) A)
    (B : LBond T → Mat) (B' : LBond T' → Mat)
    (hJcrit : SupportedCriticalField T hG (T.ef ⁻¹' ΩD) (restrictSupport T (T.ef ⁻¹' ΩD)
        (moveC oneC (aC T • retainedSupportedComparisonSolution hG ΩD oneC V₀ D₁ F₁ B))) →
      SupportedCriticalField T' hG (T'.ef ⁻¹' ΩD') (restrictSupport T' (T'.ef ⁻¹' ΩD')
        (moveC oneC (aC T' • J (retainedSupportedComparisonSolution hG ΩD oneC V₀ D₁ F₁ B)))))
    (hJQ : retainedLinearisingConstraint (S := T') ΩD' oneC
        (J (retainedSupportedComparisonSolution hG ΩD oneC V₀ D₁ F₁ B)) =
      retainedLayerRestrictL (S := T') ΩD' (retainedBackgroundConstraint V₀' B'))
    (hB : ‖B‖ < r) (hB₆ : B₆ * ‖B‖ ≤ a₅) (hreal : ∀ d, B d ∈ G.lie) :
    J (retainedSupportedComparisonSolution hG ΩD oneC V₀ D₁ F₁ B) =
      retainedSupportedComparisonSolution hG ΩD' oneC V₀' D₂ F₂ B' := by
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
  -- the uniqueness clause of the second chart at `J(φ₁(B))`
  have hU := hC₂.2.1 (J (φ B)) (hJP _ hP) (hJreal _ hLie) (hJRD _ hP hRD) ((hJn _ hP).trans hnorm)
    (hJcrit hCrit')
  rw [hJQ] at hU
  exact hU

end RetainedSmallField
end CoreLean

end
