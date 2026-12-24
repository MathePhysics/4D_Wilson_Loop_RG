module

public import CoreLean.RetainedBackgroundHolomorphicIdentity
public import CoreLean.RetainedAdmissiblePairComplete
public import CoreLean.RetainedDivergenceFixedFieldNorm
public import CoreLean.RetainedVariationalRepresentative

@[expose] public section

/-! The actual holomorphic admissible gauge of the background move. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal RelativeAverage PairConcrete
  RetainedAdmissiblePair LatticeKappa Filter Topology AverageHolo
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

/-- The principal transformation of a small complex move is the
holomorphic admissible representative, with the stated real values. -/
theorem retained_background_gauge_chart_on_blocks (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), S.L = L →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ c → IsGField G U →
    (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p U α) →
    ∀ A : Forms[S], landauFieldNorm U (fun _ => 1) A ≤ c / 4 →
      let V := moveC U (aC S • A)
      let w := principalAdmissibleTransformation S .mean U V
      (∀ x, AnalyticAt ℂ (fun X : Forms[S] => (principalAdmissibleTransformation S .mean U
         (moveC U (aC S • X)) x : Mat)) A) ∧
      IsAdmissibleRepresentative S .mean U V w ∧
      (A = 0 → w = fun _ => 1) ∧
      ((∀ i x, A i x ∈ G.lieC) → ∀ x, w x ∈ G.complexified) ∧
      ((∀ i x, A i x ∈ G.lie) → ∀ x, w x ∈ G.carrier) := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨r, hr, _, hComplex⟩ := pairTransformation_mem_complexified_of_real_chart G hGc
  obtain ⟨c₄, _, c, C₁, C₂, _, _, hc, _, _, _, _, _, hPair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh hr
  refine ⟨c, hc, ?_⟩
  intro S hSL U α hα hαc hU hPla A hA V w
  have hS : hS S = h := by simp only [hS, h, hSL]
  have hNorm (X : Forms[S]) (hX : landauFieldNorm U (fun _ => 1) X ≤ c / 4) (i) (x) :
      vectorBlockSpacing S x * ‖X i x‖ ≤ c / 4 := by
    have h := (landauValue_sample_le (fun _ => 1) (-1) X i x).trans ((le_max_left _ _).trans hX)
    simpa only [landauSiteWeight, one_mul, neg_neg, Real.rpow_one] using h
  obtain ⟨D, hOpen, hConvex, hZero, hMem⟩ :=
    exists_pair_weighted_open_chart (N := N) S (c / 2) (half_pos hc)
  have hD : ((0 : Forms[S]), A) ∈ D := (hMem _).2 (fun i x =>
    ⟨by simp [half_pos hc], (hNorm A hA i x).trans_lt (by linarith only [hc])⟩)
  have hPairAt (p : Forms[S] × Forms[S]) (hp : p ∈ D) :=
    hPair S hS U p.1 p.2 α hα hαc hU hPla
      (fun i x => ⟨((hMem p).1 hp i x).1.le, ((hMem p).1 hp i x).2.le⟩)
  have hAt := (hPairAt (0,A) hD).1
  have hw (x) : w x = pairTransformation S U 0 A x := by
    simpa only [w, V, smul_zero, moveC_zero] using hAt.principal x
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    have hPairAnal := hAt.holomorphic x
    have hParam : AnalyticAt ℂ (fun X : Forms[S] => ((0 : Forms[S]), X)) A := analyticAt_const.prod analyticAt_id
    have hSeries := hPairAnal.comp hParam
    refine hSeries.congr ?_
    have hNear : ∀ᶠ X : Forms[S] in 𝓝 A, ((0 : Forms[S]), X) ∈ D :=
      ((continuous_const.prodMk continuous_id).continuousAt : ContinuousAt
        (fun X : Forms[S] => ((0 : Forms[S]), X)) A).preimage_mem_nhds (hOpen.mem_nhds hD)
    filter_upwards [hNear] with X hX
    have he := congrArg (fun w : Matˣ => (w : Mat)) ((hPairAt (0,X) hX).1.principal x)
    change (pairTransformation S U 0 X x : Mat) = _
    simpa only [smul_zero, moveC_zero] using he.symm
  · simpa only [V, smul_zero, moveC_zero, ← funext hw] using hAt.defined
  · rintro rfl
    simp only [w, V, smul_zero, moveC_zero, principalAdmissibleTransformation_self]
  · intro hLie x
    rw [hw]
    exact hComplex S U D hOpen hConvex hZero x
      (fun p hp => (hPairAt p hp).1.holomorphic x) (fun p hp => (hPairAt p hp).2 x)
      (fun p hp h₀ h₁ => (hPairAt p hp).1.real h₀ h₁ x)
      (0,A) hD (fun _ _ => G.lie_subset_lieC G.zero_mem_lie) hLie
  · intro hLie x
    rw [hw]
    exact hAt.real (fun _ _ => G.zero_mem_lie) hLie x

/-- The physical gauge chart for a globally regular real reference field. -/
theorem retained_background_gauge_chart (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (L : ℕ) (hL₀ : 3 ≤ L) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), S.L = L →
      2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → (S.L : ℝ)^2 * α ≤ c → RegularField S hG U α →
    ∀ A : Forms[S], landauFieldNorm U (fun _ => 1) A ≤ c / 4 →
      let V := moveC U (aC S • A)
      let w := principalAdmissibleTransformation S .mean U V
      (∀ x, AnalyticAt ℂ (fun X : Forms[S] => (principalAdmissibleTransformation S .mean U
         (moveC U (aC S • X)) x : Mat)) A) ∧
      IsAdmissibleRepresentative S .mean U V w ∧
      (A = 0 → w = fun _ => 1) ∧
      ((∀ i x, A i x ∈ G.lieC) → ∀ x, w x ∈ G.complexified) ∧
      ((∀ i x, A i x ∈ G.lie) → ∀ x, w x ∈ G.carrier) := by
  obtain ⟨c, hc, hChart⟩ := retained_background_gauge_chart_on_blocks G hGc L hL₀
  refine ⟨c, hc, ?_⟩
  intro S hSL hRM U α hα hαc hReg
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  exact hChart S hSL U α hα hαc hReg.1 fun p hp =>
    determiningBlock_chart_plaquettes S p hp hRM' U hα (fun j hj => (hReg.2 j hj).1)

end

end CoreLean.RetainedVariational
