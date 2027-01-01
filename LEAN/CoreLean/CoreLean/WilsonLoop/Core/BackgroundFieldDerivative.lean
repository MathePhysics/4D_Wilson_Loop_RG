module

public import CoreLean.WilsonLoop.Core.CriticalFieldChart
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeReal
public import CoreLean.WilsonLoop.Core.SupportBackgroundField

/-!
# The derivative of a Landau family at its base

Let `U` be a critical gauge field with the background field of `CriticalFieldChart`.  A Landau
family at `U` (`IsLandauFamilyOn`) agrees with this field along every real line of data through
zero, by the uniqueness of Core `thm:critical`(ii), and the identity extends to complex parameters.
So the derivative of the gauged move of `U` by the family, at zero and along real data, is the one
of `DataActionSlice.hasDerivAt_constraintChartMove`: the lift `H₁` of the derivative of the
constraint field, up to a gauge term (Core, `lem:complex-minimisers`(i), (ii) to the first order, at
a real base).

## Main statements

* `CoreLean.RetainedVariational.IsBackgroundFieldAt.eventually_eq_of_isLandauFamilyOn`.
* `CoreLean.RetainedVariational.IsBackgroundFieldAt.hasDerivAt_constraintChartMove`.

## References

* Core `thm:critical`, `thm:background-field`, `lem:complex-minimisers`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  BlockFormDirichlet.LayerBump PairConcrete SFBounds Filter WalkLocal RetainedGauge
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {Ω : Set (Tor (ellT S.L S.mT))} {U : Config N (SequenceAverages.N0 S)}
  {V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ} {r B₆ a₅ : ℝ}
  {φ ψ : (LBond S → Matrix (Fin N) (Fin N) ℂ) → Form1 N (SequenceAverages.N0 S)}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **A Landau family is the background field near zero** (Core, `thm:critical`(ii)): along a line
of real data, for all small complex parameters. -/
theorem IsBackgroundFieldAt.eventually_eq_of_isLandauFamilyOn
    (h : IsBackgroundFieldAt hG Ω U V₀ r B₆ a₅ φ) (hr : 0 < r) (ha₅ : 0 < a₅)
    (hcollar : SupportCollar S (S.ef ⁻¹' Ω)) (hsep : 2 * S.L ≤ S.R * S.L ^ S.mM) {ρ B₆' : ℝ}
    (hρ : 0 < ρ) (hψ : IsLandauFamilyOn S hG Ω V₀ U ρ B₆' ψ) {δ : LBond S → Mat}
    (hδ : ∀ c, δ c ∈ G.lie) :
    ∀ᶠ t : ℂ in 𝓝 0, ψ (t • δ) = φ (t • δ) := by
  have hδC (t : ℝ) (c : LBond S) : (t • δ) c ∈ G.lie := G.smul_mem_lie (hδ c) t
  have h₀L (c : LBond S) : (0 : LBond S → Mat) c ∈ G.lieC := G.lie_subset_lieC G.zero_mem_lie
  have hline : AnalyticAt ℂ (fun t : ℂ ↦ t • δ) 0 := analyticAt_id.smul analyticAt_const
  have h₀ : (fun t : ℂ ↦ t • δ) 0 = 0 := zero_smul ℂ δ
  have hφ : AnalyticAt ℂ (fun t : ℂ ↦ φ (t • δ)) 0 :=
    (h.analyticAt 0 h₀L (by simpa using hr.le)).comp_of_eq hline h₀
  have hψ' : AnalyticAt ℂ (fun t : ℂ ↦ ψ (t • δ)) 0 :=
    (hψ.analyticOnNhd 0 ⟨h₀L, by simpa using hρ.le⟩).comp_of_eq hline h₀
  -- the two fields agree at small real parameters
  have hnorm (c : ℝ) (hc : 0 < c) : ∀ᶠ t : ℝ in 𝓝 0, ‖t • δ‖ < c := by
    have ht : Tendsto (fun t : ℝ ↦ ‖t • δ‖) (𝓝 0) (𝓝 0) := by
      have : Continuous fun t : ℝ ↦ ‖t • δ‖ := by fun_prop
      simpa using this.tendsto 0
    exact ht.eventually (gt_mem_nhds hc)
  have hB : 0 < |B₆'| + 1 := by positivity
  have hreal : ∀ᶠ t : ℝ in 𝓝 0, ψ (t • δ) = φ (t • δ) := by
    filter_upwards [hnorm r hr, hnorm ρ hρ, hnorm (a₅ / (|B₆'| + 1)) (div_pos ha₅ hB)]
      with t h₁ h₂ h₃
    have hc := hψ.real (t • δ) ⟨hδC t, h₂.le⟩
    have hb := hψ.complex (t • δ) ⟨fun c ↦ G.lie_subset_lieC (hδC t c), h₂.le⟩
    refine h.unique (t • δ) (hδC t) h₁ _ hc.piF1_eq hc.mem_lie hc.inLandauGauge ?_
      ((retained_support_critical_iff S hG _ hcollar hsep _).2 hc.supportedCriticalField) ?_
    · have h₄ : ‖t • δ‖ * (|B₆'| + 1) ≤ a₅ := ((lt_div_iff₀ hB).1 h₃).le
      have h₅ : B₆' * ‖t • δ‖ ≤ |B₆'| * ‖t • δ‖ :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      have h₆ := (landauFieldNorm_le_backgroundFieldNorm U _).trans hb.backgroundFieldNorm_le
      linarith only [h₄, h₅, h₆, norm_nonneg (t • δ)]
    · rw [hc.constraint_eq, h.constraint_eq (t • δ) (hδC t) h₁, h.constraintField_eq _ h₁.le]
  -- and so they agree at small complex parameters
  refine (hψ'.frequently_eq_iff_eventually_eq hφ).1 ?_
  have hto : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝 0) (𝓝 0) := by
        simpa using Complex.continuous_ofReal.tendsto 0
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Complex.ofReal_ne_zero.2 ht
  refine hto.frequently ((hreal.filter_mono nhdsWithin_le_nhds).mono fun t ht ↦ ?_).frequently
  rw [Complex.coe_smul]
  exact ht

/-- **The derivative of the gauged move at its base, along real data** (Core,
`lem:complex-minimisers`(i), (ii), to the first order): let `μ` be the derivative of the constraint
field of `e^{itδ}V₀` relative to `V₀` at `t = 0`.  Then the derivative of `𝒢(ψ(tδ); U)` is
`ia₀(H₁μ - D_Uκ)U`, where `κ` is the derivative of the transformation of the gauged move. -/
theorem IsBackgroundFieldAt.hasDerivAt_constraintChartMove
    (h : IsBackgroundFieldAt hG Ω U V₀ r B₆ a₅ φ) (hr : 0 < r)
    (hQ : HasFDerivAt (relativeAverage S U)
      (Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U).toContinuousLinearMap 0)
    (hSize : ∀ j < S.k, 4 * hS S + 2 ≤ MultiscaleAverages.nn (hS S) S.mT S.k j)
    (hchart : ∀ p : BPt S, PrincipalAdmissibleTransformationAnalyticChart S .mean U U p)
    {δ μ : LBond S → Mat} (hδ : ∀ c, δ c ∈ G.lie) (hμL : ∀ c, μ c ∈ G.lieC)
    (hμ : HasDerivAt (fun t : ℝ ↦
      constraintField S .mean (retainedBackgroundMovedData V₀ (t • δ)) V₀) μ 0)
    (hev : ∀ᶠ t : ℂ in 𝓝 0, ψ (t • δ) = φ (t • δ)) (ν : Fin 4)
    (x : Site (SequenceAverages.N0 S)) :
    HasDerivAt (fun t : ℂ ↦ (constraintChartMove S U (ψ (t • δ)) ν x : Mat))
      ((Complex.I * aC S) • (dirichletH1 hG Ω U (current (aC S) hG U) μ ν x -
        D0 (aC S) U (moveGaugeDeriv S U (dirichletH1 hG Ω U (current (aC S) hG U) μ)) ν x) *
          (U ν x : Mat)) 0 := by
  have hφ : DifferentiableAt ℂ φ 0 :=
    (h.analyticAt 0 (fun _ ↦ G.lie_subset_lieC G.zero_mem_lie) (by simpa using hr.le)).differentiableAt
  refine ((h.slice δ hδ).hasDerivAt_constraintChartMove hμ hμL h.map_zero hφ ?_ h.nested.firstLayer
    hSize hchart ν x).congr_of_eventuallyEq (hev.mono fun t ht ↦ by simp only [ht])
  intro c hc
  -- the average of the derivative is the derivative of the constraint field
  have hline : HasDerivAt (fun t : ℝ ↦ t • δ) δ 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const δ).congr_deriv (one_smul ℝ δ)
  have hφ' : HasDerivAt (fun t : ℝ ↦ φ (t • δ)) (fderiv ℂ φ 0 δ) 0 :=
    (hφ.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hline (zero_smul ℝ δ).symm
  have hX : HasDerivAt (fun t : ℝ ↦ relativeAverage S U (φ (t • δ)))
      (Qseq S (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U (fderiv ℂ φ 0 δ)) 0 :=
    (hQ.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hφ' (by rw [zero_smul, h.map_zero])
  have hXc := (hasDerivAt_pi.1 hX) c
  have hball : ∀ᶠ t : ℝ in 𝓝 0, ‖t • δ‖ < r := by
    have ht : Tendsto (fun t : ℝ ↦ ‖t • δ‖) (𝓝 0) (𝓝 0) := by
      simpa using (hline.continuousAt.norm.tendsto)
    exact ht.eventually (gt_mem_nhds hr)
  refine hXc.unique (((hasDerivAt_pi.1 hμ) c).congr_of_eventuallyEq (hball.mono fun t ht ↦ ?_))
  exact congrFun (h.constraint_eq (t • δ) (fun c ↦ G.smul_mem_lie (hδ c) t) ht) ⟨c, hc⟩

end CoreLean.RetainedVariational
