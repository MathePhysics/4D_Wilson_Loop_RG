module

public import CoreLean.RetainedBackgroundConstraint
public import CoreLean.RetainedSupportExteriorConstraint
public import CoreLean.WilsonLoop.Core.ConstraintFieldGauge
public import CoreLean.WilsonLoop.Core.ConstraintFieldPair
public import CoreLean.WilsonLoop.Core.MinimiserDerivativeContinuation

/-!
# The derivative of the constraint field of transformed data

Let data `V_σ` be, on the bonds of the layers in a support, the data `e^{ib(σ)}V₀` of a curve of small
rows, transformed by a complex gauge transformation `u`.  The derivative of their constraint field
against `V_0` is `Ad_u` of the derivative for the rows, on the bonds of the layers in the support
(Core, `lem:complex-minimisers`, `eq:flow-datum`).

## Main statements

* `CoreLean.RetainedVariational.constraintField_congr_of_mem_retained`: the constraint field at a bond
  in the support reads the data on the bonds in the support.
* `CoreLean.RetainedVariational.exists_eq_Ad_dataDeriv`: the derivative.

## References

* Core `eq:constraint-field`, `lem:problem-covariance`, `lem:complex-minimisers`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal MultiscaleAverages
  BlockFormDirichlet BlockPaths
open scoped Matrix.Norms.L2Operator Topology

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The constraint field at a bond of a layer in the support reads the data on these bonds** (Core,
`eq:constraint-field`). -/
theorem constraintField_congr_of_mem_retained {Ω : Set (Tor (ellT S.L S.mT))} (hΩ : S.IsWide Ω)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {V V' V₀ V₀' : LBond S → (Mat)ˣ}
    (hV : ∀ b ∈ retainedLayerBonds S Ω, V b = V' b)
    (hV₀ : ∀ b ∈ retainedLayerBonds S Ω, V₀ b = V₀' b) {c : LBond S}
    (hc : c ∈ retainedLayerBonds S Ω) :
    constraintField S .mean V V₀ c = constraintField S .mean V' V₀' c := by
  have hread (b : LBond S) (hb : criticalRegularConstraintUses S c b) :
      b ∈ retainedLayerBonds S Ω :=
    retained_support_constraint_reads_inside Ω hΩ hRM c b hc hb
  have hfactor (p : Tor (ellT S.L S.mT))
      (hp : p = c.val.2.1 ∨ p = S.bend c.scale c.val.2.1 c.val.2.2) :
      constraintFactor S .mean V V₀ c.scale p = constraintFactor S .mean V' V₀' c.scale p := by
    obtain ⟨j, hj⟩ : ∃ j, j = c.scale := ⟨_, rfl⟩
    rw [← hj]
    rcases j with _ | n
    · rfl
    by_cases hin : p ∈ S.Ω (n + 1)
    · simp only [constraintFactor, ite_eq_left hin]
    · have h₁ := critical_regular_constraint_local_transport S V V' c (fun b hb ↦ hV b (hread b hb))
        n hj.symm p hp hin
      have h₂ := critical_regular_constraint_local_transport S V₀ V₀' c
        (fun b hb ↦ hV₀ b (hread b hb)) n hj.symm p hp hin
      dsimp only at h₁ h₂
      simp only [constraintFactor, ite_eq_right hin, blockTransport]
      exact congrArg (expMeanLog S) (funext fun x ↦ by rw [h₁ x, h₂ x])
  simp only [constraintField]
  rw [hfactor _ (Or.inl rfl), hfactor _ (Or.inr rfl), hV c hc, hV₀ c hc]

/-- **The derivative of the constraint field of transformed data** (Core, `lem:complex-minimisers`,
`eq:flow-datum`): if the data `V_σ` are `(e^{ib(σ)}V₀)^u` on the bonds of the layers in the support,
for a differentiable curve `b` of small rows with the derivative `δ`, then the derivative `d` of their
constraint field against `V_0` is `Ad_u` of `dataDeriv V₀ δ b(0)`. -/
theorem exists_eq_Ad_dataDeriv [NeZero N] (G : GaugeGroup N) {L : ℕ} (hL : 3 ≤ L) :
    ∃ ε₀ r : ℝ, 0 < ε₀ ∧ 0 < r ∧
      ∀ S : SeqDom, S.L = L → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ Ω : Set (Tor (ellT S.L S.mT)), S.IsWide Ω →
      ∀ (V₀ : LBond S → (Mat)ˣ) (ε : ℝ), 0 ≤ ε → ε ≤ ε₀ →
        RegularDataOn S Ω V₀ ε → (∀ c, V₀ c ∈ G.carrier) →
      ∀ u : Site (SequenceAverages.N0 S) → (Mat)ˣ, (∀ x X, ‖Ad (u x) X‖ ≤ 3 * ‖X‖) →
      ∀ (b : ℂ → LBond S → Mat) (δ : LBond S → Mat), HasDerivAt b δ 0 → ‖b 0‖ < r →
      ∀ V : ℂ → LBond S → (Mat)ˣ, (∀ᶠ σ in 𝓝 (0 : ℂ), ∀ c ∈ retainedLayerBonds S Ω,
        V σ c = gaugeLayerData S (retainedBackgroundMovedData V₀ (b σ)) u c) →
      ∀ c ∈ retainedLayerBonds S Ω, ∀ d : Mat,
        HasDerivAt (fun σ ↦ constraintField S .mean (V σ) (V 0) c) d 0 →
        d = Ad (SFCov.uC S u c) (dataDeriv V₀ δ (b 0) c) := by
  obtain ⟨ε₁, r₁, hε₁, hr₁, hcov⟩ := exists_constraintField_gauge G hL
  obtain ⟨ε₂, r₂, hε₂, hr₂, han⟩ := exists_analyticAt_constraintField_pair G hL
  refine ⟨min ε₁ ε₂, min r₁ r₂, lt_min hε₁ hε₂, lt_min hr₁ hr₂, ?_⟩
  intro S hSL hRM Ω hΩ V₀ ε hε hε' hV₀r hV₀ u hu b δ hb hb₀ V hV c hc d hd
  have hb₁ : ‖b 0‖ < r₁ := hb₀.trans_le (min_le_left _ _)
  have hb₂ : ‖b 0‖ < r₂ := hb₀.trans_le (min_le_right _ _)
  -- the constraint field of the transformed data near `0`
  have hnear : ∀ᶠ σ in 𝓝 (0 : ℂ), ‖b σ‖ < r₁ := hb.continuousAt.norm.eventually_lt_const hb₁
  have heq : (fun σ ↦ constraintField S .mean (V σ) (V 0) c) =ᶠ[𝓝 0] fun σ ↦
      Ad (SFCov.uC S u c) (constraintField S .mean (retainedBackgroundMovedData V₀ (b σ))
        (retainedBackgroundMovedData V₀ (b 0)) c) := by
    have hV0 := hV.self_of_nhds
    filter_upwards [hV, hnear] with σ hσ hσ₁
    rw [constraintField_congr_of_mem_retained hΩ hRM hσ hV0 hc]
    exact congrFun (hcov S hSL hRM Ω hΩ V₀ ε hε (hε'.trans (min_le_left _ _)) hV₀r hV₀ (b σ) (b 0)
      hσ₁.le hb₁.le u hu) c
  -- the derivative for the rows
  obtain ⟨hF, -⟩ := han S hSL hRM Ω hΩ V₀ ε hε (hε'.trans (min_le_right _ _)) hV₀r hV₀ (b 0) hb₂.le
  have hpair : HasDerivAt (fun σ ↦ (b σ, b 0)) (δ, (0 : LBond S → Mat)) (0 : ℂ) :=
    hb.prodMk (hasDerivAt_const (0 : ℂ) (b 0))
  have hF' : HasFDerivAt (fun q : (LBond S → Mat) × (LBond S → Mat) ↦ constraintField S .mean
      (retainedBackgroundMovedData V₀ q.1) (retainedBackgroundMovedData V₀ q.2))
      (fderiv ℂ (fun q : (LBond S → Mat) × (LBond S → Mat) ↦ constraintField S .mean
        (retainedBackgroundMovedData V₀ q.1) (retainedBackgroundMovedData V₀ q.2)) (b 0, b 0))
      ((fun σ : ℂ ↦ (b σ, b 0)) 0) := hF.differentiableAt.hasFDerivAt
  have hrow : HasDerivAt (fun σ ↦ constraintField S .mean (retainedBackgroundMovedData V₀ (b σ))
      (retainedBackgroundMovedData V₀ (b 0))) (dataDeriv V₀ δ (b 0)) 0 :=
    HasFDerivAt.comp_hasDerivAt (f := fun σ : ℂ ↦ (b σ, b 0)) (0 : ℂ) hF' hpair
  have hrow' := ((hasDerivAt_pi.1 hrow c).const_mul
    ((SFCov.uC S u c : (Mat)ˣ) : Mat)).mul_const (((SFCov.uC S u c)⁻¹ : (Mat)ˣ) : Mat)
  exact hd.unique (HasDerivAt.congr_of_eventuallyEq hrow' heq)

end CoreLean.RetainedVariational
