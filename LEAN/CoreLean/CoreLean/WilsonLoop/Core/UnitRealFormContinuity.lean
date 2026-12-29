module

public import CoreLean.WilsonLoop.Core.ExpFieldChart
public import CoreLean.WilsonLoop.Core.StepFunctional
public import CoreLean.WilsonLoop.Core.UnitFormAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.QuadraticFormFamily

/-!
# The form of the unit lattice is continuous in the configuration

Core `thm:unit-lattice`(iii) (`Continuum Limit Drafts/BALABAN_CORE.tex`) states that the form of
the unit lattice of a step is holomorphic in the pair; the Lean form
`DomainSeq.exists_analyticAt_unitRealForm_stepData` gives the real analyticity of
`B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` along analytic families of gauge fields through a regular field.  This
file turns it into continuity in the topology of the gauge fields, jointly with `B̃`, at the pairs
`(U, J(U))` of the regular fields: near a gauge field `U₀` every gauge field is `e^{ip} U₀`
(`continuousAt_comp_expField_iff`), the chart `p ↦ e^{ip} U₀` is an analytic family
(`analyticFamilyAt_expField`) with an analytic current, and a family of quadratic forms
continuous at every vector is jointly continuous (`QuadraticForm.continuousAt_uncurry_of_forall`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_continuousAt_unitRealForm_stepData`: the form of the unit
  lattice at `(U, J(U))` is continuous in `(U, B̃)` at the regular fields.
* `CoreLean.WilsonLoop.exists_continuousOn_unitRealForm_torus`: its case on the torus, the form
  `Γ` of the step (`torusUnitData`) on the regular fields of the torus sequence of the step.

## References

* Core `thm:unit-lattice`(iii), `def:unit-form`, `lem:logarithm`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

variable (hG : G.LieInput) in
/-- **The form of the unit lattice is continuous at the regular fields** (Core,
`thm:unit-lattice`(iii)), jointly in the gauge field and the fluctuation: under the hypotheses of
`exists_analyticAt_unitRealForm_stepData`, at a gauge field `U₀ ∈ 𝔘(α)` with `M α ≤ a`, the values
`⟨C B̃, Δ^{(n)} C B̃⟩` of the form of the unit lattice of the step at the pair `(U, J(U))`, on
`T = 𝖻^*(𝒪) ∩ Λ^{(n)}_b`, are continuous in `(U, B̃)` at `(U₀, B̃₀)`.

At a fixed `B̃` the value is analytic along the chart `p ↦ e^{ip} U₀`, an analytic family of gauge
fields through `U₀` with the analytic current `J(e^{ip} U₀)`
(`exists_analyticAt_unitRealForm_stepData`, `analyticFamilyAt_expField`,
`Config.AnalyticFamilyAt.analyticAt_current`), hence continuous in the gauge field at `U₀`
(`continuousAt_comp_expField_iff`); a family of quadratic forms continuous at every vector is
jointly continuous (`QuadraticForm.continuousAt_uncurry_of_forall`). -/
theorem exists_continuousAt_unitRealForm_stepData [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ Mc ≥ L, ∀ {r : ℝ}, G.IsLogRadius r → ∃ a > (0 : ℝ), ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ}
        (hn : n + 1 ≤ S.k), 27 ≤ R → Mc ≤ S.L ^ e → D.Ω (n + 2) = ∅ →
      ∀ {α : ℝ}, 0 ≤ α → ((S.L ^ e : ℕ) : ℝ) * α ≤ a →
      ∀ U₀ : GField G S.size, SupportField.restrict Finset.univ U₀ ∈
        regularFields D Finset.univ hG α →
      ∀ (Λ : Finset (Site S.size)) (x₀ : S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ → LieSpace hG),
        ContinuousAt (fun q : GField G S.size ×
            (S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ → LieSpace hG) ↦
          unitRealForm hG (D.stepData r n hn q.1.toConfig
            (current (S.spacing 0 : ℂ) hG q.1.toConfig))
            (S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ) q.2) (U₀, x₀) := by
  obtain ⟨Mc, hLMc, H⟩ := exists_analyticAt_unitRealForm_stepData hG L
  refine ⟨Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a, ha, H⟩ := H hr
  refine ⟨a, ha, fun {S} hS e he R _ D n hn hR hMc hΩ α hα hMα U₀ hU₀ Λ x₀ ↦ ?_⟩
  refine QuadraticForm.continuousAt_uncurry_of_forall (X := GField G S.size)
    (Q := fun U ↦ unitRealForm hG (D.stepData r n hn U.toConfig
      (current (S.spacing 0 : ℂ) hG U.toConfig)) (S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ))
    (fun x ↦ ?_) x₀
  refine (continuousAt_comp_expField_iff hG hr (X := ℝ) (V₀ := U₀)
    (f := fun U : GField G S.size ↦ unitRealForm hG (D.stepData r n hn U.toConfig
      (current (S.spacing 0 : ℂ) hG U.toConfig)) (S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ) x)).1 ?_
  -- the current along the chart is analytic, and at `0` it is that of `U₀`
  have hJ := (analyticFamilyAt_expField hG U₀ 0 :
    Config.AnalyticFamilyAt (fun p ↦ (expField hG U₀ p).toConfig) 0).analyticAt_current hG
      (S.spacing 0 : ℂ)
  have hJ₀ : ∀ μ y,
      current (S.spacing 0 : ℂ) hG (expField hG U₀ 0).toConfig μ y ∈ G.lieC ∧
      S.spacing (min (D.toDomSeq.sc y) n) ^ 3 *
        ‖current (S.spacing 0 : ℂ) hG (expField hG U₀ 0).toConfig μ y -
          current (S.spacing 0 : ℂ) hG U₀.toConfig μ y‖ < a := by
    rw [expField_zero]
    intro μ y
    refine ⟨current_mem_lieC _ _ (fun μ y ↦ AverageHolo.carrier_le_complexified G G.isClosed_mats
      G.isConnected_carrier (U₀ μ y).2) μ y, ?_⟩
    rw [sub_self, norm_zero, mul_zero]
    exact ha
  exact (H hS D hn hR hMc hΩ hα hMα U₀ hU₀ (U := expField hG U₀)
    (J := fun p ↦ current (S.spacing 0 : ℂ) hG (expField hG U₀ p).toConfig)
    (expField_zero hG U₀) hJ₀ (analyticFamilyAt_expField hG U₀ 0) hJ Λ x).continuousAt

end CoreLean.WilsonLoop.DomainSeq

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

variable (hG : G.LieInput) in
/-- **The form `Γ` of the step is continuous at the regular configurations of the torus** (Core,
`thm:unit-lattice`(iii)), jointly in the configuration and the fluctuation: for a connected group
there is a block size `M_c`, depending on `L` and `G` only, and for every logarithm radius `r` a
number `a > 0` such that on every torus with the scale factor `L`, `R ≥ 27` and `M = L^e ≥ M_c`,
for every constant `0 ≤ α` with `M α ≤ a`, `(U, A) ↦ ⟨A, Γ(U) A⟩` is continuous on the
configurations of `𝔘(α)` of the torus sequence of the order `n + 1`
(`DomainSeq.exists_continuousAt_unitRealForm_stepData` on that sequence, `Λ = 𝕋`: the bonds
`𝖻^*(𝕋)` are `𝖻^*(𝒪) ∩ Λ^{(n)}_b`). -/
theorem exists_continuousOn_unitRealForm_torus [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ Mc : ℕ, ∀ {r : ℝ}, G.IsLogRadius r → ∃ a > (0 : ℝ), ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R], 27 ≤ R → Mc ≤ S.L ^ e →
      ∀ {α : ℝ}, 0 ≤ α → ((S.L ^ e : ℕ) : ℝ) * α ≤ a → ∀ {n : ℕ} (hn : n + 1 ≤ S.k),
        ContinuousOn (fun q : GField G S.size × TorusFluct hG S e he R n hn ↦
            unitRealForm hG (torusUnitData hG S e he R r n hn q.1.toConfig)
              (torusStepSets S e he R n hn).starBonds q.2)
          ({U | SupportField.restrict Finset.univ U ∈
            regularFields (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG α} ×ˢ
            Set.univ) := by
  obtain ⟨Mc, -, H⟩ := DomainSeq.exists_continuousAt_unitRealForm_stepData hG L
  refine ⟨Mc, fun {r} hr ↦ ?_⟩
  obtain ⟨a, ha, H⟩ := H hr
  refine ⟨a, ha, fun {S} hS e he R _ hR hMc α hα hMα n hn ↦ ?_⟩
  have hT : (torusStepSets S e he R n hn).starBonds =
      S.unitStarBondsIn n hn ((DomainSeq.torus S e he R (n + 1) hn).Ω (n + 1)) Finset.univ := by
    rw [Scales.unitStarBondsIn_univ]
    exact DomainSeq.starBonds_stepCoordinateSets _ _ _
  have hΩ : (DomainSeq.torus S e he R (n + 1) hn).Ω (n + 2) = ∅ :=
    DomainSeq.torus_Ω_of_lt (Nat.lt_succ_self _)
  unfold TorusFluct torusUnitData
  rw [hT]
  exact fun q hq ↦ (H hS (DomainSeq.torus S e he R (n + 1) hn) hn hR hMc hΩ hα hMα q.1 hq.1
    Finset.univ q.2).continuousWithinAt

end CoreLean.WilsonLoop
