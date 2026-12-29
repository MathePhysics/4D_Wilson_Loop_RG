module

public import CoreLean.WilsonLoop.Core.ComponentMass

/-!
# The factor of a component as a bound

The factor `𝔗_n(X)` (`CoreTerm.componentMass`) is a least constant.  It is attained: there is one
measurable bound of the density under the integral whose integral over the fields of `X` is at most
`𝔗_n(X)`, at all values of the fields outside `X`.

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.exists_bound_componentMass`: the bound.

## References

* Core, `def:component-factor`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.CoreTerm

open Cubes CubeGrid

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} [CompactSpace G.carrier] [NeZero N]
  {t : CoreTerm C G n} (c : DensityConstants C G) (Sp : DensitySpaces N C) (f : t.ComponentForm)

/-- **The factor `𝔗_n(X)` is attained**: the density under the integral has a measurable bound `F`
whose integral over the fields of `X`, at any fields outside `X`, is at most `𝔗_n(X)`. -/
theorem exists_bound_componentMass (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k)
    (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents) :
    ∃ F : t.Field → f.Φ X → ℝ≥0∞, Measurable (Function.uncurry F) ∧
      (∀ x ψ, t.massDensity c Sp f heM₁ a g X x ψ ≤ F x ψ) ∧
      ∀ x, ∫⁻ ψ, F x ψ ∂f.τ X ≤ t.componentMass c Sp f P heM₁ a g X := by
  by_cases h : t.componentMass c Sp f P heM₁ a g X = ∞
  · exact ⟨fun _ _ ↦ ∞, measurable_const, fun _ _ ↦ le_top, fun _ ↦ le_top.trans_eq h.symm⟩
  have hne : {M | ∃ F : t.Field → f.Φ X → ℝ≥0∞, Measurable (Function.uncurry F) ∧
      (∀ x ψ, t.massDensity c Sp f heM₁ a g X x ψ ≤ F x ψ) ∧
      ∀ (x : t.Field) (q : (t.freeBonds P X → G.carrier) → ℝ≥0∞), Measurable q →
        ∫⁻ ψ, q (GField.restrict (t.freeBonds P X) (t.toBlock (f.replace X x ψ))) * F x ψ ∂f.τ X ≤
          M * ∫⁻ v, q v ∂Measure.pi fun _ => haar G}.Nonempty := by
    by_contra h1
    exact h ((congrArg sInf (Set.not_nonempty_iff_eq_empty.1 h1)).trans sInf_empty)
  obtain ⟨M, -, hM, hMS⟩ := exists_seq_tendsto_sInf hne (OrderBot.bddBelow _)
  choose F hF h1 h2 using hMS
  refine ⟨fun x ψ ↦ ⨅ k, F k x ψ, Measurable.iInf hF, fun x ψ ↦ le_iInf fun k ↦ h1 k x ψ, fun x ↦ ?_⟩
  refine ge_of_tendsto' hM fun k ↦ (lintegral_mono fun ψ ↦ iInf_le _ k).trans ?_
  simpa using h2 k x (fun _ ↦ 1) measurable_const

end CoreLean.WilsonLoop.CoreTerm

end

end
