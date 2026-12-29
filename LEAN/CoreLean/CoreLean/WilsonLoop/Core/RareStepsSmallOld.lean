module

public import CoreLean.WilsonLoop.Core.RareSteps
public import CoreLean.WilsonLoop.Core.SmallOldExample

/-!
# A small and old component at small last coupling

`AdmissibleConstants.eventually_exists_isSmallOld_of_isConstructionTorus` applies the
example of Core `def:treated-components` at every active order on a construction torus.
Core `lem:component-sizes`(i) supplies the spacing of rare steps.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

namespace AdmissibleConstants

variable (a : AdmissibleConstants) {L : ℕ}

/-- The example of Core `def:treated-components` on a construction torus at every active
order, with the condition on rare steps supplied by `lem:component-sizes`(i). -/
theorem eventually_exists_isSmallOld_of_isConstructionTorus (hL : 28 ≤ L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → S.toCubeSystem.IsConstructionTorus →
      ∀ n ≤ S.k, ∀ P : OperationParams, P.IsActive S.toCubeSystem n →
        ∃ ℓ : Label S.toCubeSystem n, ∃ X, ℓ.IsSmallOld P X ∧ ℓ.Separated ∧
          ℓ.smallOldComponents P = {X} ∧ ℓ.largeComponents = {X} ∧ Nonempty ℓ.Formation := by
  filter_upwards [a.eventually_noConsecutiveRareFrom (by omega : 1 < L)]
    with γ hγ S ĝ h hg hSL hT n hn P ha
  exact Label.exists_isSmallOld_of_isConstructionTorus hn ha (hSL.symm ▸ hL) hT
    (hγ h hg hSL _ n hn)

end AdmissibleConstants

end CoreLean.WilsonLoop
