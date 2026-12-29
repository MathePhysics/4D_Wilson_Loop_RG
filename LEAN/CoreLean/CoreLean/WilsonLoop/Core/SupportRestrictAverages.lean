module

public import CoreLean.WilsonLoop.Core.SupportComparisonCritical

/-!
# The criticality of a restriction for the averages — `prop:comparison`(i)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) states `prop:comparison`(i) for the averages:
the restriction to `W ⊂ W₁` of a field critical on `W₁` for a sequence `D` is critical on `W` for a
sequence `D'` with smaller domains, "for its averages `V'` on the layers of `D'`".  The proof of
`prop:history-regular`(ii) applies it with the new and the old sequence of a step
(`Core/StepComparison.lean`).  This file states it in that form, from the criticality of the
restriction for data which agree with it on the layers of `D'`
(`IsCritical.restrict_of_Ω_subset`, `Core/SupportComparisonCritical.lean`).

## Main statements

* `CoreLean.WilsonLoop.IsCritical.restrict_averages_of_Ω_subset`: `prop:comparison`(i) with the
  averages as the data of the second sequence.  The Core concludes that the restriction is minimal;
  that form is `CriticalOrbit.isMinimal_restrict_of_Ω_subset`, and the criticality is what
  `lem:two-minimisers`(ii) asks.

## References

* Core, `prop:comparison`(i), the proof of `prop:history-regular`(ii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open SupportField

section Restrict

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {hG : G.LieInput} {α : ℝ}
  {V : Data G S} {W₁ W : Finset (Site S.size)} {U : GField G S.size}

/-- **`prop:comparison`(i) for the averages** (Core): in the setting of
`IsCritical.restrict_of_Ω_subset` (`Ω'_j ⊂ Ω_j`, `W ⊂ W₁` with the collars of `def:support`), the
restriction to `W` of a field critical on `W₁` for `D` is critical on `W` for `D'` for its averages
`M^j(U)` on the layers of `D'`, which it has on every set
(`restrict_mem_fieldsWithData_averages`).  The minimal form of the Core's conclusion is
`CriticalOrbit.isMinimal_restrict_of_Ω_subset`. -/
theorem IsCritical.restrict_averages_of_Ω_subset (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hRM' : 2 * S.L ≤ R' * S.L ^ e') (hW₁ : D.HasCollar W₁)
    (hW : D'.HasCollar W) (hWW : W ⊆ W₁) (h : IsCritical hr D W₁ hG α V (restrict W₁ U)) :
    IsCritical hr D' W hG α (Data.averages hr U) (restrict W U) :=
  h.restrict_of_Ω_subset hΩ hRM hRM' hW₁ hW hWW (restrict_mem_fieldsWithData_averages hr D' W U)

end Restrict

end CoreLean.WilsonLoop
