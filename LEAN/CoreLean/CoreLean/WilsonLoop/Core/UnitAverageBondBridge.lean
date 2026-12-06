import CoreLean.RetainedUnitAverageBond

/-!
# Upstream's `lem:unit-average-bond` setting and our gauge-group API

Upstream's `CoreLean/RetainedUnitAverageBond.lean` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:unit-average-bond`) introduces its own names for objects of the gauge group which
`CoreLean/Algebra.lean` already has.  This file identifies them, so that statements about
upstream's objects can be used with the API of `CoreLean.GaugeGroup`.

## Main statements

* `CoreLean.RetainedUnit.lieSub_eq_lieSubmodule`: upstream's `RetainedUnit.lieSub hG`, the real
  subspace `𝔤` of `M_N(ℂ)`, is `GaugeGroup.lieSubmodule hG`, by definition.

## Implementation notes

The two submodules have the same carrier `G.lie` and differ only in the proofs of the closure
properties, so they are equal by `rfl`.  The `simp` lemma rewrites upstream's name to the one of
`CoreLean/Algebra.lean`, whose API (`GaugeGroup.mem_lieSubmodule`, …) then applies.

## References

* Core, the first sentence of `lem:lie-algebra`, `lem:unit-average-bond`.
-/

namespace CoreLean.RetainedUnit

variable {N : ℕ} {G : GaugeGroup N}

/-- Upstream's real subspace `𝔤 = lieSub hG` of `RetainedUnitAverageBond.lean` is
`GaugeGroup.lieSubmodule hG` (the first sentence of `lem:lie-algebra`). -/
@[simp]
theorem lieSub_eq_lieSubmodule (hG : G.LieInput) : lieSub hG = GaugeGroup.lieSubmodule hG :=
  rfl

end CoreLean.RetainedUnit
