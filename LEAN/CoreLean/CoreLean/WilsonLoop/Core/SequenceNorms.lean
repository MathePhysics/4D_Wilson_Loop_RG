module

public import CoreLean.CubicNorms
public import CoreLean.WilsonLoop.Core.Sequence

/-!
# The spacings of a sequence of domains in upstream's weighted norms

Upstream's `CoreLean/CubicNorms.lean` formalises the weighted norms of `def:norms`(iii) and
`def:scaled-norms` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) and
`lem:cubic-gradient` on its sequences of domains `CoreLean.Blocks.DomSeq`, with the spacing
`a_j = L^j η` (`CoreLean.Blocks.DomSeq.spacing`) of a fine spacing `η`.  Through
`CoreLean.WilsonLoop.DomainSeq.toDomSeq` they apply to our sequences of domains; this file
identifies the spacings.

## Main results

* `CoreLean.WilsonLoop.DomainSeq.toDomSeq_spacing`: with `η = a₀` the spacings of upstream are
  the spacings `a_j = L^{j - k}` of `CoreLean.WilsonLoop.Scales.spacing` (`eq:spacings`).

## Implementation notes

This file is a leaf, kept apart from `CoreLean.WilsonLoop.Core.Sequence` and
`CoreLean.WilsonLoop.Core.Scales` to keep their imports narrow: they sit low in the chain of our
files, and `CoreLean.CubicNorms` brings in `CoreLean.CubicBound` and the files behind it, which
nothing else there needs.  It is the place for further bridges to the weighted norms of
`CoreLean.CubicNorms`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

/-- The spacings `a_j = L^j η` of upstream's sequence of domains (`CoreLean.Blocks.DomSeq.spacing`),
with the fine spacing `η = a₀`, are the spacings `a_j = L^{j - k}` (Core, `eq:spacings`). -/
theorem DomainSeq.toDomSeq_spacing {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) (j : ℕ) : D.toDomSeq.spacing (S.spacing 0) j = S.spacing j := by
  have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.L_pos.ne'
  rw [Blocks.DomSeq.spacing, Scales.spacing, Scales.spacing, toDomSeq_L, ← zpow_natCast,
    ← zpow_add₀ hL]
  congr 1
  ring

end WilsonLoop

end CoreLean
