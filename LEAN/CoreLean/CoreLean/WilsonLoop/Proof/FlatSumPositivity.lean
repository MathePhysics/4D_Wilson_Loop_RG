module

public import CoreLean.WilsonLoop.Proof.CommonTopStep
public import CoreLean.WilsonLoop.Proof.FlatSum

/-!
# The flat sum is positive on a set of block fields — [WL] `lem:background-averages`

The flat sum of a positive density (`Density.flatSum`) is positive at every block field at which one
flat term is. With one term positive on a whole set (`Density.HasCommonPositiveTop`) it is positive
on that set, as the averages of a background in [WL] `lem:background-averages` ask.

## Main statements

* `Density.flatSum_pos`: the flat sum is positive on a set on which one flat term is.

## References

* [WL] `lem:background-averages`, `eq:flat-value-ratio`.
-/

@[expose] public section

open scoped ComplexOrder

namespace CoreLean.WilsonLoop

namespace Density

variable {N n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  (ϱ : Density C G n) (hn : n ≤ C.k) (f : ∀ i, (ϱ.term i).ComponentForm) [Finite ϱ.Index]

/-- **The flat sum is positive where one flat term is** ([WL] `lem:background-averages`,
`eq:flat-value-ratio`): a positive density with one flat term positive on `T`
(`HasCommonPositiveTop`) has a positive flat sum on `T`. -/
theorem flatSum_pos [NeZero N] {U T : Set (GField G (C.cellNum n))}
    (hp : ϱ.toDensityExpansion.IsPositive) (hc : ϱ.HasCommonPositiveTop hn U T)
    {V : GField G (C.cellNum n)} (hV : V ∈ T) : 0 < ϱ.flatSum hn f V := by
  obtain ⟨i, hi, _, _, hpos⟩ := hc
  exact (hpos V hV).trans_le (ϱ.integrand_flatField_le_flatSum hn f hp ⟨i, hi⟩ V)

end Density

end CoreLean.WilsonLoop
