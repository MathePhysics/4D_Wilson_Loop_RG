module

public import CoreLean.WilsonLoop.Core.CentralBondPlaquettes
public import CoreLean.WilsonLoop.Core.RealNearTrivial
public import CoreLean.WilsonLoop.Core.StepCoordinateSetting

/-!
# The real form on two blocks after a small change of the bonds

## Main statements

* `CoreLean.WilsonLoop.exists_isRealNearTrivial_of_bondDeviation_le`: a real field near a reference
  field with small plaquettes on the two blocks of a coarse bond satisfies `IsRealNearTrivial`.

## Implementation notes

The statement is about `IsRealNearTrivial`. It is not in `Core/RealNearTrivial.lean`, which has few
imports and is used by the files on the Jacobian: the gauge on the two blocks needs those on the
plaquettes of averages.

## References

* Core, `prop:unit-linearising`(iv), `cor:label-data-orders`(iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- The two-block gauge of `prop:unit-linearising`(iv) for a real field `V` close to a
reference field `U`. Each of the four bonds costs at most `s` in the plaquette estimate. -/
theorem exists_isRealNearTrivial_of_bondDeviation_le (hr : G.IsLogRadius r) {L : ℕ} (hL : Odd L) :
    ∃ β > (0 : ℝ), ∀ {k : ℕ} [NeZero (L * k)], 2 * L + 2 ≤ L * k →
      ∀ (U V : GField G (L * k)) (c : Fin 4 × Site k) {α s : ℝ}, 0 ≤ α → 0 ≤ s →
        α + 4 * s ≤ β → BlockHolonomies.PlaqBoundHS U.toConfig {z | blockPair L c.1 c.2 z} α →
        (∀ b ∈ Form1.bondsIn (blockPair L c.1 c.2), bondDeviation V U b ≤ ENNReal.ofReal s) →
        IsRealNearTrivial L G V.toConfig c (unitNearRadius r L) := by
  obtain ⟨β, hβ, hg⟩ := exists_isNearTrivialWith_of_plaqBoundHS G hr.pos hL
  refine ⟨β, hβ, ?_⟩
  intro k _ hk U V c α s hα hs hβ' hU hV
  have hp : BlockHolonomies.PlaqBoundHS V.toConfig {z | blockPair L c.1 c.2 z} (α + 4 * s) := by
    intro μ ν x hx
    change (plaqDev V (x, μ, ν) : ℝ) ≤ _
    refine (GField.plaqDev_le_add_of_bondDeviation_le hs (fun b hb ↦ hV b ?_)).trans
      (add_le_add_left (hU μ ν x hx) _)
    have h : ∀ z ∈ plaqCorners x μ ν, blockPair L c.1 c.2 z := by
      classical
      have hsub : plaqCorners x μ ν ⊆ univ.filter (blockPair L c.1 c.2) := by
        simp only [plaqCorners_subset_iff, mem_filter, mem_univ, true_and]
        exact hx
      exact fun _ hz ↦ (mem_filter.1 (hsub hz)).2
    exact ⟨h _ (mem_bondsIn.1 hb).1, h _ (mem_bondsIn.1 hb).2⟩
  obtain ⟨u, A, hu, hA, -⟩ := hg hk _ c (fun μ x _ _ ↦ GField.isGField_toConfig V μ x)
    (by positivity) hβ' hp
  exact ⟨u, A, hu, hA⟩

end CoreLean.WilsonLoop
