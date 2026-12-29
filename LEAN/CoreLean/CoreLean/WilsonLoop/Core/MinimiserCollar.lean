module

public import CoreLean.WilsonLoop.Core.AxialMinimiser

/-!
# The minimiser hypotheses from a collar

## Main statement

* `CoreLean.WilsonLoop.DomainSeq.MinimiserHyp.of_collar` derives the geometric hypotheses for
  uniqueness in the axial gauge from those for continuity up to gauge.

## Implementation notes

For the layer blocks we use the `2 a₁` collar. For the bonds meeting `Ω₁` it suffices to
restrict the collar to distance `a₀`, one lattice spacing.

## References

* Core, `thm:minimiser`, `prop:constraint-chart`(iii), (v), the remark after `def:support`
  and the proof of `lem:support`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop.DomainSeq

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {hr : G.IsLogRadius r} {D : DomainSeq S e he R} {W : Finset (Site S.size)}
  {hG : G.LieInput} {a₀v a₁v B₃ : ℝ}

/-- Assemble `MinimiserHyp` (uniqueness and continuity up to gauge in `thm:minimiser`) from
`MinimalOrbit`, `4L ≤ RM`, the `2 a₁` collar of `Ω₁` and the numeric bounds; `2L ≤ RM` and the two
containment conditions follow: `W` contains the blocks of the layer bonds which it reads, and every
bond with an end in `Ω₁`. -/
theorem MinimiserHyp.of_collar (hRM : 4 * S.L ≤ R * S.L ^ e)
    (hW : D.HasCollar W)
    (hO : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₁ : 0 ≤ a₁v) (ha₀ : 0 ≤ a₀v)
    (hc : a₀v ≤ regAvgSmallConst G r S.L) (hB : B₃ * a₁v ≤ criticalMarginConst G S.L) :
    D.MinimiserHyp hr W hG a₀v a₁v B₃ := by
  have hRM₂ : 2 * S.L ≤ R * S.L ^ e := (Nat.mul_le_mul_right S.L (by decide : 2 ≤ 4)).trans hRM
  exact
    { two_mul_L_le := hRM₂
      containsLayerBlocks := hW.containsLayerBlocks hRM₂
      containsΩOneBonds := hW.containsΩOneBonds
      minimalOrbit := hO
      a₁v_nonneg := ha₁
      a₀v_nonneg := ha₀
      a₀v_le := hc
      four_mul_L_le := hRM
      hasCollar := hW
      B₃_mul_a₁v_le_criticalMarginConst := hB }

end CoreLean.WilsonLoop.DomainSeq
