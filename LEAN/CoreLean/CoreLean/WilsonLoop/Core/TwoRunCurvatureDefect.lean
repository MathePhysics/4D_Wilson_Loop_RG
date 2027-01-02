module

public import CoreLean.WilsonLoop.Core.TwoRunFields
public import CoreLean.WilsonLoop.Core.TwoRunLinearisingNumbers
import CoreLean.WilsonLoop.Core.TwoRunCurlDefect
import CoreLean.WilsonLoop.Core.TwoRunGradientDataB
import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields

/-!
# The curvature increments of two runs

## Main statements

* `TwoRunStep.exists_curvDefect_le_a0_div_spacing` bounds the difference between the average of
  the curvature increment of run B and that of run A near `Z^B(σ)` with the gain `a₀/a_n`.
* `TwoRunStep.exists_curvDefect_le` gives the corresponding bound with `ε_n`.

## Proof

In the pairing for `μ₁`, the two curvature errors are the first two brackets of the comparison
of the first entries. Apply `exists_curvDefect_le_of_unshift` using `lem:two-run-linearising`
to identify the moved field in run A.

## References

* Supplement `prop:two-run-gradients`, `eq:two-run-gradient-triple`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SeqDom SequenceAverages MultiscaleAverages PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

variable (hG) in
/-- The curvature defect in the comparison of `μ₁` in Supplement `prop:two-run-gradients`.
Assume linearising numbers as in `lem:two-run-linearising`. For real parameters and a small
Lie-valued argument, write `k^X = F(W^X) - F(𝐔^X)`. At sites of run A within `2a_n` of
`Z^B(σ)`, we have `a_n²‖Q₂k^B - k^A‖ ≤ C (α + ‖A'‖^B) (a₀/a_n)` for small `α`. -/
theorem exists_curvDefect_le_a0_div_spacing (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
      ∀ x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 2 * T.spacing) → ∀ i j : Fin 4,
        T.spacing ^ 2 * ‖(T.shift.sourceMap T.quadB.U
            (curv (aC T.shift.fine) hG (T.famB.movedConfig Yc σ s T.quadB A') -
              curv (aC T.shift.fine) hG T.quadB.U, 0, 0)).1 i j x -
          (curv (aC T.A) hG (T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A')) -
              curv (aC T.A) hG T.quadA.U) i j x‖ ≤
          C * (T.α + T.normB A') * (a0 T.A / T.spacing) := by
  obtain ⟨b, hb, hB⟩ := exists_unshiftB_mem_lie_and_normB_le hG ν hν
  obtain ⟨d, hd, hshift⟩ := exists_linearise_unshift_shiftedArgument hG hGc hν
  obtain ⟨c, hc, C, hC, hcurv⟩ := exists_curvDefect_le_of_unshift hG ν hGc
  have hθ := averageThreshold_pos G hGc ν.L
  refine ⟨min (min b (averageThreshold G hGc ν.L)) (min d c), by positivity, C, hC, ?_⟩
  intro T hT Yc σ s hs him A' hA hr
  simp only [le_min_iff] at hT hr
  obtain ⟨hX, hsize⟩ := hB T hT.1.1 Yc σ s hs him A' hA hr.1.1
  have he := (hshift T (T.hasSmallPlaquettes_of_α_le hT.1.2) Yc σ s hs A'
    (fun μ z ↦ G.lie_subset_lieC (hA μ z)) ((T.landauValueNorm_le_normB A').trans hr.2.1)).2
  exact hcurv T hT.2.2 Yc σ s hs A' hr.2.2 hX hsize he

variable (hG) in
/-- The curvature defect in the comparison of `μ₁` in Supplement `prop:two-run-gradients`.
Assume linearising numbers as in `lem:two-run-linearising`. For real parameters and a small
Lie-valued argument, write `k^X = F(W^X) - F(𝐔^X)`. At sites of run A within `2a_n` of
`Z^B(σ)`, we have `a_n²‖Q₂k^B - k^A‖ ≤ C ε_n (α + ‖A'‖^B)` for small `α`. -/
theorem exists_curvDefect_le (hGc : IsClosed G.mats) (hν : ν.IsLinearising hG) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lie) →
        T.normB A' ≤ c →
      ∀ x, (∃ p ∈ T.zB Yc σ, dist (T.A.ef x) p ≤ 2 * T.spacing) → ∀ i j : Fin 4,
        T.spacing ^ 2 * ‖(T.shift.sourceMap T.quadB.U
            (curv (aC T.shift.fine) hG (T.famB.movedConfig Yc σ s T.quadB A') -
              curv (aC T.shift.fine) hG T.quadB.U, 0, 0)).1 i j x -
          (curv (aC T.A) hG (T.famA.movedConfig Yc σ s T.quadA (T.shiftedArgument Yc σ s A')) -
              curv (aC T.A) hG T.quadA.U) i j x‖ ≤
          C * T.ε * (T.α + T.normB A') := by
  obtain ⟨c, hc, C, hC, H⟩ := exists_curvDefect_le_a0_div_spacing hG hGc hν
  exact ⟨c, hc, C, hC, fun T ht Yc σ s hs him A' hA hr x hx i j ↦
    (H T ht Yc σ s hs him A' hA hr x hx i j).trans
      ((mul_le_mul_of_nonneg_left T.a0_div_spacing_le_ε
        (mul_nonneg hC (add_nonneg T.α_nonneg (T.normB_nonneg A')))).trans_eq (mul_right_comm ..))⟩

end CoreLean.WilsonLoop.TwoRunStep
