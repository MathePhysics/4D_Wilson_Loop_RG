module

public import CoreLean.WilsonLoop.Core.ComplexMinimiserAverages

/-!
# The number against which the constant of the base is small

Core, `sec:constants`, the proof of `prop:second-configuration`.

* `averageRadius`: the number, depending on `G`, `r` and `L` only, below which the averages of a minimiser at complex data are its data.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The number of the averages at complex data** (Core, the proof of `prop:second-configuration`), that of `DomainSeq.exists_complexAverages_minimiserAt_eq`. It depends on `G`, `r` and `L` only, so that the constant `a^v_0` of the minimisers can be chosen below it. -/
def averageRadius (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) : ℝ :=
  (DomainSeq.exists_complexAverages_minimiserAt_eq (G := G) hr hG L).choose

theorem averageRadius_pos (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) : 0 < averageRadius hr hG L :=
  (DomainSeq.exists_complexAverages_minimiserAt_eq (G := G) hr hG L).choose_spec.1

end CoreLean.WilsonLoop

end
