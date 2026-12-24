module

public import CoreLean.AA4e
public import CoreLean.SA2b

@[expose] public section

/-! # `lem:argument-admissible`(ii), AA4f: the remainder `p''` on `□̃⁹` in the unit `a_j`

At a bond `(x, μ)` of `□̃⁹` which is an interior bond of `Y^♯`: `a_j³‖p''(x, μ)‖ ≤ L³γ₀ + L²γ₀`. The form `p` contributes
`L³γ₀` (`localSize_p_sup`); the differences contribute `30L^jε · L²γ₀` (`norm_p''_le_loc`, with `cK = cψ = L²γ₀/a_j²`
from `LocalSizeAt` at the corners `x − e_ν` and at `x + e_μ`), where `ε = L²n'/L^j` bounds the move `a₀A'` at the sites
of `Y^♯` with `a_j ≤ La` (`formB_value`) and `L^jε = L²n' ≤ 1/48`.
* `move_bound_near`, `p''_aj`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge PairConcrete
  RetainedSmallField LatticePaths RetainedVariational AverageHolo

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The move `a₀A'` at a site of `Y^♯` with `a_j ≤ La` is at most `L²n'/L^j`. -/
theorem move_bound_near {S : SeqDom} {Ysh : Set (Tor (ellT S.L S.mT))} (U : Config N (SequenceAverages.N0 S))
    (A' : Form1 N (SequenceAverages.N0 S)) {n' : ℝ} (hn'0 : 0 ≤ n')
    (hn' : ∀ x ∈ fineSet S Ysh, vectorBlockSpacing S x * ‖fun μ => A' μ x‖ +
      vectorBlockSpacing S x ^ 2 * ‖fun q : Fin 4 × Fin 4 => Transports.gradU (PairConcrete.aC S) U A' q x‖ ≤ n')
    {j : ℕ} (μ : Fin 4) {x : Site (SequenceAverages.N0 S)} (hx : x ∈ fineSet S Ysh)
    (hu : sp S.L S.k j ≤ (S.L : ℝ) * vectorBlockSpacing S x) :
    ‖(PairConcrete.aC S • A') μ x‖ ≤ (S.L : ℝ) ^ 2 * n' / (S.L : ℝ) ^ j := by
  have hsp : sp S.L S.k j = (S.L : ℝ) ^ j * SequenceAverages.a0 S := by
    simp only [Lattices.sp, SequenceAverages.a0]
  rw [hsp] at hu
  have h := formB_value S A' U hn'0 hu (hn' x hx) μ
  rw [le_div_iff₀ (by have := S.Lpos; positivity), mul_comm]
  exact h

end WalkFamilies
end CoreLean

end
