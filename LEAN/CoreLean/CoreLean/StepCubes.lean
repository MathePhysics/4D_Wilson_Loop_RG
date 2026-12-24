module

public import CoreLean.StepCubePartition
public import CoreLean.SeqDomFine

@[expose] public section

/-! # `def:step-cubes`: the cubes of a step and their partition of unity

`def:step-cubes`: "The cubes of the step are the cubes `□` of side `2Ma_n` which are unions of `2⁴` cubes of `π_n`, with
the centres `y_□`, and `ζ_□(x) ≔ Π_μ ζ₀((x_μ − y_{□,μ})/(Ma_n))`, `Σ_□ζ_□ = 1`." The centres are the corners of the
grid `π_n`, whose cubes of side `s = Ma_n = L^{m_M}a_n` are centred at the points of `sℤ⁴`; so the corners are
`s(k + ½)`, `k ∈ (ℤ/q)⁴`, with `q = ℓ_𝕋/s = 2L^{m_𝕋 + k − m_M − n}` (`stepQ`, `ellT_eq_stepQ`). The difference
`x_μ − y_{□,μ}` on the torus is read through its representative in `[−ℓ_𝕋/2, ℓ_𝕋/2)` (`rep`).
* `stepSide`, `stepQ`, `ellT_eq_stepQ`, `two_le_stepQ`, `stepZeta`, `stepZeta_nonneg`, `stepZeta_le_one`,
  `stepZeta_sum`. -/

noncomputable section

namespace CoreLean
namespace StepCubes

open Lattices SeqDom

variable (S : SeqDom)

/-- `s = Ma_n`, the side of the cubes of `π_n`. -/
def stepSide (n : ℕ) : ℝ := (S.L : ℝ) ^ S.mM * sp S.L S.k n

/-- `q = ℓ_𝕋/(Ma_n) = 2L^{m_𝕋 + k − m_M − n}`, the number of corners of `π_n` along a coordinate. -/
def stepQ (n : ℕ) : ℕ := 2 * S.L ^ (S.mT + S.k - S.mM - n)

theorem stepSide_pos (n : ℕ) : 0 < stepSide S n := by
  unfold stepSide sp eta
  have := S.Lpos
  positivity

theorem two_le_stepQ (n : ℕ) : 2 ≤ stepQ S n := by
  unfold stepQ
  have : 1 ≤ S.L ^ (S.mT + S.k - S.mM - n) := Nat.one_le_pow _ _ S.Lpos
  omega

/-- **`ℓ_𝕋 = q · Ma_n`** for `n ≤ k`. -/
theorem ellT_eq_stepQ {n : ℕ} (hn : n ≤ S.k) : ellT S.L S.mT = (stepQ S n : ℝ) * stepSide S n := by
  have hmM := S.mM_le
  have hL : (S.L : ℝ) ≠ 0 := by have := S.Lpos; positivity
  unfold ellT stepQ stepSide sp eta
  push_cast
  have e : (S.L : ℝ) ^ S.mT * (S.L : ℝ) ^ S.k =
      (S.L : ℝ) ^ (S.mT + S.k - S.mM - n) * (S.L : ℝ) ^ S.mM * (S.L : ℝ) ^ n := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  field_simp
  linear_combination e

/-- **`ζ_□`** of the cube of the step with the corner index `k`, at the site `x`. -/
def stepZeta (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (x : Site (SequenceAverages.N0 S)) : ℝ :=
  cubeZeta (ellT S.L S.mT) (stepSide S n) k (S.ef x)

theorem stepZeta_nonneg (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (x : Site (SequenceAverages.N0 S)) :
    0 ≤ stepZeta S n k x :=
  cubeZeta_nonneg _ _ k _

theorem stepZeta_le_one (n : ℕ) (k : Fin 4 → Fin (stepQ S n)) (x : Site (SequenceAverages.N0 S)) :
    stepZeta S n k x ≤ 1 :=
  cubeZeta_le_one _ _ k _

/-- **`Σ_□ζ_□ = 1`** (`eq:cube-partition`). -/
theorem stepZeta_sum {n : ℕ} (hn : n ≤ S.k) (x : Site (SequenceAverages.N0 S)) :
    ∑ k : Fin 4 → Fin (stepQ S n), stepZeta S n k x = 1 :=
  cubeZeta_sum' (two_le_stepQ S n) (stepSide_pos S n) (ellT_eq_stepQ S hn) (S.ef x)

end StepCubes
end CoreLean

end
