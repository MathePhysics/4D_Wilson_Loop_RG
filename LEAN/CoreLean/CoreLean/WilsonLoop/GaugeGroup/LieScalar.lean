module

public import CoreLean.Algebra

@[expose] public section

/-!
# `𝔤` is stable under the natural numbers and their inverses as complex scalars

Upstream's `CoreLean.GaugeGroup.smul_mem_lie` (`CoreLean/Algebra.lean`) says that the Lie algebra
`𝔤` of a gauge group, a real subspace of `M_N(ℂ)`, is stable under the complex scalars
`(r : ℂ)` with `r` real.  The scalars of the averages and of the differences of the lattices are
the natural numbers `L^j` and their inverses, written as complex numbers; the statements here
take them in that form, so that no cast `(n : ℂ) = ((n : ℝ) : ℂ)` has to be rewritten at the use.

## Main statements

* `CoreLean.GaugeGroup.natCast_smul_mem_lie`: `(n : ℂ) • A ∈ 𝔤` for `A ∈ 𝔤`.
* `CoreLean.GaugeGroup.inv_natCast_smul_mem_lie`: `(n : ℂ)⁻¹ • A ∈ 𝔤` for `A ∈ 𝔤`.
-/

namespace CoreLean.GaugeGroup

variable {N : ℕ} (G : GaugeGroup N) {A : Matrix (Fin N) (Fin N) ℂ}

/-- **`𝔤` is stable under the natural numbers as complex scalars.** -/
theorem natCast_smul_mem_lie (hA : A ∈ G.lie) (n : ℕ) : (n : ℂ) • A ∈ G.lie := by
  simpa using G.smul_mem_lie hA n

/-- **`𝔤` is stable under the inverses of the natural numbers as complex scalars.** -/
theorem inv_natCast_smul_mem_lie (hA : A ∈ G.lie) (n : ℕ) : (n : ℂ)⁻¹ • A ∈ G.lie := by
  simpa using G.smul_mem_lie hA (n : ℝ)⁻¹

end CoreLean.GaugeGroup
