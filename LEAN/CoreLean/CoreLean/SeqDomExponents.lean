module

public import CoreLean.SequencesTorus

@[expose] public section

/-! # The exponents of the block sizes of a sequence of domains — reblock, torus condition

A sequence of domains `S` (`def:sequence`) has the block size `M = L^{m_M}` with `m_M ≤ m_T`, so
`M ≤ L^{m_T}`.  A reblock of `S` to a block size `L^m` with `L^{m+3} ≤ M` satisfies the torus
condition `10 L^m < L^{m_T}` of the reblocked theorems, with no condition on the torus beyond
`def:sequence`.

## Main statements

* `CoreLean.Lattices.SeqDom.le_mM_of_pow_le`: `L^m ≤ L^{m_M}` gives `m ≤ m_M`.
* `CoreLean.Lattices.SeqDom.ten_mul_pow_lt_pow_mT`: `L^{m+3} ≤ L^{m_M}` gives `10 L^m < L^{m_T}`.

## References

* Core, `def:sequence`, `thm:unit-lattice`.
-/

namespace CoreLean
namespace Lattices
namespace SeqDom

/-- A block exponent `m` with `L^m ≤ M = L^{m_M}` is at most `m_M` (`def:sequence`, `L ≥ 3`). -/
theorem le_mM_of_pow_le (S : SeqDom) {m : ℕ} (h : S.L ^ m ≤ S.L ^ S.mM) : m ≤ S.mM :=
  (Nat.pow_le_pow_iff_right (by have := S.three_le_L; omega)).1 h

/-- **Ten reblocked blocks fit into the torus.** If `L^{m+3} ≤ M = L^{m_M}`, then
`10·L^m < L^{m_T}`: the reblock of `S` to the block size `L^m` satisfies the torus condition
`10M' < L^{m_T}` of the reblocked theorems, from `M ≤ L^{m_T}` (`def:sequence`) alone, since
`L³ ≥ 27`. -/
theorem ten_mul_pow_lt_pow_mT (S : SeqDom) {m : ℕ} (h : S.L ^ (m + 3) ≤ S.L ^ S.mM) :
    10 * S.L ^ m < S.L ^ S.mT := by
  have h27 : 3 ^ 3 ≤ S.L ^ 3 := Nat.pow_le_pow_left S.three_le_L 3
  have hpos : 0 < S.L ^ m := pow_pos S.Lpos m
  calc 10 * S.L ^ m < S.L ^ m * S.L ^ 3 := by nlinarith
    _ = S.L ^ (m + 3) := (pow_add _ _ _).symm
    _ ≤ S.L ^ S.mM := h
    _ ≤ S.L ^ S.mT := Nat.pow_le_pow_right S.Lpos S.mM_le

end SeqDom
end Lattices
end CoreLean
