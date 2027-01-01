module

public import CoreLean.WilsonLoop.Core.ParameterRemainderRows

/-!
# The cube bound and linearising radius of two runs

## Main definitions

* `TwoRunNumbers.IsLinearisingFor` records the bounds on the numbers of a step at prescribed
  constants for the remainder rows.
* `TwoRunNumbers.LinearisingBounds` bundles the common constants and their row estimates.
* `TwoRunNumbers.IsLinearising` requires those bounds at constants for which the row estimates
  hold uniformly for parameter families of the same scale factor.

## Main statements

* `TwoRunNumbers.IsLinearising.nonempty_linearisingBounds` supplies the common bounds,
  also available as `IsLinearising.exists_rowBounds`.
* `TwoRunNumbers.IsLinearisingFor.rowBounds` specialises their estimates at a parameter.

## Implementation notes

The two runs use the same cube bound and the same ball for the linearising equation.
The strict radius inequality places the closed ball of radius `a₃` inside the domain
of analyticity used in Core `prop:linearising-pair`. The second inequality ensures that
the quadratic estimate there bounds the correction by `a₃`.
Positivity of `ccube` and `a₃` is recorded separately in `TwoRunNumbers.IsChosenFor`.

## References

* Supplement `def:two-run-step`, `lem:two-run-parameter-operators`, `lem:two-run-linearising`.
* Core `prop:parameter-field`, `lem:constraint-remainder`, `prop:linearising-pair`.
-/

public section

namespace CoreLean.WilsonLoop.TwoRunNumbers

open WalkLocal

/-- Bounds for the linearising equation of Supplement `lem:two-run-linearising`, at prescribed
row constants. The radius of Core `prop:linearising-pair` uses the operator bound `B_s` with
the matrix norm factor `√N` as in `ParameterFamilies.analyticAt_linearise_of_row_bounds`. -/
structure IsLinearisingFor (ν : TwoRunNumbers) (N : ℕ) (c ε C₂ C₃ : ℝ) : Prop where
  /-- The cube domains lie within the threshold of the remainder estimates. -/
  ccube_mem : ν.ccube ∈ Set.Icc (0 : ℝ) c
  /-- The common bound of the operators in Supplement `lem:two-run-parameter-operators`. -/
  one_le_Bs : 1 ≤ ν.Bs
  /-- The closed ball of radius `a₃` lies inside the contraction radius. -/
  a₃_lt : ν.a₃ < retainedLinearisingRadius ν.L ε ((C₂ + 1) * (ν.L : ℝ) ^ 2)
    ((C₃ + 1) * (ν.L : ℝ) ^ 2) (ν.Bs * Real.sqrt N)
  /-- The quadratic bound on the correction is at most `a₃` on that ball for positive `a₃`. -/
  two_mul_a₃_le : 2 * ((C₂ + 1) * (ν.L : ℝ) ^ 2) * ν.a₃ ≤ 1

/-- The upper bound on the cube constant in the choice of Core `prop:parameter-field`. -/
theorem IsLinearisingFor.ccube_le {ν : TwoRunNumbers} {N : ℕ} {c ε C₂ C₃ : ℝ}
    (h : ν.IsLinearisingFor N c ε C₂ C₃) : ν.ccube ≤ c :=
  h.ccube_mem.2

/-- The numbers satisfy the bounds of Supplement `lem:two-run-linearising` at a common
choice of constants for the rows of Core `lem:constraint-remainder`. -/
structure IsLinearising {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (ν : TwoRunNumbers) : Prop where
  /-- The same threshold and row constants apply to the chosen numbers and to the estimates. -/
  out : ∃ c ε C₂ C₃ C_Q C_K : ℝ, 0 < ε ∧ 0 ≤ C₂ ∧ 0 ≤ C₃ ∧ 0 ≤ C_Q ∧ 0 ≤ C_K ∧
    ParameterFamilies.HasRemainderRows hG ν.L c ε C₂ C₃ C_Q C_K ∧ ν.IsLinearisingFor N c ε C₂ C₃

open Lattices SeqDom WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

/-- The common constants of Supplement `lem:two-run-linearising` and their estimates
from Core `lem:constraint-remainder`, with the same cube threshold for both runs. -/
structure LinearisingBounds (hG : G.LieInput) (ν : TwoRunNumbers) where
  /-- Upper bound for the cube constant of either parameter family. -/
  c : ℝ
  /-- Radius for the scaled size of a form on the support of a row. -/
  ε : ℝ
  /-- Coefficient of the quadratic bound on the remainder. -/
  C₂ : ℝ
  /-- Coefficient of the first derivative bound for an arbitrary direction. -/
  C₃ : ℝ
  /-- Kernel bound for the quadratic term with one argument supported on a single bond. -/
  C_Q : ℝ
  /-- Kernel bound for the derivative in a direction supported on a single bond. -/
  C_K : ℝ
  /-- The row estimates hold on a ball of positive radius. -/
  ε_pos : 0 < ε
  /-- The quadratic bound has a nonnegative coefficient. -/
  C₂_nonneg : 0 ≤ C₂
  /-- The derivative bound has a nonnegative coefficient. -/
  C₃_nonneg : 0 ≤ C₃
  /-- The quadratic kernel coefficient is nonnegative. -/
  C_Q_nonneg : 0 ≤ C_Q
  /-- The derivative kernel coefficient is nonnegative. -/
  C_K_nonneg : 0 ≤ C_K
  /-- The same constants work for all eligible families in Core `lem:constraint-remainder`. -/
  rows : ParameterFamilies.HasRemainderRows hG ν.L c ε C₂ C₃ C_Q C_K
  /-- The chosen cube bound and linearising radius are valid at these constants. -/
  linearising : ν.IsLinearisingFor N c ε C₂ C₃

/-- Choose the row bounds for Supplement `lem:two-run-linearising` before choosing
the family, so both runs use the same constants. The choice of linearising numbers is
assumed here (expected from `def:two-run-step` and `lem:two-run-linearising`). -/
theorem IsLinearising.nonempty_linearisingBounds (hν : ν.IsLinearising hG) :
    Nonempty (LinearisingBounds hG ν) := by
  obtain ⟨c, ε, C₂, C₃, C_Q, C_K, ε_pos, C₂_nonneg, C₃_nonneg, C_Q_nonneg, C_K_nonneg,
    rows, linearising⟩ := hν.out
  exact ⟨{
    c := c, ε, C₂, C₃, C_Q, C_K
    ε_pos, C₂_nonneg, C₃_nonneg, C_Q_nonneg, C_K_nonneg
    rows, linearising }⟩

alias IsLinearising.exists_rowBounds := IsLinearising.nonempty_linearisingBounds

/-- At a parameter of either run in Supplement `def:two-run-step`, the common row
estimates of Core `lem:constraint-remainder` apply with the cube bound of the numbers. -/
theorem IsLinearisingFor.rowBounds {c ε C₂ C₃ C_Q C_K : ℝ}
    (hν : ν.IsLinearisingFor N c ε C₂ C₃)
    (hrows : ParameterFamilies.HasRemainderRows hG ν.L c ε C₂ C₃ C_Q C_K)
    {T : SeqDom} {m n : ℕ} {E : ParameterFamilies T hG m n ν.κfam} {b : ℝ}
    (num : ν.IsNumbersOf E b) (hm : 3 ≤ T.mM) {Yc : Set (Tor (ellT T.L T.mT))}
    {σ : Finset (Tor (ellT T.L T.mT))} {s : Tor (ellT T.L T.mT) → ℂ} {Φ : Quad T N}
    (hdef : E.IsDefinedAt Yc σ s Φ) :
    (∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
      RetainedTripleSetRemainderRowBounds Φ.U b.val ε C₂ C₃ C_Q C_K) ∧
    ∀ A : Form1 N (SequenceAverages.N0 T), A ∈ lieForms hG →
      (T.L : ℝ) * landauValueNorm (S := T) (fun _ ↦ 1) (-1) A ≤ ε →
      (∀ b : retainedTripleSetRows (S := T) (ZSigma E.hD m n Yc σ),
        retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U A b ∈ G.lieC) ∧
      retainedTripleSetLayerNorm (S := T) (ZSigma E.hD m n Yc σ) (fun _ ↦ 1)
        (retainedTripleSetRemainder (S := T) (ZSigma E.hD m n Yc σ) Φ.U A) ≤
        C₂ * (T.L : ℝ) ^ 2 * landauValueNorm (S := T) (fun _ ↦ 1) (-1) A ^ 2 := by
  exact hrows E Yc σ s Φ num.L_eq hm (num.ccube_eq ▸ hν.ccube_mem) hdef

end CoreLean.WilsonLoop.TwoRunNumbers
