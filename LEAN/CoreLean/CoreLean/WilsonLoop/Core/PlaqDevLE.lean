module

public import CoreLean.WilsonLoop.Core.Sequence
public import CoreLean.WilsonLoop.Proof.PlaquetteTest

/-!
# The plaquette condition for regular fields on a support

## Main definition

* `DomainSeq.PlaqDevLE` tests the positive plaquettes in the part of each domain in the support.

## Main statements

* `DomainSeq.PlaqDevLE.mono` restricts the support and domains and increases the bound.
* `DomainSeq.PlaqDevLE.plaqDev_le` gives the bound for either orientation when `α ≥ 0`.

## Implementation notes

The last order defaults to `k`. A sequence ending at order `n` can be tested through `n` directly.
The all-directions version `DomainSeq.HasSmallPlaquettesOn` also tests equal directions.

## References

Core, `def:regular-fields`(i), `eq:plaquette-regular`, `def:support`(i).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.DomainSeq

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e R : ℕ} {he : e ≤ S.mT}

/-- The plaquette bound of `𝔘_W(α)` without the current bound (Core, `eq:plaquette-regular`,
`def:support`(i)). For each `j ≤ n`, every positive plaquette in `W ∩ Ω_j` satisfies
`|U(∂p) - 1| ≤ α (a₀/a_j)²`. By default `n = k`. -/
def PlaqDevLE (D : DomainSeq S e he R) (W : Finset (Site S.size)) (α : ℝ)
    (U : GField G S.size) (n : ℕ := S.k) : Prop :=
  ∀ j ≤ n, ∀ p ∈ plaquettesIn (W ∩ D.Ω j),
    (plaqDev U p : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2

variable {D : DomainSeq S e he R} {W W' : Finset (Site S.size)} {α β : ℝ}
  {U : GField G S.size} {n : ℕ}

/-- The bound passes to smaller domains and supports and larger constants (`def:support`(i)). -/
theorem PlaqDevLE.mono {e' R' : ℕ} {he' : e' ≤ S.mT} {D' : DomainSeq S e' he' R'}
    (h : D.PlaqDevLE W α U n) (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (hW : W' ⊆ W) (hα : α ≤ β) :
    D'.PlaqDevLE W' β U n :=
  fun j hj p hp ↦ (h j hj p (plaquettesIn_mono (inter_subset_inter hW (hΩ j)) hp)).trans
    (mul_le_mul_of_nonneg_right hα (sq_nonneg _))

/-- Reversing a plaquette preserves its deviation. Equal directions give zero, which needs
`0 ≤ α` when passing from the positive test to all directions (`eq:plaquette-regular`). -/
theorem PlaqDevLE.plaqDev_le (h : D.PlaqDevLE W α U n) (hα : 0 ≤ α) {j : ℕ} (hj : j ≤ n)
    {x : Site S.size} {μ ν : Fin 4} (hx : plaqCorners x μ ν ⊆ W ∩ D.Ω j) :
    (plaqDev U (x, μ, ν) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2 :=
  plaqDev_le_of_forall_mem_plaquettesIn (by positivity) (h j hj) hx

/-- The trivial field satisfies the plaquette condition on every support (`def:support`(i)). -/
theorem plaqDevLE_one (hα : 0 ≤ α) : D.PlaqDevLE W α (1 : GField G S.size) n :=
  fun _ _ _ _ ↦ by rw [plaqDev_one, NNReal.coe_zero]; positivity

end CoreLean.WilsonLoop.DomainSeq
