module

public import CoreLean.WilsonLoop.Cluster.Expansion

/-!
# Where the weights of a hard-core gas vanish, and the norms of their sums by size

Two facts about the weights `Φ(Γ) = φ^U(Γ) Π_{𝒢 ∈ Γ} c_𝒢` of the multisets of polymers of a
hard-core gas ([WL] `sec:reference-gas`), used to read upstream's cluster series over sequences of
polymers (`CoreLean.PolymerGrid.clTerm`, the series `Ψ(M)`, `Ψ_≥(T)` of Core
`lem:marked-expansion`) as series over multisets.

## Main statements

* `HardCoreGas.clusterWeight_eq_zero_of_mem`: a multiset with a polymer of activity `0` has the
  weight `0`.
* `HardCoreGas.sum_sym_norm_indicator_clusterWeight_le`: for finitely many polymers, the norms of
  the weights of the multisets of `n` polymers in a set `S` add up to at most
  `(1/n!) Σ_Z |ρ^T(Z) Π_i c(Z_i)|` over the sequences `Z` whose multiset of entries lies in `S`, the
  norm form of `HardCoreGas.sum_sym_indicator_clusterWeight`.

## References

* [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:reference-gas`,
  `eq:vacuum-cluster-weight`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

namespace HardCoreGas

variable {Q : Type*} (G : HardCoreGas Q)

/-- **A multiset with a polymer of activity `0` has the weight `0`**: `Φ(Γ) = φ^U(Γ) Π c_𝒢`. -/
theorem clusterWeight_eq_zero_of_mem {Γ : Multiset Q} {q : Q} (hq : q ∈ Γ)
    (h : G.activity q = 0) : G.clusterWeight Γ = 0 :=
  mul_eq_zero_of_right _ (Multiset.prod_eq_zero (h ▸ Multiset.mem_map_of_mem _ hq))

variable [Fintype Q] [DecidableEq Q]

/-- **The norms of the weights of the multisets of `n` polymers in a set `S`** add up to at most
`(1/n!) Σ_Z |ρ^T(Z) Π_i c(Z_i)|`, the sum over the sequences `Z ∈ Q^n` whose multiset of entries
lies in `S` (the norm form of `HardCoreGas.sum_sym_indicator_clusterWeight`). -/
theorem sum_sym_norm_indicator_clusterWeight_le (n : ℕ) (S : Set (Multiset Q)) :
    ∑ Γ : Sym Q n, ‖S.indicator G.clusterWeight Γ‖ ≤ ((n.factorial : ℝ))⁻¹ *
      ∑ Z : Fin n → Q, {Z : Fin n → Q | univ.val.map Z ∈ S}.indicator
        (fun Z ↦ ‖(TreeGraph.ursS G.Incompatible Z : ℂ) * ∏ i, G.activity (Z i)‖) Z := by
  rw [← sum_sym_sum_labellings, Finset.mul_sum]
  refine sum_le_sum fun Γ _ ↦ ?_
  have hnn : 0 ≤ ((n.factorial : ℝ))⁻¹ * ∑ Z ∈ labellings n (Γ : Multiset Q),
      {Z : Fin n → Q | univ.val.map Z ∈ S}.indicator
        (fun Z ↦ ‖(TreeGraph.ursS G.Incompatible Z : ℂ) * ∏ i, G.activity (Z i)‖) Z :=
    mul_nonneg (by positivity)
      (sum_nonneg fun Z _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
  by_cases hΓ : (Γ : Multiset Q) ∈ S
  swap
  · rwa [Set.indicator_of_notMem hΓ, norm_zero]
  rcases eq_or_ne (Γ : Multiset Q) 0 with h0 | h0
  · rwa [Set.indicator_of_mem hΓ, show G.clusterWeight Γ = 0 by rw [h0, clusterWeight_zero],
      norm_zero]
  rw [Set.indicator_of_mem hΓ, G.clusterWeight_eq_sum Sym.card_coe h0, norm_mul, norm_inv,
    Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun Z hZ ↦ ?_))
    (by positivity)
  rw [Set.indicator_of_mem (by rwa [Set.mem_ofPred_eq, mem_labellings.1 hZ])]

end HardCoreGas

end CoreLean.WilsonLoop
