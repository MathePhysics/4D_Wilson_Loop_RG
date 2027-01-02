module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.PairNorm
import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpScaleSum
public import CoreLean.WilsonLoop.Proof.CoverAllocation

/-!
# Convergence of the allocation on a fixed square along torus covers

In [WL] the paragraph before `eq:recover-step` compares two squares on a common cover.
Fix one of the squares and let the cover grow. At each traversal, compare the weights of
clusters on successive covers in the norm of `eq:pair-norm`. Unpaired clusters on either
cover are estimated separately by their costs, as in `prop:torus-consistency`(i).

## Main definitions and statements

* `ClusterGas.CoverPairs` records the correspondence at one root and the sum bound for
  paired weights. The cluster types and the position types may differ between covers.
* `ClusterGas.CoverPairs.nonempty_rootMatch` converts the pair estimate into an error bound
  for a match at any common lower bound for the cost threshold and the comparison exponent.
* `ClusterGas.exists_tendsto_sum_density_sub_of_coverPairs` gives the inner limit for the
  sum of the allocated densities minus a fixed constant.

## Implementation notes

The two bounds used in the comparison have different scales. For instance, in the proof of
`prop:torus-consistency`, the cost threshold is `ν ι / (512 M)` and the exponent in the pair
norm is `ι / (16 M)`. It suffices that both dominate `x L^n` eventually at a given traversal.
No uniformity in the side of the square is needed. Long arcs may persist, so the comparison
may need the whole-loop case of `def:dressed-loop`(vi).

For `LoopFunctional.isFlatOnGrid_of_gases`, apply the limit theorem to the ordinary clusters
and, at an operation step, to the clusters containing an operation group. Add the limits
and use `eq:allocation` to identify the square remainder. The identification for the actual
word and the estimates on the gases remain to be proved in that application.

## References

[WL] `lem:locality`, `eq:torus-comparison`, `eq:root-bound-pair`, `thm:flat-part`,
`eq:density-comparison`, `prop:r-flat-part`, `eq:operation-root`, `eq:recover-step`.
-/

public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop.ClusterGas

/-- **Weights compared at a traversal on two covers** ([WL] `def:dressed-loop`(vi),
`eq:torus-comparison`). The correspondence, preservation of the allocation denominator
and cost threshold `R` on both complements are assumed here (expected from `lem:locality`
and `prop:torus-consistency`). The bound `B` on the sum of pair norms at exponent `s` is
also assumed here (expected from `eq:root-bound-pair` or the pair estimate in the proof
of `prop:r-flat-part`, dropping the nonnegative charge). -/
structure CoverPairs {K K' ι ι' : Type*} (g : ClusterGas K ι ℂ) (g' : ClusterGas K' ι' ℂ)
    (b : ι) (b' : ι') (D : K → ℝ) (D' : K' → ℝ) (R s B : ℝ) where
  /-- Clusters compared on the first cover. -/
  left : Set K
  /-- Clusters compared on the second cover. -/
  right : Set K'
  /-- Each compared cluster has a unique partner in either direction. -/
  equiv : left ≃ right
  /-- The clusters on the first side contain the traversal `b`. -/
  mem_left : ∀ x ∈ left, b ∈ g.positions x
  /-- Their partners contain the corresponding traversal `b'`. -/
  mem_right : ∀ y ∈ right, b' ∈ g'.positions y
  /-- Partners divide their weights among the same number of positions in `eq:allocation`. -/
  card_eq : ∀ x : left, (g.positions x).card = (g'.positions (equiv x)).card
  /-- Unpaired clusters of nonzero weight at `b` cost at least `R`. -/
  cost_left : ∀ x ∉ left, b ∈ g.positions x → g.weight x ≠ 0 → R ≤ D x
  /-- Unpaired clusters of nonzero weight at `b'` also cost at least `R`. -/
  cost_right : ∀ y ∉ right, b' ∈ g'.positions y → g'.weight y ≠ 0 → R ≤ D' y
  /-- The sum of `eq:pair-norm` over the correspondence converges and is at most `B`. -/
  pairs : ∃ z ≤ B, HasSum (fun x : left ↦
    pairNorm ℂ (.mk (Real.exp s) (Real.exp_pos _).le)
      (g.weight x, g'.weight (equiv x))) z

namespace CoverPairs

variable {K K' ι ι' : Type*} {g : ClusterGas K ι ℂ} {g' : ClusterGas K' ι' ℂ}
  {b : ι} {b' : ι'} {D : K → ℝ} {D' : K' → ℝ} {R s B r : ℝ}

/-- The paired part of [WL] `eq:torus-comparison`. The differences of weights are absolutely
summable over the correspondence, with bound `exp (-r) * B` for every `r ≤ s`, irrespective
of the costs on the two complements. -/
theorem exists_hasSum_norm_sub (h : g.CoverPairs g' b b' D D' R s B) (hs : r ≤ s) :
    ∃ z ≤ Real.exp (-r) * B, HasSum (fun x : h.left ↦
      ‖g.weight x - g'.weight (h.equiv x)‖) z := by
  obtain ⟨z, hz, hsum⟩ := h.pairs
  let N := pairNorm ℂ (E := ℂ) (.mk (Real.exp s) (Real.exp_pos s).le)
  have hle (x : h.left) : ‖g.weight x - g'.weight (h.equiv x)‖ ≤
      Real.exp (-r) * N (g.weight x, g'.weight (h.equiv x)) := by
    calc
      _ ≤ Real.exp (-s) * N (g.weight x, g'.weight (h.equiv x)) := by
        rw [Real.exp_neg, le_inv_mul_iff₀ (Real.exp_pos s)]
        exact mul_norm_sub_le_pairNorm ℂ (.mk (Real.exp s) (Real.exp_pos s).le) _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hs))
        (apply_nonneg _ _)
  -- Domination gives summability even when no separate root bound is available.
  have hmajor := hsum.mul_left (Real.exp (-r))
  have hdiff := hmajor.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  exact ⟨_, (hasSum_le hle hdiff.hasSum hmajor).trans
    (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le), hdiff.hasSum⟩

/-- **Root match from the pair estimate** ([WL] `eq:torus-comparison`, `eq:density-comparison`).
Use a common rate `r` for the error on partners and the threshold for both tails. -/
theorem nonempty_rootMatch (h : g.CoverPairs g' b b' D D' R s B) (hr : r ≤ R) (hs : r ≤ s) :
    Nonempty (g.RootMatch g' b b' D D' r (Real.exp (-r) * B)) := by
  exact ⟨{
    left := h.left
    right := h.right
    equiv := h.equiv
    mem_left := h.mem_left
    mem_right := h.mem_right
    card_eq := h.card_eq
    cost_left x hx hb hw := hr.trans (h.cost_left x hx hb hw)
    cost_right y hy hb hw := hr.trans (h.cost_right y hy hb hw)
    error := h.exists_hasSum_norm_sub hs
  }⟩

end CoverPairs

/-- **The allocated logarithm on a fixed square converges along the covers** ([WL]
`eq:allocation` and the paragraph before `eq:recover-step`). The finite traversal set `I`
and the subtracted term `z` (the line and corner contributions) are fixed. The nonnegative
costs and common root bound on the tail are assumed here (expected from `eq:root-bound`
or `eq:operation-root`), as are comparisons at each root with both rates eventually at least
`x i * L ^ n` (expected from `prop:torus-consistency` and `eq:torus-margin`). -/
theorem exists_tendsto_sum_density_sub_of_coverPairs
    {K ι : ℕ → Type*} {I : Type*} [Fintype I]
    (g : ∀ n, ClusterGas (K n) (ι n) ℂ) (b : ∀ n, I → ι n)
    {D : ∀ n, K n → ℝ} {C : ℝ} {x B : I → ℝ} {L : ℝ}
    (hx : ∀ i, 1 ≤ x i) (hL : 2 ≤ L)
    (hD : ∀ᶠ n in atTop, 0 ≤ D n)
    (hg : ∀ᶠ n in atTop, (g n).RootBounded (D n) C)
    (hp : ∀ i, ∀ᶠ n in atTop, ∃ R s, x i * L ^ n ≤ R ∧ x i * L ^ n ≤ s ∧
      Nonempty ((g n).CoverPairs (g (n + 1)) (b n i) (b (n + 1) i)
        (D n) (D (n + 1)) R s (B i))) (z : ℂ) :
    ∃ w, Tendsto (fun n ↦ (∑ i, (g n).density (b n i)) - z) atTop (𝓝 w) := by
  refine exists_tendsto_sum_density_sub_of_rootMatch g b (C := fun _ ↦ C)
    (fun i n ↦ x i * L ^ n) (fun i n ↦ Real.exp (-(x i * L ^ n)) * B i) hD hg ?_ ?_ z
  · intro i
    filter_upwards [hp i] with n hn
    obtain ⟨R, s, hr, hs, ⟨h⟩⟩ := hn
    exact h.nonempty_rootMatch hr hs
  · intro i
    -- The paired error has coefficient `B i`, and each of the two tails has coefficient `C`.
    have h := Real.summable_exp_neg_mul_pow (hx i) hL
    exact (h.mul_right (B i)).add (h.mul_right (C + C))

end CoreLean.WilsonLoop.ClusterGas
