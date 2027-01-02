module

public import CoreLean.WilsonLoop.ForMathlib.Topology.MetricSpace.DistLimit
public import CoreLean.WilsonLoop.Proof.ChainCoefficients

/-!
# Collected coefficients on common covers

In [WL] `eq:beta-definition` a coefficient is chosen once from the moments on a chain of
tori. When the same history prefix occurs at a later order, the first torus of the chain
may change. The coefficient must still satisfy the reference estimate on **every** torus
of the new chain, including any smaller ones.

## Main statements

* `exists_common_cover_shifts` aligns the sides and the numbers of cells at each level.
* `frequently_dist_le_of_common_covers` gives a frequent comparison on the product filter
  from a bound on large common covers. By `Filter.Tendsto.dist_le_of_frequently_prod`,
  `abs_sub_le_of_common_covers` passes this bound to the two real coefficients.
* `tendsto_sub_zero_of_common_covers` gives convergence of the difference at the original
  indices when the comparison error tends to zero.
* `transfer_refBound_of_common_covers` then gives convergence to the chosen coefficient
  and all the reference estimates of the second chain.

## Implementation notes

The inputs are complex moments and the reference estimates on each chain separately.
For the application to a history and its extension in `prop:coefficients`(ii), the finite
moments should agree on common tori at fixed cutoff. This requires compatible choices of
the earlier terms and their subtractions. The comparison is an explicit hypothesis here.
For two different runs a nonzero comparison error only gives a bound on the difference.

The bound on each chain uses one fixed coefficient at every cover. A bound at one
cover alone would allow a choice anywhere in its error interval. In the construction
one must also choose a single sufficiently large `K₉` before varying the chains, even
though the comparison below allows different constants.

## References

* [WL] `def:construction`, `eq:beta-definition`, `eq:beta-split`, `lem:infinite-volume`,
  `prop:coefficients`.
* Core `def:reference-coefficient`, `cor:infinite-volume-coefficient`.
-/

public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {L : ℕ} {PC PC' : ParameterConstants L}

/-- Two chains from [WL] `lem:infinite-volume` have tails with the same side and the same
number of cells per side at every level through the common exponent. Only the blocking
factor is shared. In particular the orders of the settings can differ. -/
theorem exists_common_cover_shifts (S : PC.TubeSetting) (U : PC'.TubeSetting) :
    ∃ a b : ℕ, ∀ n : ℕ, (S.cover (n + a)).cubeSystem.size = (U.cover (n + b)).cubeSystem.size ∧
      ∀ i ≤ S.mT + (n + a) + S.k,
        (S.cover (n + a)).cubeSystem.cellNum i = (U.cover (n + b)).cubeSystem.cellNum i := by
  refine ⟨U.mT + U.k, S.mT + S.k, fun n ↦ ?_⟩
  have h : S.mT + (n + (U.mT + U.k)) + S.k = U.mT + (n + (S.mT + S.k)) + U.k := by
    omega
  exact ⟨congrArg (fun e ↦ 2 * L ^ e) h,
    fun i _ ↦ congrArg (fun e ↦ 2 * L ^ (e - i)) h⟩

/-- A bound on the difference of moments on sufficiently large common covers of the
chains in [WL] `lem:infinite-volume` holds frequently along the product filter. Both
indices tend to infinity along the aligned tails. -/
theorem frequently_dist_le_of_common_covers (S : PC.TubeSetting) (U : PC'.TubeSetting)
    {f g : ℕ → ℂ} {d : ℝ}
    (hc : ∃ r : ℕ, ∀ n ≥ r, ∀ m ≥ r,
      (S.cover n).cubeSystem.size = (U.cover m).cubeSystem.size → ‖f n - g m‖ ≤ d) :
    ∃ᶠ p : ℕ × ℕ in atTop ×ˢ atTop, dist (f p.1) (g p.2) ≤ d := by
  obtain ⟨a, c, hsize⟩ := S.exists_common_cover_shifts U
  obtain ⟨r, hr⟩ := hc
  have ht : Tendsto (fun n : ℕ ↦ (n + a, n + c)) atTop (atTop ×ˢ atTop) :=
    (tendsto_add_atTop_nat a).prodMk (tendsto_add_atTop_nat c)
  refine ht.frequently (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop r] with n hn
  rw [dist_eq_norm]
  exact hr _ (le_add_right hn) _ (le_add_right hn) (hsize n).1

/-- Pass a comparison of finite moments to the coefficients of [WL] `eq:beta-definition`.
The half-side estimates on the two chains are assumed here (expected from
`lem:infinite-volume`(i), (iii)). The comparison with error `d` is an additional input.
A single threshold applies to both cover indices, so the estimate holds in particular
along the aligned tails. -/
theorem abs_sub_le_of_common_covers (S : PC.TubeSetting) (U : PC'.TubeSetting)
    {f g : ℕ → ℂ} {b b' K E K' E' d : ℝ} {j j' : ℕ}
    (hf : ∀ n, ‖(b : ℂ) - f n‖ ≤ (S.cover n).cubeSystem.refBound K E
      ((S.cover n).cubeSystem.size / 2) j)
    (hg : ∀ n, ‖(b' : ℂ) - g n‖ ≤ (U.cover n).cubeSystem.refBound K' E'
      ((U.cover n).cubeSystem.size / 2) j')
    (hc : ∃ r : ℕ, ∀ n ≥ r, ∀ m ≥ r,
      (S.cover n).cubeSystem.size = (U.cover m).cubeSystem.size → ‖f n - g m‖ ≤ d) :
    |b - b'| ≤ d := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← dist_eq_norm]
  exact (S.tendsto_of_norm_sub_le_refBound_cover hf).dist_le_of_frequently_prod
    (U.tendsto_of_norm_sub_le_refBound_cover hg) (S.frequently_dist_le_of_common_covers U hc)

/-- The difference of the moments at the original indices tends to zero. For a history
and its extension in [WL] `prop:coefficients`(ii) with `S = U`, the covers form the same
sequence, so `hc` at `m = n` suffices without either reference estimate. The estimates
allow us to compare two towers whose sides agree only after a shift.

The estimates on each chain and the comparison at common sizes are assumed here
(expected from `lem:infinite-volume`(i), (iii) and the prefix agreement in the proof of
`prop:coefficients`(ii), respectively). -/
theorem tendsto_sub_zero_of_common_covers (S : PC.TubeSetting) (U : PC'.TubeSetting)
    {f g : ℕ → ℂ} {K E K' E' : ℝ} {j j' : ℕ}
    (hf : ∃ b : ℝ, ∀ n, ‖(b : ℂ) - f n‖ ≤ (S.cover n).cubeSystem.refBound K E
      ((S.cover n).cubeSystem.size / 2) j)
    (hg : ∃ z : ℝ, ∀ n, ‖(z : ℂ) - g n‖ ≤ (U.cover n).cubeSystem.refBound K' E'
      ((U.cover n).cubeSystem.size / 2) j')
    (hc : ∀ ε > (0 : ℝ), ∃ r : ℕ, ∀ n ≥ r, ∀ m ≥ r,
      (S.cover n).cubeSystem.size = (U.cover m).cubeSystem.size → ‖f n - g m‖ ≤ ε) :
    Tendsto (fun n ↦ f n - g n) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := hf
  obtain ⟨z, hz⟩ := hg
  have he : b = z := by
    apply sub_eq_zero.mp
    apply abs_nonpos_iff.mp
    exact le_of_forall_gt_imp_ge_of_dense fun ε hε ↦
      S.abs_sub_le_of_common_covers U hb hz (hc ε hε)
  subst z
  simpa only [sub_self] using
    (S.tendsto_of_norm_sub_le_refBound_cover hb).sub (U.tendsto_of_norm_sub_le_refBound_cover hz)

/-- A coefficient chosen on one chain is the limit on the other and satisfies the latter's
reference estimates starting at cover zero ([WL] `eq:beta-definition`,
`lem:infinite-volume`(i), (iii), (iv)). The second chain may use different constants and
a different scale.

The two sets of reference estimates are assumed here (expected from
`lem:infinite-volume`(i), (iii)). Agreement up to arbitrarily small error on large common
covers is also assumed (expected for the same prefix from the proof of
`prop:coefficients`(ii)). -/
theorem transfer_refBound_of_common_covers (S : PC.TubeSetting) (U : PC'.TubeSetting)
    {f g : ℕ → ℂ} {b K E K' E' : ℝ} {j j' : ℕ}
    (hf : ∀ n, ‖(b : ℂ) - f n‖ ≤ (S.cover n).cubeSystem.refBound K E
      ((S.cover n).cubeSystem.size / 2) j)
    (hg : ∃ z : ℝ, ∀ n, ‖(z : ℂ) - g n‖ ≤ (U.cover n).cubeSystem.refBound K' E'
      ((U.cover n).cubeSystem.size / 2) j')
    (hc : ∀ ε > (0 : ℝ), ∃ r : ℕ, ∀ n ≥ r, ∀ m ≥ r,
      (S.cover n).cubeSystem.size = (U.cover m).cubeSystem.size → ‖f n - g m‖ ≤ ε) :
    Tendsto g atTop (𝓝 (b : ℂ)) ∧ ∀ n, ‖(b : ℂ) - g n‖ ≤
      (U.cover n).cubeSystem.refBound K' E' ((U.cover n).cubeSystem.size / 2) j' := by
  have hdiff := S.tendsto_sub_zero_of_common_covers U ⟨b, hf⟩ hg hc
  obtain ⟨z, hz⟩ := hg
  have hlim := U.tendsto_of_norm_sub_le_refBound_cover hz
  -- Identifying the witness preserves even the estimates before the common tail.
  have he : b = z := Complex.ofReal_injective <| sub_eq_zero.mp <|
    tendsto_nhds_unique ((S.tendsto_of_norm_sub_le_refBound_cover hf).sub hlim) hdiff
  rw [he]
  exact ⟨hlim, hz⟩

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
