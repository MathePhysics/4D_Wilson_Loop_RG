module

public import CoreLean.WilsonLoop.Proof.RetainedEndpoints
public import CoreLean.WilsonLoop.Proof.ComparisonTubeLog
import CoreLean.WilsonLoop.Proof.CollectionDepthLog

/-!
# Retained endpoints at the comparison scales

## Main statements

* `ComparisonScales.exists_retained_endpoint_comparison_eventually` constructs the endpoint
  comparison for large cutoffs under a logarithmic bound on the lag of surviving orders.
* `ParameterConstants.exists_retained_endpoint_comparison_of_collection` uses the numerical
  range of the collection depths to obtain this lag bound uniformly over tubes.
* `ParameterConstants.exists_retained_endpoint_comparison_of_depth` obtains the same comparison
  from the depths of the surviving orders and a power bound at their reference couplings.

## Implementation notes

The length `H = S.intervalLength K` and rate `w = S.comparisonRate K` enter the tail estimate
only after the choice of the exponential weight in `exists_retained_endpoint_comparison`.
The lower endpoint is `min j b₀ - H`, so the last family starts at `b₀ - H` for every `j ≥ b₀`.

## References

Supplement `def:close-densities`, `eq:comparison-scales`, `lem:young-constants`.
Core `lem:collection-depth`.
-/

public section

open Filter Finset

namespace CoreLean.WilsonLoop

namespace ComparisonScales

variable (S : ComparisonScales)

/-- With the inputs of `RetainedEndpointInputs` and an assumed lag bound `B (1 + log K)`,
the comparison holds at the rate of Supplement `eq:comparison-scales`. For fixed `D` and `B`,
the tail after `S.intervalLength K` orders is at most this rate for large `K`, as needed in
`lem:young-constants`. -/
theorem exists_retained_endpoint_comparison_eventually {m : ℕ} {ρ c : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hc : 0 ≤ c)
    (hs : c * (2 * (m + 1 : ℝ) + 4 * (1 - ρ)⁻¹) ≤ 1 / 2) :
    ∃ η : ℝ, 0 < η ∧ ∀ D B : ℝ, 0 ≤ D → 1 ≤ B → ∀ᶠ K : ℕ in atTop, ∀ {J b₀ : ℕ},
    S.intervalLength K ≤ J → J ≤ b₀ →
    ∀ {θ : ℕ → ℕ → ℝ} {I : ℕ → Finset ℕ} {z f E O : ℕ → ℕ → ℝ} {p : ℕ → ℝ},
    RetainedEndpointInputs m ρ c (S.intervalLength K) J b₀ K D θ I z f E O p →
    (∀ n < K, ∀ k ∈ I n, k ≤ n ∧ ((n + 1 - k : ℕ) : ℝ) ≤ B * (1 + Real.log K)) →
    ∃ Y : EndpointComparison J K (S.comparisonRate K),
      Y.a = (fun j ↦ min j b₀ - S.intervalLength K) ∧
      Y.F = (fun j n ↦ E j n + O j n) ∧
      ∀ j ∈ Icc J K, p j ≤ Y.v j j ∧ (b₀ ≤ j → max (f j j) (z j j) ≤ Y.v j j) := by
  obtain ⟨η, hη, hcomp⟩ := exists_retained_endpoint_comparison hρ hρ' hc hs
  refine ⟨η, hη, fun D B hD hB ↦ ?_⟩
  filter_upwards [S.eventually_mul_rpow_le_comparisonRate D hη (one_pos.trans_le hB),
    eventually_ge_atTop 1] with K htail hK J b₀ hHJ hJb
  have hK' : (1 : ℝ) ≤ K := Nat.one_le_cast.mpr hK
  have hw : 0 < S.comparisonRate K :=
    mul_pos (S.logFactor_pos K) (Real.rpow_pos_of_pos (one_pos.trans_le hK') _)
  have hd := one_le_mul_of_one_le_of_one_le hB (le_add_of_nonneg_right (Real.log_nonneg hK'))
  intro θ I z f E O p
  exact hcomp (K := K) hHJ hJb hw hD hd htail

end ComparisonScales

/-- Endpoint comparison in Supplement `lem:young-constants` with the inputs of
`RetainedEndpointInputs`. For orders `k ∈ I n` still present before collection at `n + 1`,
including those collected then, we assume the logarithmic bound on `n - k` expected from
Core `lem:collection-depth`. The cutoff threshold is uniform over tubes with `R.tube.t ≤ K`. -/
theorem ParameterConstants.exists_retained_endpoint_comparison_of_collection {L : ℕ}
    (P : ParameterConstants L) (S : ComparisonScales) {m : ℕ} {ρ c : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hc : 0 ≤ c)
    (hs : c * (2 * (m + 1 : ℝ) + 4 * (1 - ρ)⁻¹) ≤ 1 / 2) {CD : ℝ} (hCD : 0 < CD) :
    ∃ η : ℝ, 0 < η ∧ ∀ D : ℝ, 0 ≤ D → ∀ᶠ K : ℕ in atTop, ∀ R : P.TubeSetting, R.K = K →
    R.tube.t ≤ K → ∀ {J b₀ : ℕ}, S.intervalLength K ≤ J → J ≤ b₀ →
    ∀ {θ : ℕ → ℕ → ℝ} {I : ℕ → Finset ℕ} {z f E O : ℕ → ℕ → ℝ} {p : ℕ → ℝ},
    RetainedEndpointInputs m ρ c (S.intervalLength K) J b₀ K D θ I z f E O p →
    (∀ n < K, ∀ k ∈ I n, k ≤ n ∧
      ((n - k : ℕ) : ℝ) ≤ Real.log (2 * CD ^ 2 * R.ref n ^ (-2 : ℤ)) / Real.log L) →
    ∃ Y : EndpointComparison J K (S.comparisonRate K),
      Y.a = (fun j ↦ min j b₀ - S.intervalLength K) ∧
      Y.F = (fun j n ↦ E j n + O j n) ∧
      ∀ j ∈ Icc J K, p j ≤ Y.v j j ∧ (b₀ ≤ j → max (f j j) (z j j) ≤ Y.v j j) := by
  obtain ⟨B, hB, hlag⟩ := P.exists_collection_lag_le_log hCD
  obtain ⟨η, hη, hcomp⟩ := S.exists_retained_endpoint_comparison_eventually hρ hρ' hc hs
  refine ⟨η, hη, fun D hD ↦ ?_⟩
  filter_upwards [hcomp D B hD hB] with K hK R hRK ht J b₀ hHJ hJb θ I z f E O p hin hI
  subst K
  refine hK hHJ hJb hin fun n hn k hk ↦ ?_
  obtain ⟨hkn, hdepth⟩ := hI n hn k hk
  exact ⟨hkn, hlag R ht n k hkn hdepth⟩

/-- Endpoint comparison in Supplement `lem:young-constants` on the intervals of
`def:close-densities` with the inputs of `RetainedEndpointInputs`. We assume each surviving
order `k ∈ I n` satisfies `k ≤ n` and `n - k < Dk k`, including orders collected at `n + 1`.
We also assume the power bound `L^{D_k} ≤ K_D / ĝ_k` expected from Core `lem:collection-depth`
at the tube's reference couplings, with `K_D` fixed before `K`. -/
theorem ParameterConstants.exists_retained_endpoint_comparison_of_depth {L : ℕ}
    (P : ParameterConstants L) (S : ComparisonScales) {m : ℕ} {ρ c : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hc : 0 ≤ c)
    (hs : c * (2 * (m + 1 : ℝ) + 4 * (1 - ρ)⁻¹) ≤ 1 / 2) (KD : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ D : ℝ, 0 ≤ D → ∀ᶠ K : ℕ in atTop, ∀ R : P.TubeSetting, R.K = K →
    R.tube.t ≤ K → ∀ {J b₀ : ℕ}, S.intervalLength K ≤ J → J ≤ b₀ →
    ∀ {θ : ℕ → ℕ → ℝ} {I : ℕ → Finset ℕ} {z f E O : ℕ → ℕ → ℝ} {p : ℕ → ℝ},
    RetainedEndpointInputs m ρ c (S.intervalLength K) J b₀ K D θ I z f E O p →
    ∀ Dk : ℕ → ℕ, (∀ n < K, ∀ k ∈ I n, k ≤ n ∧ n - k < Dk k ∧ (L : ℝ) ^ Dk k ≤ KD / R.ref k) →
    ∃ Y : EndpointComparison J K (S.comparisonRate K),
      Y.a = (fun j ↦ min j b₀ - S.intervalLength K) ∧
      Y.F = (fun j n ↦ E j n + O j n) ∧
      ∀ j ∈ Icc J K, p j ≤ Y.v j j ∧ (b₀ ≤ j → max (f j j) (z j j) ≤ Y.v j j) := by
  obtain ⟨B, hB, hlag⟩ := P.exists_collection_lag_le_log_of_pow_le KD
  obtain ⟨η, hη, hcomp⟩ := S.exists_retained_endpoint_comparison_eventually hρ hρ' hc hs
  refine ⟨η, hη, fun D hD ↦ ?_⟩
  filter_upwards [hcomp D B hD hB] with K hK R hRK ht J b₀ hHJ hJb θ I z f E O p hin Dk hI
  subst K
  refine hK hHJ hJb hin fun n hn k hk ↦ ?_
  obtain ⟨hkn, hlt, hpow⟩ := hI n hn k hk
  exact ⟨hkn, hlag R ht n k (Dk k) hlt hpow⟩

end CoreLean.WilsonLoop
