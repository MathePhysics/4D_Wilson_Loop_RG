module

public import CoreLean.WilsonLoop.Proof.RootPairs
public import CoreLean.WilsonLoop.Proof.SquareGases
public import CoreLean.WilsonLoop.Proof.TorusGasTail

/-!
# Comparison of successive covers from a weighted polymer bound

## Main definition

`TorusGasSequence.WeightedReadings` gathers the rooted readings, weighted polymer bounds
and cost estimates for comparing consecutive covers at a rate `y`.

## Main statement

`TorusGasSequence.controlled_of_weighted_readings` proves the weighted cluster bound on
each cover, the comparison with the next cover and the rooted estimate to the limit on
one common cluster type. A cluster absent on a cover can have weight zero there.

## Implementation notes

At each root, the same majorant `w` bounds individual activities and the norms of pairs.
Keeping the charge `d` gives the two tail estimates. Dropping it by monotonicity gives
the unweighted part of the pair bound needed for the comparison. A polymer may have
different partners in different clusters.

## References

[WL] `lem:root-bound`, `eq:kp-condition`, `lem:locality`, `prop:torus-consistency`(i)–(iii),
`eq:root-bound-pair`, `eq:torus-comparison`, `eq:torus-limit`.
-/

public section

namespace CoreLean.WilsonLoop.TorusGasSequence

variable {K ι : Type*}

/-- **Weighted readings at rate `y`** for [WL] `prop:torus-consistency`(i)–(ii).
At each cover and root the same majorant controls the ordinary reading in `G` and
the paired reading in `G` and `G'`. The rate enters only the two lower bounds
`rate_le_pairExponent` and `rate_le_cost`.

For the reference gases the following inputs are assumed here.
* The rooted readings, weight identities and injections, including the partner maps in
  `pair`, are expected from `lem:locality`(i). The ordinary reading need only be injective
  on the nonzero support at the root.
* The common majorant in `norm_activity_le` and `(pair m b).pair_le` is expected from the
  product estimates in `prop:torus-consistency`(iii). Its weighted KP condition and rooted
  polymer sum are expected from `eq:kp-condition` and the first bound of `eq:root-bound`
  for the pairs.
* The nonnegative costs and `cost_le` are expected from `def:amplitude` and `lem:root-bound`.
  Outside `A m b`, `rate_le_cost` requires a large cost at the root whenever either weight
  is nonzero. To deduce this from `eq:network-diameter` and `lem:torus-condition`, take
  `A m b` to contain every cluster at `b` that embeds in `T_m` and has nonzero weight on
  either cover.
* The bound `rate_le_pairExponent` compares the rate of `eq:torus-comparison` with the
  exponent used in `eq:root-bound-pair`, both expressed using `eq:torus-margin`. -/
structure WeightedReadings (S : TorusGasSequence K ι) {Q Q' : ℕ → ι → Type*}
    (G : ∀ m b, HardCoreGas (Q m b)) (G' : ∀ m b, HardCoreGas (Q' m b))
    (rooted : ∀ m b, Set (Q m b)) (D : K → ℝ) (C : ℝ) (y : ℕ → ℝ) where
  /-- The comparison set on cover `m`, restricted to clusters at `b` in `pair`. -/
  A : ℕ → ι → Set K
  /-- The exponent of the pair norm on cover `m`. -/
  s : ℕ → ℝ
  /-- The rooted reading of a cluster in the first gas. -/
  read : ∀ m b, K → Multiset (Q m b)
  /-- The common majorant of the activities and the activity pairs. -/
  w : ∀ m b, Q m b → ℝ
  /-- The additive charge of a polymer. -/
  d : ∀ m b, Q m b → ℝ
  /-- The weight in the Kotecký–Preiss condition. -/
  a : ∀ m b, Q m b → ℝ
  /-- Cluster costs are nonnegative. -/
  cost_nonneg : 0 ≤ D
  /-- The pair exponent dominates the comparison rate. -/
  rate_le_pairExponent : ∀ m, y m ≤ s m
  /-- Outside the comparison, a rooted cluster present on either cover costs at least `y m`. -/
  rate_le_cost : ∀ m b Γ, Γ ∉ A m b → b ∈ S.positions Γ →
    S.torusWeight m Γ ≠ 0 ∨ S.torusWeight (m + 1) Γ ≠ 0 → y m ≤ D Γ
  /-- The majorant bounds each activity in the first gas. -/
  norm_activity_le : ∀ m b q, ‖(G m b).activity q‖ ≤ w m b q
  /-- Polymer charges are nonnegative. -/
  charge_nonneg : ∀ m b q, 0 ≤ d m b q
  /-- The majorant weighted by the exponential of the charge satisfies KP. -/
  kp : ∀ m b, (G m b).KP (fun q ↦ w m b q * Real.exp (d m b q)) (a m b)
  /-- The weighted sum over rooted polymers converges and is at most `C`. -/
  exists_hasSum_le : ∀ m b, ∃ z ≤ C, HasSum (fun q : rooted m b ↦
    w m b q * Real.exp (a m b q + d m b q)) z
  /-- The ordinary reading recovers each nonzero weight at the root. -/
  weight_eq : ∀ m b Γ, b ∈ S.positions Γ → S.torusWeight m Γ ≠ 0 →
    S.torusWeight m Γ = (G m b).clusterWeight (read m b Γ)
  /-- Each such reading contains a polymer at the root. -/
  exists_mem_rooted : ∀ m b Γ, b ∈ S.positions Γ → S.torusWeight m Γ ≠ 0 →
    ∃ q ∈ read m b Γ, q ∈ rooted m b
  /-- Distinct clusters of nonzero weight at the root have distinct readings. -/
  injOn : ∀ m b, Set.InjOn (read m b) {Γ | b ∈ S.positions Γ ∧ S.torusWeight m Γ ≠ 0}
  /-- The sum of the charges in the reading dominates the cluster cost. -/
  cost_le : ∀ m b Γ, b ∈ S.positions Γ → S.torusWeight m Γ ≠ 0 →
    D Γ ≤ ((read m b Γ).map (d m b)).sum
  /-- Compared clusters at the root have paired readings with the same majorant `w`. -/
  pair : ∀ m b, S.RootPairReading m {Γ | Γ ∈ A m b ∧ b ∈ S.positions Γ}
    (G m b) (G' m b) (rooted m b) (s m) (w m b)

variable {S : TorusGasSequence K ι} {Q Q' : ℕ → ι → Type*}
  {G : ∀ m b, HardCoreGas (Q m b)} {G' : ∀ m b, HardCoreGas (Q' m b)}
  {rooted : ∀ m b, Set (Q m b)} {D : K → ℝ} {C : ℝ}

/-- The same readings and bounds serve at any smaller rate in [WL] `eq:torus-comparison`. -/
def WeightedReadings.ofRateLE {y : ℕ → ℝ} (h : S.WeightedReadings G G' rooted D C y) {y' : ℕ → ℝ}
    (hy : ∀ m, y' m ≤ y m) : S.WeightedReadings G G' rooted D C y' :=
  { h with
    rate_le_pairExponent := fun m ↦ (hy m).trans (h.rate_le_pairExponent m)
    rate_le_cost := fun m b Γ hA hb hΓ ↦ (hy m).trans (h.rate_le_cost m b Γ hA hb hΓ) }

/-- **Control and the rooted distance to the limit** ([WL] `prop:torus-consistency`(i)–(ii)).
In `eq:torus-comparison`, `C exp (-x L^m)` bounds each of the three contributions from
the pairs on `h.A m b` and the two tails. Telescoping on the fixed index set gives twice this
total for `eq:torus-limit`. Independence across sequences requires a common-cover comparison.
The scale bounds `hx` and `hL` are assumed here, as expected from `eq:torus-margin-bound`
and `eq:blocking-factor-condition`. -/
theorem controlled_of_weighted_readings {x L : ℝ}
    (h : S.WeightedReadings G G' rooted D C fun m ↦ x * L ^ m) (hx : 1 ≤ x) (hL : 2 ≤ L) :
    S.Controlled (fun m ↦ 3 * C * Real.exp (-(x * L ^ m))) D C ∧
      ∀ m b, ∑' Γ, (ClusterGas.mk S.positions (S.torusWeight m - S.limitWeight)).rootNorm b Γ ≤
        2 * (3 * C) * Real.exp (-(x * L ^ m)) := by
  -- Keep the charge for the ordinary root bound on every cover.
  have weighted (m : ℕ) (b : ι) :
      Summable (fun q : rooted m b ↦ h.w m b q * Real.exp (h.a m b q + h.d m b q)) ∧
        ∑' q : rooted m b, h.w m b q * Real.exp (h.a m b q + h.d m b q) ≤ C := by
    obtain ⟨z, hz, hsum⟩ := h.exists_hasSum_le m b
    exact ⟨hsum.summable, hsum.tsum_eq.le.trans hz⟩
  have hg := S.rootBounded_of_KP_root G rooted h.read h.norm_activity_le h.kp
    (fun m b ↦ (weighted m b).1) (fun m b ↦ (weighted m b).2)
    h.weight_eq h.exists_mem_rooted h.injOn h.cost_le
  -- At any root the weighted sum forces C ≥ 0. Without roots only summability remains.
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨b⟩⟩
  · refine ⟨⟨?_, hg⟩, fun _ b ↦ hι.elim b⟩
    exact ⟨(Real.summable_exp_neg_mul_pow hx hL).mul_left _, fun _ b ↦ hι.elim b,
      fun _ b ↦ hι.elim b⟩
  have hw₀ (m : ℕ) (b : ι) (q : Q m b) : 0 ≤ h.w m b q :=
    (norm_nonneg _).trans (h.norm_activity_le m b q)
  have hC : 0 ≤ C := (tsum_nonneg fun q : rooted 0 b ↦
    mul_nonneg (hw₀ 0 b q) (Real.exp_pos (h.a 0 b q + h.d 0 b q)).le).trans (weighted 0 b).2
  -- For the pairs, removing the charge preserves both polymer bounds.
  have hKP (m : ℕ) (b : ι) : (G m b).KP (h.w m b) (h.a m b) :=
    (h.kp m b).mono (hw₀ m b) fun q ↦
      le_mul_of_one_le_right (hw₀ m b q) (Real.one_le_exp (h.charge_nonneg m b q))
  have unweighted (m : ℕ) (b : ι) :
      Summable (fun q : rooted m b ↦ h.w m b q * Real.exp (h.a m b q)) ∧
        ∑' q : rooted m b, h.w m b q * Real.exp (h.a m b q) ≤ C := by
    have hle (q : rooted m b) :
        h.w m b q * Real.exp (h.a m b q) ≤ h.w m b q * Real.exp (h.a m b q + h.d m b q) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (le_add_of_nonneg_right (h.charge_nonneg m b q))) (hw₀ m b q)
    obtain ⟨hsum, hbound⟩ := weighted m b
    have hs' := hsum.of_nonneg_of_le
      (fun q : rooted m b ↦ mul_nonneg (hw₀ m b q) (Real.exp_pos (h.a m b q)).le) hle
    exact ⟨hs', (hs'.tsum_le_tsum hle hsum).trans hbound⟩
  have hctrl := S.controlled_of_root_pair_readings G G' rooted h.A h.s h.cost_nonneg hC hg
    hx hL h.rate_le_pairExponent h.rate_le_cost hw₀ hKP
    (fun m b ↦ (unweighted m b).1) (fun m b ↦ (unweighted m b).2) h.pair
  exact ⟨hctrl, hctrl.consistent.tsum_rootNorm_sub_le_of_cover_bound (by positivity) hx hL⟩

end CoreLean.WilsonLoop.TorusGasSequence
