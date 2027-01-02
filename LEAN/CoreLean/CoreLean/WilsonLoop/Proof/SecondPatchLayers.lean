module

public import CoreLean.WilsonLoop.Proof.SecondPatchSum
import CoreLean.WilsonLoop.Proof.BirthDecay

/-!
# Base points and far layers of the second family

## Main statements

`ComparisonScales.eventually_sum_patch_second_le_of_layer_of_card_le` and its case `A = 1`,
`ComparisonScales.eventually_sum_patch_second_le_of_layer`, bound the second-family sum in
Supplement `lem:young-constants` by `B A (1 + V) w` for at most `A L^{4(n - j)}` base points of
order `j`, allowing the bounds to depend on the layer.
The base points at order `j` may lie on a finer grid than the domains. In that case `loc j`
takes a point to the cube containing its centre, as in `norm_sum_domains_le`.

## Implementation notes

Reserve the exterior exponential with exponent `3 A / 4` for the patch sum. Put the rest into
the reading. This gives a common bound at each order, even for signed readings. For the near
layers we add the error from failure of the fixed chart. For the far layers the remaining
exponential is at most `exp (-A H / 16)`, enough to sum the individual bounds over all orders.

## References

Supplement `lem:young-constants`, `eq:fixed-second-disc` and `eq:comparison-scales`.
Core `prop:finer-second-order`, `lem:finer-sum` and `eq:domain-sum`.
-/

public section

namespace CoreLean.WilsonLoop.ComparisonScales

open Finset Filter

universe u

/-- In Supplement `lem:young-constants`, after setting aside the weight with `θ = 1/4`,
the individual bound suffices at distance `d ≥ H/2` from the last layer. -/
private theorem exp_mul_le_of_layer {A θ E F C : ℝ} {d H : ℕ} (hA : 0 ≤ A)
    (hθ : θ ≤ 1 / 8) (hE : 0 ≤ E) (hF : 0 ≤ F) (hC : 0 ≤ C)
    (hnear : 2 * d < H → E ≤ C * F) (hfar : H ≤ 2 * d → E ≤ C) :
    Real.exp ((θ - 1 / 4) * A * d) * E ≤ C * (F + Real.exp (-A / 16) ^ H) := by
  rcases lt_or_ge (2 * d) H with hd | hd
  · have hr : Real.exp ((θ - 1 / 4) * A * d) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hθ]) hA) d.cast_nonneg
    exact (mul_le_of_le_one_left hE hr).trans
      ((hnear hd).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hC))
  · have hr : Real.exp ((θ - 1 / 4) * A * d) ≤ Real.exp (-A / 16) ^ H := by
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have hd' : (H : ℝ) ≤ 2 * d := by exact_mod_cast hd
      linarith only [mul_le_mul_of_nonneg_right hθ (mul_nonneg hA d.cast_nonneg),
        mul_le_mul_of_nonneg_left hd' hA]
    rw [mul_comm]
    exact mul_le_mul (hfar hd) (hr.trans (le_add_of_nonneg_left hF)) (Real.exp_pos _).le hC

/-- Summing the two errors of Supplement `lem:young-constants` over at most `K + 1` orders
costs at most `2 w` for the failed charts and `w` for the far layers. -/
private theorem eventually_sum_patch_errors_le (S : ComparisonScales) (hΛ : 0 ≤ S.logPower)
    {p' q : ℝ} (hp' : S.aStar ≤ p') (hq : 0 ≤ q) (hq' : q < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ n ≤ K,
      ((n : ℝ) + 1) * ((K : ℝ) ^ (-p') + q ^ S.intervalLength K) ≤
        3 * S.comparisonRate K := by
  filter_upwards [S.eventually_mul_rpow_mul_pow_le_comparisonRate hq hq' 2 1,
    eventually_ge_atTop 1] with K hfar hK n hn
  have hK₁ : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hcount : (n : ℝ) + 1 ≤ 2 * K := by
    linarith only [hK₁, (Nat.cast_le.mpr hn : (n : ℝ) ≤ K)]
  have hnear : 2 * (K : ℝ) * (K : ℝ) ^ (-p') ≤ 2 * S.comparisonRate K := by
    rw [mul_assoc, mul_comm (K : ℝ), ← Real.rpow_add_one (one_pos.trans_le hK₁).ne']
    have hexp : -p' + 1 ≤ 1 - S.aStar := by linarith only [hp']
    exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow_of_exponent_le hK₁ hexp).trans
      (S.rpow_le_comparisonRate hΛ K)) zero_le_two
  specialize hfar (S.intervalLength K) le_rfl
  rw [Real.rpow_one] at hfar
  refine (mul_le_mul_of_nonneg_right hcount (by positivity)).trans ?_
  rw [mul_add]
  linarith only [hnear, hfar]

/-- The second family at the boundary in Supplement `lem:young-constants`. For `2 (n - i) < H`
we allow an error `K^{-p'}` in addition to the three order bounds of
`eventually_sum_patch_orders_le`. For `2 (n - i) ≥ H` we only need the individual bound.
There are at most `A L^{4(n - j)}` base points of order `j`, and the bound is proportional to `A`.
The constant and threshold precede `A`, the couplings, layers, base points and readings.

Both bounds on `E` and the count of base points are assumed here (expected from
`lem:young-constants`). The alternative of two zeros or leaving the patch is also assumed
here (expected from Core `prop:finer-second-order` and Supplement `eq:fixed-second-disc`). -/
theorem eventually_sum_patch_second_le_of_layer_of_card_le (S : ComparisonScales)
    {L κ c c₀ c₁ C₀ : ℝ} (hL : 1 < L) (hκ : kappaC ≤ κ / 2) (hc : 0 < c) (hc₁ : 0 < c₁)
    (hC₀ : 0 ≤ C₀) (hΛ : 0 ≤ S.logPower) (D p : ℝ) {p' : ℝ} (hp' : S.aStar ≤ p') :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop,
      ∀ {G : ℕ → ℝ} {gbar : ℝ}, IsCouplingSlope G K c gbar →
      ∀ n J b m : ℕ, n ≤ K → 2 * J ≤ K → b + S.intervalLength K ≤ K →
      (m : ℝ) ≤ D * (1 + Real.log (K + 2)) ^ p →
      ∀ {θ V A : ℝ} {E : ℕ → ℕ → ℝ}, θ ≤ 1 / 8 → 0 ≤ V → 0 ≤ A →
      (∀ i ≤ n, ∀ j ≤ i, 0 ≤ E i j) →
      (∀ i ≤ n, ∀ j ≤ i, 2 * (n - i) < S.intervalLength K →
        E i j ≤ C₀ * ((if j < J then G j ^ (2 * S.aStar) else 0) +
          (if j ∈ Ico (b - m) b then G j ^ (2 * S.aStar) else 0) +
          (if J ≤ j then G j ^ S.aStar * (V * S.comparisonRate K) else 0) + (K : ℝ) ^ (-p'))) →
      (∀ i ≤ n, ∀ j ≤ i, S.intervalLength K ≤ 2 * (n - i) →
        E i j ≤ C₀ * G j ^ (2 * S.aStar)) →
      ∀ {N : ℕ} [NeZero N] (g : ℕ → CubeGrid N) {ι : ℕ → Type u}
        (s : ℕ → ∀ j, Finset (ι j)) (loc : ∀ j, ι j → (g j).Idx)
        (y : ℕ → ∀ j, ι j → Finset (g j).Idx → ℝ),
      (∀ i ≤ n, ∀ j ≤ i, (#(s i j) : ℝ) ≤ A * L ^ (4 * (n - j))) →
      (∀ i ≤ n, ∀ j ≤ i, ∀ q ∈ s i j, ∀ X ∈ Cubes.domains (g j).num, loc j q ∈ X →
        y i j q X ≤ E i j * (c₀ * (1 + (g j).linSize X) * (L⁻¹ ^ (i - j)) ^ 2) ^ 2 *
            Real.exp (-(κ * (g j).linSize X)) ∨
          c₁ ≤ (1 + (g j).linSize X) * L⁻¹ ^ (i - j) ∧
            y i j q X ≤ E i j * Real.exp (-(κ * (g j).linSize X))) →
      ∑ i ∈ range (n + 1), Real.exp (-(1 - θ) * (6 * (1 + Real.log L)) * (n - i : ℕ)) *
          ∑ j ∈ range (i + 1), ∑ q ∈ s i j, ∑ X ∈ Cubes.domains (g j).num with loc j q ∈ X,
            y i j q X ≤
        B * A * (1 + V) * S.comparisonRate K := by
  let a := 6 * (1 + Real.log L)
  have ha : 0 < a := by unfold a; have := Real.log_pos hL; positivity
  have hr : Real.exp (-a / 16) < 1 := Real.exp_lt_one_iff.mpr (by linarith only [ha])
  obtain ⟨B₁, hB₁, hpatch⟩ := exists_sum_patch_second_le_of_map_of_card_le.{u} (c₀ := c₀) hL hκ hc₁
  obtain ⟨B₂, hB₂, horders⟩ := S.eventually_sum_patch_orders_le hc hΛ D p
  refine ⟨B₁ * C₀ * (B₂ + 3), by positivity, ?_⟩
  filter_upwards [horders, S.eventually_sum_patch_errors_le hΛ hp' (Real.exp_pos _).le hr]
    with K horders herr G gbar hG n J b m hn hJ hb hm θ V A E hθ hV hA hE hnear hfar
      N _ g ι s loc y hcard hy
  have hw := S.comparisonRate_nonneg K
  let F (j : ℕ) := (if j < J then G j ^ (2 * S.aStar) else 0) +
    (if j ∈ Ico (b - m) b then G j ^ (2 * S.aStar) else 0) +
    (if J ≤ j then G j ^ S.aStar * (V * S.comparisonRate K) else 0)
  have hF (j : ℕ) (hj : j ≤ n) : 0 ≤ F j := by
    have := hG.pos j (hj.trans hn)
    unfold F
    positivity
  -- Transfer the unused part of the exterior exponential to the reading.
  let r (i : ℕ) := Real.exp ((θ - 1 / 4) * a * (n - i : ℕ))
  let M (j : ℕ) := C₀ * (F j + (K : ℝ) ^ (-p') + Real.exp (-a / 16) ^ S.intervalLength K)
  have hM (j : ℕ) (hj : j ≤ n) : 0 ≤ M j := by
    have := hF j hj
    unfold M
    positivity
  have hbound (i : ℕ) (hi : i ≤ n) (j : ℕ) (hj : j ≤ i) : r i * E i j ≤ M j := by
    have hjn := hj.trans hi
    have hjK := hjn.trans hn
    have := hF j hjn
    refine exp_mul_le_of_layer ha.le hθ (hE i hi j hj) (by positivity) hC₀
      (hnear i hi j hj) fun hd ↦ ?_
    refine (hfar i hi j hj hd).trans (mul_le_of_le_one_right hC₀ ?_)
    exact Real.rpow_le_one (hG.pos j hjK).le ((hG.le_bound j hjK).trans hG.bound_le_one)
      (by linarith only [S.two_lt_aStar])
  have hsum := hpatch g n (θ := 1 / 4) le_rfl hA hM s loc (fun i j q X ↦ r i * y i j q X)
    hcard (by
      intro i hi j hj q hq X hX hloc
      have hr₀ : 0 ≤ r i := (Real.exp_pos _).le
      have h := hbound i hi j hj
      rcases hy i hi j hj q hq X hX hloc with h₁ | ⟨hc', h₂⟩
      · left
        refine (mul_le_mul_of_nonneg_left h₁ hr₀).trans ?_
        rw [← mul_assoc, ← mul_assoc]
        gcongr
      · refine Or.inr ⟨hc', (mul_le_mul_of_nonneg_left h₂ hr₀).trans ?_⟩
        rw [← mul_assoc]
        gcongr)
  refine le_trans (le_of_eq ?_) (hsum.trans ?_)
  · refine sum_congr rfl fun i _ ↦ ?_
    simp only [← mul_sum, ← mul_assoc, r, ← Real.exp_add]
    congr 2
    unfold a
    ring
  · have horders' : ∑ j ∈ range (n + 1), F j ≤ B₂ * (1 + V) * S.comparisonRate K :=
      horders hG n J b m hn hJ hb hm V hV
    have herr' := herr n hn
    simp only [M, ← mul_sum, add_assoc (F _), sum_add_distrib, sum_const, card_range,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ = B₁ * C₀ * A * (∑ j ∈ range (n + 1), F j +
          ((n : ℝ) + 1) * ((K : ℝ) ^ (-p') + Real.exp (-a / 16) ^ S.intervalLength K)) := by ring
      _ ≤ B₁ * C₀ * A * ((B₂ + 3) * (1 + V) * S.comparisonRate K) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        nlinarith only [horders', herr', mul_nonneg hV hw]
      _ = _ := by ring

/-- The second family at the boundary in Supplement `lem:young-constants`. For `2 (n - i) < H`
we allow an error `K^{-p'}` in addition to the three order bounds of
`eventually_sum_patch_orders_le`. For `2 (n - i) ≥ H` we only need the individual bound.
The constant and threshold precede the couplings, layers, base points and readings. This is the
case `A = 1` of `eventually_sum_patch_second_le_of_layer_of_card_le`.

Both bounds on `E` and the count of base points are assumed here (expected from
`lem:young-constants`). The alternative of two zeros or leaving the patch is also assumed
here (expected from Core `prop:finer-second-order` and Supplement `eq:fixed-second-disc`). -/
theorem eventually_sum_patch_second_le_of_layer (S : ComparisonScales) {L κ c c₀ c₁ C₀ : ℝ}
    (hL : 1 < L) (hκ : kappaC ≤ κ / 2) (hc : 0 < c) (hc₁ : 0 < c₁) (hC₀ : 0 ≤ C₀)
    (hΛ : 0 ≤ S.logPower) (D p : ℝ) {p' : ℝ} (hp' : S.aStar ≤ p') :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop,
      ∀ {G : ℕ → ℝ} {gbar : ℝ}, IsCouplingSlope G K c gbar →
      ∀ n J b m : ℕ, n ≤ K → 2 * J ≤ K → b + S.intervalLength K ≤ K →
      (m : ℝ) ≤ D * (1 + Real.log (K + 2)) ^ p →
      ∀ {θ V : ℝ} {E : ℕ → ℕ → ℝ}, θ ≤ 1 / 8 → 0 ≤ V → (∀ i ≤ n, ∀ j ≤ i, 0 ≤ E i j) →
      (∀ i ≤ n, ∀ j ≤ i, 2 * (n - i) < S.intervalLength K →
        E i j ≤ C₀ * ((if j < J then G j ^ (2 * S.aStar) else 0) +
          (if j ∈ Ico (b - m) b then G j ^ (2 * S.aStar) else 0) +
          (if J ≤ j then G j ^ S.aStar * (V * S.comparisonRate K) else 0) + (K : ℝ) ^ (-p'))) →
      (∀ i ≤ n, ∀ j ≤ i, S.intervalLength K ≤ 2 * (n - i) →
        E i j ≤ C₀ * G j ^ (2 * S.aStar)) →
      ∀ {N : ℕ} [NeZero N] (g : ℕ → CubeGrid N) {ι : ℕ → Type u}
        (s : ℕ → ∀ j, Finset (ι j)) (loc : ∀ j, ι j → (g j).Idx)
        (y : ℕ → ∀ j, ι j → Finset (g j).Idx → ℝ),
      (∀ i ≤ n, ∀ j ≤ i, (#(s i j) : ℝ) ≤ L ^ (4 * (n - j))) →
      (∀ i ≤ n, ∀ j ≤ i, ∀ q ∈ s i j, ∀ X ∈ Cubes.domains (g j).num, loc j q ∈ X →
        y i j q X ≤ E i j * (c₀ * (1 + (g j).linSize X) * (L⁻¹ ^ (i - j)) ^ 2) ^ 2 *
            Real.exp (-(κ * (g j).linSize X)) ∨
          c₁ ≤ (1 + (g j).linSize X) * L⁻¹ ^ (i - j) ∧
            y i j q X ≤ E i j * Real.exp (-(κ * (g j).linSize X))) →
      ∑ i ∈ range (n + 1), Real.exp (-(1 - θ) * (6 * (1 + Real.log L)) * (n - i : ℕ)) *
          ∑ j ∈ range (i + 1), ∑ q ∈ s i j, ∑ X ∈ Cubes.domains (g j).num with loc j q ∈ X,
            y i j q X ≤
        B * (1 + V) * S.comparisonRate K := by
  obtain ⟨B, hB, h⟩ := S.eventually_sum_patch_second_le_of_layer_of_card_le.{u} (c₀ := c₀)
    hL hκ hc hc₁ hC₀ hΛ D p hp'
  refine ⟨B, hB, ?_⟩
  filter_upwards [h] with K h G gbar hG n J b m hn hJ hb hm θ V E hθ hV hE hnear hfar
    N _ g ι s loc y hcard hy
  simpa only [mul_one] using h hG n J b m hn hJ hb hm hθ hV zero_le_one hE hnear hfar g s loc y
    (by simpa only [one_mul] using hcard) hy

end CoreLean.WilsonLoop.ComparisonScales
