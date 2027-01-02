module

public import CoreLean.WilsonLoop.Core.Scales
public import CoreLean.WilsonLoop.Proof.BoundaryCellRate
public import CoreLean.WilsonLoop.Proof.SecondPatchLayers

/-!
# The cells of order `j` in a cube of order `n` — Supplement `lem:young-constants`

A cube of side `t s` is the union of `t⁴` cubes of side `s` (Core, the remark after `def:grids`).
Hence a cube of the grid `π_n` contains `L^{4(n - j)}` cubes of `π_j`. This is the number of cells
in "The summation at the boundary" of Supplement `lem:young-constants`.

## Main statements

* `CubeGrid.card_children_of_side_mul_eq`: the count for two grids with side ratio `t`.
* `CubeSystem.card_children_pi`: the count `L^{4(n - j)}` for the grids `π_j` and `π_n`.
* `ComparisonScales.eventually_sum_boundary_cells_le_of_children`: the first family at the boundary.
* `ComparisonScales.exists_sum_patch_second_le_of_children` and
  `ComparisonScales.eventually_sum_patch_second_le_of_children`: the second family on small
  patches, with the cells among the cubes of the grids of the domains.
* `ComparisonScales.eventually_sum_patch_second_le_of_layer_of_children`: the second family
  indexed by base points, with the far layers included.

## Implementation notes

In the sums the cells of order `j` are cubes of a grid `c j` inside one cube `Q` of a grid `c'` of
the reading. The grid `c'` is separate from the family `c`, so that the cells may be the cubes of
`π_j` or the base points of order `j`. For both, `Q` may be a cube of `π_n`: the hypothesis on the
sides is then `CubeSystem.pi_side_mul_pow` with ratio `L^{n - j}`, respectively
`CubeSystem.cells_side_mul_pow` with ratio `M L^{n - j}`. The base points are more numerous by the
fixed factor `M⁴`, which appears in the bound.

For a reading on a union of cubes `Q`, sum the bounds over these cubes.

## References

Core `def:grids`; Supplement `eq:comparison-scales`, `lem:young-constants` and
`prop:two-run-stopping`.
-/

public section

namespace CoreLean.WilsonLoop

open Finset Filter

/-! ### The count -/

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- A cube of side `t s` contains `t⁴` cubes of side `s` (Core, the remark after `def:grids`):
`card_children` with the ratio of the sides given. -/
theorem card_children_of_side_mul_eq {t : ℕ} (h : g.side * t = G.side) (Q : G.Idx) :
    #(children g G Q) = t ^ 4 := by
  rw [card_children ⟨t, h.symm⟩, ← h, Nat.mul_div_cancel_left _ g.side_pos]

/-- At most `t⁴` cubes of side `s` lie in a given cube of side `t s`. -/
theorem card_le_of_subset_children {t : ℕ} (h : g.side * t = G.side) {Q : G.Idx}
    {s : Finset g.Idx} (hs : s ⊆ children g G Q) : #s ≤ t ^ 4 :=
  (card_le_card hs).trans_eq (card_children_of_side_mul_eq h Q)

/-- The count in the form used in Supplement `lem:young-constants`, for a side ratio `M L^a`. -/
private theorem cast_card_le_of_subset_children {M L a : ℕ} (h : g.side * (M * L ^ a) = G.side)
    {Q : G.Idx} {s : Finset g.Idx} (hs : s ⊆ children g G Q) :
    (#s : ℝ) ≤ (M : ℝ) ^ 4 * (L : ℝ) ^ (4 * a) := by
  have := card_le_of_subset_children h hs
  rw [mul_pow, ← pow_mul, mul_comm a] at this
  exact_mod_cast this

/-- The case `M = 1` of `cast_card_le_of_subset_children`. -/
private theorem cast_card_le_pow_of_subset_children {L a : ℕ} (h : g.side * L ^ a = G.side)
    {Q : G.Idx} {s : Finset g.Idx} (hs : s ⊆ children g G Q) :
    (#s : ℝ) ≤ (L : ℝ) ^ (4 * a) := by
  simpa using cast_card_le_of_subset_children (M := 1) (by rwa [one_mul]) hs

end CubeGrid

/-- A cube of side `L^{e'}` contains `L^{4(e' - e)}` cubes of side `L^e` (Core, the remark after
`def:grids`). -/
theorem Scales.card_children_grid (S : Scales) {e e' : ℕ} (he : e ≤ S.mT + S.k)
    (he' : e' ≤ S.mT + S.k) (h : e ≤ e') (Q : (S.grid e' he').Idx) :
    #(CubeGrid.children (S.grid e he) (S.grid e' he') Q) = S.L ^ (4 * (e' - e)) := by
  rw [CubeGrid.card_children_of_side_mul_eq (t := S.L ^ (e' - e)), ← pow_mul, mul_comm]
  simp only [Scales.grid_side, ← pow_add, Nat.add_sub_cancel' h]

/-- The side of `π_n` is `L^{n - j}` times the side of `π_j` (Core `def:grids`). -/
theorem CubeSystem.pi_side_mul_pow (C : CubeSystem) {j n : ℕ} (hjn : j ≤ n) (hn : n ≤ C.k) :
    (C.pi j (hjn.trans hn)).side * C.L ^ (n - j) = (C.pi n hn).side := by
  rw [CubeSystem.pi_side, CubeSystem.pi_side, mul_assoc, ← pow_add, Nat.add_sub_cancel' hjn]

/-- The side of `π_n` is `M L^{n - j}` times the spacing of the base points of order `j`
(Core `def:grids`). -/
theorem CubeSystem.cells_side_mul_pow (C : CubeSystem) {j n : ℕ} (hjn : j ≤ n) (hn : n ≤ C.k) :
    (C.cells j (hjn.trans hn)).side * (C.M * C.L ^ (n - j)) = (C.pi n hn).side := by
  rw [Scales.cells_side, CubeSystem.pi_side, mul_left_comm, ← pow_add, Nat.add_sub_cancel' hjn]

/-- A cube of `π_n` contains `L^{4(n - j)}` cubes of `π_j`: the number of cells of order `j` in
the proof of Supplement `lem:young-constants`. -/
theorem CubeSystem.card_children_pi (C : CubeSystem) {j n : ℕ} (hjn : j ≤ n) (hn : n ≤ C.k)
    (Q : (C.pi n hn).Idx) :
    #(CubeGrid.children (C.pi j (hjn.trans hn)) (C.pi n hn) Q) = C.L ^ (4 * (n - j)) := by
  rw [CubeGrid.card_children_of_side_mul_eq (C.pi_side_mul_pow hjn hn), ← pow_mul, mul_comm]

/-! ### The boundary and patch sums -/

namespace ComparisonScales

/-- The first family at the boundary in Supplement `lem:young-constants`, with the number of cells
proved: the cells of order `j` are cubes of the grid `c j` inside one cube `Q` of the grid `c'` of
the reading, whose side is `L^{n - j}` times that of `c j`.

That the cells lie in one cube is assumed here (expected from `lem:young-constants`), and so are
the other hypotheses of `eventually_sum_boundary_cells_le`. -/
theorem eventually_sum_boundary_cells_le_of_children (S : ComparisonScales) {L : ℕ}
    {β t C : ℝ} (hL : 1 < L) (hβ : 0 < β) (ht : 0 ≤ t) (ht' : t < 1) (hC : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop, ∀ n : ℕ, K - 2 * S.intervalLength K < n →
      n ≤ K → ∀ (θ U : ℝ) (G e : ℕ → ℝ), θ ≤ 1 / 4 → 0 ≤ U →
      (∀ j ≤ n, G j ≤ 1) → (∀ j ≤ n, 0 ≤ e j) →
      (∀ j ≤ n, e j ≤ U * comparisonWeight (S.logFactor K) t (S.comparisonRate K) G j) →
      ∀ {N : ℕ} [NeZero N] (c : ℕ → CubeGrid N) (c' : CubeGrid N) (Q : c'.Idx),
      (∀ j ≤ n, (c j).side * L ^ (n - j) = c'.side) →
      ∀ (s : ℕ → ∀ j, Finset (c j).Idx) (f : ℕ → ∀ j, (c j).Idx → ℂ),
      (∀ i ≤ n, ∀ j ≤ i, s i j ⊆ CubeGrid.children (c j) c' Q) →
      (∀ i ≤ n, ∀ j ≤ i, ∀ x ∈ s i j, ‖f i j x‖ ≤
        C * (e j + (L : ℝ)⁻¹ ^ j + if j < K / 2 then 1 else 0) *
          (if i - j ≤ 1 then 1 else ((L : ℝ)⁻¹ ^ (i - j)) ^ (4 + β))) →
      ∑ i ∈ range (n + 1), Real.exp (-(1 - θ) * (6 * (1 + Real.log L)) * (n - i : ℕ)) *
        (∑ j ∈ range (i + 1), ∑ x ∈ s i j, ‖f i j x‖) ≤ B * (1 + U) * S.comparisonRate K := by
  obtain ⟨B, hB, h⟩ := S.eventually_sum_boundary_cells_le.{0} (L := (L : ℝ))
    (by exact_mod_cast hL) hβ ht ht' hC
  refine ⟨B, hB, ?_⟩
  filter_upwards [h] with K hK n hn hnK θ U G e hθ hU hG he₀ he N _ c c' Q hside s f hs hf
  exact hK n hn hnK θ U G e hθ hU hG he₀ he s f (fun i hi j hji ↦
    CubeGrid.cast_card_le_pow_of_subset_children (hside j (hji.trans hi)) (hs i hi j hji)) hf

/-- The second family on small patches in Supplement `lem:young-constants`, with the number of
cells proved: the cells of order `j` are cubes of the grid `g j` of the domains inside one cube `Q`
of the grid `g'` of the reading, whose side is `L^{n - j}` times that of `g j`.

That the cells lie in one cube is assumed here (expected from `lem:young-constants`), and so are
the other hypotheses of `exists_sum_patch_second_le`. -/
theorem exists_sum_patch_second_le_of_children {L : ℕ} {κ c₀ c₁ : ℝ} (hL : 1 < L)
    (hκ : kappaC ≤ κ / 2) (hc₁ : 0 < c₁) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {N : ℕ} [NeZero N] (g : ℕ → CubeGrid N) (n : ℕ) (g' : CubeGrid N)
      (Q : g'.Idx), (∀ j ≤ n, (g j).side * L ^ (n - j) = g'.side) →
      ∀ {θ : ℝ} {E : ℕ → ℝ}, θ ≤ 1 / 4 → (∀ j ≤ n, 0 ≤ E j) →
      ∀ (s : ℕ → ∀ j, Finset (g j).Idx) (y : ℕ → ∀ j, (g j).Idx → Finset (g j).Idx → ℝ),
      (∀ i ≤ n, ∀ j ≤ i, s i j ⊆ CubeGrid.children (g j) g' Q) →
      (∀ i ≤ n, ∀ j ≤ i, ∀ q ∈ s i j, ∀ X ∈ Cubes.domains (g j).num, q ∈ X →
        y i j q X ≤ E j * (c₀ * (1 + (g j).linSize X) * ((L : ℝ)⁻¹ ^ (i - j)) ^ 2) ^ 2 *
            Real.exp (-(κ * (g j).linSize X)) ∨
          c₁ ≤ (1 + (g j).linSize X) * (L : ℝ)⁻¹ ^ (i - j) ∧
            y i j q X ≤ E j * Real.exp (-(κ * (g j).linSize X))) →
      ∑ i ∈ range (n + 1), Real.exp (-(1 - θ) * (6 * (1 + Real.log L)) * (n - i : ℕ)) *
          ∑ j ∈ range (i + 1), ∑ q ∈ s i j, ∑ X ∈ Cubes.domains (g j).num with q ∈ X,
            y i j q X ≤
        B * ∑ j ∈ range (n + 1), E j := by
  obtain ⟨B, hB, h⟩ := exists_sum_patch_second_le (L := (L : ℝ)) (c₀ := c₀)
    (by exact_mod_cast hL) hκ hc₁
  exact ⟨B, hB, fun g n g' Q hside θ E hθ hE s y hs hy ↦ h g n hθ hE s y (fun i hi j hji ↦
    CubeGrid.cast_card_le_pow_of_subset_children (hside j (hji.trans hi)) (hs i hi j hji)) hy⟩

/-- The second family at the boundary in Supplement `lem:young-constants`, with the cells of
`exists_sum_patch_second_le_of_children`.

That the cells lie in one cube is assumed here (expected from `lem:young-constants`), and so are
the other hypotheses of `eventually_sum_patch_second_le`. -/
theorem eventually_sum_patch_second_le_of_children (S : ComparisonScales) {L : ℕ}
    {κ c c₀ c₁ C₀ : ℝ} (hL : 1 < L) (hκ : kappaC ≤ κ / 2) (hc : 0 < c) (hc₁ : 0 < c₁) (hC₀ : 0 ≤ C₀)
    (hΛ : 0 ≤ S.logPower) (D p : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ K : ℕ in atTop,
      ∀ {G : ℕ → ℝ} {gbar : ℝ}, IsCouplingSlope G K c gbar →
      ∀ n J b m : ℕ, n ≤ K → 2 * J ≤ K → b + S.intervalLength K ≤ K →
      (m : ℝ) ≤ D * (1 + Real.log (K + 2)) ^ p →
      ∀ {θ V : ℝ} {E : ℕ → ℝ}, θ ≤ 1 / 4 → 0 ≤ V → (∀ j ≤ n, 0 ≤ E j) →
      (∀ j ≤ n, E j ≤ C₀ * ((if j < J then G j ^ (2 * S.aStar) else 0) +
        (if j ∈ Ico (b - m) b then G j ^ (2 * S.aStar) else 0) +
        (if J ≤ j then G j ^ S.aStar * (V * S.comparisonRate K) else 0))) →
      ∀ {N : ℕ} [NeZero N] (g : ℕ → CubeGrid N) (g' : CubeGrid N) (Q : g'.Idx),
      (∀ j ≤ n, (g j).side * L ^ (n - j) = g'.side) →
      ∀ (s : ℕ → ∀ j, Finset (g j).Idx) (y : ℕ → ∀ j, (g j).Idx → Finset (g j).Idx → ℝ),
      (∀ i ≤ n, ∀ j ≤ i, s i j ⊆ CubeGrid.children (g j) g' Q) →
      (∀ i ≤ n, ∀ j ≤ i, ∀ q ∈ s i j, ∀ X ∈ Cubes.domains (g j).num, q ∈ X →
        y i j q X ≤ E j * (c₀ * (1 + (g j).linSize X) * ((L : ℝ)⁻¹ ^ (i - j)) ^ 2) ^ 2 *
            Real.exp (-(κ * (g j).linSize X)) ∨
          c₁ ≤ (1 + (g j).linSize X) * (L : ℝ)⁻¹ ^ (i - j) ∧
            y i j q X ≤ E j * Real.exp (-(κ * (g j).linSize X))) →
      ∑ i ∈ range (n + 1), Real.exp (-(1 - θ) * (6 * (1 + Real.log L)) * (n - i : ℕ)) *
          ∑ j ∈ range (i + 1), ∑ q ∈ s i j, ∑ X ∈ Cubes.domains (g j).num with q ∈ X,
            y i j q X ≤
        B * (1 + V) * S.comparisonRate K := by
  obtain ⟨B, hB, h⟩ := S.eventually_sum_patch_second_le (L := (L : ℝ)) (c₀ := c₀)
    (by exact_mod_cast hL) hκ hc hc₁ hC₀ hΛ D p
  refine ⟨B, hB, ?_⟩
  filter_upwards [h] with K h G gbar hG n J b m hn hJ hb hm θ V E hθ hV hE hE'
    N _ g g' Q hside s y hs hy
  exact h hG n J b m hn hJ hb hm hθ hV hE hE' g s y (fun i hi j hji ↦
    CubeGrid.cast_card_le_pow_of_subset_children (hside j (hji.trans hi)) (hs i hi j hji)) hy

/-- The second family at the boundary in Supplement `lem:young-constants`, indexed by base points
and with the far layers included. The points of order `j` are cubes of a grid `pt j` inside one
cube `Q` of the grid `g'` of the reading, whose side is `M L^{n - j}` times that of `pt j`. Their
number is at most `M⁴ L^{4(n - j)}`, and the bound has the factor `M⁴`.

That the points lie in one cube is assumed here (expected from `lem:young-constants`), and so are
the other hypotheses of `eventually_sum_patch_second_le_of_layer_of_card_le`. -/
theorem eventually_sum_patch_second_le_of_layer_of_children (S : ComparisonScales)
    {L : ℕ} {κ c c₀ c₁ C₀ : ℝ} (hL : 1 < L) (hκ : kappaC ≤ κ / 2) (hc : 0 < c) (hc₁ : 0 < c₁)
    (hC₀ : 0 ≤ C₀) (hΛ : 0 ≤ S.logPower) (D p : ℝ) {p' : ℝ} (hp' : S.aStar ≤ p') :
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
      ∀ {N : ℕ} [NeZero N] {M : ℕ} (g pt : ℕ → CubeGrid N) (g' : CubeGrid N) (Q : g'.Idx),
      (∀ j ≤ n, (pt j).side * (M * L ^ (n - j)) = g'.side) →
      ∀ (s : ℕ → ∀ j, Finset (pt j).Idx) (loc : ∀ j, (pt j).Idx → (g j).Idx)
        (y : ℕ → ∀ j, (pt j).Idx → Finset (g j).Idx → ℝ),
      (∀ i ≤ n, ∀ j ≤ i, s i j ⊆ CubeGrid.children (pt j) g' Q) →
      (∀ i ≤ n, ∀ j ≤ i, ∀ q ∈ s i j, ∀ X ∈ Cubes.domains (g j).num, loc j q ∈ X →
        y i j q X ≤ E i j * (c₀ * (1 + (g j).linSize X) * ((L : ℝ)⁻¹ ^ (i - j)) ^ 2) ^ 2 *
            Real.exp (-(κ * (g j).linSize X)) ∨
          c₁ ≤ (1 + (g j).linSize X) * (L : ℝ)⁻¹ ^ (i - j) ∧
            y i j q X ≤ E i j * Real.exp (-(κ * (g j).linSize X))) →
      ∑ i ∈ range (n + 1), Real.exp (-(1 - θ) * (6 * (1 + Real.log L)) * (n - i : ℕ)) *
          ∑ j ∈ range (i + 1), ∑ q ∈ s i j, ∑ X ∈ Cubes.domains (g j).num with loc j q ∈ X,
            y i j q X ≤
        B * (M : ℝ) ^ 4 * (1 + V) * S.comparisonRate K := by
  obtain ⟨B, hB, h⟩ := S.eventually_sum_patch_second_le_of_layer_of_card_le.{0} (L := (L : ℝ))
    (c₀ := c₀) (by exact_mod_cast hL) hκ hc hc₁ hC₀ hΛ D p hp'
  refine ⟨B, hB, ?_⟩
  filter_upwards [h] with K h G gbar hG n J b m hn hJ hb hm θ V E hθ hV hE hnear hfar
    N _ M g pt g' Q hside s loc y hs hy
  exact h hG n J b m hn hJ hb hm hθ hV (by positivity) hE hnear hfar g s loc y (fun i hi j hji ↦
    CubeGrid.cast_card_le_of_subset_children (hside j (hji.trans hi)) (hs i hi j hji)) hy

end ComparisonScales

end CoreLean.WilsonLoop
