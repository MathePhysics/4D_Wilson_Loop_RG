module

public import CoreLean.WilsonLoop.Core.ActivitySumGeometry
public import CoreLean.WilsonLoop.Core.DomainSum
public import CoreLean.WilsonLoop.Core.LinearSizeBounds

@[expose] public section

/-!
# Potentials collected into terms of the next scale

Core (`BALABAN_CORE.tex`) `lem:potential-collection`: numbers `v(Y)` on connected unions `Y` of cubes
of a grid `g`, of the size `ε e^{-κ_a d(Y)}`, are collected by the sets `Y' = Y'_3`
(`CubeGrid.activityCentre`) of cubes of the coarser grid `G`; the rate becomes
`κ_b = 2(κ_a - κ_c) - 1`.

* `collectedPotential`: the numbers `v'(X')`.
* `sum_collectedPotential`, `norm_collectedPotential_le` (`eq:potential-collection`).
* `rate_le_collectedRate`: the last statement, `κ_b ≥ 23κ/20` for `κ_a = 4κ/5`.
-/

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}
variable {E : Type*} [NormedAddCommGroup E]

open Classical in
/-- **The collected numbers** `v'(X') = Σ_{Y ∈ 𝒴 : Y' = X'} v(Y)` (`lem:potential-collection`). -/
def collectedPotential (G : CubeGrid n) (𝒴 : Finset (Finset g.Idx)) (v : Finset g.Idx → E)
    (X' : Finset G.Idx) : E :=
  ∑ Y ∈ 𝒴 with CubeGrid.activityCentre g G Y = X', v Y

/-- **`Σ_{X'} v'(X') = Σ_Y v(Y)`** (`lem:potential-collection`). -/
theorem sum_collectedPotential (h : g.side ∣ G.side) {𝒴 : Finset (Finset g.Idx)}
    (h𝒴 : ∀ Y ∈ 𝒴, IsConn Y) (v : Finset g.Idx → E) :
    ∑ X' ∈ domains G.num, collectedPotential G 𝒴 v X' = ∑ Y ∈ 𝒴, v Y := by
  classical
  exact sum_fiberwise_of_maps_to
    (fun Y hY ↦ mem_domains.2 ((h𝒴 Y hY).cover_enlargeIter h 3)) v

/-- **`lem:potential-collection`** (`eq:potential-collection`): for `t = G.side / g.side ≥ 49`, the
ratio `L` of the sides, and `κ_a ≥ κ_c + 1`,
`|v'(X')| ≤ 2⁹ (2^{6·2¹⁰} + 1) t⁴ e^{20(κ_a - κ_c)} ε e^{-κ_b d(X')}` with
`κ_b = 2(κ_a - κ_c) - 1`. -/
theorem norm_collectedPotential_le (h : g.side ∣ G.side) (hL : 49 ≤ G.side / g.side)
    {𝒴 : Finset (Finset g.Idx)} (h𝒴 : ∀ Y ∈ 𝒴, IsConn Y) {v : Finset g.Idx → E} {κa ε : ℝ}
    (hκ : kappaC + 1 ≤ κa) (hε : 0 ≤ ε)
    (hv : ∀ Y ∈ 𝒴, ‖v Y‖ ≤ ε * Real.exp (-κa * g.linSize Y)) {X' : Finset G.Idx} (hX' : IsConn X') :
    ‖collectedPotential G 𝒴 v X'‖ ≤
      2 ^ 9 * (2 ^ (6 * 2 ^ 10) + 1) * ((G.side / g.side : ℕ) : ℝ) ^ 4 *
        Real.exp (20 * (κa - kappaC)) * ε *
          Real.exp (-(2 * (κa - kappaC) - 1) * G.linSize X') := by
  classical
  rw [← PolymerGrid.D7_eq]
  set A : ℝ := ε * (Real.exp (20 * (κa - kappaC)) *
    Real.exp (-(2 * (κa - kappaC)) * G.linSize X')) with hA
  have hA0 : 0 ≤ A := by positivity
  have hD7 : 0 < PolymerGrid.D7 := PolymerGrid.D7_pos
  -- one term
  have hterm : ∀ Y ∈ 𝒴.filter (CubeGrid.activityCentre g G · = X'),
      ‖v Y‖ ≤ A * Real.exp (-(kappaC * g.linSize Y)) := fun Y hY ↦ by
    obtain ⟨hY, hYX⟩ := mem_filter.1 hY
    have h1 := CubeGrid.linSize_activityCentre_le h hL (h𝒴 Y hY)
    rw [hYX] at h1
    refine (hv Y hY).trans ?_
    rw [hA, mul_assoc ε, ← Real.exp_add, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hε
    linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * (κa - kappaC) by linarith only [hκ])]
  -- each set `Y` contains one of the cubes of `g` in `X'`
  have hsub : 𝒴.filter (CubeGrid.activityCentre g G · = X') ⊆
      (CubeGrid.refine g G X').biUnion fun q ↦ (domains g.num).filter (q ∈ ·) := fun Y hY ↦ by
    obtain ⟨hY, hYX⟩ := mem_filter.1 hY
    obtain ⟨q, hq⟩ := (h𝒴 Y hY).nonempty
    exact mem_biUnion.2 ⟨q, hYX ▸ CubeGrid.subset_refine_activityCentre Y hq,
      mem_filter.2 ⟨mem_domains.2 (h𝒴 Y hY), hq⟩⟩
  have hcard : (#(CubeGrid.refine g G X') : ℝ) ≤
      2 ^ 9 * Real.exp (G.linSize X') * ((G.side / g.side : ℕ) : ℝ) ^ 4 := by
    rw [CubeGrid.card_refine h, Nat.cast_mul, Nat.cast_pow]
    refine mul_le_mul_of_nonneg_right ((CubeGrid.card_le_two_pow_nine_mul G hX').trans ?_)
      (by positivity)
    linarith only [Real.add_one_le_exp (G.linSize X')]
  calc ‖collectedPotential G 𝒴 v X'‖
      ≤ ∑ Y ∈ 𝒴 with CubeGrid.activityCentre g G Y = X', A * Real.exp (-(kappaC * g.linSize Y)) :=
        (norm_sum_le _ _).trans (sum_le_sum hterm)
    _ ≤ ∑ Y ∈ (CubeGrid.refine g G X').biUnion fun q ↦ (domains g.num).filter (q ∈ ·),
          A * Real.exp (-(kappaC * g.linSize Y)) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ ≤ ∑ q ∈ CubeGrid.refine g G X', ∑ Y ∈ domains g.num with q ∈ Y,
          A * Real.exp (-(kappaC * g.linSize Y)) :=
        Contracted.Grid.sum_biUnion_le' _ _ fun _ ↦ by positivity
    _ ≤ ∑ _q ∈ CubeGrid.refine g G X', A * PolymerGrid.D7 := sum_le_sum fun q _ ↦ by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (CubeGrid.sum_exp_neg_linSize_le_D7 g le_rfl q) hA0
    _ = #(CubeGrid.refine g G X') * (A * PolymerGrid.D7) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ 9 * Real.exp (G.linSize X') * ((G.side / g.side : ℕ) : ℝ) ^ 4 *
          (A * PolymerGrid.D7) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 2 ^ 9 * PolymerGrid.D7 * ((G.side / g.side : ℕ) : ℝ) ^ 4 *
          Real.exp (20 * (κa - kappaC)) * ε *
            (Real.exp (G.linSize X') * Real.exp (-(2 * (κa - kappaC)) * G.linSize X')) := by
        rw [hA]; ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- **The rate gained by the collection** (`lem:potential-collection`, the last statement): for
`κ_a = 4κ/5` with `κ ≥ 5(κ_c + 1)`, `κ_b = 2(κ_a - κ_c) - 1` is at least `23κ/20`. -/
theorem rate_le_collectedRate {κ : ℝ} (hκ : 5 * (kappaC + 1) ≤ κ) :
    23 / 20 * κ ≤ 2 * (4 / 5 * κ - kappaC) - 1 := by
  linarith only [hκ, kappaC_pos]

end CoreLean.WilsonLoop

end
