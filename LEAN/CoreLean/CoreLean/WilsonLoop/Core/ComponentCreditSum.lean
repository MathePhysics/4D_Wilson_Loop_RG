module

public import CoreLean.Vendor.Animals
public import CoreLean.WilsonLoop.Core.CollectedFamily
public import CoreLean.WilsonLoop.Core.ComponentCredit
public import CoreLean.WilsonLoop.Core.ComponentCubes
public import CoreLean.WilsonLoop.Core.EnlargeCount
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Group.FinsetCover

/-!
# The sum of the credits over the connected regions

The bound `∑_X e^{-c(X)} ≤ #(cubes) (2^{201⁴} + 1) e^{-ι}` of the sum over the connected unions of
cubes of a grid of the exponentials of their credits `c(X) = ι + μ D(X) 1_big(X)`, for `μ` large
([WL], the paragraph "The sum over the terms" of the proof of `prop:large-field-weight`, where the
number is `s_LF` of `eq:large-field-constants`).  The small ones which contain a given cube are
counted (Core, `lem:component-geometry`(iii)); a big one with `m` cubes has at least `m / 50⁴` boxes
(Core, `lem:component-sizes`(ii)), and the connected unions of `m` cubes which contain a given cube
are at most `80^{2(m-1)}` in number.

## Main statements

* `SimpleGraph.sum_pow_card_le_one`: in a graph of degree at most `Δ` the sum of `ρ^{#X}` over the
  connected sets which contain a given vertex is at most `1`, for `Δ² ρ ≤ 1/2`.
* `Cubes.degree_touchGraph_le`: a cube touches at most `80` others.
* `CubeSystem.sum_exp_neg_componentCredit_le`: the sum over the connected regions.

## References

* [WL] `prop:large-field-weight`, `eq:large-field-constants`, `eq:pattern-sum`.
-/

@[expose] public section

open Finset

open Classical in
/-- **The connected sets which contain a vertex**, weighted by the number of their vertices: in a
finite graph of degree at most `Δ` the sum of `ρ^{#X}` over the connected sets `X ∋ x` is at most
`1`, if `Δ² ρ ≤ 1/2` (`Balaban.Polymer.card_animals_le`). -/
theorem SimpleGraph.sum_pow_card_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) {Δ : ℕ} (hΔ₁ : 1 ≤ Δ) (hΔ : ∀ v, Γ.degree v ≤ Δ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hΔρ : (Δ : ℝ) ^ 2 * ρ ≤ 1 / 2) (x : V) :
    ∑ X with x ∈ X ∧ (Γ.induce ((X : Finset V) : Set V)).Connected, ρ ^ #X ≤ 1 := by
  set S : Finset (Finset V) := {X | x ∈ X ∧ (Γ.induce ((X : Finset V) : Set V)).Connected} with hS
  have hmaps : ∀ X ∈ S, #X - 1 ∈ range (Fintype.card V) := fun X hX ↦ by
    have := card_pos.2 ⟨x, (mem_filter.1 hX).2.1⟩
    have := card_le_univ X
    exact mem_range.2 (by omega)
  have hn : ∀ n, ∑ X ∈ S with #X - 1 = n, ρ ^ #X ≤ 1 / 2 * (1 / 2) ^ n := fun n ↦ by
    have hsub : {X ∈ S | #X - 1 = n} ⊆ Balaban.Polymer.animals Γ x (n + 1) := fun X hX ↦ by
      obtain ⟨hXS, hXn⟩ := mem_filter.1 hX
      obtain ⟨hx, hX⟩ := (mem_filter.1 hXS).2
      have := card_pos.2 ⟨x, hx⟩
      exact (Balaban.Polymer.mem_animals Γ).2 ⟨hx, by omega, hX⟩
    have hcard : (#{X ∈ S | #X - 1 = n} : ℝ) ≤ ((Δ : ℝ) ^ 2) ^ n := by
      have := (card_le_card hsub).trans
        (Balaban.Polymer.card_animals_le Γ hΔ x (n + 1))
      rw [← pow_mul]
      exact_mod_cast this
    calc ∑ X ∈ S with #X - 1 = n, ρ ^ #X = ∑ X ∈ S with #X - 1 = n, ρ ^ (n + 1) := by
          refine sum_congr rfl fun X hX ↦ ?_
          have := (Balaban.Polymer.mem_animals Γ).1 (hsub hX)
          rw [this.2.1]
      _ = #{X ∈ S | #X - 1 = n} * ρ ^ (n + 1) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((Δ : ℝ) ^ 2) ^ n * ρ ^ (n + 1) := by gcongr
      _ = ρ * ((Δ : ℝ) ^ 2 * ρ) ^ n := by rw [mul_pow, pow_succ]; ring
      _ ≤ 1 / 2 * (1 / 2) ^ n := by
          have hΔ₂ : (1 : ℝ) ≤ (Δ : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hΔ₁)
          gcongr
          exact (le_mul_of_one_le_left hρ hΔ₂).trans hΔρ
  calc ∑ X ∈ S, ρ ^ #X = ∑ n ∈ range (Fintype.card V), ∑ X ∈ S with #X - 1 = n, ρ ^ #X :=
        (sum_fiberwise_of_maps_to hmaps _).symm
    _ ≤ ∑ n ∈ range (Fintype.card V), 1 / 2 * (1 / 2 : ℝ) ^ n := sum_le_sum fun n _ ↦ hn n
    _ ≤ 1 := by
        rw [← mul_sum]
        linarith [sum_geometric_two_le (Fintype.card V)]

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Classical in
/-- **A cube touches at most `80 = 3⁴ - 1` other cubes.** -/
theorem Cubes.degree_touchGraph_le {m : ℕ} [NeZero m] (c : Fin 4 → ZMod m) :
    (touchGraph m).degree c ≤ 80 := by
  have hsub : (touchGraph m).neighborFinset c ⊆ (enlargeIter 1 {c}).erase c := fun d hd ↦ by
    obtain ⟨hne, h⟩ := touchGraph_adj.1 ((SimpleGraph.mem_neighborFinset _ _ _).1 hd)
    exact mem_erase.2 ⟨hne.symm, mem_enlargeIter.2 ⟨c, mem_singleton_self c, h⟩⟩
  have hc : c ∈ enlargeIter 1 {c} := mem_enlargeIter.2 ⟨c, mem_singleton_self c, near_refl _ _⟩
  have h1 := card_le_card hsub
  have h2 := card_enlargeIter_le_two_mul_add_one 1 {c}
  rw [card_erase_of_mem hc] at h1
  rw [card_singleton] at h2
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  omega

open Classical in
/-- **The sum of `e^{-credit}` over the connected regions** ([WL] `eq:large-field-constants`,
`s_LF`): it is at most `(2^{201⁴} + 1) e^{-ι}` times the number of the cubes, for a credit
`μ ≥ 10 · 50⁴` of a box. -/
theorem CubeSystem.sum_exp_neg_componentCredit_le (C : CubeSystem) {j : ℕ} (hj : j ≤ C.k)
    (ι : ℝ) {μ : ℝ} (hμ : 10 * 50 ^ 4 ≤ μ) :
    ∑ X with Cubes.IsTouchConn X, Real.exp (-C.componentCredit hj ι μ X) ≤
      Fintype.card (C.r j hj).Idx * ((2 ^ 201 ^ 4 + 1) * Real.exp (-ι)) := by
  have hexp : (12800 : ℝ) ≤ Real.exp 10 := by
    have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 10
    rw [← Real.exp_nat_mul] at h
    norm_num at h ⊢
    linarith
  -- the credit of a big union is at least `ι + 10 #X`
  have hterm : ∀ X : Finset (C.r j hj).Idx, Real.exp (-C.componentCredit hj ι μ X) ≤
      Real.exp (-ι) * ((if Cubes.IsSmall 100 X then 1 else 0) + Real.exp (-10) ^ #X) := fun X ↦ by
    unfold componentCredit
    split_ifs with hbig hX hX
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one)
        (Real.exp_pos _).le)
      rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have h1 : (#X : ℝ) ≤ 50 ^ 4 * Cubes.boxCount X := by
        exact_mod_cast Cubes.card_le_fifty_pow_four_mul_boxCount X
      have h2 := mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg (α := ℝ) (Cubes.boxCount X))
      linarith
    · rw [zero_add, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have h1 : (#X : ℝ) ≤ 50 ^ 4 * Cubes.boxCount X := by
        exact_mod_cast Cubes.card_le_fifty_pow_four_mul_boxCount X
      have h2 := mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg (α := ℝ) (Cubes.boxCount X))
      linarith
    · rw [add_zero]
      exact le_mul_of_one_le_right (Real.exp_pos _).le (le_add_of_nonneg_right (by positivity))
    · refine absurd (not_not.1 hbig : C.IsSmallComponent hj X) fun h ↦ hX fun ν ↦ (h ν).trans ?_
      unfold componentSigma
      split_ifs <;> norm_num
  have hQ : ∀ Q : (C.r j hj).Idx,
      ∑ X with Q ∈ X ∧ Cubes.IsTouchConn X, Real.exp (-C.componentCredit hj ι μ X) ≤
        (2 ^ 201 ^ 4 + 1) * Real.exp (-ι) := fun Q ↦ by
    have hsmall : (#{X : Finset (C.r j hj).Idx | Cubes.IsSmall 100 X ∧ Q ∈ X} : ℝ) ≤
        2 ^ 201 ^ 4 := by
      have h := CubeGrid.card_isSmall_mem_enlargeIter_le (g := C.r j hj) (G := C.r j hj) 100 0 Q
      simp only [CubeGrid.mem_refine, CubeGrid.parent_self] at h
      exact (Nat.cast_le.2 h).trans_eq (Nat.cast_pow _ _)
    have hbig : ∑ X with Q ∈ X ∧ Cubes.IsTouchConn X, Real.exp (-10) ^ #X ≤ 1 := by
      have hρ : ((80 : ℕ) : ℝ) ^ 2 * Real.exp (-10) ≤ 1 / 2 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        push_cast
        linarith
      exact (Cubes.touchGraph (C.r j hj).num).sum_pow_card_le_one (by norm_num)
        Cubes.degree_touchGraph_le (Real.exp_pos (-10)).le hρ Q
    calc ∑ X with Q ∈ X ∧ Cubes.IsTouchConn X, Real.exp (-C.componentCredit hj ι μ X)
        ≤ ∑ X with Q ∈ X ∧ Cubes.IsTouchConn X, Real.exp (-ι) *
            ((if Cubes.IsSmall 100 X then 1 else 0) + Real.exp (-10) ^ #X) :=
          sum_le_sum fun X _ ↦ hterm X
      _ = Real.exp (-ι) * (∑ X with Q ∈ X ∧ Cubes.IsTouchConn X,
            (if Cubes.IsSmall 100 X then 1 else 0) +
              ∑ X with Q ∈ X ∧ Cubes.IsTouchConn X, Real.exp (-10) ^ #X) := by
          rw [← mul_sum, sum_add_distrib]
      _ ≤ Real.exp (-ι) * (2 ^ 201 ^ 4 + 1) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ hbig) (Real.exp_pos _).le
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, filter_filter]
          refine le_trans (Nat.cast_le.2 (card_le_card fun X hX ↦ ?_)) hsmall
          have := (mem_filter.1 hX).2
          exact mem_filter.2 ⟨mem_univ _, this.2, this.1.1⟩
      _ = _ := mul_comm _ _
  calc ∑ X with Cubes.IsTouchConn X, Real.exp (-C.componentCredit hj ι μ X)
      ≤ ∑ Q : (C.r j hj).Idx, ∑ X with Q ∈ X ∧ Cubes.IsTouchConn X,
          Real.exp (-C.componentCredit hj ι μ X) := by
        refine sum_le_sum_sum_of_forall_exists_mem (fun X hX ↦ ?_) fun _ _ _ _ ↦
          (Real.exp_pos _).le
        have hX := (mem_filter.1 hX).2
        obtain ⟨Q, hQX⟩ := hX.nonempty
        exact ⟨Q, mem_univ _, mem_filter.2 ⟨mem_univ _, hQX, hX⟩⟩
    _ ≤ ∑ _Q : (C.r j hj).Idx, (2 ^ 201 ^ 4 + 1) * Real.exp (-ι) := sum_le_sum fun Q _ ↦ hQ Q
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end WilsonLoop

end CoreLean
