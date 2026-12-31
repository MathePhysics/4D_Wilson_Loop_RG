module

public import CoreLean.WilsonLoop.Core.MarkedSeeds

/-!
# Expansion of the groups made by the operation

For a fixed compatible selection, the quotient of the sum with the local factor `B` by
the partition function is a sum over a compatible family `A` and a set `H` of domains.
Each domain in `H` contributes the scalar `v_X = exp (-𝖤(X)) - 1` exactly once.

## Main statements

* `exp_sum_eq_mul_prod_one_add_link` and `exp_sum_eq_mul_sum_powerset_link` retain the
  exponential at the reference family and expand the links of the exponent.
* `CubeGrid.inv_partitionFunction_smul_sum_eq_sum_powerset_markedIntegral` gives the
  contribution of one selection to the quotient.
* `CubeGrid.sum_exp_card_mul_norm_exp_neg_polymerLog_sub_one_le_of_rate` bounds the
  second sum in `eq:seed-variation` at a cube.

## Implementation notes

The contact condition of `lem:marked-seeds` filters the domains before the powerset
expansion. Thus even a domain with several contacts occurs only once. The seed rate
`κ + κ₂ + 1` of `lem:operation-seeds` leaves the rate `κ` in the logarithm.

## References

* Supplement, `def:letter-parts`(iii), `lem:marked-seeds`, `prop:operation-groups`(i),
  `eq:operation-expansion`, `eq:seed-variation`.
* Core, `prop:seed-exponentiation`, `lem:operation-seeds`, `eq:cube-count`, `eq:domain-sum`.
-/

public section

open Finset MeasureTheory

namespace CoreLean.WilsonLoop

open PolymerGrid (NotSim C7 C7_pos c7_pos kappa2 D7)
open Cubes

/-! ### Links of the exponent -/

/-- Supplement `def:letter-parts`(iii). Extract the exponential at the reference point
`F₀` (the empty family in the operation) and retain one factor for each link. -/
theorem exp_sum_eq_mul_prod_one_add_link {ι T : Type*} (s : Finset ι) (e : ι → T → ℂ)
    (F F₀ : T) :
    Complex.exp (∑ X ∈ s, e X F) = Complex.exp (∑ X ∈ s, e X F₀) *
      ∏ X ∈ s, (1 + (Complex.exp (e X F - e X F₀) - 1)) := by
  simp only [add_sub_cancel, ← Complex.exp_sum, sum_sub_distrib, ← Complex.exp_add]

/-- Supplement `def:letter-parts`(iii). Expand the product of the links over all selections,
including the empty selection. -/
theorem exp_sum_eq_mul_sum_powerset_link {ι T : Type*} (s : Finset ι) (e : ι → T → ℂ)
    (F F₀ : T) :
    Complex.exp (∑ X ∈ s, e X F) = Complex.exp (∑ X ∈ s, e X F₀) *
      ∑ J ∈ s.powerset, ∏ X ∈ J, (Complex.exp (e X F - e X F₀) - 1) := by
  rw [exp_sum_eq_mul_prod_one_add_link s e F F₀, prod_one_add]

/-- The scalar estimate of Supplement `eq:seed-variation` for `v_X` on the unit ball. -/
theorem norm_exp_neg_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.exp (-z) - 1‖ ≤ Real.exp 1 * ‖z‖ := by
  have h := Complex.norm_exp_sub_one_le (x := -z) (by rwa [norm_neg])
  rw [norm_neg] at h
  have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  exact h.trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {S : Type*} [DecidableEq S] [Fintype S]
  {Ω : S → Type*} [∀ σ, MeasurableSpace (Ω σ)] {D : SeedSystem g.num Ω} {N τ α κ κ' : ℝ}
  {w : ∀ F : Finset S, (∀ σ : F, Ω σ) → ℂ}
  {f : ∀ F : Finset S, Finset g.Idx → (∀ σ : F, Ω σ) → ℂ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {B : ∀ F : Finset S, (∀ σ : F, Ω σ) → E} {M : Finset g.Idx}

open scoped Classical in
/-- Supplement `prop:operation-groups`(i), `eq:operation-expansion`, for one fixed compatible
selection with factor `B`. The marked integral carries the measures of the polymers in `A`.
The set `H` selects among the domains meeting `M ∪ |A|` at a cube or a wall. -/
theorem inv_partitionFunction_smul_sum_eq_sum_powerset_markedIntegral
    (hD : D.IsBounded N τ) (hc : SeedConditions N τ α κ κ')
    (h : D.IsLocalData (g.seedTermBound α κ') w f) (hB : D.IsLocalFactor B M) :
    (D.partitionFunction w f)⁻¹ • ∑ F ∈ D.admissible,
        ∫ ω, (w F ω * Complex.exp (∑ Y ∈ D.terms F, f F Y ω)) • B F ω ∂D.familyMeasure F =
      ∑ A with (wallGraph (ZMod g.num)).IsComponentFamily A ∧ ∀ Z ∈ A, NotSim Z M,
        ∑ H ∈ ({X ∈ domains g.num | NotSim X (M ∪ A.sup id)} : Finset _).powerset,
          (∏ X ∈ H, (Complex.exp (-polymerLog (domains g.num)
              (fun Z ↦ D.activity w f Z) X) - 1)) • D.markedIntegral w f B A := by
  rw [inv_partitionFunction_smul_sum_eq_sum_markedIntegral hD hc h hB]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [← sum_neg_distrib, Complex.exp_sum_eq_sum_powerset_prod_exp_sub_one, sum_smul]

/-! ### Weights of the polymers -/

/-- The prefactor in the logarithm bound is at most one by Core `eq:seed-conditions`. -/
theorem SeedConditions.C7_mul_seedEpsilon_le_one (hc : SeedConditions N τ α κ κ') :
    C7 * seedEpsilon N τ κ ≤ 1 := by
  refine (mul_le_mul_of_nonneg_left hc.seedEpsilon_le C7_pos.le).trans ?_
  rw [← mul_assoc, C7, div_mul_cancel₀ _ c7_pos.ne', ← Real.exp_add, Real.exp_le_one_iff]
  linarith only [hc.kappa2_add_one_le]

/-- The terms of the logarithm in Supplement `eq:operation-expansion` lie in the unit ball
by Core `prop:seed-exponentiation`(iii). -/
theorem norm_polymerLog_le_one_of_seedConditions (hD : D.IsBounded N τ)
    (hc : SeedConditions N τ α κ κ') (h : D.IsLocalData (g.seedTermBound α κ') w f)
    (X : Finset g.Idx) :
    ‖polymerLog (domains g.num) (fun Z ↦ D.activity w f Z) X‖ ≤ 1 := by
  refine ((seed_exponentiation hD hc h).2.2.2 X).trans ?_
  have hκ : 0 ≤ κ - 1 - kappa2 := by linarith only [hc.kappa2_add_one_le]
  have hε := mul_nonneg C7_pos.le (seedEpsilon_nonneg (κ := κ) hD)
  refine (mul_le_of_le_one_right hε ?_).trans hc.C7_mul_seedEpsilon_le_one
  exact Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (linSize_nonneg X))

/-- Supplement `eq:seed-variation`. Each domain of the operation contributes a factor
`v_X` of absolute value at most `e |𝖤(X)|`. -/
theorem norm_exp_neg_polymerLog_sub_one_le (hD : D.IsBounded N τ)
    (hc : SeedConditions N τ α κ κ') (h : D.IsLocalData (g.seedTermBound α κ') w f)
    (X : Finset g.Idx) :
    ‖Complex.exp (-polymerLog (domains g.num) (fun Z ↦ D.activity w f Z) X) - 1‖ ≤
      Real.exp 1 * ‖polymerLog (domains g.num) (fun Z ↦ D.activity w f Z) X‖ := by
  exact norm_exp_neg_sub_one_le (norm_polymerLog_le_one_of_seedConditions hD hc h X)

/-- Supplement `eq:seed-variation`. Compare the weighted sum of `|v_X|` at a cube with
the same sum of the absolute values of the terms of the logarithm. -/
theorem sum_exp_card_mul_norm_exp_neg_polymerLog_sub_one_le (hD : D.IsBounded N τ)
    (hc : SeedConditions N τ α κ κ') (h : D.IsLocalData (g.seedTermBound α κ') w f)
    (P : g.Idx) :
    ∑ X ∈ domains g.num with P ∈ X, Real.exp (4 * #X) *
        ‖Complex.exp (-polymerLog (domains g.num) (fun Z ↦ D.activity w f Z) X) - 1‖ ≤
      Real.exp 1 * ∑ X ∈ domains g.num with P ∈ X, Real.exp (4 * #X) *
        ‖polymerLog (domains g.num) (fun Z ↦ D.activity w f Z) X‖ := by
  rw [mul_sum]
  refine sum_le_sum fun X _ ↦ ?_
  rw [mul_left_comm (Real.exp 1)]
  exact mul_le_mul_of_nonneg_left (norm_exp_neg_polymerLog_sub_one_le hD hc h X)
    (Real.exp_pos _).le

/-- Core `eq:cube-count` and `eq:domain-sum` as used in Supplement `eq:seed-variation`.
A weight `exp (a #X)` costs at most `a 2⁹` in the rate and `exp (a 2⁹)` in the prefactor. -/
theorem sum_exp_card_mul_norm_le_of_decay {V : Type*} [SeminormedAddCommGroup V]
    {L : Finset g.Idx → V} {a C : ℝ} (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hκ : kappaC + a * 2 ^ 9 ≤ κ)
    (hL : ∀ X ∈ domains g.num, ‖L X‖ ≤ C * Real.exp (-κ * g.linSize X)) (P : g.Idx) :
    ∑ X ∈ domains g.num with P ∈ X, Real.exp (a * #X) * ‖L X‖ ≤
      C * Real.exp (a * 2 ^ 9) * D7 := by
  have hr : kappaC ≤ κ - a * 2 ^ 9 := le_sub_iff_add_le.mpr hκ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (g.sum_exp_neg_linSize_le_D7 hr P)
    (mul_nonneg hC (Real.exp_pos _).le))
  rw [mul_sum]
  refine sum_le_sum fun X hX ↦ ?_
  have hdom := (mem_filter.mp hX).1
  refine (mul_le_mul_of_nonneg_left (hL X hdom) (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm, mul_assoc C, ← Real.exp_add, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hC
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left (g.card_le_two_pow_nine_mul
    (mem_domains.mp hdom)) ha]

/-- The second sum of Supplement `eq:seed-variation` at a cube, with the explicit bound
from Core `prop:seed-exponentiation`(iii) at the rate of `lem:operation-seeds`.
The domain sum already applies without the extra `2` of decay in the Supplement. -/
theorem sum_exp_card_mul_norm_exp_neg_polymerLog_sub_one_le_of_rate
    (hD : D.IsBounded N τ) (hc : SeedConditions N τ α (κ + kappa2 + 1) κ')
    (h : D.IsLocalData (g.seedTermBound α κ') w f) (hκ : kappaC + 4 * 2 ^ 9 ≤ κ)
    (P : g.Idx) :
    ∑ X ∈ domains g.num with P ∈ X, Real.exp (4 * #X) *
        ‖Complex.exp (-polymerLog (domains g.num) (fun Z ↦ D.activity w f Z) X) - 1‖ ≤
      Real.exp 1 * (C7 * seedEpsilon N τ (κ + kappa2 + 1) * Real.exp (4 * 2 ^ 9) * D7) := by
  refine (sum_exp_card_mul_norm_exp_neg_polymerLog_sub_one_le hD hc h P).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine sum_exp_card_mul_norm_le_of_decay (by norm_num)
    (mul_nonneg C7_pos.le (seedEpsilon_nonneg hD)) hκ (fun X _ ↦ ?_) P
  simpa only [add_sub_cancel_right] using (seed_exponentiation hD hc h).2.2.2 X

end CubeGrid

end CoreLean.WilsonLoop
