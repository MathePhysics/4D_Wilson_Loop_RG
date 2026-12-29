module

public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# `PiLp` is spanned by the single vectors; its norm is monotone in the coordinates

Every `x : PiLp p β` is the sum `∑ i, single p i (x i)` of its single vectors (`PiLp.sum_single`),
so two additive maps out of `PiLp p β` which agree on the single vectors agree
(`PiLp.addMonoidHom_ext`, `PiLp.continuousLinearMap_ext`).  These are the `PiLp` forms of
`Finset.univ_sum_single` and `AddMonoidHom.functions_ext`.  The norm of `PiLp p β`, `1 ≤ p`, is
monotone in the norms of the coordinates (`PiLp.norm_le_norm_of_forall_norm_apply_le`).  Mathlib
candidates, for `Mathlib/Analysis/Normed/Lp/PiLp.lean`.
-/

@[expose] public section

namespace PiLp

variable {ι : Type*} [DecidableEq ι] {p : ENNReal} {β : ι → Type*}

/-- Every vector of `PiLp p β` is the sum of its single vectors. -/
theorem sum_single [Fintype ι] [∀ i, AddCommGroup (β i)] (x : PiLp p β) :
    ∑ i, single p i (x i) = x := by
  ext j
  simp [WithLp.ofLp_sum]

/-- Two additive maps out of `PiLp p β` which agree on the single vectors are equal. -/
theorem addMonoidHom_ext [Finite ι] [∀ i, AddCommGroup (β i)] {M : Type*} [AddCommMonoid M]
    {f g : PiLp p β →+ M} (h : ∀ i (a : β i), f (single p i a) = g (single p i a)) : f = g := by
  have := Fintype.ofFinite ι
  ext x
  rw [← sum_single x, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h i (x i)

/-- Two continuous linear maps out of `PiLp p β` which agree on the single vectors are equal. -/
theorem continuousLinearMap_ext [Finite ι] {R : Type*} [Semiring R]
    [∀ i, SeminormedAddCommGroup (β i)] [∀ i, Module R (β i)] {M : Type*} [TopologicalSpace M]
    [AddCommMonoid M] [Module R M] {f g : PiLp p β →L[R] M}
    (h : ∀ i (a : β i), f (single p i a) = g (single p i a)) : f = g :=
  ContinuousLinearMap.coe_injective <| LinearMap.toAddMonoidHom_injective <|
    addMonoidHom_ext (f := (f : PiLp p β →ₗ[R] M).toAddMonoidHom) h

omit [DecidableEq ι] in
/-- **The norm of `PiLp p β` is monotone in the norms of the coordinates**, `1 ≤ p`. -/
theorem norm_le_norm_of_forall_norm_apply_le [Fact (1 ≤ p)] [Fintype ι]
    [∀ i, SeminormedAddCommGroup (β i)] {x y : PiLp p β} (h : ∀ i, ‖x.ofLp i‖ ≤ ‖y.ofLp i‖) :
    ‖x‖ ≤ ‖y‖ := by
  rcases p.dichotomy with rfl | hp
  · rw [norm_eq_ciSup, norm_eq_ciSup]
    exact ciSup_mono (Set.finite_range _).bddAbove h
  · have hp₀ : 0 < p.toReal := by linarith
    rw [norm_eq_sum hp₀, norm_eq_sum hp₀]
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ by positivity)
      (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    exact Real.rpow_le_rpow (norm_nonneg _) (h i) hp₀.le

end PiLp
