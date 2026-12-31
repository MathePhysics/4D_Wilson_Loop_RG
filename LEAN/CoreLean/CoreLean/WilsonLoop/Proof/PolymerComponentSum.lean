module

public import CoreLean.WilsonLoop.Core.LinearSizeBounds
public import CoreLean.WilsonLoop.ForMathlib.Algebra.BigOperators.PowersetBiUnion
public import CoreLean.WilsonLoop.Proof.PolymerVertexSum

/-!
# One fine-cube factor per connected component of a polymer

In [WL] `prop:rooted-sums`(iv),(v), the fine cubes `𝔜_v` of a polymer vertex are a set of cubes
of the finer grid in the polymer `M`. When `M` has several connected components and `𝔜_v` meets
each of them, the sum of `exp (-κ' #𝔜_v)` factorises over the components and each component
pays `L⁴ e^{-κ'} e^{2 #P}`. With the two cluster sums of `prop:collar-count`, every component
`P` of `M` is left with `L⁴ e^{-κ'} e^{-(r - 3) #P}`.

## Main statements

* `Finset.prod_sum_eq_sum_powerset_biUnion_of_subset`: a product over pairwise disjoint sets of
  sums over subsets of each is a sum over the subsets of the union.
* `Cubes.sum_exp_filter_inter_nonempty_eq`: the subsets of a disjoint union which meet every
  part, weighted by `exp (-κ' #y)`.
* `CubeGrid.pairwiseDisjoint_refine`, `CubeGrid.biUnion_refine`: refinement preserves disjoint
  unions.
* `Cubes.sum_polymerMajorant_le_prod_components`: the fixed-polymer sum of [WL]
  `prop:collar-count` with one factor `L⁴ e^{-κ'} e^{-(r - 3) #P}` for each component `P`.

## References

[WL] `prop:rooted-sums`(iv),(v), `eq:root-reduction`, `prop:collar-count`.
-/

@[expose] public section

open Finset Real

noncomputable section

namespace Finset

variable {α ι R : Type*} [DecidableEq ι] {S : Finset α} {r : α → Finset ι}

/-- **A product of sums over subsets of pairwise disjoint sets is a sum over subsets of the
union**: the one-family form of `Finset.prod_sum_eq_sum_powerset_biUnion`. -/
theorem prod_sum_eq_sum_powerset_biUnion_of_subset [CommSemiring R]
    (hr : (S : Set α).PairwiseDisjoint r) {T : α → Finset (Finset ι)}
    (hT : ∀ x ∈ S, ∀ P ∈ T x, P ⊆ r x) (f : α → Finset ι → R) :
    ∏ x ∈ S, ∑ P ∈ T x, f x P =
      ∑ P ∈ (S.biUnion r).powerset with ∀ x ∈ S, P ∩ r x ∈ T x,
        ∏ x ∈ S, f x (P ∩ r x) := by
  have h := prod_sum_eq_sum_powerset_biUnion (r' := fun _ ↦ (∅ : Finset ι)) hr
    (fun _ _ _ _ _ ↦ disjoint_empty_left _) (T := fun x ↦ (T x).image (·, ∅))
    (by simpa using hT) (fun x p ↦ f x p.1)
  have h₀ : S.biUnion (fun _ ↦ (∅ : Finset ι)) = ∅ :=
    not_nonempty_iff_eq_empty.1 fun h ↦ by simp [biUnion_nonempty] at h
  simp only [sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1, h₀, inter_empty] at h
  rw [h, sum_filter, sum_filter, sum_product, powerset_empty]
  simp

end Finset

namespace CoreLean.WilsonLoop

namespace Cubes

variable {α ι : Type*} [DecidableEq ι]

/-- The nonempty subsets of fine cubes, one in each connected component, of [WL]
`prop:rooted-sums`(iv): the subsets of a union of pairwise disjoint sets `r x` which meet every
`r x`, weighted by `exp (-κ' #y)`, sum to the product of the sums of the single parts. -/
theorem sum_exp_filter_inter_nonempty_eq {S : Finset α} {r : α → Finset ι}
    (hr : (S : Set α).PairwiseDisjoint r) (κ' : ℝ)
    [DecidablePred fun y : Finset ι ↦ ∀ x ∈ S, (y ∩ r x).Nonempty] :
    ∑ y ∈ (S.biUnion r).powerset with ∀ x ∈ S, (y ∩ r x).Nonempty, exp (-κ' * #y) =
      ∏ x ∈ S, ((1 + exp (-κ')) ^ #(r x) - 1) := by
  simp_rw [← sum_exp_powerset_erase_empty]
  rw [prod_sum_eq_sum_powerset_biUnion_of_subset hr fun x _ P hP ↦
    mem_powerset.1 (mem_of_mem_erase hP)]
  refine sum_congr (filter_congr fun y _ ↦ ?_) fun y hy ↦ ?_
  · simp only [mem_erase, mem_powerset, inter_subset_right, and_true, ← nonempty_iff_ne_empty]
  · have hy : y ⊆ S.biUnion r := mem_powerset.1 (mem_filter.1 hy).1
    have hcard : #y = ∑ x ∈ S, #(y ∩ r x) := by
      conv_lhs => rw [← biUnion_inter_eq_self hy]
      exact card_biUnion (hr.mono fun _ ↦ inter_subset_right)
    rw [← exp_sum, ← mul_sum, hcard, Nat.cast_sum]

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- Refinement to a finer grid keeps pairwise disjoint unions of cubes disjoint. -/
theorem pairwiseDisjoint_refine {S : Set (Finset G.Idx)} (hS : S.PairwiseDisjoint id) :
    S.PairwiseDisjoint (refine g G) := fun _ hX _ hX' hne ↦
  disjoint_left.2 fun _ hc hc' ↦ disjoint_left.1 (hS hX hX' hne) (mem_refine.1 hc)
    (mem_refine.1 hc')

/-- Refinement to a finer grid commutes with unions. -/
theorem biUnion_refine (S : Finset (Finset G.Idx)) :
    S.biUnion (refine g G) = refine g G (S.biUnion id) := by
  ext c
  simp only [mem_biUnion, mem_refine, id]

/-- A union of `k` cubes of side `L s` is the union of `L⁴ k` cubes of side `s`. -/
theorem card_refine_of_side_eq {L : ℕ} (h : G.side = L * g.side) (X : Finset G.Idx) :
    #(refine g G X) = L ^ 4 * #X := by
  rw [card_refine ⟨L, h.trans (mul_comm _ _)⟩, h, Nat.mul_div_cancel _ g.side_pos, mul_comm]

end CubeGrid

namespace Cubes

variable {n : ℕ} [NeZero n] {V : Type*}

/-- **One fine-cube factor per connected component** ([WL] `prop:rooted-sums`(iv),(v),
the remark before the factor `ω(P)`, and `prop:collar-count`): at a fixed polymer `M`, possibly
disconnected, whose fine cubes `Y v` meet every connected component of `M`, the sum of the
majorants after `eq:root-reduction` leaves each component `P` with the factor
`L⁴ e^{-κ'} e^{-(r - 3) #P}`. For connected `M` this is `sum_polymerMajorant_le`. -/
theorem sum_polymerMajorant_le_prod_components (g G : CubeGrid n)
    (M : Finset G.Idx) (s : Finset V) (Y : V → Finset g.Idx)
    (T T' : V → Finset (Multiset (Finset G.Idx)))
    (B B₀ : Multiset (Finset G.Idx) → ℝ) (L : ℕ) (ν a r c κ' : ℝ)
    (hside : G.side = L * g.side) (ha : 0 ≤ a) (hκ : (L : ℝ) ^ 4 * exp (-κ') ≤ 1)
    (hc : (6 * exp 1 + 1) * c + 1 / 800 ≤ 1)
    (kp : PolymerKPInput M B B₀ c) (data : PolymerFiber s M (CubeGrid.refine g G M) Y T T')
    (hY : ∀ v ∈ s, ∀ Q ∈ components M, (Y v ∩ CubeGrid.refine g G Q).Nonempty) :
    ∑ v ∈ s, polymerMajorant B B₀ ν a r c κ' M (Y v) (T v) (T' v) ≤
      exp (198 * ν) * a *
        ∏ Q ∈ components M, ((L : ℝ) ^ 4 * exp (-κ')) * exp (-(r - 3) * #Q) := by
  have hdisj : (components M : Set (Finset G.Idx)).PairwiseDisjoint (CubeGrid.refine g G) :=
    CubeGrid.pairwiseDisjoint_refine fun _ hX _ hX' hne ↦ disjoint_of_mem_components hX hX' hne
  have hunion : (components M).biUnion (CubeGrid.refine g G) = CubeGrid.refine g G M := by
    rw [CubeGrid.biUnion_refine, biUnion_components]
  -- the fine sets meeting every component, and their exponential sum
  have hΦ : ∑ y ∈ ((components M).biUnion (CubeGrid.refine g G)).powerset with
      ∀ Q ∈ components M, (y ∩ CubeGrid.refine g G Q).Nonempty, exp (-κ' * #y) ≤
        ∏ Q ∈ components M, (L : ℝ) ^ 4 * exp (-κ') * exp (2 * #Q) := by
    rw [sum_exp_filter_inter_nonempty_eq hdisj]
    refine prod_le_prod₀ (fun Q _ ↦ ?_) fun Q _ ↦ ?_ <;> rw [← sum_exp_powerset_erase_empty]
    · exact sum_nonneg fun _ _ ↦ (exp_pos _).le
    · exact sum_exp_powerset_erase_empty_le _ (CubeGrid.card_refine_of_side_eq hside Q).le hκ
  refine (sum_polymerMajorant_le_of_sum_exp_le ha M _ hΦ kp data fun v hv ↦
    mem_filter.2 ⟨mem_powerset.2 (hunion ▸ (data.fine v hv).2), hY v hv⟩).trans ?_
  -- distribute the remaining exponentials of `#M` over the components
  have hexp (x : ℝ) : exp (x * #M) = ∏ Q ∈ components M, exp (x * #Q) := by
    rw [← sum_card_components M, Nat.cast_sum, mul_sum, exp_sum]
  rw [hexp, hexp (2 * exp 1 * c), hexp (4 * exp 1 * c), mul_assoc _ (∏ Q ∈ _, _), mul_assoc,
    mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib, ← prod_mul_distrib]
  refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun Q _ ↦ by positivity) fun Q _ ↦ ?_)
    (by positivity)
  have hA : 0 ≤ (L : ℝ) ^ 4 * exp (-κ') := by positivity
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (component_factor_le (r := r) hc #Q) hA)
  ring

end Cubes

end CoreLean.WilsonLoop
