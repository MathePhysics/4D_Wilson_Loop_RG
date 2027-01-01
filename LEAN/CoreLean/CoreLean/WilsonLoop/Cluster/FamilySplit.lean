module

public import CoreLean.WilsonLoop.Cluster.WeightSums
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Indicator

/-!
# Splitting the activities of a hard-core gas

## Main statements

* `HardCoreGas.hasSum_compat_sum_powerset` sums the multilinear split over families. Each
  deviation family contributes its word times the partition function compatible with it.
* `HardCoreGas.partitionFunction_withActivity_indicator_compl` removes any set of polymers.
  For those incompatible with a given set, `HardCoreGas.partitionFunction_compatibleWith_eq_mul_exp`
  gives the interaction factor.
* `HardCoreGas.partitionFunction_comap_subtype_of_activity_eq_zero` restricts the polymer type
  to a subtype containing the support of the activities.
  `HardCoreGas.partitionFunction_comap_subtype_eq_mul_exp` evaluates the partition function
  of an arbitrary subtype by removing the clusters that leave the subtype.
* `HardCoreGas.exists_kp_of_comap_subtype` extends a Kotecký–Preiss estimate from
  a subtype containing all polymers with nonzero activity.

## Implementation notes

The two parts of a family are disjoint finite sets. Absolute convergence on pairs permits
summing first over either the union or the deviation family. The cluster expansion enters
only when evaluating the ratio of partition functions.

## References

* [WL] `sec:flat-part`, `eq:multilinear-split`, `eq:exact-factorisation`, `eq:interaction-ratio`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop.HardCoreGas

variable {Q E : Type*} (G : HardCoreGas Q) [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Absolute convergence on disjoint pairs whose union is a family
([WL] `eq:exact-factorisation`). The scalar activities and the deviation words on families
are assumed absolutely summable here (expected from `eq:size-bound`). -/
theorem summable_norm_compat_disjoint [DecidableEq Q] (y : Finset Q → E)
    (hc : Summable fun q ↦ ‖G.activity q‖)
    (hy : Summable ({D | Cluster.Compat G.Incompatible D}.indicator fun D ↦ ‖y D‖)) :
    Summable fun p : Finset Q × Finset Q ↦
      ‖{S | Cluster.Compat G.Incompatible (p.1 ∪ S) ∧ Disjoint p.1 S}.indicator
        (fun S ↦ ∏ q ∈ S, G.activity q) p.2 • y p.1‖ := by
  have hp := summable_finsetProd_of_summable_nonneg (fun q ↦ norm_nonneg _) hc
  have hpair := hy.mul_of_nonneg hp
    (fun D ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)
    (fun S ↦ prod_nonneg fun _ _ ↦ norm_nonneg _)
  refine (hpair.indicator
    {p | Cluster.Compat G.Incompatible (p.1 ∪ p.2) ∧ Disjoint p.1 p.2}).congr ?_
  rintro ⟨D, S⟩
  by_cases h : Cluster.Compat G.Incompatible (D ∪ S) ∧ Disjoint D S
  · have hD : Cluster.Compat G.Incompatible D :=
      (Cluster.compat_iff_pairwise.mp h.1).mono (by simp)
    simp [Set.indicator, h, hD, norm_smul, norm_prod, mul_comm]
  · simp [Set.indicator, h]

/-- Sum [WL] `eq:multilinear-split` over families to obtain `eq:exact-factorisation` with
the compatible partition function as coefficient, including the empty deviation family.
The words may take values in any complex Banach space. Absolute summability of the activities
and of the words on families is assumed here (expected from `eq:size-bound`). -/
theorem hasSum_compat_sum_powerset [DecidableEq Q] [CompleteSpace E] (y : Finset Q → E)
    (hc : Summable fun q ↦ ‖G.activity q‖)
    (hy : Summable ({D | Cluster.Compat G.Incompatible D}.indicator fun D ↦ ‖y D‖)) :
    HasSum (fun F ↦ {F | Cluster.Compat G.Incompatible F}.indicator
        (fun F ↦ ∑ D ∈ F.powerset, (∏ q ∈ F \ D, G.activity q) • y D) F)
      (∑' D, {D | Cluster.Compat G.Incompatible D}.indicator
        (fun D ↦ (G.compatibleWith D).partitionFunction • y D) D) := by
  let f : Finset Q × Finset Q → E := fun p ↦
    {S | Cluster.Compat G.Incompatible (p.1 ∪ S) ∧ Disjoint p.1 S}.indicator
      (fun S ↦ ∏ q ∈ S, G.activity q) p.2 • y p.1
  have hf : Summable f := (G.summable_norm_compat_disjoint y hc hy).of_norm
  -- Recover the family by taking the union of the two parts.
  let e : (Σ F : Finset Q, ↥F.powerset) → Finset Q × Finset Q :=
    fun p ↦ (p.2.1, p.1 \ p.2.1)
  have he : Function.Injective e := by
    rintro ⟨F, D, hD⟩ ⟨F', D', hD'⟩ h
    simp only [e, Prod.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    have : F = F' := by
      rw [← union_sdiff_of_subset (mem_powerset.mp hD), h,
        union_sdiff_of_subset (mem_powerset.mp hD')]
    subst F'
    rfl
  have hsupp : Function.support f ⊆ Set.range e := by
    rintro ⟨D, S⟩ h
    have hDS : Cluster.Compat G.Incompatible (D ∪ S) ∧ Disjoint D S := by
      by_contra hn
      apply h
      dsimp only [f]
      rw [Set.indicator_of_notMem (by exact hn), zero_smul]
    exact ⟨⟨D ∪ S, D, mem_powerset.mpr subset_union_left⟩,
      by simp [e, union_sdiff_cancel_left hDS.2]⟩
  refine HasSum.sigma (f := f ∘ e) ?_ fun F ↦ ?_
  · refine (hf.comp_injective he).hasSum_iff.mpr ((he.tsum_eq hsupp).trans ?_)
    rw [hf.tsum_prod]
    refine tsum_congr fun D ↦ ?_
    by_cases hD : Cluster.Compat G.Incompatible D
    · rw [Set.indicator_of_mem (by exact hD), G.partitionFunction_compatibleWith_of_compat hD,
        ← Summable.tsum_smul_const]
      exact (summable_finsetProd_of_summable_norm hc).indicator _
    · rw [Set.indicator_of_notMem (by exact hD)]
      refine (tsum_congr fun S ↦ ?_).trans tsum_zero
      have hn : ¬ (Cluster.Compat G.Incompatible (D ∪ S) ∧ Disjoint D S) :=
        fun h ↦ hD ((Cluster.compat_iff_pairwise.mp h.1).mono (by simp))
      dsimp only [f]
      rw [Set.indicator_of_notMem (by exact hn), zero_smul]
  · refine (hasSum_fintype _).summable.hasSum_iff.mpr ?_
    rw [tsum_fintype]
    symm
    by_cases hF : Cluster.Compat G.Incompatible F
    · rw [Set.indicator_of_mem (by exact hF), ← Finset.sum_coe_sort]
      refine sum_congr rfl fun D _ ↦ ?_
      simp [f, e, Set.indicator, union_sdiff_of_subset (mem_powerset.mp D.2),
        disjoint_sdiff, hF]
    · rw [Set.indicator_of_notMem (by exact hF)]
      refine (sum_eq_zero fun D _ ↦ ?_).symm
      simp [f, e, Set.indicator, union_sdiff_of_subset (mem_powerset.mp D.2), hF]

/-- The sum identity of [WL] `eq:exact-factorisation` before extracting the common
partition function, with the absolute summability assumptions of
`hasSum_compat_sum_powerset` (expected from `eq:size-bound`). -/
theorem tsum_compat_sum_powerset [DecidableEq Q] [CompleteSpace E] (y : Finset Q → E)
    (hc : Summable fun q ↦ ‖G.activity q‖)
    (hy : Summable ({D | Cluster.Compat G.Incompatible D}.indicator fun D ↦ ‖y D‖)) :
    ∑' F, {F | Cluster.Compat G.Incompatible F}.indicator
        (fun F ↦ ∑ D ∈ F.powerset, (∏ q ∈ F \ D, G.activity q) • y D) F =
      ∑' D, {D | Cluster.Compat G.Incompatible D}.indicator
        (fun D ↦ (G.compatibleWith D).partitionFunction • y D) D :=
  (G.hasSum_compat_sum_powerset y hc hy).tsum_eq

/-- Removing the polymers in any set `R` subtracts the weights of the clusters meeting `R`
from the exponent ([WL] `eq:interaction-ratio`). The Kotecký–Preiss bound and summable
weighted majorant are assumed here (expected from `lem:root-bound`). -/
theorem partitionFunction_withActivity_indicator_compl {w a : Q → ℝ}
    (hc : ∀ q, ‖G.activity q‖ ≤ w q) (hKP : G.KP w a)
    (hs : Summable fun q ↦ w q * Real.exp (a q)) (R : Set Q) :
    (G.withActivity (Rᶜ.indicator G.activity)).partitionFunction = G.partitionFunction *
      Complex.exp (-∑' Γ, {Γ : Multiset Q | ∃ q ∈ Γ, q ∈ R}.indicator G.clusterWeight Γ) := by
  have hc' : ∀ q, ‖(G.withActivity (Rᶜ.indicator G.activity)).activity q‖ ≤ w q :=
    fun q ↦ (norm_indicator_le_norm_self _ _).trans (hc q)
  have hΦ := (G.summable_norm_clusterWeight hc hKP hs).of_norm
  rw [← G.exp_tsum_clusterWeight hc hKP hs, ← Complex.exp_add,
    ← (G.withActivity _).exp_tsum_clusterWeight hc' hKP hs,
    ← sub_eq_add_neg, ← hΦ.tsum_sub (hΦ.indicator _)]
  refine congrArg _ (tsum_congr fun Γ ↦ ?_)
  by_cases h : ∃ q ∈ Γ, q ∈ R
  · rw [Set.indicator_of_mem (by exact h), sub_self]
    obtain ⟨q, hq, hR⟩ := h
    exact clusterWeight_eq_zero_of_mem _ hq (Set.indicator_of_notMem (by simpa using hR) _)
  · rw [Set.indicator_of_notMem (by exact h), sub_zero, clusterWeight_withActivity]
    have heq : Γ.map (Rᶜ.indicator G.activity) = Γ.map G.activity :=
      Multiset.map_congr rfl fun q hq ↦ Set.indicator_of_mem (s := Rᶜ)
        (fun hR ↦ h ⟨q, hq, hR⟩) _
    rw [heq]
    rfl

/-- In [WL] `eq:reference-partition`, restricting to any subtype outside which the
activities vanish preserves the partition function, even without a summability hypothesis. -/
theorem partitionFunction_comap_subtype_of_activity_eq_zero (p : Q → Prop)
    (h : ∀ q, ¬p q → G.activity q = 0) :
    (G.comap ((↑) : {q // p q} → Q)).partitionFunction = G.partitionFunction := by
  classical
  rw [partitionFunction, partitionFunction,
    ← (map_injective (Function.Embedding.subtype p)).tsum_eq fun S hS ↦ ?_]
  · exact tsum_congr fun S ↦ G.familyWeight_comap_subtype S
  · have hp : ∀ q ∈ S, p q := by
      intro q hq
      by_contra hn
      apply hS
      by_cases hc : Cluster.Compat G.Incompatible S
      · rw [G.familyWeight_of_compat hc]
        exact prod_eq_zero hq (h q hn)
      · exact G.familyWeight_of_not_compat hc
    exact ⟨S.subtype p, subtype_map_of_mem hp⟩

/-- Extend the Kotecký–Preiss estimate from any subtype containing the support of the
activities ([WL] `lem:reference-gas-term`, `eq:interaction-ratio`). Outside the subtype
one can take the total weighted mass as the bound on the incompatible sum. -/
theorem exists_kp_of_comap_subtype {Q : Type*} (H : HardCoreGas Q)
    (S : Set Q) (hS : ∀ q, q ∉ S → H.activity q = 0) {w r : S → ℝ}
    (hc : ∀ q : S, ‖H.activity q‖ ≤ w q) (hKP : (H.comap Subtype.val).KP w r)
    (hs : Summable fun q ↦ w q * Real.exp (r q)) :
    ∃ b : Q → ℝ, H.KP (fun q ↦ ‖H.activity q‖) b ∧
      Summable fun q ↦ ‖H.activity q‖ * Real.exp (b q) := by
  classical
  let m (q : S) := ‖H.activity q‖ * Real.exp (r q)
  let b (q : Q) := if h : q ∈ S then r ⟨q, h⟩ else ∑' p, m p
  let f (q : Q) := ‖H.activity q‖ * Real.exp (b q)
  have hf (q : S) : f q = m q := by simp [f, b, q.2, m]
  have hz (q : Q) (h : q ∉ S) : f q = 0 := by simp [f, hS q h]
  -- Off the support the choice of bound has no effect on the weighted activity.
  have hsum : Summable f := by
    refine (Subtype.val_injective (p := (· ∈ S))).summable_iff
      (fun q h ↦ hz q fun hq ↦ h ⟨⟨q, hq⟩, rfl⟩) |>.mp ?_
    refine hs.of_nonneg_of_le (fun _ ↦ by dsimp [f]; positivity) fun q ↦ ?_
    rw [Function.comp_apply, hf]
    exact mul_le_mul_of_nonneg_right (hc q) (Real.exp_pos _).le
  refine ⟨b, fun q ↦ ⟨hsum.subtype _, ?_⟩, hsum⟩
  change ∑' p : {p // H.Incompatible p q}, f p ≤ b q
  by_cases hq : q ∈ S
  · have hk := hKP.mono (fun p ↦ norm_nonneg (H.activity p)) hc
    rw [show b q = r ⟨q, hq⟩ from dite_eq_left hq]
    refine le_trans (le_of_eq ?_) (hk ⟨q, hq⟩).2
    change _ = ∑' p : {p : S // H.Incompatible p q}, m p
    simp_rw [← hf]
    rw [tsum_subtype_subtype S (fun p ↦ H.Incompatible p q) f]
    refine (_root_.tsum_subtype {p | H.Incompatible p q} f).trans (tsum_congr fun p ↦ ?_)
    by_cases hp : p ∈ S
    · simp [Set.indicator, hp]
    · simp [Set.indicator, hp, hz p hp]
  · refine (Summable.tsum_subtype_le f {p | H.Incompatible p q}
      (fun p ↦ by dsimp [f]; positivity) hsum).trans_eq ?_
    rw [show b q = ∑' p, m p from dite_eq_right hq]
    simp_rw [← hf]
    rw [_root_.tsum_subtype]
    exact tsum_congr fun p ↦ by
      by_cases hp : p ∈ S <;> simp [hp, hz]

/-- The subgas on the polymers satisfying `p` loses precisely the terms of clusters leaving
the subtype in the exponent ([WL] `eq:interaction-ratio`). The Kotecký–Preiss bound and
summable weighted majorant on the full gas are assumed here (expected from `lem:root-bound`). -/
theorem partitionFunction_comap_subtype_eq_mul_exp {w a : Q → ℝ}
    (hc : ∀ q, ‖G.activity q‖ ≤ w q) (hKP : G.KP w a)
    (hs : Summable fun q ↦ w q * Real.exp (a q)) (p : Q → Prop) :
    (G.comap ((↑) : {q // p q} → Q)).partitionFunction = G.partitionFunction *
      Complex.exp (-∑' Γ, {Γ : Multiset Q | ∃ q ∈ Γ, ¬p q}.indicator G.clusterWeight Γ) := by
  let H := G.withActivity ({q | p q}.indicator G.activity)
  have h : H.comap ((↑) : {q // p q} → Q) = G.comap Subtype.val := by
    ext1
    · rfl
    · funext q
      exact Set.indicator_of_mem (s := {q | p q}) q.2 _
  rw [← h, H.partitionFunction_comap_subtype_of_activity_eq_zero p]
  · simpa [H] using
      G.partitionFunction_withActivity_indicator_compl hc hKP hs {q | p q}ᶜ
  · intro q hq
    exact Set.indicator_of_notMem (s := {q | p q}) hq _

/-- [WL] `eq:interaction-ratio` in multiplicative form for any set `D`. The exponent counts
each cluster incompatible with a member of `D` once. The Kotecký–Preiss bound and summable
weighted majorant are assumed here (expected from `lem:root-bound`). -/
theorem partitionFunction_compatibleWith_eq_mul_exp {w a : Q → ℝ}
    (hc : ∀ q, ‖G.activity q‖ ≤ w q) (hKP : G.KP w a)
    (hs : Summable fun q ↦ w q * Real.exp (a q)) (D : Set Q) :
    (G.compatibleWith D).partitionFunction = G.partitionFunction *
      Complex.exp (-∑' Γ, {Γ : Multiset Q | ∃ q ∈ Γ, ∃ d ∈ D, G.Incompatible q d}.indicator
        G.clusterWeight Γ) := by
  rw [partitionFunction_compatibleWith_eq_comap,
    G.partitionFunction_comap_subtype_eq_mul_exp hc hKP hs]
  simp

end CoreLean.WilsonLoop.HardCoreGas
