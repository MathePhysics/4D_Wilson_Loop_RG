module

public import Mathlib.Data.Sym.Card
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import CoreLean.WilsonLoop.ForMathlib.Data.Sym.Basic

@[expose] public section

/-!
# Sums over multisets

Two ways of reducing a sum over the multisets of a type `α` to finite sums.

* For a finite type, the multisets are graded by their cardinality (`Multiset.sigmaSymEquiv`), each
  `Sym α n` is finite, and a sum over all multisets is the sum over `n` of finite sums.
* For an arbitrary type, a nonnegative function on the multisets is summable, with sum at most
  `B`, as soon as its restrictions to the multisets of every finite subset of `α` are (exhaustion
  by finite sets).

## Main statements

* `Multiset.tsum_eq_tsum_sum_sym`: `Σ'_s f s = Σ'_n Σ_{s : Sym α n} f s` for a summable `f`.
* `Multiset.summable_of_summable_sum_sym`: a nonnegative `f` whose sums over the `Sym α n` form a
  summable sequence is summable; `Multiset.summable_of_sum_sym_succ_le`,
  `Multiset.tsum_le_of_sum_sym_succ_le`: the case of sums over the `Sym α (n + 1)` bounded by a
  summable sequence `b`, with `Σ'_s f s ≤ Σ' b` if `f 0 = 0`.
* `Multiset.summable_of_tsum_map_val_le`, `Multiset.tsum_le_of_tsum_map_val_le`: exhaustion by
  finite sets.

A Mathlib candidate, for `Mathlib/Topology/Algebra/InfiniteSum/`. These are used for the cluster
expansion of a hard-core gas, whose clusters are multisets of polymers
(`CoreLean.WilsonLoop.HardCoreGas`).
-/

open Finset

namespace Multiset

variable {α : Type*}

/-! ### Multisets of a finite type, graded by cardinality -/

section Fintype

variable [Fintype α] [DecidableEq α]

/-- A summable function on the multisets of a finite type sums to the sum over the cardinalities
`n` of its finite sums over `Sym α n`. -/
theorem tsum_eq_tsum_sum_sym {M : Type*} [AddCommGroup M] [UniformSpace M] [IsUniformAddGroup M]
    [CompleteSpace M] [T0Space M] {f : Multiset α → M} (hf : Summable f) :
    ∑' s, f s = ∑' n, ∑ s : Sym α n, f s := by
  have hσ : Summable fun p => f (sigmaSymEquiv p) := sigmaSymEquiv.summable_iff.2 hf
  rw [← sigmaSymEquiv.tsum_eq, hσ.tsum_sigma]
  exact tsum_congr fun n => tsum_fintype _

/-- A nonnegative function on the multisets of a finite type whose sums over the `Sym α n` form a
summable sequence is summable. -/
theorem summable_of_summable_sum_sym {f : Multiset α → ℝ} (hf : ∀ s, 0 ≤ f s)
    (h : Summable fun n => ∑ s : Sym α n, f s) : Summable f :=
  sigmaSymEquiv.summable_iff.1 <| (summable_sigma_of_nonneg fun _ => hf _).2
    ⟨fun _ => (hasSum_fintype _).summable, h.congr fun _ => (tsum_fintype _).symm⟩

/-- A nonnegative function on the multisets of a finite type whose sums over the `Sym α (n + 1)`
are bounded by a summable sequence is summable. -/
theorem summable_of_sum_sym_succ_le {f : Multiset α → ℝ} (hf : ∀ s, 0 ≤ f s) {b : ℕ → ℝ}
    (hb : Summable b) (h : ∀ n, ∑ s : Sym α (n + 1), f s ≤ b n) : Summable f := by
  have hs : Summable fun n => ∑ s : Sym α (n + 1), f s :=
    hb.of_nonneg_of_le (fun n => Finset.sum_nonneg fun s _ => hf s) h
  exact summable_of_summable_sum_sym hf ((summable_nat_add_iff 1).1 hs)

/-- A nonnegative function on the multisets of a finite type which vanishes at `0` and whose sums
over the `Sym α (n + 1)` are bounded by a summable sequence `b` has sum at most `Σ' b`. -/
theorem tsum_le_of_sum_sym_succ_le {f : Multiset α → ℝ} (hf : ∀ s, 0 ≤ f s) (h0 : f 0 = 0)
    {b : ℕ → ℝ} (hb : Summable b) (h : ∀ n, ∑ s : Sym α (n + 1), f s ≤ b n) :
    ∑' s, f s ≤ ∑' n, b n := by
  have hs : Summable fun n => ∑ s : Sym α (n + 1), f s :=
    hb.of_nonneg_of_le (fun n => Finset.sum_nonneg fun s _ => hf s) h
  have hs' : Summable fun n => ∑ s : Sym α n, f s := (summable_nat_add_iff 1).1 hs
  have h0' : ∑ s : Sym α 0, f s = 0 :=
    Finset.sum_eq_zero fun s _ => by rw [Sym.eq_nil_of_card_zero s, Sym.coe_nil, h0]
  rw [tsum_eq_tsum_sum_sym (summable_of_summable_sum_sym hf hs'), hs'.tsum_eq_zero_add, h0',
    zero_add]
  exact hs.tsum_le_tsum h hb

end Fintype

/-! ### Exhaustion by finite sets -/

section Exhaustion

variable {f : Multiset α → ℝ} {B : ℝ}

/-- The finite sums of a function whose restrictions to the multisets of the finite subsets of `α`
have sums at most `B` are at most `B`. -/
private lemma sum_le_of_tsum_map_val_le (hf : ∀ s, 0 ≤ f s)
    (hs : ∀ t : Finset α, Summable fun s : Multiset t => f (s.map (↑)))
    (hB : ∀ t : Finset α, ∑' s : Multiset t, f (s.map (↑)) ≤ B) (u : Finset (Multiset α)) :
    ∑ s ∈ u, f s ≤ B := by
  classical
  set t := u.biUnion toFinset
  have hinj : Function.Injective (map ((↑) : t → α)) := map_injective Subtype.val_injective
  rw [← Finset.sum_preimage _ u hinj.injOn f fun s hs hr => (hr ?_).elim]
  · exact ((hs t).sum_le_tsum _ fun s _ => hf _).trans (hB t)
  · have hst : ∀ x ∈ s, x ∈ t := fun x hx => mem_biUnion.2 ⟨s, hs, mem_toFinset.2 hx⟩
    lift s to Multiset t using hst
    exact ⟨s, rfl⟩

/-- **Exhaustion by finite sets**: a nonnegative function on the multisets of `α` whose
restrictions to the multisets of every finite subset of `α` are summable with sums at most `B` is
summable. -/
theorem summable_of_tsum_map_val_le (hf : ∀ s, 0 ≤ f s)
    (hs : ∀ t : Finset α, Summable fun s : Multiset t => f (s.map (↑)))
    (hB : ∀ t : Finset α, ∑' s : Multiset t, f (s.map (↑)) ≤ B) : Summable f :=
  summable_of_sum_le hf (sum_le_of_tsum_map_val_le hf hs hB)

/-- **Exhaustion by finite sets**, the bound: under the hypotheses of
`Multiset.summable_of_tsum_map_val_le`, `Σ'_s f s ≤ B`. -/
theorem tsum_le_of_tsum_map_val_le (hf : ∀ s, 0 ≤ f s)
    (hs : ∀ t : Finset α, Summable fun s : Multiset t => f (s.map (↑)))
    (hB : ∀ t : Finset α, ∑' s : Multiset t, f (s.map (↑)) ≤ B) : ∑' s, f s ≤ B :=
  Real.tsum_le_of_sum_le hf (sum_le_of_tsum_map_val_le hf hs hB)

end Exhaustion

end Multiset
