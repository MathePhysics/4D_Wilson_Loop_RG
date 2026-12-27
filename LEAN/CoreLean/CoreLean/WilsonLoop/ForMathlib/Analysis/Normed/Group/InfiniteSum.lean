module

public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# The difference of two series matched by an injection

For an injection `m : α → β`, a summable family `f` on `β` splits as its sum along `m` and its sum
off the range of `m` (`Summable.tsum_comp_add_tsum_compl_range`).  Hence, for absolutely summable
families `f` on `β` and `g` on `α`,
`‖∑ f - ∑ g‖ ≤ ∑_a ‖f (m a) - g a‖ + ∑_{b ∉ range m} ‖f b‖`
(`norm_tsum_sub_tsum_le_of_injective`): the two series differ by the differences of the matched
pairs and the unmatched terms.

Mathlib candidates, for `Mathlib/Analysis/Normed/Group/InfiniteSum.lean`.
-/

@[expose] public section

open Set

variable {α β E : Type*}

/-- A summable family splits as its sum along an injection `m` and its sum off the range of `m`:
`∑_a f (m a) + ∑_{b ∉ range m} f b = ∑ f`. -/
theorem Summable.tsum_comp_add_tsum_compl_range [AddCommGroup E] [UniformSpace E]
    [IsUniformAddGroup E] [CompleteSpace E] [T2Space E] {f : β → E} (hf : Summable f)
    {m : α → β} (hm : Function.Injective m) :
    ∑' a, f (m a) + ∑' b : ↥(range m)ᶜ, f b = ∑' b, f b := by
  rw [← tsum_range f hm]
  exact (hf.subtype _).tsum_add_tsum_compl (hf.subtype _)

/-- **The difference of two series matched by an injection**: for an injection `m : α → β` and
absolutely summable families `f` on `β` and `g` on `α`,
`‖∑ f - ∑ g‖ ≤ ∑_a ‖f (m a) - g a‖ + ∑_{b ∉ range m} ‖f b‖`. -/
theorem norm_tsum_sub_tsum_le_of_injective [NormedAddCommGroup E] [CompleteSpace E]
    {m : α → β} (hm : Function.Injective m) {f : β → E} {g : α → E}
    (hf : Summable fun b ↦ ‖f b‖) (hg : Summable fun a ↦ ‖g a‖) :
    ‖∑' b, f b - ∑' a, g a‖ ≤ ∑' a, ‖f (m a) - g a‖ + ∑' b : ↥(range m)ᶜ, ‖f b‖ := by
  have hfm : Summable fun a ↦ ‖f (m a)‖ := hf.comp_injective hm
  have hd : Summable fun a ↦ ‖f (m a) - g a‖ :=
    (hfm.add hg).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le _ _
  rw [← hf.of_norm.tsum_comp_add_tsum_compl_range hm, add_sub_right_comm,
    ← hfm.of_norm.tsum_sub hg.of_norm]
  exact (norm_add_le _ _).trans (add_le_add (norm_tsum_le_tsum_norm hd)
    (norm_tsum_le_tsum_norm (hf.subtype _)))
