module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Algebra.Order.Group.Indicator

/-!
# The difference of two fibrewise sums matched by injections

Let `π : α → β` and `σ : α' → β'` group two absolutely summable families `g` on `α` and `f` on `α'`
into their sums over the fibres, `F b = ∑_{π a = b} g a` and `G b' = ∑_{σ a' = b'} f a'`, and let
injections `m' : α → α'` and `m : β → β'` match them, `σ ∘ m' = m ∘ π`.  Then
`‖G (m b) - F b‖` is at most the differences `‖f (m' a) - g a‖` over the fibre of `b` and the
norms of `f` on the indices of the fibre of `m b` off the range of `m'`
(`norm_tsum_fiber_sub_tsum_fiber_le`), and summed over a set `S` of indices `b`
(`summable_and_tsum_indicator_norm_tsum_fiber_sub_le`).

Mathlib candidates, for `Mathlib/Analysis/Normed/Group/InfiniteSum.lean`.
-/

@[expose] public section

open Set

variable {α α' β β' E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
  {π : α → β} {σ : α' → β'} {m' : α → α'} {m : β → β'}

/-- **The difference of two sums over fibres matched by injections**: for `σ ∘ m' = m ∘ π`, `m`
injective and `m'` injective, and absolutely summable families `f` on `α'` and `g` on `α`, the sum
of `f` over the fibre of `m b` and that of `g` over the fibre of `b` differ by at most the
differences `‖f (m' a) - g a‖` over the fibre of `b` and the norms of `f` on the fibre of `m b` off
the range of `m'` (`norm_tsum_sub_tsum_le_of_injective` on the fibres). -/
theorem norm_tsum_fiber_sub_tsum_fiber_le (hcomm : ∀ a, σ (m' a) = m (π a))
    (hm' : Function.Injective m') (hm : Function.Injective m) {f : α' → E} {g : α → E}
    (hf : Summable fun a' ↦ ‖f a'‖) (hg : Summable fun a ↦ ‖g a‖) (b : β) :
    ‖∑' a' : σ ⁻¹' {m b}, f a' - ∑' a : π ⁻¹' {b}, g a‖ ≤
      ∑' a : π ⁻¹' {b}, ‖f (m' a) - g a‖ +
        ∑' a' : σ ⁻¹' {m b}, (range m')ᶜ.indicator (fun a' ↦ ‖f a'‖) a' := by
  -- `m'` maps the fibre of `b` into the fibre of `m b`
  let μ : π ⁻¹' {b} → σ ⁻¹' {m b} := fun a ↦
    ⟨m' a, by rw [mem_preimage, hcomm, mem_singleton_iff.1 a.2]; rfl⟩
  have hμ : Function.Injective μ := fun a₁ a₂ h ↦
    Subtype.ext (hm' (congrArg Subtype.val h))
  -- an index of the fibre of `m b` in the range of `m'` is in the range of `μ`
  have hrange : ∀ a' : σ ⁻¹' {m b}, a' ∈ range μ ↔ a'.1 ∈ range m' := fun a' ↦
    ⟨fun ⟨a, ha⟩ ↦ ⟨a, congrArg Subtype.val ha⟩, fun ⟨a, ha⟩ ↦ by
      have hb : π a = b := hm (by rw [← hcomm, ha]; exact a'.2)
      exact ⟨⟨a, hb⟩, Subtype.ext ha⟩⟩
  refine (norm_tsum_sub_tsum_le_of_injective hμ (hf.subtype _) (hg.subtype _)).trans
    (add_le_add_right (le_of_eq ?_) _)
  rw [tsum_subtype (range μ)ᶜ fun a' ↦ ‖f a'‖]
  refine tsum_congr fun a' ↦ ?_
  by_cases h : a'.1 ∈ range m'
  · rw [indicator_of_notMem (not_not.2 ((hrange a').2 h)), indicator_of_notMem (not_not.2 h)]
  · rw [indicator_of_mem (mt (hrange a').1 h), indicator_of_mem h]

/-- **The differences of two sums over fibres matched by injections, summed over a set `S`**: for
`σ ∘ m' = m ∘ π` with `m` and `m'` injective and absolutely summable families `f` on `α'` and `g`
on `α`, the norms of the differences of the sums of `f` over the fibres of `m b` and of `g` over
the fibres of `b ∈ S` are summable, with sum at most the differences `‖f (m' a) - g a‖` over
`π ⁻¹ S` and the norms of `f` over the indices of `σ ⁻¹ (m S)` off the range of `m'`. -/
theorem summable_and_tsum_indicator_norm_tsum_fiber_sub_le (hcomm : ∀ a, σ (m' a) = m (π a))
    (hm' : Function.Injective m') (hm : Function.Injective m) {f : α' → E} {g : α → E}
    (hf : Summable fun a' ↦ ‖f a'‖) (hg : Summable fun a ↦ ‖g a‖) (S : Set β) :
    Summable (S.indicator fun b ↦ ‖∑' a' : σ ⁻¹' {m b}, f a' - ∑' a : π ⁻¹' {b}, g a‖) ∧
      ∑' b, S.indicator (fun b ↦ ‖∑' a' : σ ⁻¹' {m b}, f a' - ∑' a : π ⁻¹' {b}, g a‖) b ≤
        ∑' a, (π ⁻¹' S).indicator (fun a ↦ ‖f (m' a) - g a‖) a +
          ∑' a', (σ ⁻¹' (m '' S) \ range m').indicator (fun a' ↦ ‖f a'‖) a' := by
  set u : α → ℝ := (π ⁻¹' S).indicator fun a ↦ ‖f (m' a) - g a‖
  set v : α' → ℝ := (σ ⁻¹' (m '' S) \ range m').indicator fun a' ↦ ‖f a'‖
  have hu : Summable u := (((hf.comp_injective hm').add hg).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun _ ↦ norm_sub_le _ _).indicator _
  have hv : Summable v := hf.indicator _
  have hu₀ : ∀ a, 0 ≤ u a := indicator_nonneg fun _ _ ↦ norm_nonneg _
  have hv₀ : ∀ a', 0 ≤ v a' := indicator_nonneg fun _ _ ↦ norm_nonneg _
  -- the sums of `u` and `v` over the fibres
  set U : β → ℝ := fun b ↦ ∑' a : π ⁻¹' {b}, u a
  set V : β' → ℝ := fun b' ↦ ∑' a' : σ ⁻¹' {b'}, v a'
  have hU := hu.hasSum.tsum_fiberwise π
  have hV := hv.hasSum.tsum_fiberwise σ
  have hV₀ : ∀ b', 0 ≤ V b' := fun _ ↦ tsum_nonneg fun _ ↦ hv₀ _
  have hVm : Summable (V ∘ m) := hV.summable.comp_injective hm
  -- on `S`, the bound of one fibre
  have hb : ∀ b, S.indicator (fun b ↦ ‖∑' a' : σ ⁻¹' {m b}, f a' - ∑' a : π ⁻¹' {b}, g a‖) b ≤
      U b + V (m b) := fun b ↦ by
    by_cases hbS : b ∈ S
    · rw [indicator_of_mem hbS]
      refine (norm_tsum_fiber_sub_tsum_fiber_le hcomm hm' hm hf hg b).trans
        (add_le_add (le_of_eq (tsum_congr fun a ↦ ?_)) (le_of_eq (tsum_congr fun a' ↦ ?_)))
      · have ha : (a : α) ∈ π ⁻¹' S := mem_preimage.2 ((mem_singleton_iff.1 a.2).symm ▸ hbS)
        exact (indicator_of_mem ha fun a ↦ ‖f (m' a) - g a‖).symm
      · have hσ : σ a' ∈ m '' S := ⟨b, hbS, (mem_singleton_iff.1 a'.2).symm⟩
        by_cases h : a'.1 ∈ range m'
        · rw [indicator_of_notMem (not_not.2 h)]
          exact (indicator_of_notMem (fun h' : a'.1 ∈ σ ⁻¹' (m '' S) \ range m' ↦ h'.2 h)
            fun a' ↦ ‖f a'‖).symm
        · rw [indicator_of_mem h]
          exact (indicator_of_mem (show a'.1 ∈ σ ⁻¹' (m '' S) \ range m' from ⟨hσ, h⟩)
            fun a' ↦ ‖f a'‖).symm
    · rw [indicator_of_notMem hbS]
      exact add_nonneg (tsum_nonneg fun _ ↦ hu₀ _) (hV₀ _)
  have hs : Summable fun b ↦ U b + V (m b) := hU.summable.add hVm
  have hlhs := hs.of_nonneg_of_le (indicator_nonneg fun _ _ ↦ norm_nonneg _) hb
  refine ⟨hlhs, (hlhs.tsum_le_tsum hb hs).trans ?_⟩
  rw [show ∑' b, (U b + V (m b)) = ∑' b, U b + ∑' b, V (m b) from hU.summable.tsum_add hVm,
    hU.tsum_eq, ← hV.tsum_eq]
  exact add_le_add_right (tsum_comp_le_tsum_of_inj hV.summable hV₀ hm) _
