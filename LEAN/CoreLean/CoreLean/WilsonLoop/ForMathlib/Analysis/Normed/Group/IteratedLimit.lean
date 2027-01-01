module

public import Mathlib.Analysis.Normed.Group.Continuity

/-!
# Limits of limits under a bound which separates the two variables

Let `E : α → β → F` have a limit in the second variable for eventually every value `a` of the
first. If `‖E a b‖ ≤ u a + t_a b`, where `t_a` tends to `0` in `b` for every such `a` and `u`
tends to `0`, then the limits tend to `0`. The errors `t_a` are not assumed uniform in `a`: they
disappear in the inner limit.

## Main statements

* `Filter.Tendsto.exists_tendsto_zero_of_norm_le_add`: the limits in the second variable tend to
  `0` in the first.

Mathlib candidate, for `Mathlib/Analysis/Normed/Group/Continuity.lean`.
-/

@[expose] public section

open Filter Topology

/-- **The outer limit of the inner limits**: if `E a` converges along `l'` for eventually every `a`
along `l`, and `‖E a b‖ ≤ u a + t b` eventually in `b`, with an error `t → 0` which may depend on
`a` without any uniformity, and `u → 0` along `l`, then the limits `e a` of the `E a` tend to
`0`. -/
theorem Filter.Tendsto.exists_tendsto_zero_of_norm_le_add {α β F : Type*} [NormedAddCommGroup F]
    {l : Filter α} {l' : Filter β} [l'.NeBot] {E : α → β → F} {u : α → ℝ}
    (hu : Tendsto u l (𝓝 0)) (hlim : ∀ᶠ a in l, ∃ z, Tendsto (E a) l' (𝓝 z))
    (hbound : ∀ᶠ a in l, ∃ t : β → ℝ, Tendsto t l' (𝓝 0) ∧ ∀ᶠ b in l', ‖E a b‖ ≤ u a + t b) :
    ∃ e : α → F, Tendsto e l (𝓝 0) ∧ ∀ᶠ a in l, Tendsto (E a) l' (𝓝 (e a)) := by
  have he : ∀ᶠ a in l, Tendsto (E a) l' (𝓝 (limUnder l' (E a))) :=
    hlim.mono fun a ha ↦ tendsto_nhds_limUnder ha
  refine ⟨fun a ↦ limUnder l' (E a), squeeze_zero_norm' ?_ hu, he⟩
  filter_upwards [he, hbound] with a ha ⟨t, ht, hle⟩
  simpa only [add_zero] using le_of_tendsto_of_tendsto ha.norm (ht.const_add (u a)) hle
