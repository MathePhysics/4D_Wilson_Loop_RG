module

public import Mathlib.Topology.Order.LeftRightNhds

/-!
# Properties eventually true on the right of a point

A property holds eventually in `𝓝[>] a` iff it holds on some interval `(a, u]`, `a < u`: the
form `∃ u > a, ∀ x, a < x → x ≤ u → p x` in which smallness conditions on a parameter are often
stated.  Combining such conditions is then `Filter.Eventually.and`.

## Main statements

* `eventually_nhdsGT_iff_exists_forall_le`: `∀ᶠ x in 𝓝[>] a, p x` iff `p` holds on some
  `(a, u]` with `a < u`; the `Filter.Eventually` form of `mem_nhdsGT_iff_exists_Ioc_subset`.
* `eventually_nhdsGT_forall_le`: `p` holds on `(a, y]` for all `y > a` near `a` iff it holds at all
  such `y`; the analogue of `Filter.eventually_forall_ge_atTop`.
-/

@[expose] public section

open Set Filter

open scoped Topology

variable {α : Type*} [TopologicalSpace α] [LinearOrder α] [OrderTopology α]

/-- **A property holds eventually on the right of `a` iff it holds on some `(a, u]`**, `a < u`:
the `Filter.Eventually` form of `mem_nhdsGT_iff_exists_Ioc_subset`. -/
theorem eventually_nhdsGT_iff_exists_forall_le [NoMaxOrder α] [DenselyOrdered α] {a : α}
    {p : α → Prop} : (∀ᶠ x in 𝓝[>] a, p x) ↔ ∃ u, a < u ∧ ∀ x, a < x → x ≤ u → p x :=
  mem_nhdsGT_iff_exists_Ioc_subset.trans <| exists_congr fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h _ hx hxu ↦ h ⟨hx, hxu⟩, fun h _ hx ↦ h _ hx.1 hx.2⟩

/-- **A property holds on `(a, y]` for all `y > a` near `a` iff it holds at all such `y`**: the
analogue of `Filter.eventually_forall_ge_atTop` for the filter `𝓝[>] a`. -/
theorem eventually_nhdsGT_forall_le [NoMaxOrder α] [DenselyOrdered α] {a : α} {p : α → Prop} :
    (∀ᶠ y in 𝓝[>] a, ∀ x, a < x → x ≤ y → p x) ↔ ∀ᶠ x in 𝓝[>] a, p x := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · filter_upwards [h, self_mem_nhdsWithin] with y hy hay using hy y hay le_rfl
  · obtain ⟨u, hu, h⟩ := eventually_nhdsGT_iff_exists_forall_le.1 h
    filter_upwards [Ioc_mem_nhdsGT hu] with y hy x hx hxy using h x hx (hxy.trans hy.2)
