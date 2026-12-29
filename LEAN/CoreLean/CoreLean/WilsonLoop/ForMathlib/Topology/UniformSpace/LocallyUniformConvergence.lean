module

public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Uniform convergence on compact sets from joint continuity

A family `F x : α → β` which is jointly continuous at the points `(x₀, s)`, `s` in a compact set
`S`, converges to `F x₀` uniformly on `S` as `x → x₀`.  Mathlib's `IsCompact.mem_uniformity_of_prod`
and `ContinuousOn.tendstoUniformly` ask for the continuity on a product of sets, hence near `x₀`
too.

## Main statements

* `IsCompact.tendstoUniformlyOn_of_continuousWithinAt_prod`
-/

@[expose] public section

open Filter Topology

/-- **A family jointly continuous along `{x₀} × S`, `S` compact, converges uniformly on `S`** as
`x → x₀`; the continuity is within `univ ×ˢ S`. -/
theorem IsCompact.tendstoUniformlyOn_of_continuousWithinAt_prod {X α β : Type*}
    [TopologicalSpace X] [TopologicalSpace α] [UniformSpace β] {F : X → α → β} {x₀ : X}
    {S : Set α} (hS : IsCompact S)
    (h : ∀ s ∈ S, ContinuousWithinAt (fun p : X × α ↦ F p.1 p.2) (Set.univ ×ˢ S) (x₀, s)) :
    TendstoUniformlyOn F (F x₀) (𝓝 x₀) S := by
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hS,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro s hs
  have h₂ : Tendsto (fun p : X × α ↦ F p.1 p.2) (𝓝 x₀ ×ˢ 𝓝[S] s) (𝓝 (F x₀ s)) := by
    simpa only [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_univ] using h s hs
  have h₁ : Tendsto (fun p : X × α ↦ F x₀ p.2) (𝓝 x₀ ×ˢ 𝓝[S] s) (𝓝 (F x₀ s)) :=
    h₂.comp ((tendsto_const_nhds (x := x₀)).prodMk tendsto_snd)
  exact (h₁.prodMk_nhds h₂).mono_right (nhds_le_uniformity _)
