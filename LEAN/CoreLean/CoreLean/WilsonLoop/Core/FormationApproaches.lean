module

public import CoreLean.WilsonLoop.Core.FormationFamilies

/-!
# Approaches at a closed radius

The Core forms the pairs of its terms along formations (the paragraph "Continuation along a
formation", after `def:other-terms`), on open parameter domains, and reaches a closed radius by a
limit: "At a closed radius the formation includes an approach from its interior and the value of
each term is its limit along this approach"; and, for the formations of the pairs of
`def:evaluation-pairs`, "impose the conditions at every stage on the whole family of the formation
before restricting the parameters. At equality retain the limiting formation".

## Main definitions

* `CoreLean.WilsonLoop.IsFormationApproach e F φ l z₀`: the family `φ` along the formation domain
  `F` approaches its value at the parameter `z₀` along the filter `l`: `l` is a nontrivial filter
  of parameters of `F` tending to `z₀`, and `e (φ z)` tends to `e (φ z₀)` along `l`.

## Main statements

* `IsFormationApproach.mem_closure`: the parameter of an approach lies in the closure of the
  domain; `IsFormationApproach.eventually_mem`: the approach runs through the domain.
* `IsFormationApproach.of_continuousWithinAt`: a family continuous within the domain at a point
  of its closure approaches its value there along the neighbourhoods within the domain.
* `IsFormationFamily.isFormationApproach`: **the approach within an enlarged parent**: a family
  along a parent domain approaches its value at every parameter of the parent from every subdomain
  whose closure contains it.

## Implementation notes

* The parameter `z₀` of an approach is in general not a parameter of the domain (a closed radius is
  a point of the frontier of the open domain), and `φ z₀` is the value of the limiting formation
  there, which the structure links to the family only by the limit. Membership of `φ z₀` in a set
  of pairs is not part of it.

## References

* Core `def:evaluation-pairs`, `def:other-terms` and the paragraph "Continuation along a
  formation".
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {ι P E : Type*} [TopologicalSpace E]

/-- **An approach at a closed radius** (Core, "Continuation along a formation": "At a closed
radius the formation includes an approach from its interior and the value of each term is its limit
along this approach"; `def:evaluation-pairs`: "At equality retain the limiting formation"): the
family `φ` along the formation domain `F` approaches, through the embedding `e : P → E`, its value
`φ z₀` at the parameter `z₀` along the filter `l`: `l` is a nontrivial filter of parameters of `F`
tending to `z₀`, and `e (φ z)` tends to `e (φ z₀)` along `l`. The parameter `z₀` lies in the closure
of `F` (`IsFormationApproach.mem_closure`), in general not in `F`. -/
structure IsFormationApproach (e : P → E) (F : FormationDomain ι) (φ : (ι → ℂ) → P)
    (l : Filter (ι → ℂ)) (z₀ : ι → ℂ) : Prop where
  /-- The approach is a nontrivial filter. -/
  neBot : l.NeBot
  /-- The approach runs through the domain to the parameter `z₀`. -/
  le_nhdsWithin : l ≤ 𝓝[F] z₀
  /-- The family tends to its value at `z₀`. -/
  tendsto : Tendsto (fun z ↦ e (φ z)) l (𝓝 (e (φ z₀)))

namespace IsFormationApproach

variable {e : P → E} {F : FormationDomain ι} {φ : (ι → ℂ) → P} {l : Filter (ι → ℂ)}
  {z₀ : ι → ℂ}

/-- The parameter of an approach lies in the closure of the domain. -/
theorem mem_closure (h : IsFormationApproach e F φ l z₀) : z₀ ∈ closure (F : Set (ι → ℂ)) :=
  have := h.neBot
  mem_closure_iff_nhdsWithin_neBot.2 (neBot_of_le h.le_nhdsWithin)

/-- An approach runs through the domain. -/
theorem eventually_mem (h : IsFormationApproach e F φ l z₀) : ∀ᶠ z in l, z ∈ F :=
  h.le_nhdsWithin self_mem_nhdsWithin

/-- A finer nontrivial filter is an approach. -/
theorem mono (h : IsFormationApproach e F φ l z₀) {l' : Filter (ι → ℂ)} [l'.NeBot]
    (hl : l' ≤ l) : IsFormationApproach e F φ l' z₀ :=
  ⟨‹_›, hl.trans h.le_nhdsWithin, h.tendsto.mono_left hl⟩

/-- **A family continuous within the domain at a point of its closure approaches its value
there**, along the neighbourhoods of the point within the domain. -/
theorem of_continuousWithinAt (hz₀ : z₀ ∈ closure (F : Set (ι → ℂ)))
    (hφ : ContinuousWithinAt (fun z ↦ e (φ z)) F z₀) :
    IsFormationApproach e F φ (𝓝[F] z₀) z₀ :=
  ⟨mem_closure_iff_nhdsWithin_neBot.1 hz₀, le_rfl, hφ⟩

end IsFormationApproach

/-- **The approach within an enlarged parent**: a family along a formation domain `F` approaches
its value at a parameter `z₀` of `F` along every nontrivial filter of parameters of a subdomain `F₀`
tending to `z₀`. This is the approach of the original formation before the restriction to `F₀`
(Core `def:evaluation-pairs`: the conditions are imposed "on the whole family of the formation
before restricting the parameters"), at a closed radius of `F₀` inside `F`. -/
theorem IsFormationFamily.isFormationApproach {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {e : P → E} {S : Set P} {F F₀ : FormationDomain ι} {φ : (ι → ℂ) → P}
    (hφ : IsFormationFamily e S F φ) {z₀ : ι → ℂ} (hz₀ : z₀ ∈ F) {l : Filter (ι → ℂ)} [l.NeBot]
    (hl : l ≤ 𝓝[F₀] z₀) : IsFormationApproach e F₀ φ l z₀ :=
  ⟨‹_›, hl, ((hφ.differentiableOn.differentiableAt (F.isOpen.mem_nhds hz₀)).continuousAt.tendsto
    ).mono_left (hl.trans nhdsWithin_le_nhds)⟩

end CoreLean.WilsonLoop
