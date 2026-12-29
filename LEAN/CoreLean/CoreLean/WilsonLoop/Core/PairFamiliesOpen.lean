module

public import CoreLean.WilsonLoop.Core.PairFamilies

/-!
# Families of pairs on open sets of parameters

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, "Continuation along a formation" after
`def:other-terms`) forms a pair holomorphically on a connected open set `D ⊂ ℂ^m` which meets
`ℝ^m`, with real arguments on `D ∩ ℝ^m`; the bounds and the domain conditions hold throughout the
family, and holomorphic prescriptions which agree at the real parameters agree throughout, by the
identity theorem.  The families of `def:pair-families` here (`PolydiscFamily`) are given on
polydiscs.  This file shows that holomorphy along the families is local in the parameters: a
family on an open set enters through its restrictions to the polydiscs in the set.

## Main results

* `CoreLean.WilsonLoop.HolomorphicAlongFamilies.differentiableOn_of_isOpen`,
  `CoreLean.WilsonLoop.PairOn.HolomorphicAlong.differentiableOn_of_isOpen`: a function holomorphic
  along the families of a class which contains the restrictions of a map to the polydiscs in an
  open set is holomorphic along the map on the whole set.  The converse is the restriction to a
  polydisc.

## Implementation notes

* Holomorphy along the families of the Core is holomorphy along their restrictions to the
  polydiscs in their sets of parameters, when the class `𝒜` consists of these restrictions.  The
  connectedness of `D` and the real arguments on `D ∩ ℝ^m`, which the identity theorem uses, and
  the fixed real gauge field, are properties of the class `𝒜`, a parameter of the classes of
  terms.

## References

* Core `def:pair-families`, `def:other-terms` ("Continuation along a formation"),
  `def:derived-terms`(i).
-/

@[expose] public section

open Set Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

section General

variable {P E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {e : P → E} {𝒜 : Set (PolydiscFamily P)} {D : Set P} {f : P → F}

/-- **Holomorphy along the families is local in the parameters** (Core, "Continuation along a
formation" after `def:other-terms`: the pairs are formed holomorphically on a connected open set
`D ⊂ ℂ^m`): if `f` is holomorphic along the families of a class `𝒜` which contains the
restrictions of a map `φ` to the polydiscs in an open set `Ω`, and `φ` is holomorphic on `Ω` with
values in `D`, then `f ∘ φ` is holomorphic on `Ω`.  So holomorphy along the families on open sets
is holomorphy along their restrictions to polydiscs. -/
theorem HolomorphicAlongFamilies.differentiableOn_of_isOpen (hf : HolomorphicAlongFamilies e 𝒜 D f)
    {m : ℕ} {Ω : Set (Fin m → ℂ)} (hΩ : IsOpen Ω) {φ : (Fin m → ℂ) → P}
    (hφ : DifferentiableOn ℂ (e ∘ φ) Ω) (hφD : MapsTo φ Ω D)
    (h𝒜 : ∀ c r, polydisc c r ⊆ Ω → (⟨m, c, r, φ⟩ : PolydiscFamily P) ∈ 𝒜) :
    DifferentiableOn ℂ (f ∘ φ) Ω := by
  intro s hs
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hΩ s hs
  rw [← polydisc_const s hε] at hball
  have hd : DifferentiableOn ℂ (f ∘ φ) (polydisc s fun _ ↦ ε) :=
    hf ⟨m, s, fun _ ↦ ε, φ⟩ (h𝒜 _ _ hball) (hφ.mono hball) (hφD.mono_left hball)
  have hn : polydisc s (fun _ ↦ ε) ∈ 𝓝 s := by
    rw [polydisc_const s hε]
    exact Metric.ball_mem_nhds s hε
  exact (hd.differentiableAt hn).differentiableWithinAt

end General

namespace PairOn

variable {N n : ℕ} [NeZero n] {X : Finset (Site n)} {G : GaugeGroup N}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {𝒜 : Set (PolydiscFamily (PairOn N X))}
  {D : Set (PairOn N X)} {f : PairOn N X → F}

/-- **A function holomorphic along the families of pairs is holomorphic along a family on an open
set of parameters** (Core, "Continuation along a formation" after `def:other-terms`), when the
class contains the restrictions of the family to the polydiscs in the set
(`HolomorphicAlongFamilies.differentiableOn_of_isOpen`). -/
theorem HolomorphicAlong.differentiableOn_of_isOpen (hf : HolomorphicAlong G 𝒜 D f) {m : ℕ}
    {Ω : Set (Fin m → ℂ)} (hΩ : IsOpen Ω) {φ : (Fin m → ℂ) → PairOn N X}
    (hφ : DifferentiableOn ℂ (toAmbient ∘ φ) Ω)
    (hφD : MapsTo φ Ω (D ∩ {q | q.MemComplexified G}))
    (h𝒜 : ∀ c r, polydisc c r ⊆ Ω → (⟨m, c, r, φ⟩ : PolydiscFamily (PairOn N X)) ∈ 𝒜) :
    DifferentiableOn ℂ (f ∘ φ) Ω :=
  HolomorphicAlongFamilies.differentiableOn_of_isOpen hf hΩ hφ hφD h𝒜

end PairOn

end WilsonLoop

end CoreLean
