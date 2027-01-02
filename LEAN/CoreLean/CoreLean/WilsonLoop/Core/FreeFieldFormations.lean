module

public import CoreLean.WilsonLoop.Core.FormationApproaches
public import CoreLean.WilsonLoop.Core.FreeFieldFamilies

/-!
# Pairs with a free field along a formation

Supplement `lem:free-field-pairs`, the last clause, along the formation of the pair of the kind (i):
the pairs `(e^{ia𝐀}𝐔₀, 𝐉'')` "form a family as `𝐀` and `𝐉''` vary holomorphically within these
conditions", "a holomorphic variation of the field and of the second entry of a pair of the kind
(iv)" being "one of the variations by which the families are formed" (Core `def:evaluation-pairs`).
The Core forms its pairs along families: "impose the conditions at every stage on the whole family
of the formation before restricting the parameters. At equality retain the limiting formation"
(`def:evaluation-pairs`); "we form the pair holomorphically on a connected open set `D ⊂ ℂ^m`
meeting `ℝ^m`, with real arguments on `D ∩ ℝ^m`. The bounds and domain conditions hold throughout
the family, with the real gauge field fixed. Restrictions, holomorphic substitutions and
simultaneous `G`-transforms retain the original family. […] For independent variables take the
product with their balls or polydiscs. […] At a closed radius the formation includes an approach
from its interior and the value of each term is its limit along this approach" ("Continuation along
a formation", after `def:other-terms`).

## Main definitions

* `IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F r`: relative to a supplied pool `𝓡₀` of roots, the
  roots `r z ∈ 𝓡₀`, `z ∈ F`, form a formation of pairs of the kind (i) of `𝔈°_j(X; θρ̄)` along the
  formation domain `F`: their pairs on the bonds of `X` are a family along `F` (holomorphic, and
  real at the real parameters), with the gauge field `U` fixed, and the conditions of the kind (i)
  hold at every parameter of `F`.

## Main statements

* `IsKindOneFormation.comp`: holomorphic substitutions of the parameters, among them the
  restrictions and the projections of a product, retain the formation.
* `isKindOneFormation_trivialRoot`: the constant formation at the trivial pair.
* `IsKindOneFormation.family_move`: the pairs with a free field which varies holomorphically along
  the formation form a family along it.
* `IsKindOneFormation.freeField`: **Supplement `lem:free-field-pairs`, along a formation**: over a
  formation of the kind (i), a free field and a second entry which vary holomorphically along the
  same formation domain, real at its real parameters, within the conditions of the lemma at every
  parameter, give a family along the formation, every member of which is a pair of the pointwise
  class `deepRepOver` (which contains `𝔓_j(X)`, see `Core/FreeFieldPairs.lean`), formed as a pair
  with a free field over the root of the formation at that parameter.
* `IsKindOneFormation.freeField_prod`: the same for a field and a second entry which vary in
  independent parameters, along the product of the two formation domains.
* `IsKindOneFormation.freeField_approach`: **at a closed radius**: along a given approach of the
  formation of the kind (i) to a parameter of the closure of its domain (`IsFormationApproach`),
  through the parameters where the bounds `eq:free-field-pairs` are strict, with limits of the field
  and of the second entry, the pairs with the free field are eventually pairs of `𝔓_j(X)` formed
  over the roots of the formation, and they approach the pair with the free field over the limits.
* `IsKindOneFormation.freeField_approach_trivialRoot_ball`: an instance with equality at the
  closed radius: the radial approach to the boundary of a disc, over the trivial pair.

## Implementation notes

* The parameters range over a formation domain (`FormationDomain`), connected, open and meeting
  the real points; the values at a set of parameters with no real point (a disc away from `ℝ^m`)
  are reached only as the restrictions of a formation, which is what the hypotheses ask.
* Reality is asked at the real parameters of the formation domain only, for the roots
  (`IsKindOneFormation.family`) and for the field and the second entry (`hreal`).
* The bounds of the free field and the representative of the space are asked at every parameter of
  the formation domain, before any restriction or substitution. The form `A'` of the
  representative and the forms of (E4) are chosen at each parameter separately ("the forms in (E4)
  need only exist pointwise"); no holomorphic choice of them is made.
* The closed radius. The parameter domain of a formation is open; a parameter at a closed radius
  is a point of its closure, at which the pair is the limit along an approach from the domain.
  The approach is given with the formation (`IsFormationApproach` of the pairs of the roots): it is
  not derived from the open family, whose bounds are non-strict and may hold with equality at every
  parameter. Along the given approach, with limits of the field and of the second entry, the pairs
  with the free field tend to the pair with the free field over the limits
  (`tendsto_pairCoords_restrictPair_move`, applied to the first component of the pairs of the
  roots). The pair at the limit parameter is not claimed to be a pair of `𝔓_j(X)`: only the limit
  is retained. When the approach lives in an enlarged parent of the formation, before a
  restriction, the theorem is applied to the formation of the parent; at a parameter of the parent
  the approach of its family is automatic (`IsFormationFamily.isFormationApproach`).
* The pool of roots. The family of the roots is the family of their pairs on the bonds of `X`; the
  roots themselves are parameters of the supplied set `𝓡₀`, whose membership is asked at every
  parameter, as in `IsEvaluationFamily` (`Core/EvaluationFamilies.lean`) for the finite cubes.
  The predicate is relative to that pool: it controls the pairs `r.P` of the roots and fixes
  their gauge field, but it does not certify that the roots are the trivial or indicated minimiser
  roots of the source varying with the original minimiser data, nor that their stored points
  `r.R` (the second argument of `DeepFormed`) are real. The intended pool must provide these: for
  the roots of the constructions (`stepRoots`) the stored point is the real point of the critical
  gauge field (`exists_of_mem_stepRoots`), real by the regularity of the base. The identification
  with the source's class of roots, with the simultaneous `G`-transforms, is not proved here.

## References

* Supplement `lem:free-field-pairs`.
* Core `def:evaluation-pairs`, `def:derived-terms`, `def:other-terms` and the paragraph
  "Continuation along a formation", `def:pair-families`.
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}
  {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c α₀ α₁ : ℝ} {𝓡 𝓡₀ : Set (Root S N)} {j : ℕ}
  {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}
  {U : Config N (SequenceAverages.N0 S)} {ι κ : Type*}

/-- **A formation of pairs of the kind (i)** of `𝔈°_j(X; θρ̄)` (Core `def:evaluation-pairs`(i), the
sets `𝔈°` before `prop:deep-membership`, and "Continuation along a formation" after
`def:other-terms`), relative to the supplied pool `𝓡₀` of roots of the first two forms, along the
formation domain `F`: at every parameter `z ∈ F` the root `r z` lies in `𝓡₀`, and its restriction
`(r z).P.restrict j Ω X` to `X` at the scale `j` is a pair of the kind (i) of `𝔈°_j(X; θρ̄)` (the
explicit conditions with the radii `θρ̄`, on an interior separated domain, with the form of its
base and the regularity of its gauge field); the gauge field is the fixed real gauge field `U`;
and the pairs on the bonds of `X` are a family along `F`, holomorphic and real at the real
parameters. The conditions are those of `freeField_mem_deepRepOver` on the pair of the kind (i),
imposed at every parameter of the whole family. That the roots are the minimiser roots of the
source, varying with the original minimiser data, and that their stored points `(r z).R` are real,
is not part of the predicate: the intended pool provides it (for `stepRoots`, by
`exists_of_mem_stepRoots`); the identification with the source's class is not proved here. -/
structure IsKindOneFormation (Q : PairSetting hG S) (ρ : StepRadii) (r₀ r₁ c : ℝ)
    (𝓡₀ : Set (Root S N)) (j : ℕ) (Ω : ℕ → Set (Tor (ellT S.L S.mT)))
    (X : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (F : FormationDomain ι)
    (r : (ι → ℂ) → Root S N) : Prop where
  /-- The pairs of the roots on the bonds of `X` are a family along `F`. -/
  family : IsFormationFamily (pairCoords (N := N) S (X := X)) (realPairs S G X) F
    fun z ↦ restrictPair S X (r z).P.Ub (r z).P.J
  /-- The real gauge field is fixed along the family. -/
  gauge_eq : ∀ z ∈ F, (r z).P.U = U
  /-- The roots are roots of the first two forms. -/
  mem : ∀ z ∈ F, r z ∈ 𝓡₀
  /-- The labels are nested. -/
  below : ∀ z ∈ F, IsBelow (r z).P j Ω X
  /-- The explicit conditions with the radii `θρ̄`. -/
  explicit : ∀ z ∈ F, ((r z).P.restrict j Ω X).IsExplicit Q (ρ.const r₀ r₁ c) .strict
  /-- The domain is interior. -/
  interior : ∀ z ∈ F, ((r z).P.restrict j Ω X).IsInterior
  /-- The domain is separated. -/
  separated : ∀ z ∈ F, ((r z).P.restrict j Ω X).IsSeparated
  /-- The form of the base and the regularity of the gauge field in the layers. -/
  base : ∀ z ∈ F, ∃ F₀ : BaseForms N S,
    (r z).HasBaseForm Q.βd (ρ.const r₀ r₁ c) .large hG ((r z).P.restrict j Ω X, F₀)

namespace IsKindOneFormation

variable {F : FormationDomain ι} {F' : FormationDomain κ} {r : (ι → ℂ) → Root S N}

/-- **Substitutions retain the formations** (Core, "Continuation along a formation": "restrictions,
holomorphic substitutions […] retain the original family"): the roots at the substituted
parameters form a formation along the domain of the substitution. -/
theorem comp [Finite ι] [Finite κ] (h : IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F r)
    (g : FormationMap F' F) : IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F' (r ∘ g) where
  family := h.family.comp g
  gauge_eq _ hz := h.gauge_eq _ (g.mapsTo hz)
  mem _ hz := h.mem _ (g.mapsTo hz)
  below _ hz := h.below _ (g.mapsTo hz)
  explicit _ hz := h.explicit _ (g.mapsTo hz)
  interior _ hz := h.interior _ (g.mapsTo hz)
  separated _ hz := h.separated _ (g.mapsTo hz)
  base _ hz := h.base _ (g.mapsTo hz)

end IsKindOneFormation

/-- **The constant formation at the trivial pair** (Supplement `lem:free-field-pairs`: "the trivial
pair is of the kind (i)"): on every formation domain, the trivial root at a scale `k' ≥ j`, with the
label of the whole torus, is a formation of the kind (i) of `𝔈°_j(X; θρ̄)` with the gauge field `1`,
if it is a root of `𝓡₀`, for the numbers of the lemma with `1 ≤ Kreg` and `0 ≤ reg`. -/
theorem isKindOneFormation_trivialRoot [Finite ι] (Q : PairSetting hG S) {k' : ℕ}
    (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hK : 1 ≤ ρ.Kreg) (hreg : ∀ i, 0 ≤ ρ.reg i) (hjk : j ≤ k')
    (hr : trivialRoot S N k' ∈ 𝓡₀) (X : Set (Tor (ellT S.L S.mT))) (F : FormationDomain ι) :
    IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j (fun _ ↦ univ) X 1 F fun _ ↦ trivialRoot S N k' where
  family := isFormationFamily_const fun _ ↦ ⟨G.carrier.one_mem, G.zero_mem_lie⟩
  gauge_eq _ _ := rfl
  mem _ _ := hr
  below _ _ := ⟨hjk, rfl, fun _ _ ↦ subset_rfl, fun _ _ ↦ subset_rfl, subset_univ _⟩
  explicit _ _ := hρ.isExplicit_trivial Q j X
  interior _ _ _ _ _ _ := trivial
  separated _ _ := ⟨rfl, fun _ _ _ _ _ _ ↦ trivial⟩
  base _ _ :=
    ⟨{ A := 0, K := 0, ψ := 0, p := 0, base := 0 }, hρ.hasBaseForm_one hK hreg rfl rfl rfl⟩

namespace IsKindOneFormation

variable {F : FormationDomain ι} {F' : FormationDomain κ} {r : (ι → ℂ) → Root S N}

/-- **The family of the pairs with a free field along a formation** (Supplement
`lem:free-field-pairs`, the last clause): over a formation `r` of the kind (i) along `F`, a field
`𝐀` and a second entry `𝐉''` which vary holomorphically along `F` on the bonds of `X`, with values
in `𝔤` at its real parameters, give pairs `(e^{ia𝐀}𝐔₀, 𝐉'')` on the bonds of `X` which form a family
along `F`, holomorphic and real at its real parameters. No bound of the field is asked. -/
theorem family_move [Finite ι] (h : IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F r)
    {A J : (ι → ℂ) → Form1 N (SequenceAverages.N0 S)}
    (hAJ : DifferentiableOn ℂ (fun z ↦ (restrictForm S X (A z), restrictForm S X (J z))) F)
    (hreal : ∀ z ∈ F, star z = z → ∀ b : XBonds S X,
      A z b.val.1 b.val.2 ∈ G.lie ∧ J z b.val.1 b.val.2 ∈ G.lie) :
    IsFormationFamily (pairCoords (N := N) S (X := X)) (realPairs S G X) F
      fun z ↦ restrictPair S X (MovedPlaquette.move (r z).P.Ub (A z) (a0 S)) (J z) := by
  have := Fintype.ofFinite ι
  refine ⟨differentiableOn_pairCoords_restrictPair_move (a0 S) h.family.differentiableOn.fst
    hAJ.fst hAJ.snd, fun z hz hzr ↦ ?_⟩
  have hU := mem_realPairs.1 (h.family.mem_of_star_eq z hz hzr)
  exact restrictPair_move_mem_realPairs (a0 S) (fun b ↦ (hU b).1) (fun b ↦ (hreal z hz hzr b).1)
    fun b ↦ (hreal z hz hzr b).2

/-- **Supplement `lem:free-field-pairs`, along a formation**: over a formation `r` of pairs of the
kind (i) of `𝔈°_j(X; θρ̄)` along the formation domain `F`, with the gauge field `U`, let the field
`𝐀` and the second entry `𝐉''` vary holomorphically along `F` on the bonds of `X`, with values in
`𝔤` at the real parameters of `F`, and within the conditions of the lemma at every parameter of
`F`: `𝐀` with values in `𝔤^c` on the bonds of `X`, the two bounds `eq:free-field-pairs`, and the
pair `(e^{ia𝐀}𝐔₀, 𝐉'')` over the pair of the root, with the real part `U`, a representative of
`𝔘^c_j(X; α₀, α₁)` (with a form `A'` chosen at each parameter), for `α₀ ≤ r̄₀/(2C_J)`,
`α₁ ≤ r̄₁/2`. Then the pairs `(e^{ia𝐀}𝐔₀, 𝐉'')` on the bonds of `X` form a family along the same
formation domain, holomorphic and real at its real parameters, and at every parameter `z` the pair
is a pair of the class `deepRepOver` (which contains `𝔓_j(X)`), carried by the pair with the free
field extended by zero from `X`, which is formed as a pair with a free field over the root `r z`,
with the stored point `(r z).R` of the root restricted to `X` with the second entry zero (a real
pair when the pool of roots provides it, see `IsKindOneFormation`). -/
theorem freeField [Finite ι] (h : IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F r)
    (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 2)
    (hk : j ≤ S.k) {A J : (ι → ℂ) → Form1 N (SequenceAverages.N0 S)}
    (hAJ : DifferentiableOn ℂ (fun z ↦ (restrictForm S X (A z), restrictForm S X (J z))) F)
    (hreal : ∀ z ∈ F, star z = z → ∀ b : XBonds S X,
      A z b.val.1 b.val.2 ∈ G.lie ∧ J z b.val.1 b.val.2 ∈ G.lie)
    (hAf : ∀ z ∈ F, ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, A z μ x ∈ G.lieC)
    (hsup : ∀ z ∈ F, sp S.L S.k j * sup1On S X (A z) ≤ c * r₀)
    (hgrad : ∀ z ∈ F, sp S.L S.k j ^ 2 * supGradOn S X U (A z) ≤ c * r₀)
    (hrep : ∀ z ∈ F, ∃ A', PairSpaceRep Q j X α₀ α₁ α₀
      (restrictPair S X (MovedPlaquette.move (r z).P.Ub (A z) (a0 S)) (J z))
      (restrictSupport S (fineSet S X) U) A') :
    IsFormationFamily (pairCoords (N := N) S (X := X)) (realPairs S G X) F
        (fun z ↦ restrictPair S X (MovedPlaquette.move (r z).P.Ub (A z) (a0 S)) (J z)) ∧
      ∀ z ∈ F,
        (restrictPair S X (MovedPlaquette.move (r z).P.Ub (A z) (a0 S)) (J z),
            restrictSupport S (fineSet S X) U) ∈ deepRepOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ X ∧
          DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ (r z) false
            ⟨j, Ω, X, MovedPlaquette.move (r z).P.Ub
              (formValue S X (restrictForm S X (A z))) (a0 S), J z, U⟩
            (((r z).R.restrict j Ω X).withSecond 0) := by
  refine ⟨h.family_move hAJ hreal, fun z hz ↦ ?_⟩
  obtain ⟨A', hA'⟩ := hrep z hz
  obtain ⟨F₀, hB⟩ := h.base z hz
  have hU := h.gauge_eq z hz
  subst hU
  exact freeField_mem_deepRepOver_deepFormed hρ hα₀ hα₁ hk (h.mem z hz) (h.below z hz)
    (h.explicit z hz) (h.interior z hz) (h.separated z hz) hB (hAf z hz) (hsup z hz)
    (hgrad z hz) hA'

/-- **Supplement `lem:free-field-pairs`, for independent parameters** (Core, "Continuation along a
formation": "for independent variables take the product with their balls or polydiscs"): over a
formation `r` of the kind (i) along `F`, a field `𝐀` and a second entry `𝐉''` which vary
holomorphically along another formation domain `F'`, with values in `𝔤` at its real parameters,
within the conditions of the lemma at every pair of parameters of `F` and `F'`, give a family along
the product `F.prod F'`, every member of which is a pair of the class `deepRepOver` (which
contains `𝔓_j(X)`), formed as a pair with a free field over the root at the first block of the
parameters. -/
theorem freeField_prod [Finite ι] [Finite κ] (h : IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F r)
    (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 2)
    (hk : j ≤ S.k) {A J : (κ → ℂ) → Form1 N (SequenceAverages.N0 S)}
    (hAJ : DifferentiableOn ℂ (fun w ↦ (restrictForm S X (A w), restrictForm S X (J w))) F')
    (hreal : ∀ w ∈ F', star w = w → ∀ b : XBonds S X,
      A w b.val.1 b.val.2 ∈ G.lie ∧ J w b.val.1 b.val.2 ∈ G.lie)
    (hAf : ∀ w ∈ F', ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, A w μ x ∈ G.lieC)
    (hsup : ∀ w ∈ F', sp S.L S.k j * sup1On S X (A w) ≤ c * r₀)
    (hgrad : ∀ w ∈ F', sp S.L S.k j ^ 2 * supGradOn S X U (A w) ≤ c * r₀)
    (hrep : ∀ z ∈ F, ∀ w ∈ F', ∃ A', PairSpaceRep Q j X α₀ α₁ α₀
      (restrictPair S X (MovedPlaquette.move (r z).P.Ub (A w) (a0 S)) (J w))
      (restrictSupport S (fineSet S X) U) A') :
    IsFormationFamily (pairCoords (N := N) S (X := X)) (realPairs S G X) (F.prod F')
        (fun p ↦ restrictPair S X (MovedPlaquette.move (r (FormationMap.fst F F' p)).P.Ub
          (A (FormationMap.snd F F' p)) (a0 S)) (J (FormationMap.snd F F' p))) ∧
      ∀ p ∈ F.prod F',
        (restrictPair S X (MovedPlaquette.move (r (FormationMap.fst F F' p)).P.Ub
            (A (FormationMap.snd F F' p)) (a0 S)) (J (FormationMap.snd F F' p)),
          restrictSupport S (fineSet S X) U) ∈ deepRepOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ X ∧
        DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ (r (FormationMap.fst F F' p)) false
          ⟨j, Ω, X, MovedPlaquette.move (r (FormationMap.fst F F' p)).P.Ub
            (formValue S X (restrictForm S X (A (FormationMap.snd F F' p)))) (a0 S),
            J (FormationMap.snd F F' p), U⟩
          (((r (FormationMap.fst F F' p)).R.restrict j Ω X).withSecond 0) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have hmaps := (FormationMap.snd F F').mapsTo
  exact (h.comp (FormationMap.fst F F')).freeField hρ hα₀ hα₁ hk (A := A ∘ FormationMap.snd F F')
    (J := J ∘ FormationMap.snd F F')
    (hAJ.comp (FormationMap.snd F F').differentiableOn hmaps)
    (fun p hp hpr ↦ hreal _ (hmaps hp) ((FormationMap.snd F F').star_eq hp hpr))
    (fun p hp ↦ hAf _ (hmaps hp)) (fun p hp ↦ hsup _ (hmaps hp)) (fun p hp ↦ hgrad _ (hmaps hp))
    fun p hp ↦ hrep _ ((FormationMap.fst F F').mapsTo hp) _ (hmaps hp)

/-- **Supplement `lem:free-field-pairs`, at a closed radius** (Core, "Continuation along a
formation": "At a closed radius the formation includes an approach from its interior and the value
of each term is its limit along this approach"; `def:evaluation-pairs`: "At equality retain the
limiting formation"): in the setting of `IsKindOneFormation.freeField`, let the formation of the
kind (i) come with an approach `l` to the parameter `z₀` of the closure of `F`, along which the
pairs of the roots on the bonds of `X` tend to the pair of the root `r z₀` of the limiting formation
(`IsFormationApproach`); let the field `𝐀` and the second entry `𝐉''` on the bonds of `X` tend to
their values at `z₀` along `l`; and let the approach run through the parameters at which the two
bounds `eq:free-field-pairs` are strict. Then the pairs `(e^{ia𝐀}𝐔₀, 𝐉'')` form the family of
`IsKindOneFormation.freeField`; eventually along `l` the parameter lies in `F`, the bounds are
strict, and the pair is a pair of the class `deepRepOver` (which contains `𝔓_j(X)`), formed as a
pair with a free field over the root `r z`; and the pairs approach the pair with the free field
over the limits at `z₀` along `l`. Nothing is claimed of the pair at `z₀` beyond this limit. The
formation may be that of an enlarged parent, before the restriction to the domain where the bounds
hold. -/
theorem freeField_approach [Finite ι] (h : IsKindOneFormation Q ρ r₀ r₁ c 𝓡₀ j Ω X U F r)
    (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 2)
    (hk : j ≤ S.k) {A J : (ι → ℂ) → Form1 N (SequenceAverages.N0 S)}
    (hAJ : DifferentiableOn ℂ (fun z ↦ (restrictForm S X (A z), restrictForm S X (J z))) F)
    (hreal : ∀ z ∈ F, star z = z → ∀ b : XBonds S X,
      A z b.val.1 b.val.2 ∈ G.lie ∧ J z b.val.1 b.val.2 ∈ G.lie)
    (hAf : ∀ z ∈ F, ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, A z μ x ∈ G.lieC)
    (hsup : ∀ z ∈ F, sp S.L S.k j * sup1On S X (A z) ≤ c * r₀)
    (hgrad : ∀ z ∈ F, sp S.L S.k j ^ 2 * supGradOn S X U (A z) ≤ c * r₀)
    (hrep : ∀ z ∈ F, ∃ A', PairSpaceRep Q j X α₀ α₁ α₀
      (restrictPair S X (MovedPlaquette.move (r z).P.Ub (A z) (a0 S)) (J z))
      (restrictSupport S (fineSet S X) U) A')
    {l : Filter (ι → ℂ)} {z₀ : ι → ℂ}
    (hl : IsFormationApproach (pairCoords (N := N) S (X := X)) F
      (fun z ↦ restrictPair S X (r z).P.Ub (r z).P.J) l z₀)
    (hlAJ : Tendsto (fun z ↦ (restrictForm S X (A z), restrictForm S X (J z))) l
      (𝓝 (restrictForm S X (A z₀), restrictForm S X (J z₀))))
    (hlt : ∀ᶠ z in l, sp S.L S.k j * sup1On S X (A z) < c * r₀ ∧
      sp S.L S.k j ^ 2 * supGradOn S X U (A z) < c * r₀) :
    IsFormationFamily (pairCoords (N := N) S (X := X)) (realPairs S G X) F
        (fun z ↦ restrictPair S X (MovedPlaquette.move (r z).P.Ub (A z) (a0 S)) (J z)) ∧
      (∀ᶠ z in l, z ∈ F ∧ (sp S.L S.k j * sup1On S X (A z) < c * r₀ ∧
        sp S.L S.k j ^ 2 * supGradOn S X U (A z) < c * r₀) ∧
        (restrictPair S X (MovedPlaquette.move (r z).P.Ub (A z) (a0 S)) (J z),
            restrictSupport S (fineSet S X) U) ∈ deepRepOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ X ∧
          DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ (r z) false
            ⟨j, Ω, X, MovedPlaquette.move (r z).P.Ub
              (formValue S X (restrictForm S X (A z))) (a0 S), J z, U⟩
            (((r z).R.restrict j Ω X).withSecond 0)) ∧
      IsFormationApproach (pairCoords (N := N) S (X := X)) F
        (fun z ↦ restrictPair S X (MovedPlaquette.move (r z).P.Ub (A z) (a0 S)) (J z)) l z₀ := by
  obtain ⟨hfam, hmem⟩ := h.freeField (𝓡 := 𝓡) hρ hα₀ hα₁ hk hAJ hreal hAf hsup hgrad hrep
  refine ⟨hfam, (hl.eventually_mem.and hlt).mono fun z hz ↦ ⟨hz.1, hz.2, hmem z hz.1⟩,
    ⟨hl.neBot, hl.le_nhdsWithin, ?_⟩⟩
  exact tendsto_pairCoords_restrictPair_move (a0 S) hl.tendsto.fst_nhds hlAJ.fst_nhds
    hlAJ.snd_nhds

end IsKindOneFormation

/-! ### An approach with equality at the closed radius -/

omit [NeZero N] in
/-- The free field `M` constant on the bonds of the whole torus has `‖M‖_∞ = ‖M‖`. -/
theorem sup1On_univ_const (S : SeqDom) (M : Matrix (Fin N) (Fin N) ℂ) :
    sup1On S univ (fun _ _ ↦ M : Form1 N (SequenceAverages.N0 S)) = ‖M‖ :=
  le_antisymm ((supOn_le_iff (norm_nonneg M)).2 fun _ _ ↦ le_rfl)
    (le_supOn (f := fun _ ↦ ‖M‖) (a := (0, 0)) ⟨trivial, trivial⟩)

omit [NeZero N] in
/-- A constant field has no gradient over the trivial gauge field. -/
theorem supGradOn_one_const_nonpos (X : Set (Tor (ellT S.L S.mT)))
    (M : Matrix (Fin N) (Fin N) ℂ) :
    supGradOn S X 1 (fun _ _ ↦ M : Form1 N (SequenceAverages.N0 S)) ≤ 0 :=
  (supOn_le_iff le_rfl).2 fun _ _ ↦ by simp [Transports.gradU, Dfw, Ad]

/-- **An approach with equality at the closed radius** (an instance of
`IsKindOneFormation.freeField_approach`): over the constant formation at the trivial pair on the
disc `|z| < R` of one parameter, on the whole torus, take the free field `z • V`, for a nonzero
`V ∈ 𝔤` with `a_j R ‖V‖ = c r̄₀`, and the second entry zero, with representatives of the space at
the parameters of the disc. Then the first bound `eq:free-field-pairs` holds with equality at the
boundary point `R`, and along the approach to `R` from the disc the pairs are eventually pairs of
`𝔓_j(𝕋)` formed over the trivial root, and approach the pair with the free field `R • V`. -/
theorem freeField_approach_trivialRoot_ball (Q : PairSetting hG S) {k' : ℕ}
    (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hK : 1 ≤ ρ.Kreg) (hreg : ∀ i, 0 ≤ ρ.reg i) (hjk : j ≤ k')
    (hk : j ≤ S.k) (hr : trivialRoot S N k' ∈ 𝓡₀) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ))
    (hα₁ : α₁ ≤ r₁ / 2) {V : Matrix (Fin N) (Fin N) ℂ} (hV : V ∈ G.lie) (hV₀ : V ≠ 0) {R : ℝ}
    (hR : 0 < R) (heq : sp S.L S.k j * (R * ‖V‖) = c * r₀)
    (hrep : ∀ z : Unit → ℂ, ‖z‖ < R → ∃ A', PairSpaceRep Q j univ α₀ α₁ α₀
      (restrictPair S univ (MovedPlaquette.move 1 (fun _ _ ↦ z () • V) (a0 S)) 0)
      (restrictSupport S (fineSet S univ) 1) A') :
    sp S.L S.k j * sup1On S univ (fun _ _ ↦ (R : ℂ) • V : Form1 N (SequenceAverages.N0 S)) =
        c * r₀ ∧
      (∀ᶠ z in 𝓝[Metric.ball (0 : Unit → ℂ) R] fun _ ↦ (R : ℂ),
        (restrictPair S univ (MovedPlaquette.move 1 (fun _ _ ↦ z () • V) (a0 S)) 0,
            restrictSupport S (fineSet S univ) 1) ∈ deepRepOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ univ ∧
          DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ (trivialRoot S N k') false
            ⟨j, fun _ ↦ univ, univ, MovedPlaquette.move 1
              (formValue S univ (restrictForm S univ fun _ _ ↦ z () • V)) (a0 S), 0, 1⟩
            (((trivialRoot S N k').R.restrict j (fun _ ↦ univ) univ).withSecond 0)) ∧
      Tendsto (fun z : Unit → ℂ ↦ pairCoords (N := N) S
          (restrictPair S univ (MovedPlaquette.move 1 (fun _ _ ↦ z () • V) (a0 S)) 0))
        (𝓝[Metric.ball (0 : Unit → ℂ) R] fun _ ↦ (R : ℂ))
        (𝓝 (pairCoords (N := N) S
          (restrictPair S univ (MovedPlaquette.move 1 (fun _ _ ↦ (R : ℂ) • V) (a0 S)) 0))) := by
  have hsp : 0 < sp S.L S.k j := Lattices.sp_pos S.Lpos j
  have hcr : 0 < c * r₀ := heq ▸ by have := norm_pos_iff.2 hV₀; positivity
  -- the first bound of the field `z • V`, by the norm of the parameter
  have hsup (z : Unit → ℂ) : sp S.L S.k j * sup1On S univ
      (fun _ _ ↦ z () • V : Form1 N (SequenceAverages.N0 S)) = sp S.L S.k j * (‖z‖ * ‖V‖) := by
    rw [sup1On_univ_const, norm_smul, ← pi_norm_const (ι := Unit) (z ())]
  have hgrad (z : Unit → ℂ) : sp S.L S.k j ^ 2 * supGradOn S univ 1
      (fun _ _ ↦ z () • V : Form1 N (SequenceAverages.N0 S)) < c * r₀ :=
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (supGradOn_one_const_nonpos _ _)).trans_lt hcr
  let F := FormationDomain.ball (0 : Unit → ℂ) (star_zero _) hR
  have hF : (F : Set (Unit → ℂ)) = Metric.ball 0 R := FormationDomain.coe_ball _ _ _
  have hmem (z : Unit → ℂ) (hz : z ∈ F) : ‖z‖ < R := by
    rwa [← SetLike.mem_coe, hF, mem_ball_zero_iff] at hz
  have hlt (z : Unit → ℂ) (hz : z ∈ F) : sp S.L S.k j * sup1On S univ
      (fun _ _ ↦ z () • V : Form1 N (SequenceAverages.N0 S)) < c * r₀ := by
    rw [hsup, ← heq]
    have := norm_pos_iff.2 hV₀
    gcongr
    exact hmem z hz
  have hreal (z : Unit → ℂ) (hzr : star z = z) : z () • V ∈ G.lie := by
    rw [← Complex.conj_eq_iff_re.1 (congrFun hzr ())]
    exact G.smul_mem_lie hV _
  -- the boundary point is approached from the disc
  have hz₀ : ‖(fun _ ↦ (R : ℂ) : Unit → ℂ)‖ = R := by
    rw [pi_norm_const, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have hcl : (fun _ ↦ (R : ℂ) : Unit → ℂ) ∈ closure (F : Set (Unit → ℂ)) := by
    rw [hF, closure_ball _ hR.ne', mem_closedBall_zero_iff, hz₀]
  have hdif : Differentiable ℂ fun z : Unit → ℂ ↦
      restrictForm S univ (fun _ _ ↦ z () • V : Form1 N (SequenceAverages.N0 S)) :=
    differentiable_pi.2 fun _ ↦ (differentiable_apply ()).smul_const V
  have h0 := isKindOneFormation_trivialRoot (𝓡₀ := 𝓡₀) (c := c) (j := j) Q hρ hK hreg hjk hr univ F
  have h := h0.freeField_approach (𝓡 := 𝓡) hρ hα₀ hα₁ hk
    (A := fun z _ _ ↦ z () • V) (J := fun _ ↦ 0)
    (hdif.differentiableOn.prodMk (differentiableOn_const _))
    (fun z _ hzr _ ↦ ⟨hreal z hzr, G.zero_mem_lie⟩)
    (fun z _ _ _ _ ↦ (G.lieCSubmodule hG).smul_mem (z ()) (G.lie_subset_lieC hV))
    (fun z hz ↦ (hlt z hz).le) (fun z _ ↦ (hgrad z).le)
    (fun z hz ↦ hrep z (hmem z hz))
    (IsFormationApproach.of_continuousWithinAt hcl continuousWithinAt_const)
    ((hdif.continuous.prodMk continuous_const).continuousWithinAt)
    (eventually_nhdsWithin_of_forall fun z hz ↦ ⟨hlt z hz, hgrad z⟩)
  rw [← hF]
  exact ⟨(hsup fun _ ↦ (R : ℂ)).trans (by rw [hz₀, heq]), h.2.1.mono fun _ hz ↦ hz.2.2,
    h.2.2.tendsto⟩

end CoreLean.WilsonLoop
