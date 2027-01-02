module

public import CoreLean.RetainedRegularTerms
public import CoreLean.WilsonLoop.Core.FreeFieldPairs
public import CoreLean.WilsonLoop.Core.PairFamilies

/-!
# Families of pairs with a free field

Supplement `lem:free-field-pairs`, the last clause: the pairs `(e^{ia𝐀}𝐔₀, 𝐉'')` of the lemma
"form a family as `𝐀` and `𝐉''` vary holomorphically within these conditions"; by the last
sentence of its proof, "a holomorphic variation of the field and of the second entry of a pair of
the kind (iv) is one of the variations by which the families are formed" (Core
`def:evaluation-pairs`).

## Main definitions

* `realPairs S G X`: the real pairs `G^𝖻 × 𝔤^𝖻` on the bonds of `X`.
* `freeFieldFamily Ub X φ`: for a family `φ` of pairs `(𝐀, 𝐉'')` of `1`-forms on a polydisc, the
  family of the pairs `(e^{ia𝐀}Ub, 𝐉'')` on the bonds of `X` (Core `def:pair-families`).

## Main statements

* `differentiableOn_pairCoords_restrictPair_move`, `tendsto_pairCoords_restrictPair_move`,
  `restrictPair_move_mem_realPairs`: the free move `(U, 𝐀, 𝐉'') ↦ (e^{iη𝐀}U, 𝐉'')` on the bonds of
  `X` is holomorphic, continuous along every approach, and real at real arguments.
* `isHolomorphic_freeFieldFamily`: the family is holomorphic in the coordinates `pairCoords` of
  the pairs when `𝐀` and `𝐉''` vary holomorphically on the bonds of `X`.
* `freeField_family`: **Supplement `lem:free-field-pairs`, in coordinates**: over one pair of the
  kind (i), when `𝐀` and `𝐉''` vary holomorphically on a polydisc within the conditions of the
  lemma, the pairs form a holomorphic family, every member of which is a pair of the pointwise
  class `deepRepOver` (which contains `𝔓_j(X)`), formed as a pair with a free field over the
  same root, with the same stored point `r.R` (real when the pool of roots provides it).

## Implementation notes

* `freeField_family` records no formation. Its polydisc need not meet the real points, the root
  `r` is fixed, and nothing links its pairs to a formation of the kind (i) with its real
  parameters, its substitutions or its approach at a closed radius ("Continuation along a
  formation", after Core `def:other-terms`). It is the coordinate and pointwise statement; the
  family of the lemma along a formation of the kind (i), with reality on the real parameters of
  the formation and the conditions imposed on the whole family, is `IsKindOneFormation.freeField`
  (`Core/FreeFieldFormations.lean`).
* Closed radii. The bounds `eq:free-field-pairs` and those of the representative are the closed
  ones of the lemma, and are asked at every parameter of the open polydisc. At a closed radius the
  pair is the limit along an approach from the interior, given with the formation; the free move
  carries such an approach (`tendsto_pairCoords_restrictPair_move`), and along a formation of the
  kind (i) this is `IsKindOneFormation.freeField_approach`.
* No choice along the family. The form `A'` of the representative and the forms of the explicit
  condition (E4) are chosen at each parameter separately; the statement asks no holomorphic
  choice of them, as the source asks none.
* The holomorphy of the variation is asked of the restrictions of `𝐀` and `𝐉''` to the bonds of
  `X` only, on which the pairs depend.

## References

* Supplement `lem:free-field-pairs`.
* Core `def:pair-families`, `def:evaluation-pairs`, `def:derived-terms`, and the paragraph
  "Continuation along a formation".
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField RetainedVariational
  PairConcrete
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom} {G : GaugeGroup N} {hG : G.LieInput}

/-! ### The family -/

/-- **The family of the pairs with a free field** (Supplement `lem:free-field-pairs`): for a
family `φ` of pairs `(𝐀, 𝐉'')` of `1`-forms on a polydisc, the pairs `(e^{ia𝐀}Ub, 𝐉'')` on the
bonds of `X`, with the spacing `a` of the fine lattice. -/
def freeFieldFamily (Ub : Config N (SequenceAverages.N0 S)) (X : Set (Tor (ellT S.L S.mT)))
    (φ : PolydiscFamily (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) :
    PolydiscFamily (RetainedSmallField.PairOn (N := N) S X) :=
  φ.map fun AJ ↦ restrictPair S X (MovedPlaquette.move Ub AJ.1 (a0 S)) AJ.2

@[simp] theorem freeFieldFamily_toFun (Ub : Config N (SequenceAverages.N0 S))
    (X : Set (Tor (ellT S.L S.mT)))
    (φ : PolydiscFamily (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)))
    (z : Fin φ.dim → ℂ) :
    (freeFieldFamily Ub X φ).toFun z =
      restrictPair S X (MovedPlaquette.move Ub (φ.toFun z).1 (a0 S)) (φ.toFun z).2 :=
  rfl

@[simp] theorem domain_freeFieldFamily (Ub : Config N (SequenceAverages.N0 S))
    (X : Set (Tor (ellT S.L S.mT)))
    (φ : PolydiscFamily (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))) :
    (freeFieldFamily Ub X φ).domain = φ.domain :=
  rfl

/-- **The real pairs on the bonds of `X`**, `G^𝖻 × 𝔤^𝖻`: the real points of the manifold
`PairManifold S G X` of the pairs (Core, "Continuation along a formation": "with real arguments on
`D ∩ ℝ^m`"). -/
def realPairs (S : SeqDom) (G : GaugeGroup N) (X : Set (Tor (ellT S.L S.mT))) :
    Set (RetainedSmallField.PairOn (N := N) S X) :=
  {q | ∀ b, q.1 b ∈ G.carrier ∧ q.2 b ∈ G.lie}

/-- Membership in the real pairs, bond by bond. -/
theorem mem_realPairs {X : Set (Tor (ellT S.L S.mT))} {q : RetainedSmallField.PairOn (N := N) S X} :
    q ∈ realPairs S G X ↔ ∀ b, q.1 b ∈ G.carrier ∧ q.2 b ∈ G.lie :=
  Iff.rfl

/-- **The free move of a real pair by a real field is real**: for `U` with values in `G` and `𝐀`,
`𝐉''` with values in `𝔤` on the bonds of `X`, the pair `(e^{iη𝐀}U, 𝐉'')` on the bonds of `X` is
real. -/
theorem restrictPair_move_mem_realPairs {X : Set (Tor (ellT S.L S.mT))}
    {U : Config N (SequenceAverages.N0 S)} {A J : Form1 N (SequenceAverages.N0 S)} (η : ℝ)
    (hU : ∀ b : XBonds S X, U b.val.1 b.val.2 ∈ G.carrier)
    (hA : ∀ b : XBonds S X, A b.val.1 b.val.2 ∈ G.lie)
    (hJ : ∀ b : XBonds S X, J b.val.1 b.val.2 ∈ G.lie) :
    restrictPair S X (MovedPlaquette.move U A η) J ∈ realPairs S G X := fun b ↦
  ⟨G.carrier.mul_mem (by rw [smul_smul]; exact (hA b).2 η) (hU b), hJ b⟩

/-- The exponential `M ↦ e^{iηM}` of a bond variable is an entire function of the matrix `M`. -/
theorem differentiable_expU_I_smul (η : ℝ) :
    Differentiable ℂ fun M : Matrix (Fin N) (Fin N) ℂ ↦
      ((expU (Complex.I • ((η : ℂ) • M)) : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
        Matrix (Fin N) (Fin N) ℂ) := fun _ ↦
  (analyticAt_expU (analyticAt_id.const_smul (c := (η : ℂ))) Complex.I).differentiableAt

/-- **The free move is holomorphic** (Core `def:pair-families`): along holomorphic variations of a
configuration `U`, a field `𝐀` and a second entry `𝐉''` on the bonds of `X`, on any set of a
complex normed space, the pairs `(e^{iη𝐀}U, 𝐉'')` on the bonds of `X` vary holomorphically in the
coordinates `pairCoords`. -/
theorem differentiableOn_pairCoords_restrictPair_move {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {s : Set E} {X : Set (Tor (ellT S.L S.mT))}
    {U : E → Config N (SequenceAverages.N0 S)} {A J : E → Form1 N (SequenceAverages.N0 S)}
    (η : ℝ) (hU : DifferentiableOn ℂ (fun z (b : XBonds S X) ↦
      (U z b.val.1 b.val.2 : Matrix (Fin N) (Fin N) ℂ)) s)
    (hA : DifferentiableOn ℂ (fun z ↦ restrictForm S X (A z)) s)
    (hJ : DifferentiableOn ℂ (fun z ↦ restrictForm S X (J z)) s) :
    DifferentiableOn ℂ (fun z ↦ pairCoords (N := N) S
      (restrictPair S X (MovedPlaquette.move (U z) (A z) η) (J z))) s :=
  DifferentiableOn.prodMk (differentiableOn_pi.2 fun b ↦
    ((differentiable_expU_I_smul η).comp_differentiableOn (differentiableOn_pi.1 hA b)).mul
      (differentiableOn_pi.1 hU b)) hJ

/-- **The free move is continuous**, along any approach (Core, "Continuation along a formation":
"at a closed radius the formation includes an approach from its interior"): if the configuration
`U`, the field `𝐀` and the second entry `𝐉''` on the bonds of `X` tend to `U₀`, `𝐀₀`, `𝐉''₀` along a
filter, the pairs `(e^{iη𝐀}U, 𝐉'')` on the bonds of `X` tend to `(e^{iη𝐀₀}U₀, 𝐉''₀)` along it. -/
theorem tendsto_pairCoords_restrictPair_move {α : Type*} {l : Filter α}
    {X : Set (Tor (ellT S.L S.mT))} {U : α → Config N (SequenceAverages.N0 S)}
    {A J : α → Form1 N (SequenceAverages.N0 S)} {U₀ : Config N (SequenceAverages.N0 S)}
    {A₀ J₀ : Form1 N (SequenceAverages.N0 S)} (η : ℝ)
    (hU : Tendsto (fun t (b : XBonds S X) ↦ (U t b.val.1 b.val.2 : Matrix (Fin N) (Fin N) ℂ)) l
      (𝓝 fun b ↦ (U₀ b.val.1 b.val.2 : Matrix (Fin N) (Fin N) ℂ)))
    (hA : Tendsto (fun t ↦ restrictForm S X (A t)) l (𝓝 (restrictForm S X A₀)))
    (hJ : Tendsto (fun t ↦ restrictForm S X (J t)) l (𝓝 (restrictForm S X J₀))) :
    Tendsto (fun t ↦ pairCoords (N := N) S
      (restrictPair S X (MovedPlaquette.move (U t) (A t) η) (J t))) l
      (𝓝 (pairCoords (N := N) S (restrictPair S X (MovedPlaquette.move U₀ A₀ η) J₀))) :=
  Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun b ↦
    (((differentiable_expU_I_smul η).continuous.tendsto _).comp (tendsto_pi_nhds.1 hA b)).mul
      (tendsto_pi_nhds.1 hU b)) hJ

/-- **The family of the pairs with a free field is holomorphic** (Core `def:pair-families`) in the
coordinates `pairCoords` of the pairs on the bonds of `X`, when the field and the second entry vary
holomorphically on the bonds of `X`. -/
theorem isHolomorphic_freeFieldFamily (Ub : Config N (SequenceAverages.N0 S))
    {X : Set (Tor (ellT S.L S.mT))}
    {φ : PolydiscFamily (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    (hφ : φ.IsHolomorphic fun AJ ↦ (restrictForm S X AJ.1, restrictForm S X AJ.2)) :
    (freeFieldFamily Ub X φ).IsHolomorphic (pairCoords (N := N) S (X := X)) :=
  differentiableOn_pairCoords_restrictPair_move (U := fun _ ↦ Ub) (a0 S) (differentiableOn_const _)
    hφ.fst hφ.snd

/-! ### The family of Supplement `lem:free-field-pairs` -/

variable [NeZero N] {Q : PairSetting hG S} {ρ : StepRadii} {r₀ r₁ c α₀ α₁ : ℝ}
  {𝓡 𝓡₀ : Set (Root S N)}

/-- **Supplement `lem:free-field-pairs`, the family in coordinates**: over the pair
`(𝐔₀, 𝐉₀) = r.P.restrict j Ω X`
of the kind (i) of `𝔈°_j(X; θρ̄)`, in the setting of `freeField_mem_deepRepOver`, let the field
`𝐀` and the second entry `𝐉''` vary in a family `φ` on a polydisc, holomorphically on the bonds of
`X`, within the conditions of the lemma at every parameter: `𝐀` with values in `𝔤^c` on the bonds
of `X`, the two bounds `eq:free-field-pairs`, and `(e^{ia𝐀}𝐔₀, 𝐉'')` with the real part `U₀` a
representative of `𝔘^c_j(X; α₀, α₁)` (with a form `A'` chosen at each parameter). Then the pairs
form a holomorphic family (`freeFieldFamily`, `isHolomorphic_freeFieldFamily`), and at every
parameter the pair is a pair of the class `deepRepOver` (which contains `𝔓_j(X)`), carried by the
pair with the free field extended by zero from `X`, which is formed as a pair with a free field
over the same root `r`, with its stored point `r.R` (`freeField_mem_deepRepOver_deepFormed`). The
statement records no formation of the pair of the kind (i); along a formation it is
`IsKindOneFormation.freeField`. -/
theorem freeField_family {r : Root S N} {j : ℕ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))}
    {X : Set (Tor (ellT S.L S.mT))}
    {φ : PolydiscFamily (Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    (hρ : ρ.IsFreeFieldRadii r₀ r₁) (hα₀ : α₀ ≤ r₀ / (2 * ρ.CJ)) (hα₁ : α₁ ≤ r₁ / 2)
    (hk : j ≤ S.k) (hr : r ∈ 𝓡₀) (hb : IsBelow r.P j Ω X)
    (hE : (r.P.restrict j Ω X).IsExplicit Q (ρ.const r₀ r₁ c) .strict)
    (hint : (r.P.restrict j Ω X).IsInterior) (hsep : (r.P.restrict j Ω X).IsSeparated)
    {F₀ : BaseForms N S}
    (hB : r.HasBaseForm Q.βd (ρ.const r₀ r₁ c) .large hG (r.P.restrict j Ω X, F₀))
    (hφ : φ.IsHolomorphic fun AJ ↦ (restrictForm S X AJ.1, restrictForm S X AJ.2))
    (hAf : ∀ z ∈ φ.domain, ∀ μ, ∀ x ∈ bondsOf (fineSet S X) μ, (φ.toFun z).1 μ x ∈ G.lieC)
    (hsup : ∀ z ∈ φ.domain, sp S.L S.k j * sup1On S X (φ.toFun z).1 ≤ c * r₀)
    (hgrad : ∀ z ∈ φ.domain, sp S.L S.k j ^ 2 * supGradOn S X r.P.U (φ.toFun z).1 ≤ c * r₀)
    (hrep : ∀ z ∈ φ.domain, ∃ A', PairSpaceRep Q j X α₀ α₁ α₀
      ((freeFieldFamily r.P.Ub X φ).toFun z) (restrictSupport S (fineSet S X) r.P.U) A') :
    (freeFieldFamily r.P.Ub X φ).IsHolomorphic (pairCoords (N := N) S (X := X)) ∧
      ∀ z ∈ φ.domain,
        ((freeFieldFamily r.P.Ub X φ).toFun z, restrictSupport S (fineSet S X) r.P.U) ∈
          deepRepOver Q ρ r₀ r₁ c 𝓡 𝓡₀ j α₀ α₁ X ∧
        DeepFormed Q ρ r₀ r₁ c 𝓡 𝓡₀ r false
          ⟨j, Ω, X, MovedPlaquette.move r.P.Ub
            (formValue S X (restrictForm S X (φ.toFun z).1)) (a0 S), (φ.toFun z).2, r.P.U⟩
          ((r.R.restrict j Ω X).withSecond 0) := by
  refine ⟨isHolomorphic_freeFieldFamily _ hφ, fun z hz ↦ ?_⟩
  obtain ⟨A', h⟩ := hrep z hz
  exact freeField_mem_deepRepOver_deepFormed hρ hα₀ hα₁ hk hr hb hE hint hsep hB (hAf z hz)
    (hsup z hz) (hgrad z hz) h

end CoreLean.WilsonLoop
