module

public import CoreLean.WilsonLoop.ForMathlib.Data.Finset.Sum
public import CoreLean.WilsonLoop.Proof.TermFactors

/-!
# The weight of the tensors of a term of the step — [WL] `eq:pre-grouping`, `eq:group-product`

In the word `w(𝔅, 𝔜, 𝔐)` of [WL] `eq:pre-grouping`
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:groups-of-step`) the tensors
`Ĥ(M)` of the marked polymers are contracted with the insertions of the *untouched* members of
`𝔅`, those which no component of a marked polymer touches.  The bound `eq:group-product` of an
insertion `Y_𝒢` of `def:groups-of-step` is the product of the norms of these factors over the
marked polymers and the untouched members of the group `𝒢`, times its numerical factors.  The
proof of `prop:regrouping` uses that these products of a term are the products over its groups.

This file defines the untouched members of a set of constituents (`TermConstituent.untouched`) and
the weight of its tensors (`TermConstituent.tensorWeight`): a weight `f` of the untouched members
times a weight `g` of the marked polymers.  It proves that the weight is multiplicative over a set
of pairwise compatible groups: a marked polymer of a group touches only members of its own group
(`TermConstituent.TouchingValid.mem_of_mem_touched`), so that a member of a group is untouched in
the union iff it is untouched in its group (`TermConstituent.untouched_sup`); and the same for the
weight times the norm of the numerical factor of the term (`TermConstituent.termFactor`).

## Main definitions

* `TermConstituent.untouched s`: the members of `s` which no marked polymer of `s` touches.
* `TermConstituent.tensorWeight f g s`: `Π_{W untouched} f W · Π_M g M`.

## Main statements

* `TermConstituent.untouched_sup`: the untouched members of the union of a pairwise disjoint
  family of sets of constituents with valid touched members are the union of their untouched
  members.
* `TermConstituent.tensorWeight_sup`, `TermConstituent.tensorWeight_sup_of_isGroupFamily`: **the
  weight of the tensors is multiplicative over the groups**.
* `TermConstituent.eNorm_termFactor_mul_tensorWeight_sup_of_isGroupFamily`: so is its product with
  the norm of the numerical factor: the product of the factors at a configuration, with the weights
  of the choices of the carriers, which `eq:group-product` bounds.

## Implementation notes

The weights are parameters: for `eq:group-product`, `f W = ‖Y_W‖_{(k)}` (the norm of the old form at
the step `k`, `DressedLoopForm.stepNorm`) and `g M = sup ‖e^{-Ψ_∘(M)} H̃(M)‖`, which depends on the
marked polymer without the links which it carries (`MarkedConstituent.forgetLinks`).  Every weight,
zero included, is allowed: the multiplicativity is a statement about the index sets.

## References

* [WL] `eq:pre-grouping`, `def:groups-of-step`, `prop:regrouping` and its proof,
  `eq:group-product`.
-/

@[expose] public section

open Finset

open scoped ENNReal

namespace CoreLean.WilsonLoop

section Step

variable {C : CubeSystem} {κ : Type*} {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace TermConstituent

variable [DecidableEq (TermGroup C γ hk)]

/-! ### The untouched members -/

/-- **The untouched members of a set of constituents** ([WL] `eq:pre-grouping`: "the insertions at
`U_{k+1}` of the untouched members of `𝔅`"): its members (`.inl (.inl W)`) which are touched by no
marked polymer of the set (`MarkedConstituent.touched`). -/
def untouched (s : Finset (TermConstituent γ hk hk')) : Finset (TermGroup C γ hk) :=
  s.toLeft.toLeft \ s.toRight.biUnion MarkedConstituent.touched

/-- A member is untouched iff it is a member of the set touched by none of its marked polymers. -/
@[simp]
theorem mem_untouched {s : Finset (TermConstituent γ hk hk')} {W : TermGroup C γ hk} :
    W ∈ untouched s ↔ .inl (.inl W) ∈ s ∧ ∀ M, .inr M ∈ s → W ∉ M.touched := by
  simp [untouched]

/-- The set without constituents has no untouched members. -/
@[simp]
theorem untouched_empty : untouched (∅ : Finset (TermConstituent γ hk hk')) = ∅ := by
  ext; simp

/-- Disjoint sets of constituents have disjoint untouched members. -/
theorem disjoint_untouched {s t : Finset (TermConstituent γ hk hk')} (h : Disjoint s t) :
    Disjoint (untouched s) (untouched t) :=
  disjoint_left.2 fun _ hs ht ↦ disjoint_left.1 h (mem_untouched.1 hs).1 (mem_untouched.1 ht).1

/-! ### The weight of the tensors -/

variable {E : Type*} [CommMonoid E] (f : TermGroup C γ hk → E)
  (g : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk) → E)

/-- **The weight of the tensors of a set of constituents** ([WL] `eq:pre-grouping`,
`eq:group-product`): the product of the weights `f W` of its untouched members (`untouched`) and of
the weights `g M` of its marked polymers.  For `f W = ‖Y_W‖_{(k)}` and
`g M = sup ‖e^{-Ψ_∘(M)} H̃(M)‖` it is the part of `P(𝒢)` in `eq:group-product` which bounds the
tensors of the insertion `Y_𝒢`. -/
def tensorWeight (s : Finset (TermConstituent γ hk hk')) : E :=
  (∏ W ∈ untouched s, f W) * ∏ M ∈ s.toRight, g M

/-- The set without constituents has weight `1`: the term without constituents. -/
@[simp]
theorem tensorWeight_empty : tensorWeight f g (∅ : Finset (TermConstituent γ hk hk')) = 1 := by
  simp [tensorWeight]

/-! ### Multiplicativity over the groups -/

variable [DecidableEq κ] [DecidableEq (TermConstituent γ hk hk')]
  {𝔉 : Finset (Finset (TermConstituent γ hk hk'))}

/-- **The untouched members of a union of groups are the untouched members of the groups** ([WL]
the proof of `prop:regrouping`): for a pairwise disjoint family of sets of constituents whose
marked polymers touch members of their own set only (`TouchingValid.mem_of_mem_touched`), a member
of one set is touched by no marked polymer of the union iff it is touched by none of its own set,
since a marked polymer of another set touching it would make it a member of that set too. -/
theorem untouched_sup (hd : (𝔉 : Set (Finset (TermConstituent γ hk hk'))).PairwiseDisjoint id)
    (ht : ∀ A ∈ 𝔉, TouchingValid A) : untouched (𝔉.sup id) = 𝔉.biUnion untouched := by
  ext W
  simp only [mem_untouched, mem_biUnion, mem_sup, id_eq]
  constructor
  · rintro ⟨⟨A, hA, hWA⟩, hW⟩
    exact ⟨A, hA, hWA, fun M hM ↦ hW M ⟨A, hA, hM⟩⟩
  · rintro ⟨A, hA, hWA, hW⟩
    refine ⟨⟨A, hA, hWA⟩, fun M ⟨B, hB, hMB⟩ hWM ↦ ?_⟩
    obtain rfl : A = B := hd.elim hA hB <| not_disjoint_iff.2
      ⟨_, hWA, (ht B hB).mem_of_mem_touched M hMB W hWM⟩
    exact hW M hMB hWM

/-- **A product over the untouched members of a union of groups is the product over the groups**
(`untouched_sup`). -/
theorem prod_untouched_sup
    (hd : (𝔉 : Set (Finset (TermConstituent γ hk hk'))).PairwiseDisjoint id)
    (ht : ∀ A ∈ 𝔉, TouchingValid A) :
    ∏ W ∈ untouched (𝔉.sup id), f W = ∏ A ∈ 𝔉, ∏ W ∈ untouched A, f W := by
  rw [untouched_sup hd ht]
  exact prod_biUnion fun A hA B hB hAB ↦ disjoint_untouched (hd hA hB hAB)

/-- **The weight of the tensors is multiplicative over a pairwise disjoint family of sets of
constituents with valid touched members** (`prod_untouched_sup`, `Finset.prod_toRight_sup`). -/
theorem tensorWeight_sup
    (hd : (𝔉 : Set (Finset (TermConstituent γ hk hk'))).PairwiseDisjoint id)
    (ht : ∀ A ∈ 𝔉, TouchingValid A) :
    tensorWeight f g (𝔉.sup id) = ∏ A ∈ 𝔉, tensorWeight f g A := by
  rw [tensorWeight, prod_untouched_sup f hd ht, prod_toRight_sup hd, ← prod_mul_distrib]
  rfl

/-- **The weight of the tensors is multiplicative over a set of pairwise compatible groups** ([WL]
the proof of `prop:regrouping`, with `eq:pre-grouping` and `eq:group-product`), for a validity which
gives valid touched members, as `IsTerm` does: the groups are disjoint, and a marked polymer of a
group touches only members of its group. -/
theorem tensorWeight_sup_of_isGroupFamily {Inc R : TermGroup C γ hk → TermGroup C γ hk → Prop}
    {V : Finset (TermConstituent γ hk hk') → Prop} (hV : ∀ A, V A → TouchingValid A)
    (h𝔉 : IsGroupFamily Inc R V 𝔉) :
    tensorWeight f g (𝔉.sup id) = ∏ A ∈ 𝔉, tensorWeight f g A :=
  tensorWeight_sup f g (fun _ hA _ hB hAB ↦ (h𝔉.pairwise hA hB hAB).1)
    fun A hA ↦ hV A (h𝔉.valid A hA)

/-- **The norm of the numerical factor times the weight of the tensors is multiplicative over a set
of pairwise compatible groups** ([WL] `eq:group-product` and the proof of `prop:regrouping`): the
product of the factors at a configuration, with the weights of the choices of the carriers, which
`eq:group-product` bounds.  For a validity which gives valid carriers and touched members, as
`IsTerm` does,
`‖termFactor (⋃ 𝔉)‖ₑ · tensorWeight (⋃ 𝔉) = Π_{𝒢 ∈ 𝔉} ‖termFactor 𝒢‖ₑ · tensorWeight 𝒢`
(`termFactor_sup_of_isGroupFamily`, `tensorWeight_sup_of_isGroupFamily`). -/
theorem eNorm_termFactor_mul_tensorWeight_sup_of_isGroupFamily {K : Type*} [NormedField K]
    (u : Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx) → K)
    (v : ℕ → Multiset (Finset (C.pi (k + 1) hk').Idx) → K) (φ : Multiset (TermGroup C γ hk) → K)
    (f : TermGroup C γ hk → ℝ≥0∞)
    (g : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk) → ℝ≥0∞)
    {Inc R : TermGroup C γ hk → TermGroup C γ hk → Prop}
    {V : Finset (TermConstituent γ hk hk') → Prop}
    (hC : ∀ A, V A → CarriersValid Inc (A : Set (TermConstituent γ hk hk')))
    (hT : ∀ A, V A → TouchingValid A) (h𝔉 : IsGroupFamily Inc R V 𝔉) :
    ‖termFactor u v φ (𝔉.sup id)‖ₑ * tensorWeight f g (𝔉.sup id) =
      ∏ A ∈ 𝔉, ‖termFactor u v φ A‖ₑ * tensorWeight f g A := by
  rw [termFactor_sup_of_isGroupFamily u v φ hC h𝔉, tensorWeight_sup_of_isGroupFamily f g hT h𝔉,
    prod_mul_distrib, eNorm_eq_nnNorm, nnNorm_prod, ENNReal.ofNNReal_finsetProd]
  simp only [eNorm_eq_nnNorm]

/-- **`eNorm_termFactor_mul_tensorWeight_sup_of_isGroupFamily` for [WL]'s numerical factors**
(`numericalFactor`: the factors of the links and the vacuum occurrences formed from the weights of
the clusters of vacuum polymers at the configuration `H` and at the reference data `R₀`, and the
numbers `φ_k` of the old form). -/
theorem eNorm_numericalFactor_mul_tensorWeight_sup_of_isGroupFamily {N : ℕ} {G : GaugeGroup N}
    {t : CoreTerm C G k} {d : κ → ℕ} (F : DressedLoopForm t γ (d := d))
    {P : Finset (Finset (C.pi (k + 1) hk').Idx)} (H R₀ : P → ℂ)
    [DecidableEq (TermGroup C γ t.label.ord_le)]
    [DecidableEq (TermConstituent γ t.label.ord_le hk')]
    {𝔉 : Finset (Finset (TermConstituent γ t.label.ord_le hk'))}
    (f : TermGroup C γ t.label.ord_le → ℝ≥0∞)
    (g : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
      (TermGroup C γ t.label.ord_le) → ℝ≥0∞)
    {Inc R : TermGroup C γ t.label.ord_le → TermGroup C γ t.label.ord_le → Prop}
    {V : Finset (TermConstituent γ t.label.ord_le hk') → Prop}
    (hC : ∀ A, V A → CarriersValid Inc (A : Set (TermConstituent γ t.label.ord_le hk')))
    (hT : ∀ A, V A → TouchingValid A) (h𝔉 : IsGroupFamily Inc R V 𝔉) :
    ‖numericalFactor F H R₀ (𝔉.sup id)‖ₑ * tensorWeight f g (𝔉.sup id) =
      ∏ A ∈ 𝔉, ‖numericalFactor F H R₀ A‖ₑ * tensorWeight f g A :=
  eNorm_termFactor_mul_tensorWeight_sup_of_isGroupFamily _ _ _ f g hC hT h𝔉

end TermConstituent

end Step

end CoreLean.WilsonLoop
