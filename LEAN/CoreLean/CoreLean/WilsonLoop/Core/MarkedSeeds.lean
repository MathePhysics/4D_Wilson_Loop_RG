module

public import CoreLean.WilsonLoop.Core.PolymerIncompatibility
public import CoreLean.WilsonLoop.Core.PolymerRestriction
public import CoreLean.WilsonLoop.Core.SeedExponentiation
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.TouchingPart

/-!
# The quotient of a sum over seeds with a local factor

The Supplement (`Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`), `lem:marked-seeds`: in the
setting of `prop:seed-exponentiation` of the Core, let `B(F, ω)` be a bounded factor which does not
depend on the seeds whose bodies have no contact with a set `M` of cubes (the source's `D`).  Then
the sum over the seeds with the factor `B`, divided by the sum `Ξ` without it, is a sum over the
compatible families `A` of polymers which are all in contact with `M`,
`Σ_A e^{-Σ_{X ⋈ (M ∪ |A|)} 𝖤(X)} ∫ B(F_A, ω_A) Π_{Z ∈ A} dν_Z`.

## Main definitions

* `Cubes.SeedSystem.IsLocalFactor`: the hypotheses on `B`, among them `eq:mark-locality`.
* `Cubes.SeedSystem.pairsOf D Z`: the pairs `(F_Z, 𝐃_Z)` with the union `Z`, the index set of the
  components of the measure `ν_Z`; `Cubes.SeedSystem.joinPairs`: the union of a family of pairs.
* `Cubes.SeedSystem.markedIntegral`: `∫ B(F_A, ω_A) Π_{Z ∈ A} dν_Z`.
* `Cubes.SeedSystem.markedActivity`: the activity `𝖧(Z)` with the factor `B` under the integrals.

## Main statements

* `Cubes.SeedSystem.IsLocalData.markedActivity_union`: `B` is only seen by the part in contact
  with `M`.
* `Cubes.SeedSystem.IsLocalData.markedIntegral_eq_markedActivity`: the product of the measures
  `ν_Z` over a compatible family is the sum over the pairs with the union `|A|`.
* `CubeGrid.inv_partitionFunction_smul_sum_eq_sum_markedIntegral`: `lem:marked-seeds`.

## Implementation notes

* **Contact.**  The Supplement writes `X ⋈ M` when `X` and `M` have a cube or a wall in common.
  This is the relation `≁` of the Core, `PolymerGrid.NotSim`.
* **The measure `ν_Z`** is a complex measure on the disjoint union of the spaces `Ω_{F_Z}` over the
  pairs `(F_Z, 𝐃_Z)` with the union `Z`.  An integral against `Π_{Z ∈ A} dν_Z` is therefore the sum
  over the choices of a pair for every `Z ∈ A` of the integrals over `Ω_{F_A}`,
  `F_A = ⋃_{Z ∈ A} F_Z`, with the product of the densities; `markedIntegral` is this sum.
* **Values of `B`.**  The factor has values in a complex normed space, for the tensors of a word.
* **`𝖤(X)`** is `Cubes.polymerLog` of the activities, whose sum is `log Ξ`
  (`CubeGrid.seed_exponentiation`).

## References

* Supplement, `lem:marked-seeds`, `eq:mark-locality`, `eq:marked-seed-expansion`.
* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:seed-data`, `prop:seed-exponentiation`.
-/

@[expose] public section

open Finset MeasureTheory

namespace CoreLean.WilsonLoop

open PolymerGrid (NotSim notSim_symm)

namespace Cubes

namespace SeedSystem

variable {m : ℕ} [NeZero m] {S : Type*} [DecidableEq S] {Ω : S → Type*}
  [∀ σ, MeasurableSpace (Ω σ)] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (D : SeedSystem m Ω)

/-- **A bounded factor which is local about `M`** (Supplement, `lem:marked-seeds`): for the
admissible families `F` the function `B(F, ·)` is measurable, with a common bound, and
`B(F, ω) = B(F₁, ω|_{F₁})` if `F = F₁ ∪ F₂`, `F₁` and `F₂` are apart, and no body of `F₂` has a cube
or a wall in common with `M` (`eq:mark-locality`). -/
structure IsLocalFactor (B : ∀ F : Finset S, (∀ σ : F, Ω σ) → E) (M : Finset (Fin 4 → ZMod m)) :
    Prop where
  /-- The factor is measurable. -/
  aestronglyMeasurable : ∀ F ∈ D.admissible, AEStronglyMeasurable (B F) (D.familyMeasure F)
  /-- The factor is bounded. -/
  exists_norm_le : ∃ C : ℝ, ∀ F ∈ D.admissible, ∀ ω, ‖B F ω‖ ≤ C
  /-- The factor does not depend on the seeds without contact with `M`. -/
  apply_union : ∀ F₁ F₂ : Finset S, F₁ ∪ F₂ ∈ D.admissible → D.Apart F₁ F₂ →
    (∀ ρ ∈ F₂, ¬NotSim (D.body ρ) M) →
      ∀ ω, B (F₁ ∪ F₂) ω = B F₁ (restrict₂ (π := Ω) subset_union_left ω)

/-- **The pairs with the union `Z`**: the pairs `(F_Z, 𝐃_Z)` of the summands of `𝖧(Z)`. -/
noncomputable def pairsOf (Z : Finset (Fin 4 → ZMod m)) :
    Finset ((_ : Finset S) × Finset (Finset (Fin 4 → ZMod m))) :=
  {p ∈ D.pairs | D.pairUnion p = Z}

/-- **The union of a family of pairs**, `(⋃_i F_i, ⋃_i 𝐃_i)`. -/
def joinPairs {ι : Type*} (s : Finset ι)
    (q : ι → (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m))) :
    (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m)) :=
  ⟨s.biUnion fun i ↦ (q i).1, s.biUnion fun i ↦ (q i).2⟩

variable (w : ∀ F : Finset S, (∀ σ : F, Ω σ) → ℂ)
  (f : ∀ F : Finset S, Finset (Fin 4 → ZMod m) → (∀ σ : F, Ω σ) → ℂ)
  (B : ∀ F : Finset S, (∀ σ : F, Ω σ) → E)

/-- The term of a pair with the factor `B`, `∫ B(F) w_F Π_{Y ∈ 𝐃} (e^{f_F(Y)} - 1) dμ_F`. -/
noncomputable def markedPairIntegral (p : (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m))) : E :=
  ∫ ω, pairIntegrand w f p ω • B p.1 ω ∂D.familyMeasure p.1

/-- **The activity with the factor `B`**: the sum over the pairs with the union `Z` of the terms
with the factor `B`. -/
noncomputable def markedActivity (Z : Finset (Fin 4 → ZMod m)) : E :=
  ∑ p ∈ D.pairsOf Z, D.markedPairIntegral w f B p

/-- **The integral `∫ B(F_A, ω_A) Π_{Z ∈ A} dν_Z`** (Supplement, `lem:marked-seeds`): the sum over
the choices `q` of a pair `(F_Z, 𝐃_Z)` with the union `Z` for every `Z ∈ A` of the integrals over
`Ω_{F_A}`, `F_A = ⋃_{Z ∈ A} F_Z`, of `B(F_A, ω)` times the product over `Z ∈ A` of the densities
`w_{F_Z} Π_{Y ∈ 𝐃_Z} (e^{f_{F_Z}(Y)} - 1)` at `ω|_{F_Z}`. -/
noncomputable def markedIntegral (A : Finset (Finset (Fin 4 → ZMod m))) : E :=
  ∑ q ∈ Fintype.piFinset fun Z : A ↦ D.pairsOf Z,
    ∫ ω, (∏ Z : A, pairIntegrand w f (q Z) (restrict₂ (π := Ω)
        (subset_biUnion_of_mem (fun Z ↦ (q Z).1) (mem_univ Z)) ω)) •
      B (joinPairs univ q).1 ω ∂D.familyMeasure (joinPairs univ q).1

variable {D w f B} {β : Finset (Fin 4 → ZMod m) → ℝ} {M Z Z₁ Z₂ : Finset (Fin 4 → ZMod m)}
  {A : Finset (Finset (Fin 4 → ZMod m))}
  {p q : (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m))}

theorem mem_pairsOf : p ∈ D.pairsOf Z ↔ p ∈ D.pairs ∧ D.pairUnion p = Z :=
  mem_filter

variable (D w f) in
theorem activity_eq_sum_pairsOf (Z : Finset (Fin 4 → ZMod m)) :
    D.activity w f Z = ∑ p ∈ D.pairsOf Z, D.pairIntegral w f p :=
  rfl

/-! ### The union of two pairs -/

section Union

variable (hZ : (wallGraph (ZMod m)).Separated (Z₁ : Set (Fin 4 → ZMod m)) Z₂)
include hZ

/-- The union of two pairs with separated unions is a pair with the union of the unions. -/
theorem union_mem_pairsOf (hp : p ∈ D.pairsOf Z₁) (hq : q ∈ D.pairsOf Z₂) :
    (⟨p.1 ∪ q.1, p.2 ∪ q.2⟩ : (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m))) ∈
      D.pairsOf (Z₁ ∪ Z₂) := by
  obtain ⟨hp, hpZ⟩ := mem_pairsOf.1 hp
  obtain ⟨hq, hqZ⟩ := mem_pairsOf.1 hq
  obtain ⟨hF, hE⟩ := mem_pairs.1 hp
  obtain ⟨hF', hE'⟩ := mem_pairs.1 hq
  obtain ⟨hapart, h₁₂, h₂₁, -⟩ := apart_of_pairUnion hZ hp hpZ hqZ
  have hF₂ := (D.union_mem_iff _ _ hapart).2 ⟨hF, hF'⟩
  refine mem_pairsOf.2 ⟨mem_pairs.2 ⟨hF₂, union_subset
    (fun Y hY ↦ mem_terms_union hF₂ hapart (hE hY) (h₁₂ Y hY)) fun Y hY ↦ ?_⟩, ?_⟩
  · rw [union_comm]
    exact mem_terms_union (union_comm q.1 p.1 ▸ hF₂) hapart.symm (hE' hY) (h₂₁ Y hY)
  · rw [← hpZ, ← hqZ, pairUnion, pairUnion, pairUnion, union_biUnion, union_biUnion,
      union_union_union_comm]

/-- The part in `Z₁` of a pair with the union `Z₁ ∪ Z₂` is a pair with the union `Z₁`. -/
theorem pairPart_mem_pairsOf (hp : p ∈ D.pairsOf (Z₁ ∪ Z₂)) : D.pairPart Z₁ p ∈ D.pairsOf Z₁ := by
  obtain ⟨hp, hpZ⟩ := mem_pairsOf.1 hp
  exact mem_pairsOf.2 ⟨pairPart_mem hZ hp hpZ.subset, pairUnion_pairPart hZ hp hpZ⟩

/-- **A sum over the pairs with the union `Z₁ ∪ Z₂`** of two separated unions is the double sum over
the pairs with the unions `Z₁` and `Z₂` (Core, the proof of `prop:seed-exponentiation`(i)). -/
theorem sum_pairsOf_union {N : Type*} [AddCommMonoid N]
    (φ : (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m)) → N) :
    ∑ p ∈ D.pairsOf (Z₁ ∪ Z₂), φ p =
      ∑ p ∈ D.pairsOf Z₁, ∑ q ∈ D.pairsOf Z₂, φ ⟨p.1 ∪ q.1, p.2 ∪ q.2⟩ := by
  rw [← sum_product']
  have hZ' := hZ.symm
  symm
  refine sum_nbij' (fun q ↦ ⟨q.1.1 ∪ q.2.1, q.1.2 ∪ q.2.2⟩)
    (fun p ↦ (D.pairPart Z₁ p, D.pairPart Z₂ p)) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (fun q hq ↦ ?_)
    (fun p hp ↦ ?_) fun _ _ ↦ rfl
  · exact union_mem_pairsOf hZ (mem_product.1 hq).1 (mem_product.1 hq).2
  · exact mem_product.2 ⟨pairPart_mem_pairsOf hZ hp,
      pairPart_mem_pairsOf hZ' (union_comm Z₁ Z₂ ▸ hp)⟩
  · obtain ⟨p, q⟩ := q
    obtain ⟨hp, hq⟩ := mem_product.1 hq
    obtain ⟨hp, hpZ⟩ := mem_pairsOf.1 hp
    obtain ⟨hq, hqZ⟩ := mem_pairsOf.1 hq
    refine Prod.ext (pairPart_union_left hZ hq hpZ hqZ) ?_
    simp only [union_comm p.1, union_comm p.2]
    exact pairPart_union_left hZ' hp hqZ hpZ
  · obtain ⟨hp, hpZ⟩ := mem_pairsOf.1 hp
    exact pairPart_union hZ hp hpZ.subset

/-- **The density of a union of pairs is the product of the densities** (Core, the proof of
`prop:seed-exponentiation`(i)). -/
theorem IsLocalData.pairIntegrand_union (h : D.IsLocalData β w f) (hp : p ∈ D.pairsOf Z₁)
    (hq : q ∈ D.pairsOf Z₂) (ω : ∀ σ : ↥(p.1 ∪ q.1), Ω σ) :
    pairIntegrand w f ⟨p.1 ∪ q.1, p.2 ∪ q.2⟩ ω =
      pairIntegrand w f p (restrict₂ (π := Ω) subset_union_left ω) *
        pairIntegrand w f q (restrict₂ (π := Ω) subset_union_right ω) := by
  obtain ⟨hF, hE⟩ := mem_pairs.1 (mem_pairsOf.1 (union_mem_pairsOf hZ hp hq)).1
  obtain ⟨hp, hpZ⟩ := mem_pairsOf.1 hp
  obtain ⟨hapart, h₁₂, h₂₁, hdisj⟩ := apart_of_pairUnion hZ hp hpZ (mem_pairsOf.1 hq).2
  simp only [pairIntegrand]
  rw [h.weight_union _ _ hF hapart, prod_union hdisj,
    prod_congr rfl fun Y hY ↦ by
      rw [h.term_union _ _ hF hapart Y (hE (mem_union_left _ hY)) (h₁₂ Y hY)],
    prod_congr (s₁ := q.2) rfl fun Y hY ↦ by
      rw [h.term_union_right hF hapart (hE (mem_union_right _ hY)) (h₂₁ Y hY)]]
  ring

/-- **The seeds without contact with `M` integrate out** (Supplement, the proof of
`lem:marked-seeds`): if `Z₂` has no contact with `M`, the term with the factor `B` of a union of two
pairs with the unions `Z₁` and `Z₂` is the term of the second pair times the term with the factor
`B` of the first. -/
theorem IsLocalData.markedPairIntegral_union (h : D.IsLocalData β w f) (hB : D.IsLocalFactor B M)
    (hM : ¬NotSim Z₂ M) (hp : p ∈ D.pairsOf Z₁) (hq : q ∈ D.pairsOf Z₂) :
    D.markedPairIntegral w f B ⟨p.1 ∪ q.1, p.2 ∪ q.2⟩ =
      D.pairIntegral w f q • D.markedPairIntegral w f B p := by
  have hF := (mem_pairs.1 (mem_pairsOf.1 (union_mem_pairsOf hZ hp hq)).1).1
  have hapart := (apart_of_pairUnion hZ (mem_pairsOf.1 hp).1 (mem_pairsOf.1 hp).2
    (mem_pairsOf.1 hq).2).1
  have hbody : ∀ ρ ∈ q.1, ¬NotSim (D.body ρ) M := fun ρ hρ hn ↦
    hM (hn.mono ((mem_pairsOf.1 hq).2 ▸ body_subset_pairUnion hρ) subset_rfl)
  have key : ∀ ω : ∀ σ : ↥(p.1 ∪ q.1), Ω σ,
      pairIntegrand w f ⟨p.1 ∪ q.1, p.2 ∪ q.2⟩ ω • B (p.1 ∪ q.1) ω =
        pairIntegrand w f q (restrict₂ (π := Ω) subset_union_right ω) •
          pairIntegrand w f p (restrict₂ (π := Ω) subset_union_left ω) •
            B p.1 (restrict₂ (π := Ω) subset_union_left ω) := fun ω ↦ by
    rw [h.pairIntegrand_union hZ hp hq, hB.apply_union _ _ hF hapart hbody, smul_smul, mul_comm]
  simp only [markedPairIntegral, pairIntegral, familyMeasure, key]
  rw [← (measurePreserving_piFinsetUnion hapart.disjoint D.measure).integral_comp',
    ← integral_prod_smul, ← integral_prod_swap]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  have hl : restrict₂ (π := Ω) subset_union_left
      (MeasurableEquiv.piFinsetUnion Ω hapart.disjoint x.swap) = x.2 :=
    funext fun σ ↦ Equiv.piFinsetUnion_left Ω hapart.disjoint σ.2 _
  have hr : restrict₂ (π := Ω) subset_union_right
      (MeasurableEquiv.piFinsetUnion Ω hapart.disjoint x.swap) = x.1 :=
    funext fun σ ↦ Equiv.piFinsetUnion_right Ω hapart.disjoint σ.2 _
  simp only [hl, hr]

/-- **The factor is only seen by the part in contact with `M`**: for separated `Z₁` and `Z₂`, of
which `Z₂` has no contact with `M`, the activity of `Z₁ ∪ Z₂` with the factor `B` is `𝖧(Z₂)` times
that of `Z₁`. -/
theorem IsLocalData.markedActivity_union (h : D.IsLocalData β w f) (hB : D.IsLocalFactor B M)
    (hM : ¬NotSim Z₂ M) :
    D.markedActivity w f B (Z₁ ∪ Z₂) = D.activity w f Z₂ • D.markedActivity w f B Z₁ := by
  simp only [markedActivity, activity_eq_sum_pairsOf]
  rw [sum_pairsOf_union hZ, sum_smul_sum, sum_comm]
  exact sum_congr rfl fun q hq ↦ sum_congr rfl fun p hp ↦
    h.markedPairIntegral_union hZ hB hM hp hq

end Union

/-! ### The integral against the product of the measures `ν_Z` -/

omit [NeZero m] [DecidableEq S] [∀ σ, MeasurableSpace (Ω σ)] in
/-- Equal pairs have the same density at the restrictions of a point. -/
theorem pairIntegrand_restrict_congr {F : Finset S} (h : p = q) (hp : p.1 ⊆ F) (hq : q.1 ⊆ F)
    (ω : ∀ σ : F, Ω σ) :
    pairIntegrand w f p (restrict₂ (π := Ω) hp ω) =
      pairIntegrand w f q (restrict₂ (π := Ω) hq ω) := by
  subst h
  rfl

section Family

variable {ι : Type*} {Q : ι → Finset (Fin 4 → ZMod m)}
  {c : ι → (_ : Finset S) × Finset (Finset (Fin 4 → ZMod m))}

omit [NeZero m] in
theorem joinPairs_insert [DecidableEq ι] (i : ι) (s : Finset ι) :
    joinPairs (insert i s) c = ⟨(c i).1 ∪ (joinPairs s c).1, (c i).2 ∪ (joinPairs s c).2⟩ := by
  simp only [joinPairs, biUnion_insert]

variable (hQ : Pairwise fun i j ↦ (wallGraph (ZMod m)).Separated (Q i : Set (Fin 4 → ZMod m)) (Q j))
  (hc : ∀ i, c i ∈ D.pairsOf (Q i))
include hQ hc

/-- The union of pairs with pairwise separated unions is a pair. -/
theorem joinPairs_mem_pairsOf (s : Finset ι) : joinPairs s c ∈ D.pairsOf (s.biUnion Q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact mem_pairsOf.2 ⟨mem_pairs.2 ⟨D.empty_mem, empty_subset _⟩, by
      simp [joinPairs, pairUnion]⟩
  | insert i s hi ih =>
    rw [joinPairs_insert, biUnion_insert]
    exact union_mem_pairsOf
      (SimpleGraph.separated_biUnion_right.2 fun j hj ↦ hQ fun h ↦ hi (h ▸ hj)) (hc i) ih

/-- **The density of a union of pairs** with pairwise separated unions is the product of their
densities. -/
theorem IsLocalData.pairIntegrand_joinPairs (h : D.IsLocalData β w f) {F : Finset S}
    (hF : ∀ i, (c i).1 ⊆ F) (s : Finset ι) (ω : ∀ σ : F, Ω σ) :
    pairIntegrand w f (joinPairs s c)
        (restrict₂ (π := Ω) (biUnion_subset.2 fun i _ ↦ hF i) ω) =
      ∏ i ∈ s, pairIntegrand w f (c i) (restrict₂ (π := Ω) (hF i) ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairIntegrand, joinPairs, h.weight_empty]
  | insert i s hi ih =>
    have hsub : (joinPairs s c).1 ⊆ F := biUnion_subset.2 fun i _ ↦ hF i
    have hs : (wallGraph (ZMod m)).Separated (Q i : Set (Fin 4 → ZMod m))
        (s.biUnion Q : Finset _) :=
      SimpleGraph.separated_biUnion_right.2 fun j hj ↦ hQ fun h ↦ hi (h ▸ hj)
    rw [prod_insert hi, ← ih]
    exact (pairIntegrand_restrict_congr (joinPairs_insert i s) _ (union_subset (hF i) hsub) ω).trans
      (h.pairIntegrand_union hs (hc i) (joinPairs_mem_pairsOf hQ hc s) _)

/-- The part of a union of pairs in one of the unions is the pair with this union. -/
theorem pairPart_joinPairs [Fintype ι] (i : ι) : D.pairPart (Q i) (joinPairs univ c) = c i := by
  classical
  have hi : insert i (univ.erase i) = (univ : Finset ι) := insert_erase (mem_univ i)
  rw [← hi, joinPairs_insert]
  have hs := joinPairs_mem_pairsOf hQ hc (univ.erase i)
  exact pairPart_union_left
    (SimpleGraph.separated_biUnion_right.2 fun j hj ↦ hQ (ne_of_mem_erase hj).symm)
    (mem_pairsOf.1 hs).1 (mem_pairsOf.1 (hc i)).2 (mem_pairsOf.1 hs).2

end Family

omit [NeZero m] in
/-- The members of a compatible family are pairwise separated. -/
theorem pairwise_separated_coe (hA : (wallGraph (ZMod m)).IsComponentFamily A) :
    Pairwise fun Z Z' : A ↦ (wallGraph (ZMod m)).Separated (Z.1 : Set (Fin 4 → ZMod m)) Z'.1 :=
  fun Z Z' h ↦ hA.2 Z.2 Z'.2 fun h' ↦ h (Subtype.ext h')

/-- The parts of a pair in the members of a compatible family with its union make up the pair. -/
theorem joinPairs_pairPart (hA : (wallGraph (ZMod m)).IsComponentFamily A)
    (hp : p ∈ D.pairsOf (univ.biUnion fun Z : A ↦ Z.1)) :
    joinPairs univ (fun Z : A ↦ D.pairPart Z.1 p) = p := by
  obtain ⟨F, 𝒟⟩ := p
  obtain ⟨hp, hpA⟩ := mem_pairsOf.1 hp
  obtain ⟨hF, hE⟩ := mem_pairs.1 hp
  -- a connected set in the union lies in one member
  have key : ∀ X, IsConn X → X ⊆ D.pairUnion ⟨F, 𝒟⟩ → ∃ Z : A, X ⊆ Z.1 := fun X hX hXp ↦ by
    obtain ⟨x, hx⟩ := hX.nonempty
    obtain ⟨Z, -, hxZ⟩ := mem_biUnion.1 (hpA ▸ hXp hx)
    refine ⟨Z, fun y hy ↦ mem_coe.1 ?_⟩
    refine ((SimpleGraph.connected_induce_iff_reachableIn.1 hX).2 x hx y hy).mem_of_closed
      (mem_coe.2 hxZ) fun u hu v hv huv ↦ ?_
    obtain ⟨Z', -, hvZ'⟩ := mem_biUnion.1 (hpA ▸ hXp (mem_coe.1 hv))
    by_cases hne : Z = Z'
    · exact hne ▸ hvZ'
    · exact absurd huv (pairwise_separated_coe hA hne u hu v hvZ').2
  simp only [joinPairs, pairPart]
  congr 1
  · ext σ
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦
      (key _ (D.isConn_body σ) (body_subset_pairUnion h)).imp fun _ h' ↦ ⟨h, h'⟩⟩
  · ext Y
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨fun ⟨_, h, _⟩ ↦ h, fun h ↦
      (key _ (D.isConn_of_mem_terms F hF Y (hE h)) (subset_pairUnion h)).imp fun _ h' ↦ ⟨h, h'⟩⟩

/-- **The product of the measures `ν_Z`** (Supplement, the proof of `lem:marked-seeds`): over a
compatible family `A` the integral `∫ B(F_A, ω_A) Π_{Z ∈ A} dν_Z` is the activity of the union `|A|`
with the factor `B`. -/
theorem IsLocalData.markedIntegral_eq_markedActivity (h : D.IsLocalData β w f)
    (hA : (wallGraph (ZMod m)).IsComponentFamily A) :
    D.markedIntegral w f B A = D.markedActivity w f B (A.sup id) := by
  have hQ := pairwise_separated_coe hA
  have hsup : A.sup id = univ.biUnion fun Z : A ↦ Z.1 := by
    ext x
    simp
  have hc : ∀ q ∈ Fintype.piFinset fun Z : A ↦ D.pairsOf Z.1, ∀ Z, q Z ∈ D.pairsOf Z.1 :=
    fun q hq ↦ Fintype.mem_piFinset.1 hq
  rw [hsup, markedIntegral, markedActivity]
  refine sum_nbij' (fun q ↦ joinPairs univ q) (fun p Z ↦ D.pairPart Z.1 p)
    (fun q hq ↦ joinPairs_mem_pairsOf hQ (hc q hq) univ)
    (fun p hp ↦ Fintype.mem_piFinset.2 fun Z ↦ ?_)
    (fun q hq ↦ funext (pairPart_joinPairs hQ (hc q hq))) (fun p hp ↦ joinPairs_pairPart hA hp)
    fun q hq ↦ integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  · have hZ : insert Z (univ.erase Z) = (univ : Finset A) := insert_erase (mem_univ Z)
    rw [← hZ, biUnion_insert] at hp
    exact pairPart_mem_pairsOf
      (SimpleGraph.separated_biUnion_right.2 fun Z' hZ' ↦ hQ (ne_of_mem_erase hZ').symm) hp
  · exact congrArg (· • B _ ω) (h.pairIntegrand_joinPairs hQ (hc q hq)
      (fun Z ↦ subset_biUnion_of_mem (fun Z ↦ (q Z).1) (mem_univ Z)) univ ω).symm

/-! ### The sum over the seeds with the factor -/

/-- **The sum over the seeds with the factor `B` is the sum over all unions `Z` of cubes of the
activities with the factor `B`**: the exponential is expanded in the subsets of `𝒴(F)`. -/
theorem IsLocalData.sum_integral_smul_eq_sum_markedActivity (h : D.IsLocalData β w f)
    (hB : D.IsLocalFactor B M) :
    ∑ F ∈ D.admissible,
        ∫ ω, (w F ω * Complex.exp (∑ Y ∈ D.terms F, f F Y ω)) • B F ω ∂D.familyMeasure F =
      ∑ Z, D.markedActivity w f B Z := by
  obtain ⟨C, hC⟩ := hB.exists_norm_le
  simp only [markedActivity, pairsOf]
  rw [sum_fiberwise, pairs, sum_sigma]
  refine sum_congr rfl fun F hF ↦ ?_
  simp only [markedPairIntegral]
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_))
    (integral_finsetSum _ fun 𝒟 h𝒟 ↦ (h.integrable_pairIntegrand (p := ⟨F, 𝒟⟩)
      (mem_pairs.2 ⟨hF, mem_powerset.1 h𝒟⟩)).smul_bdd C (hB.aestronglyMeasurable F hF)
        (Filter.Eventually.of_forall (hC F hF)))
  simp only [pairIntegrand]
  rw [Complex.exp_sum_eq_sum_powerset_prod_exp_sub_one, mul_sum, sum_smul]

/-- **The activity of a union of cubes is the product of the activities of its components** (Core,
the proof of `prop:seed-exponentiation`(i)). -/
theorem IsLocalData.activity_eq_prod_components (h : D.IsLocalData β w f)
    (Z : Finset (Fin 4 → ZMod m)) : D.activity w f Z = ∏ C ∈ components Z, D.activity w f C := by
  rw [components_eq_parts_componentsIn]
  rcases Z.eq_empty_or_nonempty with rfl | hZ
  · rw [h.activity_empty, Finpartition.parts_eq_empty_iff.2 rfl, prod_empty]
  · exact SimpleGraph.eq_prod_parts_componentsIn (φ := D.activity w f)
      (fun t u htu _ _ ↦ h.activity_union htu) hZ

open scoped Classical in
/-- **The sum of the activities of the unions without contact with `M`** is the polymer sum over the
polymers without contact with `M`. -/
theorem IsLocalData.sum_activity_eq_polymerSum (h : D.IsLocalData β w f)
    (M : Finset (Fin 4 → ZMod m)) :
    ∑ Z with ¬NotSim Z M, D.activity w f Z =
      polymerSum (compatibleWith (domains m) {M}) fun Z ↦ D.activity w f Z := by
  rw [← sum_prod_components_eq_polymerSum _ fun Z hZ ↦ mem_domains.1 (compatibleWith_subset hZ)]
  refine sum_congr (filter_congr fun Z _ ↦ ?_) fun Z _ ↦ h.activity_eq_prod_components Z
  simp only [subset_iff, mem_compatibleWith_singleton, mem_domains]
  refine ⟨fun hZ C hC ↦ ⟨isConn_of_mem_components hC, fun ⟨c, hc, hcM⟩ ↦ hZ ⟨c, ?_, hcM⟩⟩,
    fun hZ ⟨c, hc, hcM⟩ ↦ ?_⟩
  · exact biUnion_components Z ▸ mem_biUnion.2 ⟨C, hC, hc⟩
  · exact (hZ (mem_components.2 ⟨c, hc, rfl⟩)).2 ⟨c, self_mem_component hc, hcM⟩

open scoped Classical in
/-- **The sum over the seeds with a local factor** (Supplement, the proof of `lem:marked-seeds`):
the polymers in contact with `M` form a compatible family `A`, over which the factor is integrated,
and the others sum to the polymer sum over the polymers without contact with `M ∪ |A|`. -/
theorem IsLocalData.sum_integral_smul_eq_sum_polymerSum_smul (h : D.IsLocalData β w f)
    (hB : D.IsLocalFactor B M) :
    ∑ F ∈ D.admissible,
        ∫ ω, (w F ω * Complex.exp (∑ Y ∈ D.terms F, f F Y ω)) • B F ω ∂D.familyMeasure F =
      ∑ A with (wallGraph (ZMod m)).IsComponentFamily A ∧ ∀ Z ∈ A, NotSim Z M,
        polymerSum (compatibleWith (domains m) {M ∪ A.sup id}) (fun Z ↦ D.activity w f Z) •
          D.markedIntegral w f B A := by
  -- the cubes in contact with `M`
  set T : Finset (Fin 4 → ZMod m) := {c | NotSim {c} M} with hT
  have hTdisj : ∀ X, Disjoint X T ↔ ¬NotSim X M := fun X ↦ by
    simp [hT, disjoint_left, NotSim]
  calc _ = ∑ Z, D.markedActivity w f B Z := h.sum_integral_smul_eq_sum_markedActivity hB
    _ = ∑ Z, D.activity w f (Z \ (wallGraph (ZMod m)).touchingPart Z T) •
          D.markedActivity w f B ((wallGraph (ZMod m)).touchingPart Z T) := by
        refine sum_congr rfl fun Z _ ↦ ?_
        rw [← h.markedActivity_union SimpleGraph.separated_sdiff_touchingPart.symm hB
          ((hTdisj _).1 SimpleGraph.disjoint_sdiff_touchingPart),
          union_sdiff_of_subset SimpleGraph.touchingPart_subset]
    _ = ∑ V with (wallGraph (ZMod m)).ComponentsMeet V T,
          ∑ W with Disjoint W T ∧ (wallGraph (ZMod m)).Separated (W : Set (Fin 4 → ZMod m)) V,
            D.activity w f W • D.markedActivity w f B V :=
        SimpleGraph.sum_touchingPart_sdiff T fun V W ↦
          D.activity w f W • D.markedActivity w f B V
    _ = ∑ V with (wallGraph (ZMod m)).ComponentsMeet V T,
          polymerSum (compatibleWith (domains m) {M ∪ V}) (fun Z ↦ D.activity w f Z) •
            D.markedActivity w f B V := by
        refine sum_congr rfl fun V _ ↦ ?_
        rw [← h.sum_activity_eq_polymerSum, sum_smul]
        refine sum_congr (filter_congr fun W _ ↦ ?_) fun _ _ ↦ rfl
        rw [hTdisj, ← not_notSim_iff_separated, PolymerGrid.notSim_union_right, not_or]
    _ = _ := by
        rw [SimpleGraph.sum_componentsMeet]
        simp only [hTdisj, not_not]
        exact sum_congr rfl fun A hA ↦ by
          rw [h.markedIntegral_eq_markedActivity (mem_filter.1 hA).2.1]

end SeedSystem

end Cubes

namespace CubeGrid

open Cubes

variable {n : ℕ} [NeZero n] {g : CubeGrid n} {S : Type*} [DecidableEq S] [Fintype S]
  {Ω : S → Type*} [∀ σ, MeasurableSpace (Ω σ)] {D : SeedSystem g.num Ω} {N τ α κ κ' : ℝ}
  {w : ∀ F : Finset S, (∀ σ : F, Ω σ) → ℂ}
  {f : ∀ F : Finset S, Finset g.Idx → (∀ σ : F, Ω σ) → ℂ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {B : ∀ F : Finset S, (∀ σ : F, Ω σ) → E} {M : Finset g.Idx}

open scoped Classical in
/-- **The quotient for a local factor** (Supplement, `lem:marked-seeds`,
`eq:marked-seed-expansion`): in the setting of `prop:seed-exponentiation` of the Core let `B(F, ω)`
be a bounded measurable factor with `eq:mark-locality` for a set `M` of cubes.  Then
`Ξ⁻¹ Σ_F ∫ B(F, ω) w_F e^{Σ_Y f_F(Y)} dμ_F =
  Σ_A e^{-Σ_{X ⋈ (M ∪ |A|)} 𝖤(X)} ∫ B(F_A, ω_A) Π_{Z ∈ A} dν_Z`,
where `A` ranges over the families of pairwise compatible polymers, each with a cube or a wall in
common with `M`, and `X` over the connected unions with one in common with `M ∪ |A|`. -/
theorem inv_partitionFunction_smul_sum_eq_sum_markedIntegral (hD : D.IsBounded N τ)
    (hc : SeedConditions N τ α κ κ') (h : D.IsLocalData (g.seedTermBound α κ') w f)
    (hB : D.IsLocalFactor B M) :
    (D.partitionFunction w f)⁻¹ • ∑ F ∈ D.admissible,
        ∫ ω, (w F ω * Complex.exp (∑ Y ∈ D.terms F, f F Y ω)) • B F ω ∂D.familyMeasure F =
      ∑ A with (wallGraph (ZMod g.num)).IsComponentFamily A ∧ ∀ Z ∈ A, NotSim Z M,
        Complex.exp (-∑ X ∈ domains g.num with NotSim X (M ∪ A.sup id),
          polymerLog (domains g.num) (fun Z ↦ D.activity w f Z) X) • D.markedIntegral w f B A := by
  have hΞ := (seed_exponentiation hD hc h).1
  rw [h.sum_integral_smul_eq_sum_polymerSum_smul hB, smul_sum]
  refine sum_congr rfl fun A _ ↦ ?_
  rw [polymerSum_compatibleWith (fun Z hZ ↦ mem_domains.1 hZ)
    (by linarith [hc.kappa2_add_one_le]) (seedEpsilon_nonneg hD) hc.seedEpsilon_le
    (fun Z hZ ↦ norm_activity_le hD hc h (mem_domains.1 hZ)), ← h.partitionFunction_eq_polymerSum,
    smul_smul, inv_mul_cancel_left₀ hΞ]

end CubeGrid

end CoreLean.WilsonLoop
