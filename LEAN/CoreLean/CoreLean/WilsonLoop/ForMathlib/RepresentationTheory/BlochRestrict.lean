module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochBlock

/-!
# The Bloch decomposition along a homomorphism of translation groups

Let `φ : H →+ G` be a homomorphism of finite abelian groups: the translations of a coarse lattice
`T^{(k)}` read on a finer lattice (Supplement `S-prop:one-loop-window`, Step 2: "the fields of a
level decompose under the translations of `T^{(k)}`").  A representation `ρ` of `G` (on the fields
of the fine lattice) restricts to the representation `ρ ∘ φ` of `H`, and a character `ψ₀` of `G`
(the plane wave of a fine momentum `θ`) restricts to the character `ψ₀ ∘ φ` of `H` (the plane wave
of the coarse momentum `p` of which `θ` is an alias).

The isotypic component of a character `η` of `H` in `ρ ∘ φ` is the sum of the isotypic components
of the characters `χ` of `G` with `χ ∘ φ = η`; for the real projections of sets of characters closed
under `χ ↦ -χ` this is `Representation.realIsotypicProj_comp`.  The restriction maps the multiples
of `ψ₀` to those of `ψ₀ ∘ φ`, so that it induces a map of the cosets
(`AddChar.restrictCoset`), and the pair `{𝒪, -𝒪}` of the restriction of `χ` is the image of the
pair of `χ` (`AddChar.blochPair_compAddMonoidHom`).  So the real Bloch block of `ρ ∘ φ` of a coarse
pair is the sum of the real Bloch blocks of `ρ` of the fine pairs above it
(`Representation.realBlochProj_comp`, `Representation.blochBlock_comp`): "each coset of `T^{(k)}`
is a union of fibres of that level".  The coarse pair of `χ` is not that of `ℤ(ψ₀ ∘ φ)` exactly when
`χ ∘ φ ∉ ℤ(ψ₀ ∘ φ)` (`AddChar.restrictCoset_image_blochPair_mem_nonzeroBlochPairs_iff`), and the
fine pairs above the coarse pairs `𝒪 ≠ ℤ(ψ₀ ∘ φ)` are pairs `𝒪' ≠ ℤψ₀`
(`AddChar.mem_nonzeroBlochPairs_of_restrictCoset_image`).

## Main definitions

* `AddChar.restrictHom φ`: the restriction `χ ↦ χ ∘ φ` of the characters, a homomorphism of the
  duals.
* `AddChar.restrictCoset φ ψ₀`: the map it induces from the cosets of `ℤψ₀` to those of
  `ℤ(ψ₀ ∘ φ)`.
* `AddChar.blochPairsAbove φ ψ₀ s`: the fine pairs above a set `s` of coarse pairs, with
  `AddChar.sum_blochPairsAbove`: a sum over them is the sum over `s` of the sums over the fine pairs
  above each coarse pair.

## Main statements

* `AddChar.blochPair_compAddMonoidHom`: the coarse pair of `χ ∘ φ` is the image of the fine pair
  of `χ`.
* `AddChar.mapDomain_realIdempotent`: the image of the real idempotent of a set `t` of characters
  of `H` is the real idempotent of the characters of `G` which restrict into `t`.
* `Representation.realIsotypicProj_comp`, `Representation.realIsotypicProj_eq_sum_fibres`.
* `Representation.realBlochProj_comp`, `Representation.blochBlock_comp`: **the coarse real Bloch
  projections and blocks are the sums of the fine ones above them.**
* `Representation.eq_sum_realBlochProj_of_mem_blochBlock_comp`: a vector of a coarse block is the
  sum of its fine real Bloch projections above the coarse pair.
* `Representation.finrank_blochBlock_comp`: **the dimension of a coarse block is the sum of those
  of the fine blocks above it.**
* `Representation.IsKerIntertwining.det_blochBlockMap_comp`: **the determinant of the coarse block
  of an operator which commutes with the fine translations `ker ψ₀` is the product of the
  determinants of its fine blocks above it**; `IsKerIntertwining.det_blochBlockMap_comp_ne_zero`,
  `log_det_blochBlockMap_comp`, `log_abs_det_blochBlockMap_comp`: it does not vanish when they do
  not, and the logarithms are sums.

## Implementation notes

Goes with the real Bloch blocks of `Bloch.lean` (the isotypic components of the characters of a
finite abelian group, paired into real blocks); with them, a Mathlib candidate for a new file in
`Mathlib/RepresentationTheory/`, next to `Mathlib/RepresentationTheory/Invariants.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets"), `S-prop:one-loop-window`
  (Step 2).
-/

@[expose] public section

open Finset MonoidAlgebra

namespace AddChar

section Restrict

variable {H G M : Type*} [AddCommGroup H] [AddCommGroup G] [CommMonoid M] (φ : H →+ G)

/-- **The restriction of the characters along `φ`**, `χ ↦ χ ∘ φ`, as a homomorphism of the dual
groups. -/
def restrictHom : AddChar G M →+ AddChar H M where
  toFun χ := χ.compAddMonoidHom φ
  map_zero' := by ext; simp
  map_add' χ χ' := by ext; simp

@[simp]
theorem restrictHom_apply (χ : AddChar G M) : restrictHom φ χ = χ.compAddMonoidHom φ :=
  rfl

variable (ψ₀ : AddChar G M)

/-- **The restriction maps the multiples of `ψ₀` to those of `ψ₀ ∘ φ`.** -/
theorem compAddMonoidHom_mem_zmultiples {χ : AddChar G M}
    (hχ : χ ∈ AddSubgroup.zmultiples ψ₀) :
    χ.compAddMonoidHom φ ∈ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ) := by
  obtain ⟨k, rfl⟩ := hχ
  exact ⟨k, by simp [← restrictHom_apply]⟩

/-- **The map of the cosets induced by the restriction**: the coset of `χ` modulo `ℤψ₀` goes to
the coset of `χ ∘ φ` modulo `ℤ(ψ₀ ∘ φ)`. -/
noncomputable def restrictCoset :
    AddChar G M ⧸ AddSubgroup.zmultiples ψ₀ →+
      AddChar H M ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ) :=
  QuotientAddGroup.map _ _ (restrictHom φ) <| AddSubgroup.zmultiples_le.2 <|
    compAddMonoidHom_mem_zmultiples φ ψ₀ (AddSubgroup.mem_zmultiples ψ₀)

@[simp]
theorem restrictCoset_mk (χ : AddChar G M) :
    restrictCoset φ ψ₀ (χ : AddChar G M ⧸ AddSubgroup.zmultiples ψ₀) =
      ((χ.compAddMonoidHom φ : AddChar H M) : _ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ)) :=
  rfl

end Restrict

section RestrictPair

variable {H G : Type*} [AddCommGroup H] [AddCommGroup G] (φ : H →+ G) (ψ₀ : AddChar G ℂ)

/-- **The coarse pair `{𝒪, -𝒪}` of the restriction `χ ∘ φ` is the image of the fine pair of `χ`.**
-/
theorem blochPair_compAddMonoidHom (χ : AddChar G ℂ) :
    (ψ₀.compAddMonoidHom φ).blochPair (χ.compAddMonoidHom φ) =
      (ψ₀.blochPair χ).image (restrictCoset φ ψ₀) := by
  classical
  have h : (-χ).compAddMonoidHom φ = -χ.compAddMonoidHom φ := by
    rw [← restrictHom_apply, map_neg, restrictHom_apply]
  simp only [blochPair, image_insert, image_singleton, restrictCoset_mk, h]

/-- **The coarse pair of `χ` is not that of `ℤ(ψ₀ ∘ φ)` exactly when `χ ∘ φ ∉ ℤ(ψ₀ ∘ φ)`.** -/
theorem restrictCoset_image_blochPair_mem_nonzeroBlochPairs_iff [Fintype H] {χ : AddChar G ℂ} :
    (ψ₀.blochPair χ).image (restrictCoset φ ψ₀) ∈ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs ↔
      χ.compAddMonoidHom φ ∉ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ) := by
  rw [← blochPair_compAddMonoidHom, blochPair_mem_nonzeroBlochPairs_iff]

/-- **A fine pair above a coarse pair `𝒪 ≠ ℤ(ψ₀ ∘ φ)` is a pair `𝒪' ≠ ℤψ₀`**: the restriction maps
`ℤψ₀` into `ℤ(ψ₀ ∘ φ)`. -/
theorem mem_nonzeroBlochPairs_of_restrictCoset_image [Fintype H] [Fintype G]
    {j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hj : j ∈ univ.image ψ₀.blochPair)
    (h : j.image (restrictCoset φ ψ₀) ∈ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs) :
    j ∈ ψ₀.nonzeroBlochPairs := by
  obtain ⟨χ, -, rfl⟩ := mem_image.1 hj
  rw [restrictCoset_image_blochPair_mem_nonzeroBlochPairs_iff] at h
  exact blochPair_mem_nonzeroBlochPairs_iff.2 fun hχ ↦ h (compAddMonoidHom_mem_zmultiples φ ψ₀ hχ)

/-- **The fine pairs above a set of coarse pairs**: the pairs `{𝒪', -𝒪'}` of cosets of `ℤψ₀` whose
image along the restriction `χ ↦ χ ∘ φ` is a pair of `s`. -/
noncomputable def blochPairsAbove [Fintype G] (s : Finset (Finset (AddChar H ℂ ⧸
    AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ)))) :
    Finset (Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :=
  (univ.image ψ₀.blochPair).filter (·.image (restrictCoset φ ψ₀) ∈ s)

variable {φ ψ₀}

theorem mem_blochPairsAbove [Fintype G]
    {s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ)))}
    {j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)} :
    j ∈ blochPairsAbove φ ψ₀ s ↔ j ∈ univ.image ψ₀.blochPair ∧ j.image (restrictCoset φ ψ₀) ∈ s :=
  mem_filter

/-- The fine pairs above one coarse pair `j` are the pairs whose image is `j`. -/
theorem blochPairsAbove_singleton [Fintype G]
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))) :
    blochPairsAbove φ ψ₀ {j} =
      (univ.image ψ₀.blochPair).filter (·.image (restrictCoset φ ψ₀) = j) := by
  simp only [blochPairsAbove, mem_singleton]

theorem mem_blochPairsAbove_singleton [Fintype G]
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))}
    {j' : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)} :
    j' ∈ blochPairsAbove φ ψ₀ {j} ↔ j' ∈ univ.image ψ₀.blochPair ∧
      j'.image (restrictCoset φ ψ₀) = j := by
  rw [mem_blochPairsAbove, mem_singleton]

@[simp]
theorem blochPairsAbove_empty [Fintype G] : blochPairsAbove φ ψ₀ ∅ = ∅ := by
  simp [blochPairsAbove]

theorem blochPairsAbove_mono [Fintype G]
    {s t : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ)))}
    (h : s ⊆ t) : blochPairsAbove φ ψ₀ s ⊆ blochPairsAbove φ ψ₀ t :=
  fun _ hj ↦ mem_blochPairsAbove.2 ⟨(mem_blochPairsAbove.1 hj).1, h (mem_blochPairsAbove.1 hj).2⟩

theorem blochPairsAbove_union [Fintype G]
    (s t : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ)))) :
    blochPairsAbove φ ψ₀ (s ∪ t) = blochPairsAbove φ ψ₀ s ∪ blochPairsAbove φ ψ₀ t := by
  ext j
  simp only [mem_union, mem_blochPairsAbove, and_or_left]

/-- **A product over the fine pairs above a set `s` of coarse pairs is the product over `s` of the
products over the fine pairs above each coarse pair.** -/
@[to_additive /-- **A sum over the fine pairs above a set `s` of coarse pairs is the sum over `s`
of the sums over the fine pairs above each coarse pair.** -/]
theorem prod_blochPairsAbove [Fintype G] {M : Type*} [CommMonoid M]
    (s : Finset (Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))))
    (f : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀) → M) :
    ∏ j' ∈ blochPairsAbove φ ψ₀ s, f j' = ∏ j ∈ s, ∏ j' ∈ blochPairsAbove φ ψ₀ {j}, f j' := by
  classical
  rw [← prod_fiberwise_of_maps_to (g := (·.image (restrictCoset φ ψ₀)))
    fun j' hj' ↦ (mem_blochPairsAbove.1 hj').2]
  refine prod_congr rfl fun j hj ↦ prod_congr ?_ fun _ _ ↦ rfl
  ext j'
  rw [mem_filter, mem_blochPairsAbove, mem_blochPairsAbove_singleton]
  exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2 ▸ hj⟩, h.2⟩⟩

/-- **The fine pairs above the coarse pairs `𝒪 ≠ ℤ(ψ₀ ∘ φ)` are pairs `𝒪' ≠ ℤψ₀`**
(`AddChar.mem_nonzeroBlochPairs_of_restrictCoset_image`). -/
theorem blochPairsAbove_nonzeroBlochPairs_subset [Fintype H] [Fintype G] :
    blochPairsAbove φ ψ₀ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs ⊆ ψ₀.nonzeroBlochPairs :=
  fun _ hj ↦ mem_nonzeroBlochPairs_of_restrictCoset_image φ ψ₀ (mem_blochPairsAbove.1 hj).1
    (mem_blochPairsAbove.1 hj).2

/-- **The characters of the fine pairs above the coarse pairs `𝒪 ≠ ℤ(ψ₀ ∘ φ)`** are the `χ` with
`χ ∘ φ ∉ ℤ(ψ₀ ∘ φ)` (`AddChar.restrictCoset_image_blochPair_mem_nonzeroBlochPairs_iff`). -/
theorem blochPair_mem_blochPairsAbove_nonzeroBlochPairs_iff [Fintype H] [Fintype G]
    {χ : AddChar G ℂ} :
    ψ₀.blochPair χ ∈ blochPairsAbove φ ψ₀ (ψ₀.compAddMonoidHom φ).nonzeroBlochPairs ↔
      χ.compAddMonoidHom φ ∉ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ) := by
  rw [mem_blochPairsAbove, restrictCoset_image_blochPair_mem_nonzeroBlochPairs_iff,
    and_iff_right (mem_image_of_mem _ (mem_univ χ))]

end RestrictPair

/-! ### The real idempotents along a homomorphism -/

section Idempotent

variable {H G : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]

/-- **The image of a real idempotent along a homomorphism**: for a set `t` of characters of `H`
closed under `η ↦ -η`, the image of its real idempotent in `ℝ[G]` is the real idempotent of the
characters of `G` which restrict into `t` (`AddChar.mapDomain_idempotent`).  The converse direction,
for a union of fibres of the restriction, is `AddChar.realIdempotent_eq_mapDomain`. -/
theorem mapDomain_realIdempotent (f : H →+ G) {t : Finset (AddChar H ℂ)}
    (ht : ∀ η ∈ t, -η ∈ t) :
    mapDomainRingHom ℝ f.toMultiplicative (realIdempotent t) =
      realIdempotent (univ.filter fun ψ : AddChar G ℂ ↦ ψ.compAddMonoidHom f ∈ t) := by
  classical
  have hneg (ψ : AddChar G ℂ) : (-ψ).compAddMonoidHom f = -ψ.compAddMonoidHom f := by
    rw [← restrictHom_apply, map_neg, restrictHom_apply]
  refine map_injective (Complex.ofRealHom : ℝ →+* ℂ).toAddMonoidHom Complex.ofReal_injective ?_
  change ((mapRingHom _ Complex.ofRealHom).comp (mapDomainRingHom ℝ f.toMultiplicative)) _ =
    mapRingHom _ Complex.ofRealHom _
  rw [mapRingHom_comp_mapDomainRingHom, RingHom.comp_apply, map_ofReal_realIdempotent ht,
    map_ofReal_realIdempotent fun ψ hψ ↦ by simpa [hneg] using ht _ (mem_filter.1 hψ).2, map_sum]
  simp_rw [mapDomain_idempotent]
  rw [← sum_fiberwise_of_maps_to (g := fun ψ : AddChar G ℂ ↦ ψ.compAddMonoidHom f) (t := t)
    fun ψ hψ ↦ (mem_filter.1 hψ).2]
  refine sum_congr rfl fun η hη ↦ sum_congr ?_ fun _ _ ↦ rfl
  ext ψ
  simp only [mem_filter, mem_univ, true_and, iff_and_self]
  rintro rfl
  exact hη

end Idempotent

end AddChar

namespace Representation

variable {H G V : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]
  [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ (Multiplicative G) V)

/-- **The real isotypic projections along a homomorphism, as a preimage.**  Along any homomorphism
`f : H →+ G` (not necessarily injective), the real isotypic projection of `ρ ∘ f` for a set `t`
of characters of `H` closed under `η ↦ -η` is the real isotypic projection of `ρ` for the
characters of `G` which restrict into `t`. -/
theorem realIsotypicProj_comp (f : H →+ G) {t : Finset (AddChar H ℂ)} (ht : ∀ η ∈ t, -η ∈ t) :
    realIsotypicProj (ρ.comp f.toMultiplicative) t =
      ρ.realIsotypicProj (univ.filter fun ψ : AddChar G ℂ ↦ ψ.compAddMonoidHom f ∈ t) := by
  rw [realIsotypicProj, realIsotypicProj, asAlgebraHom_comp_apply,
    AddChar.mapDomain_realIdempotent f ht]

/-- **The real isotypic projection of a union of fibres is the sum of those of the fibres**: for
`π : Ĝ → J` and `g : J → J'`, the projection of the characters with `g (π χ) = j` is the sum of the
projections of the fibres of `π` over the `i` with `g i = j`. -/
theorem realIsotypicProj_eq_sum_fibres {J J' : Type*} [Fintype J] [DecidableEq J]
    [DecidableEq J'] (π : AddChar G ℂ → J) (g : J → J') (j : J') :
    ρ.realIsotypicProj (univ.filter fun χ ↦ g (π χ) = j) =
      ∑ i with g i = j, ρ.realIsotypicProj (univ.filter fun χ ↦ π χ = i) := by
  simp only [realIsotypicProj, ← map_sum, AddChar.realIdempotent, ← MonoidAlgebra.map_sum]
  congr 2
  rw [← sum_fiberwise_of_maps_to (g := π) (t := univ.filter fun i ↦ g i = j)
    fun χ hχ ↦ by simpa using hχ]
  refine sum_congr rfl fun i hi ↦ sum_congr ?_ fun _ _ ↦ rfl
  ext χ
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  simpa using hi

variable (φ : H →+ G) (ψ₀ : AddChar G ℂ)

/-- **The coarse real Bloch projections are the sums of the fine ones above them**: along
`φ : H →+ G`, the real Bloch projection of `ρ ∘ φ` for a pair `j` of cosets of `ℤ(ψ₀ ∘ φ)` is the
sum of the real Bloch projections of `ρ` for the pairs `j'` of cosets of `ℤψ₀` whose image is `j`
(Supplement `S-prop:one-loop-window`, Step 2: "each coset of `T^{(k)}` is a union of fibres of that
level"). -/
theorem realBlochProj_comp
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))) :
    realBlochProj (ρ.comp φ.toMultiplicative) (ψ₀.compAddMonoidHom φ) j =
      ∑ j' with j'.image (AddChar.restrictCoset φ ψ₀) = j, ρ.realBlochProj ψ₀ j' := by
  classical
  rw [realBlochProj, realIsotypicProj_comp _ _ fun η hη ↦ by
    simpa [AddChar.blochPair_neg] using hη]
  simp only [mem_filter, mem_univ, true_and, AddChar.blochPair_compAddMonoidHom]
  exact ρ.realIsotypicProj_eq_sum_fibres ψ₀.blochPair (·.image (AddChar.restrictCoset φ ψ₀)) j

/-- **The coarse real Bloch block of a pair is spanned by the fine blocks above it**: along
`φ : H →+ G`, the real Bloch block of `ρ ∘ φ` of a pair `j` of cosets of `ℤ(ψ₀ ∘ φ)` is the supremum
of the real Bloch blocks of `ρ` of the pairs of cosets of `ℤψ₀` whose image is `j`. -/
theorem blochBlock_comp
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))) :
    blochBlock (ρ.comp φ.toMultiplicative) (ψ₀.compAddMonoidHom φ) j =
      ⨆ (j' : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀))
        (_ : j'.image (AddChar.restrictCoset φ ψ₀) = j), ρ.blochBlock ψ₀ j' := by
  classical
  rw [blochBlock, realBlochProj_comp,
    (ρ.completeOrthogonalIdempotents_realBlochProj ψ₀).toOrthogonalIdempotents.range_sum]
  simp

variable {ρ φ ψ₀} in
/-- **A vector of a coarse block is the sum of its fine real Bloch projections above the coarse
pair** (`Representation.realBlochProj_comp`). -/
theorem eq_sum_realBlochProj_of_mem_blochBlock_comp
    {j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))} {v : V}
    (hv : v ∈ blochBlock (ρ.comp φ.toMultiplicative) (ψ₀.compAddMonoidHom φ) j) :
    v = ∑ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j}, ρ.realBlochProj ψ₀ j' v := by
  classical
  conv_lhs => rw [← mem_blochBlock_iff.1 hv, realBlochProj_comp, LinearMap.sum_apply]
  rw [AddChar.blochPairsAbove_singleton]
  refine (sum_subset (filter_subset_filter _ (subset_univ _)) fun j' hj hj' ↦ ?_).symm
  rw [realBlochProj_eq_zero, LinearMap.zero_apply]
  exact fun ⟨χ, h⟩ ↦ hj' (mem_filter.2 ⟨h ▸ mem_image_of_mem _ (mem_univ χ), (mem_filter.1 hj).2⟩)

/-- **The dimension of a coarse block is the sum of the dimensions of the fine blocks above it**:
the dimension of a block is the trace of its real Bloch projection, the coarse projection is the
sum of the fine ones above it (`realBlochProj_comp`), and the fine blocks off the image vanish. -/
theorem finrank_blochBlock_comp [FiniteDimensional ℝ V]
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))) :
    Module.finrank ℝ (blochBlock (ρ.comp φ.toMultiplicative) (ψ₀.compAddMonoidHom φ) j) =
      ∑ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j}, Module.finrank ℝ (ρ.blochBlock ψ₀ j') := by
  classical
  have hP := ρ.completeOrthogonalIdempotents_realBlochProj ψ₀
  have hc := completeOrthogonalIdempotents_realBlochProj (ρ.comp φ.toMultiplicative)
    (ψ₀.compAddMonoidHom φ)
  refine Nat.cast_injective (R := ℝ) ?_
  rw [Nat.cast_sum, blochBlock, ← (LinearMap.IsIdempotentElem.isProj_range _ (hc.idem j)).trace,
    realBlochProj_comp, map_sum, AddChar.blochPairsAbove_singleton]
  refine (sum_subset (filter_subset_filter _ (subset_univ _)) fun j' hj hj' ↦ ?_).symm.trans
    (sum_congr rfl fun j' _ ↦ (LinearMap.IsIdempotentElem.isProj_range _ (hP.idem j')).trace)
  rw [realBlochProj_eq_zero, map_zero]
  exact fun ⟨χ, h⟩ ↦ hj' (mem_filter.2 ⟨h ▸ mem_image_of_mem _ (mem_univ χ), (mem_filter.1 hj).2⟩)

end Representation

/-! ### The blocks of an operator along a homomorphism -/

namespace Representation

section Det

variable {H G V W : Type*} [AddCommGroup H] [AddCommGroup G] {φ : H →+ G} {ψ₀ : AddChar G ℂ}

/-- **A map which commutes with the translations `ker ψ₀` commutes with the translations
`ker (ψ₀ ∘ φ)`** of the restrictions along `φ : H →+ G`: `φ` maps `ker (ψ₀ ∘ φ)` into `ker ψ₀`. -/
theorem IsKerIntertwining.compAddMonoidHom [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {ρ : Representation ℝ (Multiplicative G) V}
    {σ : Representation ℝ (Multiplicative G) W} {f : V →ₗ[ℝ] W} (hf : ρ.IsKerIntertwining σ ψ₀ f) :
    IsKerIntertwining (ρ.comp φ.toMultiplicative) (σ.comp φ.toMultiplicative)
      (ψ₀.compAddMonoidHom φ) f :=
  ⟨fun y ↦ hf.isIntertwining
    (Multiplicative.ofAdd ⟨φ y.toAdd, AddChar.mem_ker.2 (AddChar.mem_ker.1 y.toAdd.2)⟩)⟩

/-- **The determinant of a coarse block is the product of the determinants of the fine blocks above
it**: along `φ : H →+ G`, for an operator `f` which commutes with the translations `ker ψ₀`, the
block of `f` on the real Bloch block of `ρ ∘ φ` of a pair `j` of cosets of `ℤ(ψ₀ ∘ φ)` has the
determinant `Π_{j'} det f_{j'}` over the pairs `j'` of cosets of `ℤψ₀` above `j`
(`AddChar.blochPairsAbove`)
(`Representation.realBlochProj_comp`, `CompleteOrthogonalIdempotents.det_restrict_sum_fiberwise`):
the coarse block is the direct sum of the fine blocks above it, each invariant under `f`
(Supplement `S-prop:one-loop-window`, Step 2: "each coset of `T^{(k)}` is a union of fibres of that
level"). -/
theorem IsKerIntertwining.det_blochBlockMap_comp [Fintype H] [Fintype G] [NormedAddCommGroup V]
    [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {ρ : Representation ℝ (Multiplicative G) V} {f : V →ₗ[ℝ] V}
    (hf : ρ.IsKerIntertwining ρ ψ₀ f)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ))) :
    LinearMap.det (blochBlockMap (ρ.comp φ.toMultiplicative) (ρ.comp φ.toMultiplicative)
        (ψ₀.compAddMonoidHom φ) f j) =
      ∏ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j}, LinearMap.det (blochBlockMap ρ ρ ψ₀ f j') := by
  classical
  rw [AddChar.blochPairsAbove_singleton,
    prod_subset (filter_subset_filter _ (subset_univ _)) fun j' hj hj' ↦ ?_]
  swap
  · have : Subsingleton (ρ.blochBlock ψ₀ j') := Submodule.subsingleton_iff_eq_bot.2
      (ρ.blochBlock_eq_bot ψ₀ fun h ↦ hj' (mem_filter.2 ⟨h, (mem_filter.1 hj).2⟩))
    exact LinearMap.det_eq_one_of_subsingleton _
  have hc := isKerIntertwining_iff_commute.1 hf
  have key : ∀ (P : Module.End ℝ V)
      (_ : P = ∑ j' with j'.image (AddChar.restrictCoset φ ψ₀) = j, ρ.realBlochProj ψ₀ j')
      (h : ∀ v ∈ LinearMap.range P, f v ∈ LinearMap.range P), LinearMap.det (f.restrict h) =
        ∏ j' with j'.image (AddChar.restrictCoset φ ψ₀) = j,
          LinearMap.det (f.restrict (ρ.commute_realBlochProj ψ₀ hc j').mapsTo_range) := by
    rintro _ rfl h
    exact (ρ.completeOrthogonalIdempotents_realBlochProj ψ₀).det_restrict_sum_fiberwise _
      (ρ.commute_realBlochProj ψ₀ hc) j
  rw [hf.compAddMonoidHom.blochBlockMap_eq_restrict, key _ (realBlochProj_comp ρ φ ψ₀ j)]
  exact prod_congr rfl fun j' _ ↦ by rw [hf.blochBlockMap_eq_restrict]

/-- **The coarse block of an operator which commutes with the fine translations has a nonzero
determinant when its fine blocks above it do** (`IsKerIntertwining.det_blochBlockMap_comp`). -/
theorem IsKerIntertwining.det_blochBlockMap_comp_ne_zero [Fintype H] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ (Multiplicative G) V} {f : V →ₗ[ℝ] V} (hf : ρ.IsKerIntertwining ρ ψ₀ f)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ)))
    (h : ∀ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j}, LinearMap.det (blochBlockMap ρ ρ ψ₀ f j') ≠ 0) :
    LinearMap.det (blochBlockMap (ρ.comp φ.toMultiplicative) (ρ.comp φ.toMultiplicative)
      (ψ₀.compAddMonoidHom φ) f j) ≠ 0 := by
  rw [hf.det_blochBlockMap_comp j]
  exact prod_ne_zero_iff.2 h

/-- **The logarithm of the determinant of a coarse block is the sum of those of the fine blocks
above it**, when these do not vanish (`IsKerIntertwining.det_blochBlockMap_comp`). -/
theorem IsKerIntertwining.log_det_blochBlockMap_comp [Fintype H] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ (Multiplicative G) V} {f : V →ₗ[ℝ] V} (hf : ρ.IsKerIntertwining ρ ψ₀ f)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ)))
    (h : ∀ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j}, LinearMap.det (blochBlockMap ρ ρ ψ₀ f j') ≠ 0) :
    Real.log (LinearMap.det (blochBlockMap (ρ.comp φ.toMultiplicative)
        (ρ.comp φ.toMultiplicative) (ψ₀.compAddMonoidHom φ) f j)) =
      ∑ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j},
        Real.log (LinearMap.det (blochBlockMap ρ ρ ψ₀ f j')) := by
  rw [hf.det_blochBlockMap_comp j, Real.log_prod h]

/-- `IsKerIntertwining.log_det_blochBlockMap_comp` for the absolute values of the determinants. -/
theorem IsKerIntertwining.log_abs_det_blochBlockMap_comp [Fintype H] [Fintype G]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ρ : Representation ℝ (Multiplicative G) V} {f : V →ₗ[ℝ] V} (hf : ρ.IsKerIntertwining ρ ψ₀ f)
    (j : Finset (AddChar H ℂ ⧸ AddSubgroup.zmultiples (ψ₀.compAddMonoidHom φ)))
    (h : ∀ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j}, LinearMap.det (blochBlockMap ρ ρ ψ₀ f j') ≠ 0) :
    Real.log |LinearMap.det (blochBlockMap (ρ.comp φ.toMultiplicative)
        (ρ.comp φ.toMultiplicative) (ψ₀.compAddMonoidHom φ) f j)| =
      ∑ j' ∈ AddChar.blochPairsAbove φ ψ₀ {j},
        Real.log |LinearMap.det (blochBlockMap ρ ρ ψ₀ f j')| := by
  simp only [Real.log_abs]
  exact hf.log_det_blochBlockMap_comp j h

end Det

end Representation
