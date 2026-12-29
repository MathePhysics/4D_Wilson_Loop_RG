module

public import Mathlib.Algebra.MonoidAlgebra.MapDomain
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import Mathlib.RepresentationTheory.Invariants
public import CoreLean.WilsonLoop.ForMathlib.RingTheory.Idempotents

/-!
# The character idempotents of the group algebra of a finite abelian group

For a finite abelian group `H`, a field `k` in which `|H| ≠ 0`, and a character `χ : AddChar H k`,
the element `e_χ = |H|⁻¹ ∑_h χ(-h) h` of the group algebra `k[H]` (`AddChar.idempotent`) is an
idempotent on which `h` acts by `χ(h)` (`AddChar.single_mul_idempotent`), and the `e_χ` are
orthogonal (`AddChar.idempotent_mul_idempotent`): this is the orthogonality of characters
(`AddChar.sum_eq_ite`).  For `χ = 0` it is Mathlib's averaging idempotent `GroupAlgebra.average`
(`AddChar.idempotent_zero`).  Over `ℂ` they add up to `1` (`AddChar.sum_idempotent`, from
Pontryagin duality `AddChar.sum_apply_eq_ite`), so they form a complete family of orthogonal
idempotents (`AddChar.completeOrthogonalIdempotents_idempotent`).  Through any representation of
`H` they give the projections onto the isotypic components, and every map which commutes with `H`
is block-diagonal in them (`ForMathlib/RepresentationTheory/Isotypic.lean`).

Two further facts are what the Bloch decomposition of fields on a torus needs (Supplement
`S-sec:symbols`, "Cosets"):

* **Restriction to a subgroup.**  For a homomorphism `f : H →+ G` of finite abelian groups (the
  inclusion of a subgroup of translations), the image of `e_χ` in `ℂ[G]` is the sum of the `e_ψ`
  over the characters `ψ` of `G` with `ψ ∘ f = χ` (`AddChar.mapDomain_idempotent`): the isotypic
  component of `χ` under `H` is the sum of the Fourier modes of `G` which restrict to `χ`.
* **Real coefficients.**  If a set `s` of characters is closed under `χ ↦ -χ` (complex
  conjugation), `∑_{χ ∈ s} e_χ` has real coefficients (`AddChar.map_ofReal_realIdempotent`), so
  that it acts on real representations (`AddChar.realIdempotent`).  Summed over the fibres of a
  map which is invariant under `χ ↦ -χ`, they again form a complete family of orthogonal
  idempotents (`AddChar.completeOrthogonalIdempotents_realIdempotent`).

## Main definitions

* `AddChar.idempotent χ : k[Multiplicative H]`.
* `AddChar.realIdempotent s : ℝ[Multiplicative H]`.

## Main statements

* `AddChar.single_mul_idempotent`, `AddChar.lift_idempotent`, `AddChar.idempotent_mul_idempotent`,
  `AddChar.orthogonalIdempotents_idempotent`, `AddChar.idempotent_zero`.
* `AddChar.sum_idempotent`, `AddChar.completeOrthogonalIdempotents_idempotent`,
  `AddChar.mapDomain_idempotent`.
* `AddChar.map_ofReal_realIdempotent`, `AddChar.coeff_realIdempotent_neg`,
  `AddChar.isIdempotentElem_realIdempotent`,
  `AddChar.completeOrthogonalIdempotents_realIdempotent`.

## Implementation notes

The group algebra of the additive group `H` is `MonoidAlgebra k (Multiplicative H)`, which is the
algebra that `Representation.asAlgebraHom` takes for a representation of `Multiplicative H`.  The
character `χ` acts on it as the algebra map `MonoidAlgebra.lift k k _ χ.toMonoidHom`.  Mathlib has
the averaging idempotent `GroupAlgebra.average` (the case `χ = 0`), but not the idempotents of the
other characters.  Completeness needs enough characters: it is stated over `ℂ`, where Mathlib has
Pontryagin duality.  Mathlib candidates for `Mathlib/Analysis/Fourier/FiniteAbelian/`.
-/

@[expose] public section

open Finset MonoidAlgebra

namespace AddChar

section Field

variable {k H G : Type*} [Field k] [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]

/-- **The idempotent of the character `χ`** in the group algebra of `H`:
`e_χ = |H|⁻¹ ∑_h χ(-h) h`.  Through a representation of `H` it acts as the projection onto the
vectors on which `h` acts by `χ(h)`. -/
noncomputable def idempotent (χ : AddChar H k) : MonoidAlgebra k (Multiplicative H) :=
  ∑ h : H, single (Multiplicative.ofAdd h) ((Fintype.card H : k)⁻¹ * χ (-h))

theorem idempotent_eq_sum (χ : AddChar H k) :
    idempotent χ = ∑ h : H, single (Multiplicative.ofAdd h) ((Fintype.card H : k)⁻¹ * χ (-h)) :=
  rfl

/-- The coefficient of `h` in the sum of the idempotents of a set of characters. -/
theorem coeff_sum_idempotent (s : Finset (AddChar H k)) (h : H) :
    (∑ χ ∈ s, idempotent χ).coeff (Multiplicative.ofAdd h) =
      ∑ χ ∈ s, (Fintype.card H : k)⁻¹ * χ (-h) := by
  classical
  simp [idempotent, Finsupp.single_apply]

theorem coeff_idempotent (χ : AddChar H k) (h : H) :
    (idempotent χ).coeff (Multiplicative.ofAdd h) = (Fintype.card H : k)⁻¹ * χ (-h) := by
  classical
  simpa using coeff_sum_idempotent {χ} h

/-- **The group acts on `e_χ` through `χ`**: `h · e_χ = χ(h) e_χ`. -/
theorem single_mul_idempotent (χ : AddChar H k) (h : H) (r : k) :
    single (Multiplicative.ofAdd h) r * idempotent χ = (r * χ h) • idempotent χ := by
  ext x
  obtain ⟨x, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [coeff_single_mul_apply, coeff_smul_apply, smul_eq_mul, ← ofAdd_neg, ← ofAdd_add,
    coeff_idempotent, coeff_idempotent]
  simp only [neg_add_rev, neg_neg, map_add_eq_mul]
  ring

variable [NeZero (Fintype.card H : k)]

/-- **A character evaluated on an idempotent**: the algebra map `k[H] → k` of the character `ψ`
takes `e_χ` to `1` if `χ = ψ` and to `0` otherwise (orthogonality of characters). -/
theorem lift_idempotent (χ ψ : AddChar H k) :
    MonoidAlgebra.lift k k (Multiplicative H) ψ.toMonoidHom (idempotent χ) =
      if χ = ψ then 1 else 0 := by
  classical
  have := sum_eq_ite (ψ - χ)
  simp only [sub_apply', sub_eq_zero, eq_comm (a := ψ)] at this
  simp only [idempotent_eq_sum, map_sum, lift_single, toMonoidHom_apply, toAdd_ofAdd, smul_eq_mul,
    mul_assoc, ← mul_sum]
  rw [sum_congr rfl fun h _ ↦ by rw [map_neg_eq_inv, ← div_eq_inv_mul], this]
  split_ifs <;> simp [inv_mul_cancel₀ (NeZero.ne (Fintype.card H : k))]

/-- **Restriction to a subgroup, against one character of the group.**  Under a homomorphism
`f : H →+ G`, the image of the idempotent of a character `χ` of `H` multiplies the idempotent of a
character `ψ` of `G` by `1` if `ψ ∘ f = χ`, and by `0` otherwise. -/
theorem mapDomain_idempotent_mul_idempotent (f : H →+ G) (χ : AddChar H k)
    (ψ : AddChar G k) :
    mapDomainRingHom k f.toMultiplicative (idempotent χ) * idempotent ψ =
      if ψ.compAddMonoidHom f = χ then idempotent ψ else 0 := by
  have hsum := lift_idempotent χ (ψ.compAddMonoidHom f)
  simp only [idempotent_eq_sum χ, map_sum, lift_single] at hsum
  calc _ = (∑ h : H, ((Fintype.card H : k)⁻¹ * χ (-h)) * ψ (f h)) • idempotent ψ := by
        simp only [idempotent_eq_sum χ, map_sum, mapDomainRingHom_apply, mapDomain_single,
          sum_mul, sum_smul]
        exact sum_congr rfl fun h _ ↦ single_mul_idempotent ψ (f h) _
    _ = _ := by
        simp only [toMonoidHom_apply, compAddMonoidHom_apply, toAdd_ofAdd, smul_eq_mul] at hsum
        rw [hsum]
        by_cases h : ψ.compAddMonoidHom f = χ
        · simp [h]
        · simp [h, Ne.symm h]

/-- **The idempotents of the characters are orthogonal**: `e_χ e_χ' = δ_{χχ'} e_χ`. -/
theorem idempotent_mul_idempotent (χ χ' : AddChar H k) :
    idempotent χ * idempotent χ' = if χ = χ' then idempotent χ else 0 := by
  have := mapDomain_idempotent_mul_idempotent (.id H) χ χ'
  rw [AddMonoidHom.toMultiplicative_id, mapDomainRingHom_id, RingHom.id_apply,
    show χ'.compAddMonoidHom (.id H) = χ' from rfl] at this
  rw [this]
  rcases eq_or_ne χ χ' with rfl | h
  · simp
  · simp [h, Ne.symm h]

/-- **The idempotents of the characters are orthogonal idempotents.** -/
theorem orthogonalIdempotents_idempotent :
    OrthogonalIdempotents (idempotent : AddChar H k → MonoidAlgebra k (Multiplicative H)) where
  idem χ := by simp [IsIdempotentElem, idempotent_mul_idempotent]
  ortho χ χ' h := by simp [idempotent_mul_idempotent, h]

omit [NeZero (Fintype.card H : k)] in
/-- **The idempotent of the trivial character is the average over the group**
(`GroupAlgebra.average`), which acts on a representation as the projection onto its invariants
(`Representation.averageMap`). -/
theorem idempotent_zero [Invertible (Fintype.card (Multiplicative H) : k)] :
    idempotent (0 : AddChar H k) = GroupAlgebra.average k (Multiplicative H) := by
  rw [idempotent_eq_sum, GroupAlgebra.average, smul_sum, invOf_eq_inv]
  exact Fintype.sum_equiv Multiplicative.ofAdd _ _ fun h ↦ by simp [smul_single]

end Field

/-! ### Complex coefficients: completeness -/

section Complex

variable {H G : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup G] [Fintype G]

/-- **The idempotents of the characters add up to `1`** (Pontryagin duality). -/
theorem sum_idempotent : ∑ χ : AddChar H ℂ, idempotent χ = 1 := by
  classical
  ext x
  obtain ⟨h, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [coeff_sum_idempotent, one_def, coeff_single, Finsupp.single_apply, ← mul_sum,
    sum_apply_eq_ite]
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · simp [hh, eq_comm (a := (1 : Multiplicative H))]

/-- **The idempotents of the characters of a finite abelian group form a complete family of
orthogonal idempotents** of its complex group algebra. -/
theorem completeOrthogonalIdempotents_idempotent :
    CompleteOrthogonalIdempotents (idempotent : AddChar H ℂ → MonoidAlgebra ℂ (Multiplicative H))
    where
  toOrthogonalIdempotents := orthogonalIdempotents_idempotent
  complete := sum_idempotent

/-- **Restriction to a subgroup.**  Under a homomorphism `f : H →+ G` (for instance the inclusion
of a subgroup), the idempotent of a character `χ` of `H` becomes the sum of the idempotents of the
characters `ψ` of `G` with `ψ ∘ f = χ`: the isotypic component of `χ` under `H` is the sum of the
Fourier modes of `G` which restrict to `χ`. -/
theorem mapDomain_idempotent (f : H →+ G) (χ : AddChar H ℂ) :
    mapDomainRingHom ℂ f.toMultiplicative (idempotent χ) =
      ∑ ψ : AddChar G ℂ with ψ.compAddMonoidHom f = χ, idempotent ψ := by
  rw [← mul_one (mapDomainRingHom ℂ f.toMultiplicative (idempotent χ)), ← sum_idempotent,
    mul_sum, sum_filter]
  exact sum_congr rfl fun ψ _ ↦ mapDomain_idempotent_mul_idempotent f χ ψ

/-- **A union of fibres of the restriction.**  If a set `s` of characters of `G` is a union of
fibres of `ψ ↦ ψ ∘ f`, the sum of their idempotents is the image of the sum of the idempotents of
the restricted characters: it lies in the image of the group algebra of `H`. -/
theorem sum_idempotent_eq_mapDomain (f : H →+ G) {s : Finset (AddChar G ℂ)}
    (hs : ∀ ψ ∈ s, ∀ ψ', ψ'.compAddMonoidHom f = ψ.compAddMonoidHom f → ψ' ∈ s) :
    ∑ ψ ∈ s, idempotent ψ = mapDomainRingHom ℂ f.toMultiplicative
      (∑ χ ∈ s.image (·.compAddMonoidHom f), idempotent χ) := by
  classical
  rw [map_sum, ← sum_fiberwise_of_maps_to (g := (·.compAddMonoidHom f))
    (t := s.image (·.compAddMonoidHom f)) fun ψ hψ ↦ mem_image_of_mem _ hψ]
  refine sum_congr rfl fun χ hχ ↦ ?_
  obtain ⟨ψ, hψ, rfl⟩ := mem_image.1 hχ
  rw [mapDomain_idempotent]
  exact sum_congr (by ext ψ'; simpa using fun h ↦ hs ψ hψ ψ' h) fun _ _ ↦ rfl

/-! ### Real coefficients -/

/-- **The real idempotent of a set `s` of characters**: the real part of `∑_{χ ∈ s} e_χ`, an
element of the real group algebra.  When `s` is closed under `χ ↦ -χ` it is `∑_{χ ∈ s} e_χ`
itself (`map_ofReal_realIdempotent`), and through a real representation it acts as the
projection described in `Representation.range_realIsotypicProj`. -/
noncomputable def realIdempotent (s : Finset (AddChar H ℂ)) : MonoidAlgebra ℝ (Multiplicative H) :=
  map Complex.reAddGroupHom (∑ χ ∈ s, idempotent χ)

@[simp]
theorem realIdempotent_empty : realIdempotent (∅ : Finset (AddChar H ℂ)) = 0 := by
  simp [realIdempotent]

/-- **The coefficients of a real idempotent are even**, `a(-h) = a(h)`, for any set of characters:
`χ(h) = conj χ(-h)` for a character with values in `ℂ`. -/
theorem coeff_realIdempotent_neg (s : Finset (AddChar H ℂ)) (h : H) :
    (realIdempotent s).coeff (Multiplicative.ofAdd (-h)) =
      (realIdempotent s).coeff (Multiplicative.ofAdd h) := by
  rw [realIdempotent, coeff_map, Finsupp.mapRange_apply, Finsupp.mapRange_apply,
    coeff_sum_idempotent, coeff_sum_idempotent, Complex.coe_reAddGroupHom, ← Complex.conj_re,
    map_sum]
  congr 1
  refine sum_congr rfl fun χ _ ↦ ?_
  rw [map_mul, map_inv₀, map_natCast, neg_neg, map_neg_eq_conj]

/-- For a set of characters closed under `χ ↦ -χ`, `∑_{χ ∈ s} e_χ` has real coefficients, so that
it is the complexification of `realIdempotent s`. -/
theorem map_ofReal_realIdempotent {s : Finset (AddChar H ℂ)} (hs : ∀ χ ∈ s, -χ ∈ s) :
    mapRingHom _ Complex.ofRealHom (realIdempotent s) = ∑ χ ∈ s, idempotent χ := by
  ext x
  obtain ⟨h, rfl⟩ := Multiplicative.ofAdd.surjective x
  rw [coeff_mapRingHom, realIdempotent, coeff_map, Finsupp.mapRange_apply, coeff_sum_idempotent,
    Complex.coe_reAddGroupHom, Complex.ofRealHom_eq_coe, ← Complex.conj_eq_iff_re, map_sum]
  refine sum_nbij' (- ·) (- ·) (fun χ hχ ↦ hs χ hχ) (fun χ hχ ↦ hs χ hχ) (by simp) (by simp)
    fun χ _ ↦ ?_
  rw [map_mul, map_inv₀, map_natCast, ← inv_apply_eq_conj, neg_apply, neg_neg, map_neg_eq_inv,
    inv_inv]

/-- The real idempotent of a set of characters closed under `χ ↦ -χ` is an idempotent. -/
theorem isIdempotentElem_realIdempotent {s : Finset (AddChar H ℂ)} (hs : ∀ χ ∈ s, -χ ∈ s) :
    IsIdempotentElem (realIdempotent s) := by
  refine map_injective (Complex.ofRealHom : ℝ →+* ℂ).toAddMonoidHom Complex.ofReal_injective ?_
  change mapRingHom _ Complex.ofRealHom (_ * _) = mapRingHom _ Complex.ofRealHom _
  rw [map_mul, map_ofReal_realIdempotent hs]
  exact orthogonalIdempotents_idempotent.isIdempotentElem_sum

/-- **A union of fibres of the restriction, real coefficients.**  If a set `s` of characters of
`G`, closed under `ψ ↦ -ψ`, is a union of fibres of `ψ ↦ ψ ∘ f`, its real idempotent is the image of
the real idempotent of the restricted characters. -/
theorem realIdempotent_eq_mapDomain (f : H →+ G) {s : Finset (AddChar G ℂ)}
    (hneg : ∀ ψ ∈ s, -ψ ∈ s)
    (hs : ∀ ψ ∈ s, ∀ ψ', ψ'.compAddMonoidHom f = ψ.compAddMonoidHom f → ψ' ∈ s) :
    realIdempotent s = mapDomainRingHom ℝ f.toMultiplicative
      (realIdempotent (s.image (·.compAddMonoidHom f))) := by
  classical
  refine map_injective (Complex.ofRealHom : ℝ →+* ℂ).toAddMonoidHom Complex.ofReal_injective ?_
  change mapRingHom _ Complex.ofRealHom _ =
    ((mapRingHom _ Complex.ofRealHom).comp (mapDomainRingHom ℝ f.toMultiplicative)) _
  rw [mapRingHom_comp_mapDomainRingHom, RingHom.comp_apply, map_ofReal_realIdempotent hneg,
    map_ofReal_realIdempotent, sum_idempotent_eq_mapDomain f hs]
  simp only [mem_image, forall_exists_index, and_imp]
  rintro _ ψ hψ rfl
  exact ⟨-ψ, hneg ψ hψ, by ext; simp⟩

/-- **The real idempotents of the fibres of a map invariant under `χ ↦ -χ`** form a complete
family of orthogonal idempotents of the real group algebra.  For instance the fibres of
`χ ↦ {χ, -χ}`, which give the decomposition of real representations into real isotypic
components. -/
theorem completeOrthogonalIdempotents_realIdempotent {J : Type*} [Fintype J] [DecidableEq J]
    (π : AddChar H ℂ → J) (hπ : ∀ χ, π (-χ) = π χ) :
    CompleteOrthogonalIdempotents fun j ↦ realIdempotent {χ | π χ = j} := by
  rw [← CompleteOrthogonalIdempotents.map_injective_iff (mapRingHom _ Complex.ofRealHom)
    (map_injective _ Complex.ofReal_injective)]
  convert completeOrthogonalIdempotents_idempotent.sum_fiberwise π using 1
  ext1 j
  exact map_ofReal_realIdempotent fun χ hχ ↦ by simpa [hπ] using hχ

end Complex

end AddChar
