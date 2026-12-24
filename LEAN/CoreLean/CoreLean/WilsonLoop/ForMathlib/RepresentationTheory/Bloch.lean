module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Isotypic

@[expose] public section

/-!
# Bloch cosets: the decomposition along the translations which fix a character

Let `G` be a finite abelian group (the translations of a torus `T`), `ρ` a representation of `G`
(on the fields), and `ψ₀` a character of `G` (the plane wave `y ↦ e^{ip·y}` of a momentum `p`).
The subgroup `T_p = ker ψ₀` of the translations which fix `ψ₀` acts on the fields, and the
characters of `G` which are trivial on it are the multiples of `ψ₀`
(`AddChar.ker_le_ker_iff`).  So the isotypic components of `ρ` restricted to `T_p` are the sums of
the isotypic components of `ρ` over the cosets `O = ψ + ℤψ₀` of `ℤψ₀` in the dual
(`Representation.blochProj_eq_isotypicProj`), and every operator which commutes with `T_p` is
block-diagonal in these cosets (`Representation.commute_blochProj`), with the determinant the
product of the determinants of its blocks (`Representation.det_eq_prod_det_bloch`).  For real
fields the blocks are indexed by the pairs `{O, -O}` (`AddChar.blochPair`), and the block of
`{O, -O}` consists of the real fields whose complexification has characters in `O ∪ (-O)`
(`Representation.realBlochProj`, `Representation.range_realBlochProj`); the determinant is the
product over these pairs (`Representation.det_eq_prod_det_realBloch`).

This is the decomposition of Supplement `S-sec:symbols`, "Cosets": "every such operator is
block-diagonal in the cosets `𝒪 := p' + ℤp`", with `X_𝒪`, `Y_𝒪` the real fields with
quasi-momenta in `𝒪 ∪ (-𝒪)`.  The fields on the torus are the functions `X → V` on a set `X` on
which `G` acts (the sites, or the bonds), with `G` acting by translation
(`Representation.translation`); for `X = G` the isotypic component of `ψ` consists of the plane
waves `x ↦ ψ(x) v`, so that the components are the Fourier modes; for a set `X` with a
fundamental domain they are the Bloch waves (`ForMathlib/RepresentationTheory/BlochFibre.lean`).

## Main definitions

* `Representation.translation k V G X`: `G` acting on `X → V` by `(g · f)(x) = f(g +ᵥ x)`.
* `Representation.IsKerIntertwining ρ σ ψ₀ f`: `f` commutes with the translations `ker ψ₀`.
* `Representation.blochProj ρ ψ₀ O`: the projection onto the coset `O ∈ Ĝ ⧸ ℤψ₀`.
* `Representation.realBlochProj ρ ψ₀ j`: the projection onto the real fields with characters in
  `O ∪ (-O)`, for `j = {O, -O}`.

## Main statements

* `Representation.completeOrthogonalIdempotents_blochProj`,
  `Representation.range_blochProj_eq_iSup`, `Representation.blochProj_eq_isotypicProj`,
  `Representation.range_blochProj`, `Representation.blochProj_apply_of_mem_isotypic`,
  `Representation.isotypicProj_comp_blochProj_of_ne`, `Representation.blochProj_intertwining`,
  `Representation.commute_blochProj`, `Representation.det_eq_prod_det_bloch`.
* `Representation.completeOrthogonalIdempotents_realBlochProj`,
  `Representation.realBlochProj_eq_zero`, `Representation.range_realBlochProj`,
  `Representation.realBlochProj_eq_comp`, `Representation.realBlochProj_intertwining`,
  `Representation.commute_realBlochProj`, `Representation.det_eq_prod_det_realBloch`.

## Implementation notes

* The source takes `p ∈ (2π/N)ℤ⁴` on a torus of side `N` and `T_p = {y | e^{ip·y} = 1}`; here
  `ψ₀` is any character of any finite abelian group and `T_p = AddChar.ker ψ₀`.  On the torus
  `(ℤ/n)^d`, `ψ₀` is `CoreLean.WilsonLoop.planeWave q` for the label `q` of `p`.
* The real blocks are indexed by `Finset (Ĝ ⧸ ℤψ₀)`: the block of `j` is that of the characters
  `ψ` with `{ψ + ℤψ₀, -ψ + ℤψ₀} = j`, which is `0` unless `j` is such a pair
  (`Representation.realBlochProj_eq_zero`), so that only the pairs `{O, -O}` enter the
  determinant.
* The maps which commute with the translations `T_p` only (not with all of `G`) are stated with
  `Representation.IsKerIntertwining`, the abbreviation of `Representation.IsIntertwiningMap` for
  the restrictions `ρ ∘ (T_p ↪ G)`; `Representation.isIntertwiningMap_comp_subtype_iff` and
  `Representation.isKerIntertwining_iff_commute` unfold this.
* The convention of `Representation.translation` is discussed in its docstring.
-/

open Finset

namespace Representation

section Translation

variable (k V G X : Type*) [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommGroup G]
  [AddAction G X]

/-- **The translation representation**: `G` acts on the functions `X → V` by translating the
argument, `(g · f)(x) = f(g +ᵥ x)`.  For `X` the sites or the bonds of a torus and `G` its
translations, this is the action of the translations on the fields.

This is the convention of the Bloch waves of Supplement `S-sec:symbols`: `X(x + y) = e^{ip·y} X(x)`
says that `X` lies in the isotypic component of the character `y ↦ e^{ip·y}`
(`Representation.mem_isotypic_translation_iff_exists_blochWave`, in `BlochFibre.lean`).  It is a
representation, and not an anti-representation, because `G` is abelian.  It is the inverse of the
convention of Mathlib's `Representation.ofMulAction` (`(g · f)(x) = f(g⁻¹ • x)`) and of the
translations `permField E (translateBond a) 1` of `Core/Polarisation.lean`, which take `B` to
`B(· - a)`: through those, the translation by `a` acts as the translation by `-a` here, the
isotypic component of `ψ` becomes that of `-ψ`, and `blochProj ψ₀ O` becomes
`blochProj ψ₀ (-O)`. -/
def translation : Representation k (Multiplicative G) (X → V) where
  toFun g := LinearMap.funLeft k V (Multiplicative.toAdd g +ᵥ ·)
  map_one' := by ext; simp
  map_mul' g g' := by ext; simp [add_vadd, add_comm (Multiplicative.toAdd g)]

variable {k V G X}

@[simp]
theorem translation_apply (g : Multiplicative G) (f : X → V) (x : X) :
    translation k V G X g f x = f (Multiplicative.toAdd g +ᵥ x) :=
  rfl

end Translation

section KerIntertwining

variable {k G V W : Type*} [CommSemiring k] [AddCommGroup G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W]

/-- `f` **commutes with the translations `T_p = ker ψ₀` which fix the character `ψ₀`**: it
intertwines the restrictions of `ρ` and `σ` to `ker ψ₀` (Supplement `S-sec:symbols`, "Cosets":
"every operator above is a translation-covariant function of the background and so commutes with
`T_p`").  Intertwining maps compose (`Representation.IsIntertwiningMap.comp`), and the identity is
one (`Representation.isIntertwiningMap_id`). -/
abbrev IsKerIntertwining (ρ : Representation k (Multiplicative G) V)
    (σ : Representation k (Multiplicative G) W) (ψ₀ : AddChar G ℂ) (f : V →ₗ[k] W) : Prop :=
  IsIntertwiningMap (ρ.comp ψ₀.ker.subtype.toMultiplicative)
    (σ.comp ψ₀.ker.subtype.toMultiplicative) f

/-- An endomorphism commutes with the translations `T_p` exactly when it commutes with each
`ρ y`, `y ∈ ker ψ₀`. -/
theorem isKerIntertwining_iff_commute {ρ : Representation k (Multiplicative G) V}
    {ψ₀ : AddChar G ℂ} {f : Module.End k V} :
    ρ.IsKerIntertwining ρ ψ₀ f ↔ ∀ y ∈ ψ₀.ker, Commute f (ρ (Multiplicative.ofAdd y)) := by
  rw [IsKerIntertwining, isIntertwiningMap_iff_commute]
  exact ⟨fun h y hy ↦ h (Multiplicative.ofAdd ⟨y, hy⟩), fun h y ↦ h _ (Multiplicative.toAdd y).2⟩

end KerIntertwining

variable {G V W : Type*} [AddCommGroup G] [Fintype G] [AddCommGroup V] [AddCommGroup W]

section Complex

variable [Module ℂ V] [Module ℂ W] (ρ : Representation ℂ (Multiplicative G) V) (ψ₀ : AddChar G ℂ)

/-- **The Bloch projection of a coset** `O = ψ + ℤψ₀` of the multiples of `ψ₀` in the dual: the
sum of the isotypic projections of the characters in `O` (Supplement `S-sec:symbols`, "Cosets"). -/
noncomputable def blochProj (O : AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀) : Module.End ℂ V :=
  ∑ ψ : AddChar G ℂ with QuotientAddGroup.mk (s := AddSubgroup.zmultiples ψ₀) ψ = O,
    ρ.isotypicProj ψ

/-- The Bloch projections of the cosets form a complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_blochProj :
    CompleteOrthogonalIdempotents (ρ.blochProj ψ₀) :=
  ρ.completeOrthogonalIdempotents_isotypicProj.sum_fiberwise QuotientAddGroup.mk

/-- **The Bloch block of a coset is the sum of the isotypic components of its characters.** -/
theorem range_blochProj_eq_iSup (O : AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀) :
    LinearMap.range (ρ.blochProj ψ₀ O) =
      ⨆ (ψ : AddChar G ℂ) (_ : (ψ : AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀) = O),
        ρ.isotypic ψ := by
  simp_rw [blochProj, ρ.orthogonalIdempotents_isotypicProj.range_sum, range_isotypicProj,
    mem_filter, mem_univ, true_and]

/-- **The Bloch projection of a coset is an isotypic projection of the translations `T_p` which
fix `ψ₀`**: that of the restriction of any character of the coset to `T_p = ker ψ₀`. -/
theorem blochProj_eq_isotypicProj [Fintype ψ₀.ker] (ψ : AddChar G ℂ) :
    ρ.blochProj ψ₀ ψ = isotypicProj (ρ.comp ψ₀.ker.subtype.toMultiplicative)
      (ψ.compAddMonoidHom ψ₀.ker.subtype) := by
  rw [isotypicProj_comp, blochProj]
  simp_rw [AddChar.compAddMonoidHom_ker_subtype_eq_iff]

/-- **The Bloch block of a coset consists of the Bloch waves**: the range of the Bloch projection
of the coset of `ψ` is the space of the `v` with `ρ(y) v = ψ(y) v` for the translations `y ∈ T_p`
(a Bloch wave of quasi-momentum `ψ`, Supplement `S-sec:symbols`). -/
theorem range_blochProj (ψ : AddChar G ℂ) :
    LinearMap.range (ρ.blochProj ψ₀ ψ) = isotypic (ρ.comp ψ₀.ker.subtype.toMultiplicative)
      (ψ.compAddMonoidHom ψ₀.ker.subtype) := by
  classical
  rw [blochProj_eq_isotypicProj, range_isotypicProj]

variable {ρ} in
/-- **A map which intertwines the translations `T_p` intertwines the Bloch projections**: it maps
the Bloch block of each coset into the Bloch block of the same coset. -/
theorem blochProj_intertwining {σ : Representation ℂ (Multiplicative G) W} {f : V →ₗ[ℂ] W}
    (hf : ρ.IsKerIntertwining σ ψ₀ f)
    (O : AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀) :
    f ∘ₗ ρ.blochProj ψ₀ O = σ.blochProj ψ₀ O ∘ₗ f := by
  classical
  obtain ⟨ψ, rfl⟩ := QuotientAddGroup.mk_surjective O
  rw [blochProj_eq_isotypicProj, blochProj_eq_isotypicProj]
  exact hf.comp_asAlgebraHom _

variable {ρ ψ₀} in
/-- **The Bloch projection of the coset of `ψ` fixes the isotypic component of `ψ`.** -/
theorem blochProj_apply_of_mem_isotypic {ψ : AddChar G ℂ} {v : V} (hv : v ∈ ρ.isotypic ψ) :
    ρ.blochProj ψ₀ ψ v = v := by
  classical
  rw [blochProj, LinearMap.sum_apply, Finset.sum_eq_single_of_mem ψ (by simp)]
  · exact isotypicProj_apply_of_mem hv
  · exact fun ψ' _ hψ' ↦ isotypicProj_apply_of_mem_of_ne (Ne.symm hψ') hv

variable {ψ₀} in
/-- **The isotypic projection of a character off a coset kills the Bloch block of the coset.** -/
theorem isotypicProj_comp_blochProj_of_ne {ψ : AddChar G ℂ}
    {O : AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀}
    (hψ : (ψ : AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀) ≠ O) :
    ρ.isotypicProj ψ ∘ₗ ρ.blochProj ψ₀ O = 0 := by
  classical
  refine LinearMap.ext fun v ↦ ?_
  rw [LinearMap.comp_apply, blochProj, LinearMap.sum_apply, map_sum, LinearMap.zero_apply]
  refine Finset.sum_eq_zero fun ψ' hψ' ↦ isotypicProj_apply_of_mem_of_ne ?_
    (isotypicProj_mem_isotypic _ ψ' _)
  rintro rfl
  exact hψ (Finset.mem_filter.1 hψ').2

/-- **An operator which commutes with the translations `T_p` is block-diagonal in the Bloch
cosets.** -/
theorem commute_blochProj {f : Module.End ℂ V}
    (hf : ∀ y ∈ ψ₀.ker, Commute f (ρ (Multiplicative.ofAdd y)))
    (O : AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀) : Commute f (ρ.blochProj ψ₀ O) :=
  blochProj_intertwining ψ₀ (isKerIntertwining_iff_commute.2 hf) O

/-- **The determinant of an operator which commutes with the translations `T_p` is the product of
the determinants of its Bloch blocks.** -/
theorem det_eq_prod_det_bloch [FiniteDimensional ℂ V] {f : Module.End ℂ V}
    (hf : ∀ y ∈ ψ₀.ker, Commute f (ρ (Multiplicative.ofAdd y))) :
    LinearMap.det f = ∏ O, LinearMap.det (f.restrict
      (ρ.commute_blochProj ψ₀ hf O).mapsTo_range) :=
  (ρ.completeOrthogonalIdempotents_blochProj ψ₀).det_eq_prod_det_restrict
    (ρ.commute_blochProj ψ₀ hf)

end Complex

section Real

variable [Module ℝ V] (ρ : Representation ℝ (Multiplicative G) V) (ψ₀ : AddChar G ℂ)

/-- **The real Bloch projection** of `j = {O, -O}` (`AddChar.blochPair`): the projection onto the
real fields with characters in `O ∪ (-O)`, the space `X_𝒪` of Supplement `S-sec:symbols`,
"Cosets" (`Representation.range_realBlochProj`).  It is `0` unless `j` is such a pair
(`Representation.realBlochProj_eq_zero`). -/
noncomputable def realBlochProj (j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    Module.End ℝ V :=
  ρ.realIsotypicProj {ψ | ψ₀.blochPair ψ = j}

/-- The real Bloch projections form a complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_realBlochProj :
    CompleteOrthogonalIdempotents (ρ.realBlochProj ψ₀) :=
  ρ.completeOrthogonalIdempotents_realIsotypicProj _ (AddChar.blochPair_neg ψ₀)

/-- The real Bloch projection of a set of cosets which is no pair `{O, -O}` vanishes. -/
theorem realBlochProj_eq_zero {j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)}
    (hj : j ∉ Set.range ψ₀.blochPair) : ρ.realBlochProj ψ₀ j = 0 := by
  rw [realBlochProj, filter_false_of_mem fun ψ _ h ↦ hj ⟨ψ, h⟩, realIsotypicProj_empty]

omit [AddCommGroup W] in
/-- The real Bloch projection is that of the restriction of the representation to `T_p`. -/
theorem realBlochProj_eq_comp [Fintype ψ₀.ker]
    (j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    ρ.realBlochProj ψ₀ j = realIsotypicProj (ρ.comp ψ₀.ker.subtype.toMultiplicative)
      ((univ.filter fun ψ ↦ ψ₀.blochPair ψ = j).image (·.compAddMonoidHom ψ₀.ker.subtype)) := by
  refine realIsotypicProj_eq_comp _ ψ₀.ker.subtype (by simp [AddChar.blochPair_neg]) ?_
  simp only [mem_filter, mem_univ, true_and, AddChar.compAddMonoidHom_ker_subtype_eq_iff]
  rintro ψ rfl ψ' h
  exact AddChar.blochPair_eq_of_mk_eq h

variable {ρ} in
/-- **A real map which intertwines the translations `T_p` intertwines the real Bloch
projections**: it maps each real Bloch block `X_𝒪` into the block `Y_𝒪` of the same pair. -/
theorem realBlochProj_intertwining [Module ℝ W] {σ : Representation ℝ (Multiplicative G) W}
    {f : V →ₗ[ℝ] W} (hf : ρ.IsKerIntertwining σ ψ₀ f)
    (j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    f ∘ₗ ρ.realBlochProj ψ₀ j = σ.realBlochProj ψ₀ j ∘ₗ f := by
  classical
  rw [realBlochProj_eq_comp, realBlochProj_eq_comp]
  exact hf.comp_asAlgebraHom _

/-- **An operator which commutes with the translations `T_p` is block-diagonal in the real Bloch
blocks `X_𝒪`.** -/
theorem commute_realBlochProj {f : Module.End ℝ V}
    (hf : ∀ y ∈ ψ₀.ker, Commute f (ρ (Multiplicative.ofAdd y)))
    (j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)) :
    Commute f (ρ.realBlochProj ψ₀ j) :=
  realBlochProj_intertwining ψ₀ (isKerIntertwining_iff_commute.2 hf) j

/-- The block of a set of cosets which is no pair `{O, -O}` does not contribute to the
determinant. -/
theorem det_restrict_realBlochProj_eq_one {f : Module.End ℝ V}
    (hf : ∀ y ∈ ψ₀.ker, Commute f (ρ (Multiplicative.ofAdd y)))
    {j : Finset (AddChar G ℂ ⧸ AddSubgroup.zmultiples ψ₀)} (hj : j ∉ Set.range ψ₀.blochPair) :
    LinearMap.det (f.restrict
      (ρ.commute_realBlochProj ψ₀ hf j).mapsTo_range) = 1 :=
  LinearMap.det_restrict_eq_one_of_eq_zero (ρ.realBlochProj_eq_zero ψ₀ hj) _

/-- **The determinant of a real operator which commutes with the translations `T_p` is the
product of the determinants of its real Bloch blocks**, one for each pair `{O, -O}` of cosets. -/
theorem det_eq_prod_det_realBloch [FiniteDimensional ℝ V] {f : Module.End ℝ V}
    (hf : ∀ y ∈ ψ₀.ker, Commute f (ρ (Multiplicative.ofAdd y))) :
    LinearMap.det f = ∏ j ∈ univ.image ψ₀.blochPair, LinearMap.det (f.restrict
      (ρ.commute_realBlochProj ψ₀ hf j).mapsTo_range) := by
  rw [(ρ.completeOrthogonalIdempotents_realBlochProj ψ₀).det_eq_prod_det_restrict
    (ρ.commute_realBlochProj ψ₀ hf)]
  refine (prod_subset (subset_univ _) fun j _ hj ↦ ?_).symm
  exact ρ.det_restrict_realBlochProj_eq_one ψ₀ hf fun ⟨ψ, h⟩ ↦ hj (by simp [← h])

variable [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  {σ : Representation ℂ (Multiplicative G) W} {ι : V →ₗ[ℝ] W}

variable {ρ} in
/-- **The real Bloch block `X_𝒪`**: for an injective real-linear map `ι : V → W` which intertwines
`ρ` with a complex representation `σ` (a complexification of `ρ`), the range of the real Bloch
projection of `{O, -O}` consists of the `v` such that `ι v` lies in the sum of the Bloch blocks of
`σ` of the cosets `O` and `-O`: the real fields with quasi-momenta in `𝒪 ∪ (-𝒪)` (Supplement
`S-sec:symbols`, "Cosets"). -/
theorem range_realBlochProj (hι_inj : Function.Injective ι) (hι : ∀ g v, ι (ρ g v) = σ g (ι v))
    (ψ : AddChar G ℂ) :
    LinearMap.range (ρ.realBlochProj ψ₀ (ψ₀.blochPair ψ)) =
      ((LinearMap.range (σ.blochProj ψ₀ ψ) ⊔
        LinearMap.range (σ.blochProj ψ₀ (-ψ : AddChar G ℂ))).restrictScalars ℝ).comap ι := by
  rw [realBlochProj, range_realIsotypicProj (by simp [AddChar.blochPair_neg]) hι_inj hι,
    range_blochProj_eq_iSup, range_blochProj_eq_iSup, ← iSup_sup_eq]
  simp_rw [mem_filter, mem_univ, true_and, AddChar.blochPair_eq_blochPair_iff, iSup_or]

end Real

end Representation
