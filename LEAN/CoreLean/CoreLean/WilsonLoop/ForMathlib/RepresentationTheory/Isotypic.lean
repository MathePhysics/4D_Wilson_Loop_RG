module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Fourier.FiniteAbelian.CharacterIdempotents
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Basic
public import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Isotypic components of a representation of a finite abelian group

For a representation `ρ` of an abelian group `H` on a `k`-module `V` and a character
`χ : AddChar H k`, the **isotypic component** of `χ` is the submodule `ρ.isotypic χ` of the `v`
with `ρ(h) v = χ(h) v` for all `h`: the simultaneous eigenspace of the `ρ(h)` for the eigenvalues
`χ(h)` (`Representation.isotypic_eq_iInf_eigenspace`).  For `χ = 0` it is the submodule of
invariants (`Representation.isotypic_zero`).  Intertwining maps preserve the isotypic components
(`Representation.mapsTo_isotypic`).

For `H` finite and `k` a field in which `|H| ≠ 0`, the character idempotents of the group algebra
(`ForMathlib/Analysis/Fourier/FiniteAbelian/CharacterIdempotents.lean`) act as projections onto
the isotypic components (`Representation.isotypicProj`, `Representation.range_isotypicProj`);
for `χ = 0` this is `Representation.averageMap`.  Over `ℂ` they form a complete family of
orthogonal idempotents (`Representation.completeOrthogonalIdempotents_isotypicProj`), so `V` is the
internal direct sum of the isotypic components (`Representation.isInternal_isotypic`).  An operator
which commutes with `ρ` maps each component into itself, and its determinant is the product of
the determinants of its restrictions (`Representation.det_eq_prod_det_isotypic`).

For a real representation the same holds with the real idempotents of sets `s` of characters
closed under `χ ↦ -χ` (`Representation.realIsotypicProj`).  Their ranges are described through
any complexification: if `ι : V → W` is an injective real-linear map which intertwines `ρ` with a
complex representation `σ` (for instance `V ⊗ ℂ`, or the real fields inside the complex fields),
then `v` lies in the range of the real projection of `s` exactly when `ι v` lies in the sum of the
isotypic components of `σ` for the characters in `s` (`Representation.range_realIsotypicProj`).

Along a homomorphism `f : K →+ H` (the inclusion of a subgroup), the projection of the
representation `ρ ∘ f` onto the component of a character `χ` of `K` is the sum of the projections
of `ρ` onto the characters `ψ` of `H` with `ψ ∘ f = χ` (`Representation.isotypicProj_comp`).

## Main definitions

* `Representation.isotypic ρ χ`, `Representation.isotypicProj ρ χ`.
* `Representation.realIsotypicProj ρ s`.

## Main statements

* `Representation.isotypic_eq_iInf_eigenspace`, `Representation.isotypic_zero`,
  `Representation.asAlgebraHom_apply_of_mem_isotypic`, `Representation.mapsTo_isotypic`.
* `Representation.isotypicProj_mem_isotypic`, `Representation.isotypicProj_apply_of_mem`,
  `Representation.isotypicProj_apply_of_mem_of_ne`,
  `Representation.range_isotypicProj`, `Representation.isotypicProj_zero`,
  `Representation.completeOrthogonalIdempotents_isotypicProj`,
  `Representation.isInternal_isotypic`, `Representation.det_eq_prod_det_isotypic`,
  `Representation.isotypicProj_comp`.
* `Representation.completeOrthogonalIdempotents_realIsotypicProj`,
  `Representation.map_realIsotypicProj`, `Representation.range_realIsotypicProj`,
  `Representation.det_eq_prod_det_realIsotypic`, `Representation.realIsotypicProj_eq_comp`.

## Implementation notes

A representation of the additive group `H` is a `Representation k (Multiplicative H) V`.  The
isotypic component of a character is the generalisation of `Representation.invariants` (the
trivial character) to the other characters of an abelian group.  It is not Mathlib's
`isotypicComponent` (`Mathlib/RingTheory/SimpleModule/Isotypic.lean`), the sum of the submodules
of a module isomorphic to a given simple module.  For the `k[H]`-module `ρ.asModule` and the
one-dimensional module of `χ` the two agree, but this bridge is not proved here.  Mathlib
candidates.  They carry the
decomposition of the fields on a torus into Bloch cosets (Supplement `S-sec:symbols`, "Cosets";
`ForMathlib/RepresentationTheory/Bloch.lean`).
-/

@[expose] public section

open Finset MonoidAlgebra

namespace Representation

section CommSemiring

variable {k H V W : Type*} [CommSemiring k] [AddMonoid H] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] (ρ : Representation k (Multiplicative H) V)

/-- **The isotypic component of a character `χ`**: the vectors `v` with `ρ(h) v = χ(h) v` for
all `h`.  For `χ = 0` these are the invariants (`Representation.isotypic_zero`). -/
def isotypic (χ : AddChar H k) : Submodule k V where
  carrier := {v | ∀ h, ρ (Multiplicative.ofAdd h) v = χ h • v}
  add_mem' hv hw h := by simp_all
  zero_mem' h := by simp
  smul_mem' c v hv h := by simp_all [smul_comm c]

theorem mem_isotypic {χ : AddChar H k} {v : V} :
    v ∈ ρ.isotypic χ ↔ ∀ h, ρ (Multiplicative.ofAdd h) v = χ h • v :=
  Iff.rfl

/-- **The group algebra acts on the isotypic component of `χ` through `χ`**: an element `a` of
the group algebra acts there as multiplication by the value of the algebra map of `χ` on `a`. -/
theorem asAlgebraHom_apply_of_mem_isotypic {χ : AddChar H k} {v : V} (hv : v ∈ ρ.isotypic χ)
    (a : MonoidAlgebra k (Multiplicative H)) :
    ρ.asAlgebraHom a v = MonoidAlgebra.lift k k (Multiplicative H) χ.toMonoidHom a • v := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, LinearMap.add_apply, hx, hy, map_add, add_smul]
  | single g r =>
    obtain ⟨h, rfl⟩ := Multiplicative.ofAdd.surjective g
    rw [asAlgebraHom_single, LinearMap.smul_apply, hv h, lift_single, smul_smul, smul_eq_mul,
      AddChar.toMonoidHom_apply, toAdd_ofAdd, mul_comm]

variable {ρ} in
/-- **An intertwining map preserves the isotypic components.** -/
theorem mapsTo_isotypic {σ : Representation k (Multiplicative H) W} {f : V →ₗ[k] W}
    (hf : ρ.IsIntertwiningMap σ f) (χ : AddChar H k) :
    Set.MapsTo f (ρ.isotypic χ) (σ.isotypic χ) := fun v hv h ↦ by
  rw [← hf.isIntertwining, hv h, map_smul]

end CommSemiring

section CommRing

variable {k H V : Type*} [CommRing k] [AddMonoid H] [AddCommGroup V] [Module k V]
  (ρ : Representation k (Multiplicative H) V)

/-- **The isotypic component of `χ` is the simultaneous eigenspace** of the `ρ(h)` for the
eigenvalues `χ(h)`. -/
theorem isotypic_eq_iInf_eigenspace (χ : AddChar H k) :
    ρ.isotypic χ = ⨅ h, Module.End.eigenspace (ρ (Multiplicative.ofAdd h)) (χ h) := by
  ext v
  simp [mem_isotypic, Submodule.mem_iInf]

end CommRing

section AddGroup

variable {k H V : Type*} [CommRing k] [AddGroup H] [AddCommGroup V] [Module k V]
  (ρ : Representation k (Multiplicative H) V)

/-- **The isotypic component of the trivial character is the submodule of invariants.** -/
theorem isotypic_zero : ρ.isotypic 0 = ρ.invariants := by
  ext v
  simp only [mem_isotypic, AddChar.zero_apply, one_smul, mem_invariants]
  exact ⟨fun h g ↦ h (Multiplicative.toAdd g), fun h x ↦ h _⟩

end AddGroup

section Field

variable {k H K V W : Type*} [Field k] [AddCommGroup H] [Fintype H] [AddCommGroup K] [Fintype K]
  [AddCommGroup V] [Module k V] (ρ : Representation k (Multiplicative H) V)

/-- **The projection onto the isotypic component of `χ`**: the action of the idempotent
`e_χ = |H|⁻¹ ∑_h χ(-h) h` of the group algebra. -/
noncomputable def isotypicProj (χ : AddChar H k) : Module.End k V :=
  ρ.asAlgebraHom χ.idempotent

theorem isotypicProj_apply (χ : AddChar H k) (v : V) :
    ρ.isotypicProj χ v =
      ∑ h : H, ((Fintype.card H : k)⁻¹ * χ (-h)) • ρ (Multiplicative.ofAdd h) v := by
  simp [isotypicProj, AddChar.idempotent_eq_sum, asAlgebraHom_single]

/-- An operator which commutes with `ρ` commutes with its isotypic projections. -/
theorem commute_isotypicProj {f : Module.End k V} (hf : ∀ h, Commute f (ρ h))
    (χ : AddChar H k) : Commute f (ρ.isotypicProj χ) :=
  commute_asAlgebraHom hf _

/-- **The projection onto the isotypic component of the trivial character is the averaging
map** `Representation.averageMap`. -/
theorem isotypicProj_zero [Invertible (Fintype.card (Multiplicative H) : k)] :
    ρ.isotypicProj 0 = ρ.averageMap := by
  rw [isotypicProj, AddChar.idempotent_zero, averageMap]

/-- **The isotypic projection of `χ` lands in the isotypic component of `χ`.** -/
theorem isotypicProj_mem_isotypic (χ : AddChar H k) (v : V) :
    ρ.isotypicProj χ v ∈ ρ.isotypic χ := fun h ↦ by
  rw [← one_smul k (ρ (Multiplicative.ofAdd h)), ← asAlgebraHom_single, isotypicProj,
    ← mul_apply_eq_comp, ← map_mul, AddChar.single_mul_idempotent, map_smul, one_mul,
    LinearMap.smul_apply]

variable [NeZero (Fintype.card H : k)]

/-- The isotypic projections are orthogonal idempotents. -/
theorem orthogonalIdempotents_isotypicProj : OrthogonalIdempotents ρ.isotypicProj :=
  AddChar.orthogonalIdempotents_idempotent.map ρ.asAlgebraHom.toRingHom

variable {ρ} in
/-- **The isotypic projection of `χ` fixes the isotypic component of `χ`.** -/
theorem isotypicProj_apply_of_mem {χ : AddChar H k} {v : V} (hv : v ∈ ρ.isotypic χ) :
    ρ.isotypicProj χ v = v := by
  rw [isotypicProj, ρ.asAlgebraHom_apply_of_mem_isotypic hv, AddChar.lift_idempotent]
  simp

variable {ρ} in
/-- **The isotypic projection of `χ'` annihilates the isotypic component of `χ ≠ χ'`.** -/
theorem isotypicProj_apply_of_mem_of_ne {χ χ' : AddChar H k} (hχ : χ ≠ χ') {v : V}
    (hv : v ∈ ρ.isotypic χ) : ρ.isotypicProj χ' v = 0 := by
  simp [isotypicProj, ρ.asAlgebraHom_apply_of_mem_isotypic hv, AddChar.lift_idempotent, hχ.symm]

/-- **The range of the isotypic projection of `χ` is the isotypic component of `χ`.** -/
theorem range_isotypicProj (χ : AddChar H k) :
    LinearMap.range (ρ.isotypicProj χ) = ρ.isotypic χ :=
  le_antisymm (LinearMap.range_le_iff_comap.2 <| Submodule.eq_top_iff'.2 <|
    ρ.isotypicProj_mem_isotypic χ) fun v hv ↦ ⟨v, isotypicProj_apply_of_mem hv⟩

end Field

section Complex

variable {H K V : Type*} [AddCommGroup H] [AddCommGroup K] [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (Multiplicative H) V)

/-- The isotypic projections form a complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_isotypicProj [Fintype H] :
    CompleteOrthogonalIdempotents ρ.isotypicProj :=
  AddChar.completeOrthogonalIdempotents_idempotent.map ρ.asAlgebraHom.toRingHom

/-- **A representation of a finite abelian group is the internal direct sum of its isotypic
components.** -/
theorem isInternal_isotypic [Finite H] : DirectSum.IsInternal ρ.isotypic := by
  have := Fintype.ofFinite H
  classical
  simpa only [range_isotypicProj] using
    ρ.completeOrthogonalIdempotents_isotypicProj.isInternal_range

/-- **The determinant of an operator which commutes with a representation of a finite abelian
group** is the product of the determinants of its restrictions to the isotypic components. -/
theorem det_eq_prod_det_isotypic [Finite H] [FiniteDimensional ℂ V] {f : Module.End ℂ V}
    (hf : ∀ h, Commute f (ρ h)) :
    LinearMap.det f = ∏ χ, LinearMap.det (f.restrict
      (mapsTo_isotypic (isIntertwiningMap_iff_commute.2 hf) χ)) := by
  classical
  exact LinearMap.det_eq_prod_det_restrict ρ.isInternal_isotypic _

/-- **Restriction to a subgroup.**  Along `f : K →+ H` (for instance the inclusion of a subgroup),
the isotypic projection of `ρ ∘ f` for a character `χ` of `K` is the sum of the isotypic
projections of `ρ` for the characters `ψ` of `H` with `ψ ∘ f = χ`. -/
theorem isotypicProj_comp [Fintype H] [Fintype K] (f : K →+ H) (χ : AddChar K ℂ) :
    isotypicProj (ρ.comp f.toMultiplicative) χ =
      ∑ ψ : AddChar H ℂ with ψ.compAddMonoidHom f = χ, ρ.isotypicProj ψ := by
  rw [isotypicProj, asAlgebraHom_comp_apply, AddChar.mapDomain_idempotent, map_sum]
  rfl

end Complex

section Real

variable {H K V W : Type*} [AddCommGroup H] [Fintype H] [AddCommGroup K] [Fintype K]
  [AddCommGroup V] [Module ℝ V] (ρ : Representation ℝ (Multiplicative H) V)

/-- **The real isotypic projection of a set `s` of characters**: the action of the real
idempotent of `s` (`AddChar.realIdempotent`).  For `s` closed under `χ ↦ -χ` it is the restriction
to `V` of the sum of the isotypic projections of a complexification for the characters in `s`
(`Representation.map_realIsotypicProj`), and its range consists of the real vectors whose image
in the complexification has characters in `s` (`Representation.range_realIsotypicProj`). -/
noncomputable def realIsotypicProj (s : Finset (AddChar H ℂ)) : Module.End ℝ V :=
  ρ.asAlgebraHom (AddChar.realIdempotent s)

@[simp]
theorem realIsotypicProj_empty : ρ.realIsotypicProj ∅ = 0 := by
  simp [realIsotypicProj]

/-- The real isotypic projection of a set of characters closed under `χ ↦ -χ` is idempotent. -/
theorem isIdempotentElem_realIsotypicProj {s : Finset (AddChar H ℂ)} (hs : ∀ χ ∈ s, -χ ∈ s) :
    IsIdempotentElem (ρ.realIsotypicProj s) :=
  (AddChar.isIdempotentElem_realIdempotent hs).map ρ.asAlgebraHom

/-- **The real isotypic projections of the fibres of a map invariant under `χ ↦ -χ`** form a
complete family of orthogonal idempotents. -/
theorem completeOrthogonalIdempotents_realIsotypicProj {J : Type*} [Fintype J] [DecidableEq J]
    (π : AddChar H ℂ → J) (hπ : ∀ χ, π (-χ) = π χ) :
    CompleteOrthogonalIdempotents fun j ↦ ρ.realIsotypicProj {χ | π χ = j} :=
  (AddChar.completeOrthogonalIdempotents_realIdempotent π hπ).map ρ.asAlgebraHom.toRingHom

/-- An operator which commutes with `ρ` commutes with its real isotypic projections. -/
theorem commute_realIsotypicProj {f : Module.End ℝ V} (hf : ∀ h, Commute f (ρ h))
    (s : Finset (AddChar H ℂ)) : Commute f (ρ.realIsotypicProj s) :=
  commute_asAlgebraHom hf _

/-- **The determinant of an operator which commutes with a real representation of a finite
abelian group** is the product of the determinants of its restrictions to the real isotypic
components of the fibres of a map invariant under `χ ↦ -χ`. -/
theorem det_eq_prod_det_realIsotypic [FiniteDimensional ℝ V] {J : Type*} [Fintype J]
    [DecidableEq J] (π : AddChar H ℂ → J) (hπ : ∀ χ, π (-χ) = π χ) {f : Module.End ℝ V}
    (hf : ∀ h, Commute f (ρ h)) :
    LinearMap.det f = ∏ j, LinearMap.det (f.restrict
      (ρ.commute_realIsotypicProj hf {χ | π χ = j}).mapsTo_range) :=
  (ρ.completeOrthogonalIdempotents_realIsotypicProj π hπ).det_eq_prod_det_restrict
    fun j ↦ ρ.commute_realIsotypicProj hf {χ | π χ = j}

/-- **Restriction to a subgroup, real coefficients.**  If a set `s` of characters of `H`, closed
under `ψ ↦ -ψ`, is a union of fibres of `ψ ↦ ψ ∘ f`, its real isotypic projection is that of the
representation `ρ ∘ f` for the restricted characters. -/
theorem realIsotypicProj_eq_comp (f : K →+ H) {s : Finset (AddChar H ℂ)}
    (hneg : ∀ ψ ∈ s, -ψ ∈ s)
    (hs : ∀ ψ ∈ s, ∀ ψ', ψ'.compAddMonoidHom f = ψ.compAddMonoidHom f → ψ' ∈ s) :
    ρ.realIsotypicProj s =
      realIsotypicProj (ρ.comp f.toMultiplicative) (s.image (·.compAddMonoidHom f)) := by
  rw [realIsotypicProj, realIsotypicProj, asAlgebraHom_comp_apply,
    ← AddChar.realIdempotent_eq_mapDomain f hneg hs]

/-! ### The real projections through a complexification -/

variable [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
  {σ : Representation ℂ (Multiplicative H) W} {ι : V →ₗ[ℝ] W}

omit [Fintype H] in
variable {ρ} in
/-- **Complexification of the action of the real group algebra.**  If a real-linear map
`ι : V → W` intertwines `ρ` with a complex representation `σ`, then it intertwines the action of
an element `a` of the real group algebra through `ρ` with that of its image in the complex group
algebra through `σ`. -/
theorem map_asAlgebraHom_ofReal (hι : ∀ h v, ι (ρ h v) = σ h (ι v))
    (a : MonoidAlgebra ℝ (Multiplicative H)) (v : V) :
    ι (ρ.asAlgebraHom a v) = σ.asAlgebraHom (mapRingHom _ Complex.ofRealHom a) (ι v) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  | single g r =>
    rw [asAlgebraHom_single, LinearMap.smul_apply, map_smul, hι, mapRingHom_single,
      asAlgebraHom_single, LinearMap.smul_apply, Complex.ofRealHom_eq_coe,
      ← Complex.coe_algebraMap, algebraMap_smul]

variable {ρ} in
/-- **The real isotypic projection is the restriction of the complex one.**  For `s` closed under
`χ ↦ -χ` and a real-linear map `ι : V → W` which intertwines `ρ` with a complex representation `σ`,
`ι` takes the real isotypic projection of `s` to the sum of the isotypic projections of `σ` for
the characters in `s`. -/
theorem map_realIsotypicProj {s : Finset (AddChar H ℂ)} (hs : ∀ χ ∈ s, -χ ∈ s)
    (hι : ∀ h v, ι (ρ h v) = σ h (ι v)) (v : V) :
    ι (ρ.realIsotypicProj s v) = ∑ χ ∈ s, σ.isotypicProj χ (ι v) := by
  rw [realIsotypicProj, map_asAlgebraHom_ofReal hι, AddChar.map_ofReal_realIdempotent hs,
    map_sum, LinearMap.sum_apply]
  rfl

variable {ρ} in
/-- **The range of a real isotypic projection.**  For `s` closed under `χ ↦ -χ` and an injective
real-linear map `ι : V → W` which intertwines `ρ` with a complex representation `σ` (a
complexification of `ρ`), the range of the real isotypic projection of `s` consists of the `v`
such that `ι v` lies in the sum of the isotypic components of `σ` for the characters in `s`.  On a
torus, with `ι` the inclusion of the real fields into the complex fields: the real fields whose
Fourier modes lie in `s`. -/
theorem range_realIsotypicProj {s : Finset (AddChar H ℂ)} (hs : ∀ χ ∈ s, -χ ∈ s)
    (hι_inj : Function.Injective ι) (hι : ∀ h v, ι (ρ h v) = σ h (ι v)) :
    LinearMap.range (ρ.realIsotypicProj s) =
      ((⨆ χ ∈ s, σ.isotypic χ).restrictScalars ℝ).comap ι := by
  ext v
  simp_rw [Submodule.mem_comap, Submodule.restrictScalars_mem, ← range_isotypicProj,
    ← σ.orthogonalIdempotents_isotypicProj.range_sum,
    LinearMap.IsIdempotentElem.mem_range_iff (ρ.isIdempotentElem_realIsotypicProj hs),
    LinearMap.IsIdempotentElem.mem_range_iff
      σ.orthogonalIdempotents_isotypicProj.isIdempotentElem_sum,
    LinearMap.sum_apply, ← map_realIsotypicProj hs hι, hι_inj.eq_iff]

variable {ρ} in
theorem mem_range_realIsotypicProj_iff {s : Finset (AddChar H ℂ)} (hs : ∀ χ ∈ s, -χ ∈ s)
    (hι_inj : Function.Injective ι) (hι : ∀ h v, ι (ρ h v) = σ h (ι v)) {v : V} :
    v ∈ LinearMap.range (ρ.realIsotypicProj s) ↔ ι v ∈ ⨆ χ ∈ s, σ.isotypic χ := by
  rw [range_realIsotypicProj hs hι_inj hι]
  rfl

end Real

end Representation
