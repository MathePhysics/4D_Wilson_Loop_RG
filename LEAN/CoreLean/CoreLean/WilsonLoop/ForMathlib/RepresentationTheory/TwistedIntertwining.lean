module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Isotypic

/-!
# Twisted intertwining maps: the maps which shift the isotypic components by a character

Let `ρ`, `σ` be representations of an additive monoid `H` on `k`-modules `V`, `W`, and `ψ` a
character of `H`.  A linear map `f : V → W` is a **`ψ`-twisted intertwining map** if
`σ(h) (f v) = ψ(h) f(ρ(h) v)` for all `h` and `v` (`Representation.IsTwistedIntertwiningMap`).  For
`ψ = 0` these are the intertwining maps (`Representation.isTwistedIntertwiningMap_zero_iff`).  A
`ψ`-twisted map carries the isotypic component of `χ` into that of `ψ + χ`
(`Representation.IsTwistedIntertwiningMap.mapsTo_isotypic`), the twists add under composition
(`Representation.IsTwistedIntertwiningMap.comp`), and, for a finite abelian group, the map
carries the isotypic projections along
(`Representation.IsTwistedIntertwiningMap.isotypicProj_comp`).

For a group `H`, the twisted maps of `ρ` to `σ` are the isotypic components of the representation
`ρ.linHom σ` on `V →ₗ W`, by conjugation (`Representation.mem_isotypic_linHom_iff`).  This is the
**shift of the quasi-momenta by a plane wave** of Supplement `S-sec:symbols`, "Symbols" ("the
one-loop integrand of its Bloch form, with internal lines at the quasi-momenta `p'` and
`p' + p`"): the first order term `A₁ : X → Hom(V, W)` of a family of operators which is covariant
under the translations intertwines the translations `τ` of the backgrounds `X` with the
conjugation, and then `A₁[x]` is `ψ`-twisted for a background `x` in the isotypic component of
`ψ`, a plane wave of momentum `p`: it moves the Bloch fibre at `p'` to the fibre at `p' + p`
(`Representation.IsTwistedIntertwiningMap.apply_of_mem_isotypic`).  Applied twice it gives the
twists of the second order terms `A₂[x, y]`.

## Main definitions

* `Representation.IsTwistedIntertwiningMap ρ σ ψ f`: `σ(h) ∘ f = ψ(h) • f ∘ ρ(h)` for all `h`.

## Main statements

* `Representation.isTwistedIntertwiningMap_zero_iff`: the `0`-twisted maps are the intertwining
  maps.
* `Representation.IsTwistedIntertwiningMap.comp`, `.zero`, `.add`, `.smul`, `.neg`, `.sub`,
  `.sum`: the twisted maps of a given twist form a submodule, and the twists add under
  composition.
* `Representation.IsTwistedIntertwiningMap.mapsTo_isotypic`: a `ψ`-twisted map carries the
  isotypic component of `χ` into that of `ψ + χ`.
* `Representation.mem_isotypic_linHom_iff`: the `ψ`-twisted maps are the isotypic component of
  `ψ` for the conjugation `ρ.linHom σ`;
  `Representation.IsTwistedIntertwiningMap.apply_of_mem_isotypic`: so a map `L : X → Hom(V, W)`
  which is `φ`-twisted for the conjugation takes the isotypic component of `ψ` to `(φ + ψ)`-twisted
  maps.
* `Representation.isIntertwiningMap_linHom_iff`,
  `Representation.IsIntertwiningMap.apply_apply_mem_isotypic`: a bilinear map commuting with the
  actions, as a map intertwining `τ` with the conjugation, takes the isotypic components of `ψ` and
  `ψ'` into that of `ψ + ψ'`.
* `Representation.IsTwistedIntertwiningMap.isotypicProj_comp`: `Q_{ψ+χ} ∘ f = f ∘ Q_χ`.

## Implementation notes

The twist is on the left, `σ(h) (f v) = ψ(h) f(ρ(h) v)`, so that no inverse of `ψ(h)` appears and
the definition makes sense over a semiring; Mathlib's `Representation.IsIntertwiningMap` is the
case `ψ = 0`, with the two sides exchanged.  Mathlib candidate.
-/

@[expose] public section

namespace Representation

variable {k H V W U X : Type*}

section CommSemiring

variable [AddMonoid H] [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommMonoid W]
  [Module k W] [AddCommMonoid U] [Module k U]
  {ρ : Representation k (Multiplicative H) V} {σ : Representation k (Multiplicative H) W}
  {τ : Representation k (Multiplicative H) U}

variable (ρ σ) in
/-- **A `ψ`-twisted intertwining map**: `σ(h) (f v) = ψ(h) f(ρ(h) v)` for all `h`, `v`.  It carries
the isotypic component of `χ` into that of `ψ + χ` (`IsTwistedIntertwiningMap.mapsTo_isotypic`);
for `ψ = 0` it is an intertwining map (`isTwistedIntertwiningMap_zero_iff`). -/
@[mk_iff]
structure IsTwistedIntertwiningMap (ψ : AddChar H k) (f : V →ₗ[k] W) : Prop where
  /-- `σ(h) (f v) = ψ(h) f(ρ(h) v)`. -/
  isTwistedIntertwining (h : H) (v : V) :
    σ (Multiplicative.ofAdd h) (f v) = ψ h • f (ρ (Multiplicative.ofAdd h) v)

/-- **The `0`-twisted maps are the intertwining maps.** -/
theorem isTwistedIntertwiningMap_zero_iff {f : V →ₗ[k] W} :
    ρ.IsTwistedIntertwiningMap σ 0 f ↔ ρ.IsIntertwiningMap σ f := by
  simp only [isTwistedIntertwiningMap_iff, isIntertwiningMap_iff, AddChar.zero_apply, one_smul]
  exact ⟨fun h g v ↦ (h (Multiplicative.toAdd g) v).symm, fun h g v ↦ (h _ v).symm⟩

alias ⟨IsTwistedIntertwiningMap.isIntertwiningMap, IsIntertwiningMap.isTwistedIntertwiningMap⟩ :=
  isTwistedIntertwiningMap_zero_iff

namespace IsTwistedIntertwiningMap

variable (ρ σ) in
/-- The zero map is twisted by every character. -/
protected theorem zero (ψ : AddChar H k) : ρ.IsTwistedIntertwiningMap σ ψ 0 :=
  ⟨fun _ _ ↦ by simp⟩

variable {ψ ψ' : AddChar H k} {f f' : V →ₗ[k] W}

/-- **The twists add under composition.** -/
theorem comp {g : W →ₗ[k] U} (hg : σ.IsTwistedIntertwiningMap τ ψ' g)
    (hf : ρ.IsTwistedIntertwiningMap σ ψ f) :
    ρ.IsTwistedIntertwiningMap τ (ψ' + ψ) (g ∘ₗ f) :=
  ⟨fun h v ↦ by
    rw [LinearMap.comp_apply, hg.isTwistedIntertwining, hf.isTwistedIntertwining, map_smul,
      smul_smul, AddChar.coe_add, Pi.mul_apply, LinearMap.comp_apply]⟩

theorem add (hf : ρ.IsTwistedIntertwiningMap σ ψ f) (hf' : ρ.IsTwistedIntertwiningMap σ ψ f') :
    ρ.IsTwistedIntertwiningMap σ ψ (f + f') :=
  ⟨fun h v ↦ by
    simp only [LinearMap.add_apply, map_add, hf.isTwistedIntertwining,
      hf'.isTwistedIntertwining, smul_add]⟩

theorem smul (hf : ρ.IsTwistedIntertwiningMap σ ψ f) (a : k) :
    ρ.IsTwistedIntertwiningMap σ ψ (a • f) :=
  ⟨fun h v ↦ by
    simp only [LinearMap.smul_apply, map_smul, hf.isTwistedIntertwining, smul_comm a]⟩

theorem sum {ι : Type*} (s : Finset ι) {f : ι → V →ₗ[k] W}
    (hf : ∀ i ∈ s, ρ.IsTwistedIntertwiningMap σ ψ (f i)) :
    ρ.IsTwistedIntertwiningMap σ ψ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsTwistedIntertwiningMap.zero ρ σ ψ
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- **A `ψ`-twisted map carries the isotypic component of `χ` into that of `ψ + χ`**: the Bloch
waves of the quasi-momentum `χ` to those of `ψ + χ`. -/
theorem mapsTo_isotypic (hf : ρ.IsTwistedIntertwiningMap σ ψ f) (χ : AddChar H k) :
    Set.MapsTo f (ρ.isotypic χ) (σ.isotypic (ψ + χ)) := fun v hv h ↦ by
  rw [hf.isTwistedIntertwining, hv h, map_smul, smul_smul, AddChar.coe_add, Pi.mul_apply]

end IsTwistedIntertwiningMap

variable (ρ) in
/-- The identity is `0`-twisted. -/
theorem isTwistedIntertwiningMap_id : ρ.IsTwistedIntertwiningMap ρ 0 LinearMap.id :=
  (isIntertwiningMap_id ρ).isTwistedIntertwiningMap

end CommSemiring

section Group

variable {G : Type*} [Group G] [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommMonoid W]
  [Module k W] [AddCommMonoid X] [Module k X] {ρ : Representation k G V} {σ : Representation k G W}

/-- **The bilinear maps intertwining `τ` with the conjugation `ρ.linHom σ`** are those with
`B (τ(h) x) (ρ(h) y) = σ(h) (B x y)`: the bilinear maps which commute with the actions. -/
theorem isIntertwiningMap_linHom_iff {τ : Representation k G X} {B : X →ₗ[k] V →ₗ[k] W} :
    τ.IsIntertwiningMap (ρ.linHom σ) B ↔ ∀ h x y, B (τ h x) (ρ h y) = σ h (B x y) := by
  refine ⟨fun hB h x y ↦ ?_, fun hB ↦ ⟨fun h x ↦ LinearMap.ext fun y ↦ ?_⟩⟩
  · rw [hB.isIntertwining, linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  · rw [linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← hB, ← mul_apply_eq_comp,
      ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]

end Group

section AddGroup

variable [AddGroup H] [CommSemiring k] [AddCommMonoid V] [Module k V] [AddCommMonoid W]
  [Module k W] [AddCommMonoid X] [Module k X] {ρ : Representation k (Multiplicative H) V}
  {σ : Representation k (Multiplicative H) W}

/-- **The `ψ`-twisted maps are the isotypic component of `ψ` for the conjugation**
`ρ.linHom σ`, `f ↦ σ(h) ∘ f ∘ ρ(h)⁻¹`. -/
theorem mem_isotypic_linHom_iff {ψ : AddChar H k} {f : V →ₗ[k] W} :
    f ∈ (ρ.linHom σ).isotypic ψ ↔ ρ.IsTwistedIntertwiningMap σ ψ f := by
  refine ⟨fun hf ↦ ⟨fun h v ↦ ?_⟩, fun hf h ↦ LinearMap.ext fun v ↦ ?_⟩
  · have := LinearMap.congr_fun (hf h) (ρ (Multiplicative.ofAdd h) v)
    rwa [linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, ← mul_apply_eq_comp,
      ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self, LinearMap.smul_apply] at this
  · rw [linHom_apply, LinearMap.comp_apply, LinearMap.comp_apply, hf.isTwistedIntertwining,
      ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self,
      LinearMap.smul_apply]

/-- **The shift of the quasi-momenta by a plane wave**: if `L : X → Hom(V, W)` is `φ`-twisted for
the conjugation `ρ.linHom σ` (for `φ = 0`: `L(τ(h) x) = σ(h) ∘ L x ∘ ρ(h)⁻¹`, the first order term
of a covariant family of operators), then `L x` is `(φ + ψ)`-twisted for every `x` in the isotypic
component of `ψ` (a plane wave of momentum `p`): it moves the Bloch waves of `χ` to those of
`φ + ψ + χ`.  For a bilinear `L₂ : X → Y → Hom(V, W)`, intertwining `τ` with
`τ'.linHom (ρ.linHom σ)`, it applies twice: `L₂ x y` is `(ψ + ψ')`-twisted. -/
theorem IsTwistedIntertwiningMap.apply_of_mem_isotypic {τ : Representation k (Multiplicative H) X}
    {φ ψ : AddChar H k} {L : X →ₗ[k] V →ₗ[k] W}
    (hL : τ.IsTwistedIntertwiningMap (ρ.linHom σ) φ L) {x : X} (hx : x ∈ τ.isotypic ψ) :
    ρ.IsTwistedIntertwiningMap σ (φ + ψ) (L x) :=
  mem_isotypic_linHom_iff.1 (hL.mapsTo_isotypic ψ hx)

/-- **A bilinear map commuting with the actions multiplies the characters**: if `B` intertwines
`τ` with the conjugation `ρ.linHom σ` (`isIntertwiningMap_linHom_iff`), then `B x y` lies in the
isotypic component of `ψ + ψ'` for `x` in that of `ψ` and `y` in that of `ψ'`: the second
derivative of a map commuting with the translations, at Bloch waves of `-q` and `q`, is a Bloch
wave of `0`. -/
theorem IsIntertwiningMap.apply_apply_mem_isotypic {τ : Representation k (Multiplicative H) X}
    {B : X →ₗ[k] V →ₗ[k] W} (hB : τ.IsIntertwiningMap (ρ.linHom σ) B) {ψ ψ' : AddChar H k}
    {x : X} (hx : x ∈ τ.isotypic ψ) {y : V} (hy : y ∈ ρ.isotypic ψ') :
    B x y ∈ σ.isotypic (ψ + ψ') := by
  simpa using (hB.isTwistedIntertwiningMap.apply_of_mem_isotypic hx).mapsTo_isotypic ψ' hy

end AddGroup

section CommRing

variable [AddMonoid H] [CommRing k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k (Multiplicative H) V} {σ : Representation k (Multiplicative H) W}
  {ψ : AddChar H k} {f f' : V →ₗ[k] W}

namespace IsTwistedIntertwiningMap

theorem neg (hf : ρ.IsTwistedIntertwiningMap σ ψ f) : ρ.IsTwistedIntertwiningMap σ ψ (-f) := by
  simpa using hf.smul (-1)

theorem sub (hf : ρ.IsTwistedIntertwiningMap σ ψ f) (hf' : ρ.IsTwistedIntertwiningMap σ ψ f') :
    ρ.IsTwistedIntertwiningMap σ ψ (f - f') := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

end IsTwistedIntertwiningMap

end CommRing

section Field

variable [AddCommGroup H] [Field k] [Fintype H] [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]
  {ρ : Representation k (Multiplicative H) V} {σ : Representation k (Multiplicative H) W}

/-- **A `ψ`-twisted map carries the isotypic projections along**: `Q_{ψ+χ} ∘ f = f ∘ Q_χ`. -/
theorem IsTwistedIntertwiningMap.isotypicProj_comp {ψ : AddChar H k} {f : V →ₗ[k] W}
    (hf : ρ.IsTwistedIntertwiningMap σ ψ f) (χ : AddChar H k) :
    σ.isotypicProj (ψ + χ) ∘ₗ f = f ∘ₗ ρ.isotypicProj χ :=
  LinearMap.ext fun v ↦ by
    simp only [LinearMap.comp_apply, isotypicProj_apply, map_sum, map_smul,
      hf.isTwistedIntertwining, smul_smul, AddChar.coe_add, Pi.mul_apply]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [mul_assoc, mul_right_comm (ψ (-h)), ← AddChar.map_add_eq_mul, neg_add_cancel,
      AddChar.map_zero_eq_one, one_mul]

end Field

end Representation
