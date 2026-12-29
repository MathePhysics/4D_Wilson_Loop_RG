module

public import Mathlib.RepresentationTheory.Intertwining

/-!
# Images and preimages of subrepresentations

Complements to `Mathlib/RepresentationTheory/Subrepresentation.lean`.  An intertwining map
`f : ρ → σ` carries the subrepresentations of `ρ` to those of `σ` and back: the image
`Subrepresentation.map f p = f(p)` and the preimage `Subrepresentation.comap f q = f⁻¹(q)`, which
form a Galois connection (`Subrepresentation.gc_map_comap`), as for submodules.  An equivalence of
representations `φ : ρ ≃ σ` therefore identifies the lattices of subrepresentations
(`Subrepresentation.orderIsoMapComap`).

## Main definitions

* `Subrepresentation.map f p`, `Subrepresentation.comap f q`: the image and the preimage under an
  intertwining map.
* `Subrepresentation.orderIsoMapComap φ`: the order isomorphism `p ↦ φ(p)` of the
  subrepresentations given by an equivalence of representations.

## Main statements

* `Subrepresentation.mem_map`, `Subrepresentation.mem_comap`, `Subrepresentation.map_id`,
  `Subrepresentation.map_comp`, `Subrepresentation.monotone_map`.
* `Subrepresentation.gc_map_comap`: `map f` is left adjoint to `comap f`.

## Implementation notes

Mathlib candidates, next to `Submodule.map`, `Submodule.comap` and `Submodule.orderIsoMapComap`,
whose statements these follow on the underlying submodules.
-/

@[expose] public section

namespace Subrepresentation

open Representation

variable {k G V W U : Type*} [Semiring k] [Monoid G] [AddCommMonoid V] [Module k V]
  [AddCommMonoid W] [Module k W] [AddCommMonoid U] [Module k U]
  {ρ : Representation k G V} {σ : Representation k G W} {τ : Representation k G U}

/-- The image `f(p)` of a subrepresentation `p` of `ρ` under an intertwining map `f` from `ρ` to
`σ`, a subrepresentation of `σ`. -/
def map (f : ρ.IntertwiningMap σ) (p : Subrepresentation ρ) : Subrepresentation σ where
  toSubmodule := p.toSubmodule.map f.toLinearMap
  apply_mem_toSubmodule g := by
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨ρ g v, p.apply_mem_toSubmodule g hv, IntertwiningMap.isIntertwining ρ σ f g v⟩

/-- The preimage `f⁻¹(q)` of a subrepresentation `q` of `σ` under an intertwining map `f` from `ρ`
to `σ`, a subrepresentation of `ρ`. -/
def comap (f : ρ.IntertwiningMap σ) (q : Subrepresentation σ) : Subrepresentation ρ where
  toSubmodule := q.toSubmodule.comap f.toLinearMap
  apply_mem_toSubmodule g v hv := by
    change f (ρ g v) ∈ q.toSubmodule
    rw [IntertwiningMap.isIntertwining ρ σ f g v]
    exact q.apply_mem_toSubmodule g hv

variable (f : ρ.IntertwiningMap σ)

@[simp]
theorem toSubmodule_map (p : Subrepresentation ρ) :
    (p.map f).toSubmodule = p.toSubmodule.map f.toLinearMap :=
  rfl

@[simp]
theorem toSubmodule_comap (q : Subrepresentation σ) :
    (q.comap f).toSubmodule = q.toSubmodule.comap f.toLinearMap :=
  rfl

@[simp]
theorem mem_map {p : Subrepresentation ρ} {w : W} : w ∈ p.map f ↔ ∃ v ∈ p, f v = w :=
  Iff.rfl

@[simp]
theorem mem_comap {q : Subrepresentation σ} {v : V} : v ∈ q.comap f ↔ f v ∈ q :=
  Iff.rfl

@[simp]
theorem map_id (p : Subrepresentation ρ) : p.map (IntertwiningMap.id ρ) = p :=
  toSubmodule_injective p.toSubmodule.map_id

theorem map_comp (g : σ.IntertwiningMap τ) (p : Subrepresentation ρ) :
    p.map (g.comp f) = (p.map f).map g :=
  toSubmodule_injective (p.toSubmodule.map_comp f.toLinearMap g.toLinearMap)

/-- **The image and the preimage under an intertwining map form a Galois connection.** -/
theorem gc_map_comap : GaloisConnection (map f) (comap f) := fun _ _ ↦
  Submodule.map_le_iff_le_comap

theorem monotone_map : Monotone (map f) :=
  (gc_map_comap f).monotone_l

theorem monotone_comap : Monotone (comap f) :=
  (gc_map_comap f).monotone_u

@[gcongr]
theorem map_mono {p p' : Subrepresentation ρ} (h : p ≤ p') : p.map f ≤ p'.map f :=
  monotone_map f h

@[gcongr]
theorem comap_mono {q q' : Subrepresentation σ} (h : q ≤ q') : q.comap f ≤ q'.comap f :=
  monotone_comap f h

/-- **An equivalence of representations `φ : ρ ≃ σ` identifies their subrepresentations**,
`p ↦ φ(p)`, with inverse `q ↦ φ⁻¹(q)`. -/
def orderIsoMapComap (φ : ρ.Equiv σ) : Subrepresentation ρ ≃o Subrepresentation σ where
  toFun := map φ.toIntertwiningMap
  invFun := comap φ.toIntertwiningMap
  left_inv p := toSubmodule_injective <|
    (Submodule.orderIsoMapComap φ.toLinearEquiv).left_inv p.toSubmodule
  right_inv q := toSubmodule_injective <|
    (Submodule.orderIsoMapComap φ.toLinearEquiv).right_inv q.toSubmodule
  map_rel_iff' := Submodule.map_le_map_iff_of_injective φ.toLinearEquiv.injective _ _

@[simp]
theorem orderIsoMapComap_apply (φ : ρ.Equiv σ) (p : Subrepresentation ρ) :
    orderIsoMapComap φ p = p.map φ.toIntertwiningMap :=
  rfl

@[simp]
theorem orderIsoMapComap_symm_apply (φ : ρ.Equiv σ) (q : Subrepresentation σ) :
    (orderIsoMapComap φ).symm q = q.comap φ.toIntertwiningMap :=
  rfl

end Subrepresentation
