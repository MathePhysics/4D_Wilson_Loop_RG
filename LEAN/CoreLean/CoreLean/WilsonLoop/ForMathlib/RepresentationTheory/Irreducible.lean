module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Submodule
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Basic
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Subrepresentation

/-!
# Irreducible representations through their invariant submodules

Complements to `Mathlib/RepresentationTheory/Irreducible.lean`.  Mathlib defines a representation
`ρ : Representation k G V` to be irreducible when the lattice of its subrepresentations is simple
(`Representation.IsIrreducible`), and has the sublattice `ρ.invtSubmodule` of the submodules of
`V` invariant under every `ρ g` (`Mathlib/RepresentationTheory/Submodule.lean`).  The two lattices
are isomorphic (`Subrepresentation.orderIsoInvtSubmodule`), so that `ρ` is
irreducible if and only if `ρ.invtSubmodule` is a simple order
(`Representation.isIrreducible_iff_isSimpleOrder_invtSubmodule`): `V` is nontrivial and every
invariant submodule is `⊥` or `⊤` (`Representation.isIrreducible_iff`).  Schur's lemma, which
Mathlib states for the bundled intertwining maps
(`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`), is restated
for an endomorphism which commutes with every `ρ g`
(`Representation.IsIrreducible.exists_eq_smul_one_of_commute`); in characteristic zero the multiple
is the normalised trace (`Representation.IsIrreducible.eq_trace_div_finrank_smul_one_of_commute`),
in particular for an endomorphism which is invariant under the conjugation by every `ρ g`
(`Representation.IsIrreducible.eq_trace_div_finrank_smul_one_of_mem_invariants_linHom`).

## Main statements

* `Representation.mem_invtSubmodule_iff_forall_mem_of_mem`: `p` is invariant if and only if
  `ρ g v ∈ p` for all `g` and `v ∈ p`.
* `Subrepresentation.orderIsoInvtSubmodule`: the subrepresentations of `ρ` are its
  invariant submodules.
* `Representation.isIrreducible_iff_isSimpleOrder_invtSubmodule`,
  `Representation.IsIrreducible.nontrivial`, `Representation.IsIrreducible.eq_bot_or_eq_top`,
  `Representation.IsIrreducible.of_forall_eq_bot_or_eq_top`, `Representation.isIrreducible_iff`:
  irreducibility through the invariant submodules.
* `Representation.IsIrreducible.exists_eq_smul_one_of_commute`: **Schur's lemma** over an
  algebraically closed field, for an endomorphism of a finite-dimensional irreducible
  representation which commutes with the action.
* `Representation.IsIrreducible.eq_trace_div_finrank_smul_one_of_commute`,
  `Representation.IsIrreducible.eq_trace_div_finrank_smul_one_of_mem_invariants_linHom`: the
  multiple is `Tr f / dim V` in characteristic zero; the second form is the flat value of [WL]
  `sec:small-field-map`.
* `Representation.Equiv.isIrreducible_iff`: equivalent representations are irreducible together,
  since an equivalence identifies their subrepresentations (`Subrepresentation.orderIsoMapComap`).

## Implementation notes

Mathlib candidates, next to `Representation.irreducible_iff_isSimpleModule_asModule` and
`Representation.mapSubmodule`.
-/

@[expose] public section

namespace Representation

variable {G k V : Type*} [Monoid G] [Field k] [AddCommGroup V] [Module k V]
  {ρ : Representation k G V}

/-- A submodule is invariant under `ρ` if and only if it contains `ρ g v` for all `g` and all of
its elements `v`. -/
theorem mem_invtSubmodule_iff_forall_mem_of_mem {p : Submodule k V} :
    p ∈ ρ.invtSubmodule ↔ ∀ g, ∀ v ∈ p, ρ g v ∈ p :=
  ρ.mem_invtSubmodule

variable (ρ) in
/-- The subrepresentations of `ρ` are its invariant submodules. -/
def _root_.Subrepresentation.orderIsoInvtSubmodule : Subrepresentation ρ ≃o ρ.invtSubmodule where
  toFun σ := ⟨σ.toSubmodule, mem_invtSubmodule_iff_forall_mem_of_mem.2 σ.apply_mem_toSubmodule⟩
  invFun p := ⟨p, fun g _ hv ↦ mem_invtSubmodule_iff_forall_mem_of_mem.1 p.2 g _ hv⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

@[simp]
theorem _root_.Subrepresentation.coe_orderIsoInvtSubmodule_apply (σ : Subrepresentation ρ) :
    (Subrepresentation.orderIsoInvtSubmodule ρ σ : Submodule k V) = σ.toSubmodule :=
  rfl

/-- **A representation is irreducible if and only if its lattice of invariant submodules is
simple.** -/
theorem isIrreducible_iff_isSimpleOrder_invtSubmodule :
    ρ.IsIrreducible ↔ IsSimpleOrder ρ.invtSubmodule :=
  (Subrepresentation.orderIsoInvtSubmodule ρ).isSimpleOrder_iff

namespace IsIrreducible

/-- The space of an irreducible representation is nontrivial. -/
theorem nontrivial (ρ : Representation k G V) [h : ρ.IsIrreducible] : Nontrivial V :=
  have := isIrreducible_iff_isSimpleOrder_invtSubmodule.1 h
  (invtSubmodule.nontrivial_iff ρ).1 inferInstance

/-- A submodule which is invariant under an irreducible representation is `⊥` or `⊤`. -/
theorem eq_bot_or_eq_top [ρ.IsIrreducible] {W : Submodule k V} (hW : ∀ g, ∀ v ∈ W, ρ g v ∈ W) :
    W = ⊥ ∨ W = ⊤ :=
  (IsSimpleOrder.eq_bot_or_eq_top (⟨W, hW⟩ : Subrepresentation ρ)).imp
    (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)

end IsIrreducible

/-- A representation on a nontrivial space whose invariant submodules are `⊥` and `⊤` is
irreducible. -/
theorem IsIrreducible.of_forall_eq_bot_or_eq_top [Nontrivial V]
    (h : ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) : ρ.IsIrreducible :=
  isIrreducible_iff_isSimpleOrder_invtSubmodule.2
    { eq_bot_or_eq_top := fun p ↦
        (h p (mem_invtSubmodule_iff_forall_mem_of_mem.1 p.2)).imp Subtype.ext Subtype.ext }

/-- **A representation is irreducible if and only if its space is nontrivial and every invariant
submodule is `⊥` or `⊤`.** -/
theorem isIrreducible_iff :
    ρ.IsIrreducible ↔
      Nontrivial V ∧ ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤ :=
  ⟨fun _ ↦ ⟨IsIrreducible.nontrivial ρ, fun _ ↦ IsIrreducible.eq_bot_or_eq_top⟩,
    fun ⟨_, h⟩ ↦ IsIrreducible.of_forall_eq_bot_or_eq_top h⟩

/-- **Schur's lemma**: an endomorphism of a finite-dimensional irreducible representation over an
algebraically closed field which commutes with every `ρ g` is a multiple of the identity.  This is
`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed` read for the
unbundled intertwining map `f`. -/
theorem IsIrreducible.exists_eq_smul_one_of_commute [ρ.IsIrreducible] [FiniteDimensional k V]
    [IsAlgClosed k] {f : Module.End k V} (hf : ∀ g, Commute f (ρ g)) : ∃ c : k, f = c • 1 := by
  obtain ⟨c, hc⟩ := algebraMap_intertwiningMap_bijective_of_isAlgClosed.2
    (f.intertwiningMap_of_isIntertwiningMap ρ ρ (isIntertwiningMap_iff_commute.2 hf).1)
  refine ⟨c, LinearMap.ext fun v ↦ ?_⟩
  simpa using (DFunLike.congr_fun hc v).symm

/-- **Schur's lemma, with the multiple**: over an algebraically closed field of characteristic
zero, an endomorphism `f` of a finite-dimensional irreducible representation which commutes with
every `ρ g` is `(Tr f / dim V) • 1`. -/
theorem IsIrreducible.eq_trace_div_finrank_smul_one_of_commute [ρ.IsIrreducible]
    [FiniteDimensional k V] [IsAlgClosed k] [CharZero k] {f : Module.End k V}
    (hf : ∀ g, Commute f (ρ g)) : f = (LinearMap.trace k V f / Module.finrank k V) • 1 := by
  obtain ⟨c, rfl⟩ := exists_eq_smul_one_of_commute hf
  have := IsIrreducible.nontrivial ρ
  have hd : (Module.finrank k V : k) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
  rw [map_smul, LinearMap.trace_one, smul_eq_mul, mul_div_cancel_right₀ _ hd]

/-- **An endomorphism invariant under conjugation is a scalar**: over an algebraically closed
field of characteristic zero, an endomorphism `f` of a finite-dimensional irreducible
representation with `ρ g ∘ f ∘ ρ g⁻¹ = f` for every `g` (`f` invariant under Mathlib's
`linHom ρ ρ`) is `(Tr f / dim V) • 1`.  This is how [WL] `sec:small-field-map` ("The flat parts")
finds the flat value of a group: invariant under the constant gauge transformations, it is
`c_W id` by Schur's lemma. -/
theorem IsIrreducible.eq_trace_div_finrank_smul_one_of_mem_invariants_linHom {G : Type*}
    [Group G] {ρ : Representation k G V} [ρ.IsIrreducible] [FiniteDimensional k V]
    [IsAlgClosed k] [CharZero k] {f : Module.End k V} (hf : f ∈ (linHom ρ ρ).invariants) :
    f = (LinearMap.trace k V f / Module.finrank k V) • 1 :=
  eq_trace_div_finrank_smul_one_of_commute <| isIntertwiningMap_iff_commute.1 <|
    (mem_linHom_invariants_iff_isIntertwining f).1 hf

/-! ### Equivalent representations -/

section Equiv

variable {W : Type*} [AddCommGroup W] [Module k W] {σ : Representation k G W}

/-- **Equivalent representations are irreducible together.** -/
theorem Equiv.isIrreducible_iff (φ : ρ.Equiv σ) : ρ.IsIrreducible ↔ σ.IsIrreducible :=
  (Subrepresentation.orderIsoMapComap φ).isSimpleOrder_iff

end Equiv

end Representation
