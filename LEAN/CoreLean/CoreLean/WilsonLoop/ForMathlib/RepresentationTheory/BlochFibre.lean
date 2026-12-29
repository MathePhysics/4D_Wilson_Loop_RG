module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Group.Action.ProdSnd
public import CoreLean.WilsonLoop.ForMathlib.GroupTheory.GroupAction.Quotient
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Bloch
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.TwistedIntertwining

/-!
# The Bloch fibres of an operator which commutes with the translations

Let a group `H` act freely on a set `X` with a fundamental domain `D`, through an equivariant
identification `H × D ≃ X`, `(h, d) ↦ h +ᵥ d` (`AddAction.FundamentalChart`): the sites of a fine
lattice, on which the translations of a coarse lattice act, `D` being one cell.  For a character
`χ` of `H`, the isotypic component of `χ` for the translations of the functions `X → V`
(`Representation.translation`) consists of the **Bloch waves** `f(h +ᵥ d) = χ(h) v(d)`, one for
each function `v : D → V` on the cell (`Representation.blochWave`,
`Representation.blochWaveEquiv`).  An operator `T` which commutes with the translations maps the
Bloch waves of `χ` to Bloch waves of `χ`: its **Bloch fibre** at `χ` is the operator on the
functions on the cells with `T (blochWave χ v) = blochWave χ (T̂(χ) v)`
(`Representation.blochFibre`, `Representation.IsIntertwiningMap.apply_blochWave`), the
restriction of `T` to the isotypic components read through the Bloch waves
(`Representation.IsIntertwiningMap.blochFibre_eq`).  The fibres compose
(`Representation.IsIntertwiningMap.blochFibre_comp`).  The same holds for an operator which shifts
the quasi-momenta by a character `ψ` (`Representation.IsTwistedIntertwiningMap`, the first order
term of a covariant family along a plane wave of momentum `ψ`): its fibre at `χ` is read from the
fibre `χ` of the source to the fibre `ψ + χ` of the target
(`Representation.IsTwistedIntertwiningMap.apply_blochWave`,
`Representation.IsTwistedIntertwiningMap.blochFibre_comp`).  For any operator `T`, the trace of
`T` on the isotypic component of `χ` is the trace of the fibre of `Q_χ T`
(`Representation.trace_isotypicProj_comp_eq_trace_blochFibre`), and of the fibre of `T` itself
when `T` commutes with the translations
(`Representation.IsIntertwiningMap.trace_isotypicProj_comp`).

This is Supplement `S-sec:symbols`, "Symbols": "At `U = 1` every operator commutes with the
translations of the coarse lattice, and its Bloch fibre at quasi-momentum `q` is its *symbol*",
and "the fibre of each operator at `U = 1` is its infinite-volume symbol, because inverses,
projections, and Schur complements are taken fibrewise".

## Main definitions

* `AddAction.FundamentalChart H D X`: an equivariant identification `H × D ≃ X`;
  `AddAction.FundamentalChart.ofFree`: the chart of a free action, by a choice of a point in each
  orbit (`AddAction.selfEquivOrbitsQuotientProd`);
  `AddAction.FundamentalChart.self`: the chart of `H` acting on itself, with a one-point cell;
  `AddAction.FundamentalChart.ofAddMonoidHom`: the chart of the translations through a
  homomorphism `φ`, from a transversal of its range;
  `AddAction.FundamentalChart.prodSnd`: the chart of `ι × X` (the bonds) from that of `X`.
* `Representation.blochWave c χ v`: the Bloch wave `h +ᵥ d ↦ χ(h) v(d)`.
* `Representation.blochRestrict k c f`: the restriction `d ↦ f(0 +ᵥ d)` to the cell.
* `Representation.blochWaveEquiv c χ`: the functions on the cell `≃` the isotypic component.
* `Representation.blochFibre c c' χ T`: the Bloch fibre of `T` at `χ`.

## Main statements

* `Representation.mem_isotypic_translation_iff_exists_blochWave`: the Bloch waves of `χ` are the
  isotypic component of `χ`; for `X = H` they are the plane waves
  (`Representation.mem_isotypic_translation_iff`).
* `Representation.IsIntertwiningMap.apply_blochWave`:
  `T (blochWave χ v) = blochWave χ (T̂(χ) v)`; for an operator shifting the quasi-momenta by `ψ`
  (`Representation.IsTwistedIntertwiningMap`), `T (blochWave χ v) = blochWave (ψ + χ) (T̂(χ) v)`
  (`Representation.IsTwistedIntertwiningMap.apply_blochWave`).
* `Representation.IsTwistedIntertwiningMap.injective_blochFibre`,
  `Representation.IsIntertwiningMap.injective_blochFibre`: the fibres of an injective operator are
  injective.
* `Representation.IsIntertwiningMap.blochFibre_comp`, `Representation.blochFibre_id`: the fibre
  of a composite is the composite of the fibres; `(T' T)^(χ) = T'^(ψ + χ) T̂(χ)` for a twisted
  first factor (`Representation.IsTwistedIntertwiningMap.blochFibre_comp`).  The fibre is linear
  in the operator (`Representation.blochFibre_add`, `Representation.blochFibre_smul`).
* `Representation.blochFibre_eq_zero_of_forall_invariant`: an operator with invariant values has
  the fibre `0` at `χ ≠ 1`.
* `Representation.trace_isotypicProj_comp_eq_trace_blochFibre`: `tr(Q_χ T) = tr (Q_χ T)^(χ)`;
  `Representation.IsIntertwiningMap.trace_isotypicProj_comp`: `tr(Q_χ T) = tr T̂(χ)`.

## Implementation notes

A Mathlib candidate, with the isotypic components of `Isotypic.lean`, for a new file in
`Mathlib/RepresentationTheory/`.
-/

@[expose] public section

open Module

/-- **A fundamental chart of an action**: an identification `H × D ≃ X` under which `H` acts on
the first factor, `g +ᵥ (h, d) = (g + h, d)`.  For the translations of a coarse lattice `H` acting
on a fine lattice `X`, `D` is a cell. -/
structure AddAction.FundamentalChart (H D X : Type*) [AddGroup H] [AddAction H X] where
  /-- The identification `H × D ≃ X`. -/
  equiv : H × D ≃ X
  /-- `H` acts on the first factor. -/
  vadd_equiv (g h : H) (d : D) : g +ᵥ equiv (h, d) = equiv (g + h, d)

namespace AddAction.FundamentalChart

variable {H D X : Type*} [AddGroup H] [AddAction H X] (c : FundamentalChart H D X)

theorem equiv_eq_vadd (h : H) (d : D) : c.equiv (h, d) = h +ᵥ c.equiv (0, d) := by
  rw [c.vadd_equiv, add_zero]

include c in
/-- **The cell of a fundamental chart of a finite set is finite**: it embeds in the set. -/
theorem finite [Finite X] : Finite D :=
  Finite.of_injective (fun d ↦ c.equiv (0, d)) fun _ _ h ↦ by
    simpa using congrArg Prod.snd (c.equiv.injective h)

/-- **The fundamental chart of a free action** (`∀ x, stabilizer H x = ⊥`):
`(h, ω) ↦ h +ᵥ ω.out` identifies `H × (X / H)` with `X`, the cell being a choice of one point in
each orbit (`AddAction.selfEquivOrbitsQuotientProd`). -/
noncomputable def ofFree (hX : ∀ x : X, stabilizer H x = ⊥) :
    FundamentalChart H (orbitRel.Quotient H X) X where
  equiv := (Equiv.prodComm _ _).trans (selfEquivOrbitsQuotientProd hX).symm
  vadd_equiv g h ω := by simp [add_vadd]

@[simp]
theorem ofFree_equiv_apply (hX : ∀ x : X, stabilizer H x = ⊥) (h : H)
    (ω : orbitRel.Quotient H X) : (ofFree hX).equiv (h, ω) = h +ᵥ ω.out := by
  simp [ofFree]

variable (H) in
/-- **The chart of a group acting on itself**, with a one-point cell. -/
def self : FundamentalChart H Unit H where
  equiv := Equiv.prodPUnit H
  vadd_equiv _ _ _ := rfl

@[simp]
theorem self_equiv_apply (h : H) (u : Unit) : (self H).equiv (h, u) = h :=
  rfl

section prodSnd

attribute [local instance] AddAction.prodSnd

/-- **The chart of the bonds**: a chart of `X` gives one of `ι × X`, on which `H` acts on the
second factor (`AddAction.prodSnd`), with the cell `ι × D`. -/
def prodSnd (ι : Type*) : FundamentalChart H (ι × D) (ι × X) where
  equiv :=
    { toFun := fun p ↦ (p.2.1, c.equiv (p.1, p.2.2))
      invFun := fun b ↦ ((c.equiv.symm b.2).1, (b.1, (c.equiv.symm b.2).2))
      left_inv := fun p ↦ by simp
      right_inv := fun b ↦ by simp }
  vadd_equiv g h p := by
    simp only [Equiv.coe_fn_mk, AddAction.prodSnd_vadd, c.vadd_equiv]

@[simp]
theorem prodSnd_equiv_apply (ι : Type*) (h : H) (p : ι × D) :
    (c.prodSnd ι).equiv (h, p) = (p.1, c.equiv (h, p.2)) :=
  rfl

end prodSnd

section ofAddMonoidHom

variable {M : Type*} [AddMonoid M]

/-- **The chart of the translations through a homomorphism, from a transversal**: if
`(h, d) ↦ φ h + ι d` is bijective, it is a fundamental chart of the action of `H` on `M` by the
translations `x ↦ φ h + x` (`AddAction.compHom`); `ι` embeds the cell. -/
noncomputable def ofAddMonoidHom (φ : H →+ M) (ι : D → M)
    (hι : Function.Bijective fun p : H × D ↦ φ p.1 + ι p.2) :
    @FundamentalChart H D M _ (AddAction.compHom M φ) :=
  letI := AddAction.compHom M φ
  { equiv := Equiv.ofBijective _ hι
    vadd_equiv := fun g h d ↦ by
      change φ g + (φ h + ι d) = φ (g + h) + ι d
      rw [map_add, add_assoc] }

@[simp]
theorem ofAddMonoidHom_equiv_apply (φ : H →+ M) (ι : D → M)
    (hι : Function.Bijective fun p : H × D ↦ φ p.1 + ι p.2) (h : H) (d : D) :
    letI := AddAction.compHom M φ
    (ofAddMonoidHom φ ι hι).equiv (h, d) = φ h + ι d :=
  rfl

end ofAddMonoidHom

end AddAction.FundamentalChart

namespace Representation

open AddAction

section Waves

variable {k H D X V : Type*} [CommRing k] [AddCommGroup H] [AddAction H X] [AddCommGroup V]
  [Module k V] (c : FundamentalChart H D X) (χ : AddChar H k)

/-- **The Bloch wave** `h +ᵥ d ↦ χ(h) v(d)` of a function `v` on the cell `D`
(`blochWave_apply_equiv`): the element of the isotypic component of `χ`
(`blochWave_mem_isotypic`) with the values `v` on the cell. -/
def blochWave : (D → V) →ₗ[k] (X → V) where
  toFun v x := χ (c.equiv.symm x).1 • v (c.equiv.symm x).2
  map_add' _ _ := funext fun _ ↦ smul_add _ _ _
  map_smul' a _ := funext fun _ ↦ smul_comm _ a _

@[simp]
theorem blochWave_apply_equiv (v : D → V) (h : H) (d : D) :
    blochWave c χ v (c.equiv (h, d)) = χ h • v d := by
  simp [blochWave]

/-- **A Bloch wave of `χ` lies in the isotypic component of `χ`.** -/
theorem blochWave_mem_isotypic (v : D → V) :
    blochWave c χ v ∈ (translation k V H X).isotypic χ := fun g ↦ funext fun x ↦ by
  obtain ⟨⟨h, d⟩, rfl⟩ := c.equiv.surjective x
  simp [c.vadd_equiv, AddChar.map_add_eq_mul, mul_smul]

variable (k) in
/-- **The restriction to the cell** `d ↦ f(0 +ᵥ d)`. -/
def blochRestrict : (X → V) →ₗ[k] (D → V) :=
  LinearMap.funLeft k V fun d ↦ c.equiv (0, d)

@[simp]
theorem blochRestrict_apply (f : X → V) (d : D) : blochRestrict k c f d = f (c.equiv (0, d)) :=
  rfl

@[simp]
theorem blochRestrict_blochWave (v : D → V) : blochRestrict k c (blochWave c χ v) = v :=
  funext fun d ↦ by simp

/-- **An element of the isotypic component of `χ` is the Bloch wave of its values on the cell.** -/
theorem blochWave_blochRestrict {f : X → V} (hf : f ∈ (translation k V H X).isotypic χ) :
    blochWave c χ (blochRestrict k c f) = f := funext fun x ↦ by
  obtain ⟨⟨h, d⟩, rfl⟩ := c.equiv.surjective x
  have := congr_fun (hf h) (c.equiv (0, d))
  rw [translation_apply, toAdd_ofAdd, c.vadd_equiv, add_zero] at this
  rw [blochWave_apply_equiv, blochRestrict_apply, this, Pi.smul_apply]

/-- **The isotypic component of `χ` consists of the Bloch waves of `χ`**; for `X = H` they are the
plane waves `x ↦ χ(x) v` (`mem_isotypic_translation_iff`). -/
theorem mem_isotypic_translation_iff_exists_blochWave {f : X → V} :
    f ∈ (translation k V H X).isotypic χ ↔ ∃ v, blochWave c χ v = f :=
  ⟨fun hf ↦ ⟨_, blochWave_blochRestrict c χ hf⟩, by
    rintro ⟨v, rfl⟩
    exact blochWave_mem_isotypic c χ v⟩

/-- **The Fourier modes are the plane waves.**  The isotypic component of a character `ψ` of `H`
for the translations of the functions `H → V` consists of the plane waves `x ↦ ψ(x) v`: the Bloch
waves for the chart `FundamentalChart.self`. -/
theorem mem_isotypic_translation_iff {ψ : AddChar H k} {f : H → V} :
    f ∈ (translation k V H H).isotypic ψ ↔ ∀ x, f x = ψ x • f 0 := by
  refine (mem_isotypic_translation_iff_exists_blochWave (FundamentalChart.self H) ψ).trans
    ⟨?_, fun hf ↦ ⟨fun _ ↦ f 0, funext fun x ↦ (hf x).symm⟩⟩
  rintro ⟨v, rfl⟩ x
  have e (y : H) : blochWave (FundamentalChart.self H) ψ v y = ψ y • v () :=
    blochWave_apply_equiv _ ψ v y _
  rw [e, e, AddChar.map_zero_eq_one, one_smul]

/-- **The Bloch waves of `χ` are its isotypic component**: `v ↦ blochWave χ v` is an equivalence
of the functions on the cell with the isotypic component of `χ`, with inverse the restriction to
the cell. -/
def blochWaveEquiv : (D → V) ≃ₗ[k] (translation k V H X).isotypic χ where
  toFun v := ⟨blochWave c χ v, blochWave_mem_isotypic c χ v⟩
  invFun f := blochRestrict k c f
  map_add' v w := Subtype.ext (map_add _ v w)
  map_smul' a v := Subtype.ext (map_smul _ a v)
  left_inv v := blochRestrict_blochWave c χ v
  right_inv f := Subtype.ext (blochWave_blochRestrict c χ f.2)

@[simp]
theorem coe_blochWaveEquiv_apply (v : D → V) : (blochWaveEquiv c χ v : X → V) = blochWave c χ v :=
  rfl

end Waves

section Fibre

variable {k H D D' D'' X Y Z V W U : Type*} [CommRing k] [AddCommGroup H] [AddAction H X]
  [AddAction H Y] [AddAction H Z] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup U] [Module k U] (c : FundamentalChart H D X) (c' : FundamentalChart H D' Y)
  (c'' : FundamentalChart H D'' Z) (χ : AddChar H k)

/-- **The Bloch fibre of an operator at `χ`**: `v ↦ T (blochWave χ v)` read on the cell.  For an
operator which commutes with the translations it is the operator on the functions on the cells by
which `T` acts on the Bloch waves of `χ` (`IsIntertwiningMap.apply_blochWave`): its symbol at the
quasi-momentum `χ` (Supplement `S-sec:symbols`, "Symbols"). -/
def blochFibre (T : (X → V) →ₗ[k] (Y → W)) : (D → V) →ₗ[k] (D' → W) :=
  blochRestrict k c' ∘ₗ T ∘ₗ blochWave c χ

theorem blochFibre_apply (T : (X → V) →ₗ[k] (Y → W)) (v : D → V) :
    blochFibre c c' χ T v = blochRestrict k c' (T (blochWave c χ v)) :=
  rfl

@[simp]
theorem blochFibre_id : blochFibre c c χ (LinearMap.id : (X → V) →ₗ[k] (X → V)) = LinearMap.id :=
  LinearMap.ext fun v ↦ blochRestrict_blochWave c χ v

@[simp]
theorem blochFibre_zero : blochFibre c c' χ (0 : (X → V) →ₗ[k] (Y → W)) = 0 :=
  rfl

@[simp]
theorem blochFibre_add (T T' : (X → V) →ₗ[k] (Y → W)) :
    blochFibre c c' χ (T + T') = blochFibre c c' χ T + blochFibre c c' χ T' := by
  simp only [blochFibre, LinearMap.add_comp, LinearMap.comp_add]

@[simp]
theorem blochFibre_neg (T : (X → V) →ₗ[k] (Y → W)) :
    blochFibre c c' χ (-T) = -blochFibre c c' χ T := by
  simp only [blochFibre, LinearMap.neg_comp, LinearMap.comp_neg]

@[simp]
theorem blochFibre_sub (T T' : (X → V) →ₗ[k] (Y → W)) :
    blochFibre c c' χ (T - T') = blochFibre c c' χ T - blochFibre c c' χ T' := by
  simp only [blochFibre, LinearMap.sub_comp, LinearMap.comp_sub]

@[simp]
theorem blochFibre_smul (a : k) (T : (X → V) →ₗ[k] (Y → W)) :
    blochFibre c c' χ (a • T) = a • blochFibre c c' χ T := by
  simp only [blochFibre, LinearMap.smul_comp, LinearMap.comp_smul]

variable {c c' c'' χ}

/-- **A twisted operator moves the Bloch waves through its fibre**: for an operator which shifts
the quasi-momenta by `ψ` (`IsTwistedIntertwiningMap`),
`T (blochWave χ v) = blochWave (ψ + χ) (T̂(χ) v)`, the fibre `T̂(χ)` being read from the fibre `χ`
of the source to the fibre `ψ + χ` of the target. -/
theorem IsTwistedIntertwiningMap.apply_blochWave {ψ : AddChar H k} {T : (X → V) →ₗ[k] (Y → W)}
    (hT : (translation k V H X).IsTwistedIntertwiningMap (translation k W H Y) ψ T) (v : D → V) :
    T (blochWave c χ v) = blochWave c' (ψ + χ) (blochFibre c c' χ T v) :=
  (blochWave_blochRestrict c' _ (hT.mapsTo_isotypic χ (blochWave_mem_isotypic c χ v))).symm

/-- **An operator which commutes with the translations acts on the Bloch waves through its
fibre**: `T (blochWave χ v) = blochWave χ (T̂(χ) v)`. -/
theorem IsIntertwiningMap.apply_blochWave {T : (X → V) →ₗ[k] (Y → W)}
    (hT : (translation k V H X).IsIntertwiningMap (translation k W H Y) T) (v : D → V) :
    T (blochWave c χ v) = blochWave c' χ (blochFibre c c' χ T v) := by
  simpa using hT.isTwistedIntertwiningMap.apply_blochWave (c := c) (c' := c') (χ := χ) v

/-- **The fibres of an injective twisted operator are injective**: `T` maps the Bloch wave of `v`
to that of its fibre at `v` (`IsTwistedIntertwiningMap.apply_blochWave`), and the Bloch waves are
determined by their values on the cell (`blochRestrict_blochWave`). -/
theorem IsTwistedIntertwiningMap.injective_blochFibre {ψ : AddChar H k}
    {T : (X → V) →ₗ[k] (Y → W)}
    (hT : (translation k V H X).IsTwistedIntertwiningMap (translation k W H Y) ψ T)
    (hinj : Function.Injective T) : Function.Injective (blochFibre c c' χ T) := by
  intro v w h
  have e := congrArg (blochWave c' (ψ + χ)) h
  rw [← hT.apply_blochWave, ← hT.apply_blochWave] at e
  simpa only [blochRestrict_blochWave] using congrArg (blochRestrict k c) (hinj e)

/-- **The fibres of an injective operator which commutes with the translations are injective**
(`IsTwistedIntertwiningMap.injective_blochFibre`). -/
theorem IsIntertwiningMap.injective_blochFibre {T : (X → V) →ₗ[k] (Y → W)}
    (hT : (translation k V H X).IsIntertwiningMap (translation k W H Y) T)
    (hinj : Function.Injective T) : Function.Injective (blochFibre c c' χ T) :=
  hT.isTwistedIntertwiningMap.injective_blochFibre hinj

/-- **The fibre of a composite is the composite of the fibres**, the first factor shifting the
quasi-momenta by `ψ`: `(T' T)^(χ) = T'^(ψ + χ) T̂(χ)`. -/
theorem IsTwistedIntertwiningMap.blochFibre_comp {ψ : AddChar H k} {T : (X → V) →ₗ[k] (Y → W)}
    (hT : (translation k V H X).IsTwistedIntertwiningMap (translation k W H Y) ψ T)
    (T' : (Y → W) →ₗ[k] (Z → U)) :
    blochFibre c c'' χ (T' ∘ₗ T) = blochFibre c' c'' (ψ + χ) T' ∘ₗ blochFibre c c' χ T :=
  LinearMap.ext fun v ↦ by
    rw [blochFibre_apply, LinearMap.comp_apply, hT.apply_blochWave (c' := c')]
    rfl

/-- **The fibre of a composite is the composite of the fibres**, the first factor commuting with
the translations. -/
theorem IsIntertwiningMap.blochFibre_comp {T : (X → V) →ₗ[k] (Y → W)}
    (hT : (translation k V H X).IsIntertwiningMap (translation k W H Y) T)
    (T' : (Y → W) →ₗ[k] (Z → U)) :
    blochFibre c c'' χ (T' ∘ₗ T) = blochFibre c' c'' χ T' ∘ₗ blochFibre c c' χ T := by
  simpa using hT.isTwistedIntertwiningMap.blochFibre_comp (c := c) (c' := c') (c'' := c'')
    (χ := χ) T'

/-- **The fibre of an operator commuting with the translations is its restriction to the
isotypic components**, read on the cells through the Bloch waves (`blochWaveEquiv`). -/
theorem IsIntertwiningMap.blochFibre_eq {T : (X → V) →ₗ[k] (Y → W)}
    (hT : (translation k V H X).IsIntertwiningMap (translation k W H Y) T) :
    blochFibre c c' χ T = (blochWaveEquiv c' χ).symm.toLinearMap ∘ₗ
      T.restrict (mapsTo_isotypic hT χ) ∘ₗ (blochWaveEquiv c χ).toLinearMap :=
  rfl

end Fibre

section Invariant

variable {k H D D' X Y V W : Type*} [Field k] [AddCommGroup H] [AddAction H X] [AddAction H Y]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W] {c : FundamentalChart H D X}
  {c' : FundamentalChart H D' Y}

/-- **An operator with values in the invariant functions vanishes on the fibres of the characters
`χ ≠ 1`.** -/
theorem blochFibre_eq_zero_of_forall_invariant {T : (X → V) →ₗ[k] (Y → W)}
    (hT : (translation k V H X).IsIntertwiningMap (translation k W H Y) T)
    (h : ∀ g f, translation k W H Y g (T f) = T f) {χ : AddChar H k} (hχ : χ ≠ 1) :
    blochFibre c c' χ T = 0 := by
  obtain ⟨g, hg⟩ : ∃ g, χ g ≠ 1 := by
    by_contra! h'
    exact hχ (DFunLike.ext _ _ fun g ↦ (h' g).trans (_root_.one_apply g).symm)
  refine LinearMap.ext fun v ↦ ?_
  have h₁ := h (Multiplicative.ofAdd g) (blochWave c χ v)
  rw [← hT.isIntertwining, blochWave_mem_isotypic c χ v g, map_smul, ← sub_eq_zero] at h₁
  nth_rewrite 2 [← one_smul k (T _)] at h₁
  rw [← sub_smul, smul_eq_zero] at h₁
  rw [blochFibre_apply, h₁.resolve_left (sub_ne_zero.2 hg), map_zero, LinearMap.zero_apply]

end Invariant

section Trace

variable {k H D D' X Y V W : Type*} [Field k] [AddCommGroup H] [Fintype H] [AddAction H X]
  [AddAction H Y] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (c : FundamentalChart H D X) {c' : FundamentalChart H D' Y} (χ : AddChar H k)

/-- **The isotypic projection of the target fibre does not change the fibre of a twisted
operator**: `(Q_{ψ+χ} T)^(χ) = T̂(χ)` for an operator shifting the quasi-momenta by `ψ`. -/
theorem IsTwistedIntertwiningMap.blochFibre_isotypicProj_comp [NeZero (Fintype.card H : k)]
    {ψ : AddChar H k} {T : (X → V) →ₗ[k] (Y → W)}
    (hT : (translation k V H X).IsTwistedIntertwiningMap (translation k W H Y) ψ T) :
    blochFibre c c' χ ((translation k W H Y).isotypicProj (ψ + χ) ∘ₗ T) = blochFibre c c' χ T :=
  LinearMap.ext fun v ↦ by
    rw [blochFibre_apply, LinearMap.comp_apply,
      isotypicProj_apply_of_mem (hT.mapsTo_isotypic χ (blochWave_mem_isotypic c χ v))]
    rfl

/-- **The isotypic projection does not change the fibre of an operator commuting with the
translations**: `(Q_χ T)^(χ) = T̂(χ)`. -/
theorem IsIntertwiningMap.blochFibre_isotypicProj_comp [NeZero (Fintype.card H : k)]
    {T : (X → V) →ₗ[k] (Y → W)}
    (hT : (translation k V H X).IsIntertwiningMap (translation k W H Y) T) :
    blochFibre c c' χ ((translation k W H Y).isotypicProj χ ∘ₗ T) = blochFibre c c' χ T := by
  simpa using hT.isTwistedIntertwiningMap.blochFibre_isotypicProj_comp (c := c) (c' := c')
    (χ := χ)

/-- **The trace of an operator on the isotypic component of `χ` is the trace of a fibre**:
`tr(Q_χ T) = tr (Q_χ T)^(χ)` for every operator `T` on the functions on a finite set with a
fundamental chart: `Q_χ T` factors through the Bloch waves of `χ`. -/
theorem trace_isotypicProj_comp_eq_trace_blochFibre [Finite X] [FiniteDimensional k V]
    (T : (X → V) →ₗ[k] (X → V)) :
    LinearMap.trace k (X → V) ((translation k V H X).isotypicProj χ ∘ₗ T) =
      LinearMap.trace k (D → V)
        (blochFibre c c χ ((translation k V H X).isotypicProj χ ∘ₗ T)) := by
  have := c.finite
  have h : (translation k V H X).isotypicProj χ ∘ₗ T =
      blochWave c χ ∘ₗ (blochRestrict k c ∘ₗ (translation k V H X).isotypicProj χ ∘ₗ T) :=
    LinearMap.ext fun f ↦ (blochWave_blochRestrict c χ (isotypicProj_mem_isotypic _ χ _)).symm
  conv_lhs => rw [h, LinearMap.trace_comp_comm']
  rfl

/-- **The trace of an operator commuting with the translations on the isotypic component of `χ`
is the trace of its fibre**: `tr(Q_χ T) = tr T̂(χ)`. -/
theorem IsIntertwiningMap.trace_isotypicProj_comp [NeZero (Fintype.card H : k)] [Finite X]
    [FiniteDimensional k V]
    {T : (X → V) →ₗ[k] (X → V)}
    (hT : (translation k V H X).IsIntertwiningMap (translation k V H X) T) :
    LinearMap.trace k (X → V) ((translation k V H X).isotypicProj χ ∘ₗ T) =
      LinearMap.trace k (D → V) (blochFibre c c χ T) := by
  rw [trace_isotypicProj_comp_eq_trace_blochFibre c, hT.blochFibre_isotypicProj_comp]

end Trace

end Representation
