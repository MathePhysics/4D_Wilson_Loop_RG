module

public import CoreLean.Differences

@[expose] public section

/-!
# Configurations along an equality of sizes

Additions to upstream's lattice: lemmas in upstream's namespace `CoreLean.Config`
(`CoreLean/Lattice.lean`) which upstream does not state and which our bridges between lattices
of propositionally equal sizes use (for instance `CoreLean.WilsonLoop.GField.toConfig_cast` and
the identification of the block average with upstream's `CoreLean.MultiscaleAverages.Mcfg` in
`Core/MultiscaleBridge.lean`).  They are kept together, with no dependency on our folder, so
that they can be offered upstream (to `Lattice.lean`) as they are.  `Lattice/GFieldCast.lean`
is the counterpart for gauge fields.

## Main definitions

* `CoreLean.Site.cast`: a site of the lattice with `n` sites per side as a site of the lattice
  with `n' = n` sites per side.
* `CoreLean.Site.castEquiv`, `CoreLean.Site.bondCastEquiv`: the transport of the sites and of the
  positive bonds as equivalences.
* `CoreLean.Config.cast`: a configuration of the lattice with `n` sites per side as a
  configuration of the lattice with `n' = n` sites per side.
* `CoreLean.Form1.cast`, `CoreLean.Form1.castₗ`: the same for `1`-forms, and the complex linear
  equivalence it defines.

## Main statements

* `CoreLean.Site.cast_eq_natCast_val`: the transported site is the site read modulo `n'`;
  `CoreLean.Site.val_cast_apply`: its coordinates have the same representatives.
* `CoreLean.Site.cast_add`, `CoreLean.Site.cast_unit`: the transport of sites is additive and
  maps the unit vectors to the unit vectors.
* `CoreLean.Config.cast_apply_cast`: the transported configuration at the transported site is
  the configuration at the site.
* `CoreLean.Config.cast_rfl`, `CoreLean.Config.cast_cast`: the transport along `rfl` is the
  identity, and transports compose.
* `CoreLean.Config.cast_apply`: the value of a transported configuration at a site is its value
  at the transported site.
* `CoreLean.Site.sum_cast`, `CoreLean.Site.forall_cast`, `CoreLean.Site.image_cast`,
  `CoreLean.Site.range_cast`: sums, statements, images and the range over the sites along an
  equality of sizes.
* `CoreLean.Form1.cast_apply_cast`, `CoreLean.Form1.cast_cast`, `CoreLean.Form1.cast_adF1`: the
  transport of `1`-forms at the transported site, its composition, and its commutation with the
  conjugation by a gauge transformation; `CoreLean.Form1.sum_cast_apply`: sums over the bonds of
  the values of a transported `1`-form.
* `CoreLean.Config.cast_gauge`, `CoreLean.plaq_cast`, `CoreLean.actionTerm_cast`,
  `CoreLean.action_cast`: the transport commutes with the gauge transformations and preserves
  the plaquettes, the terms of the action and the action.

## Implementation notes

The file imports upstream's `CoreLean.Differences` (which imports `CoreLean.Lattice`) rather than
`CoreLean.Lattice` alone, for the `1`-forms `Form1` and their conjugation `AdF1` by a gauge
transformation, which `Form1.cast` and `Form1.cast_adF1` use.
-/

namespace CoreLean

variable {N : ℕ}

/-! ### Sites along an equality of sizes -/

namespace Site

variable {n n' : ℕ}

/-- A site of the lattice with `n` sites per side as a site of the lattice with `n' = n` sites
per side. -/
def cast (h : n = n') (x : Site n) : Site n' := h ▸ x

/-- The transport along `rfl` is the identity. -/
@[simp]
theorem cast_rfl (x : Site n) : x.cast rfl = x := rfl

/-- The transports along two equalities of sizes compose. -/
@[simp]
theorem cast_cast {n'' : ℕ} (h : n = n') (h' : n' = n'') (x : Site n) :
    (x.cast h).cast h' = x.cast (h.trans h') := by
  subst h h'
  rfl

/-- The transport of sites along an equality of sizes is injective. -/
theorem cast_injective (h : n = n') : Function.Injective (cast h) := by
  subst h
  exact fun _ _ ↦ id

/-- Two sites are equal if and only if their transports along an equality of sizes are. -/
@[simp]
theorem cast_inj (h : n = n') {x y : Site n} : x.cast h = y.cast h ↔ x = y :=
  (cast_injective h).eq_iff

/-- The transported site is the site whose coordinates are read modulo `n'`. -/
theorem cast_eq_natCast_val [NeZero n] (h : n = n') (x : Site n) :
    x.cast h = fun σ ↦ ((x σ).val : ZMod n') := by
  subst h
  funext σ
  simp only [cast_rfl, ZMod.natCast_zmod_val]

/-- A site given by natural coordinates is transported to the site with the same coordinates. -/
theorem cast_natCast (h : n = n') (t : Fin 4 → ℕ) :
    Site.cast h (fun σ ↦ (t σ : ZMod n)) = fun σ ↦ (t σ : ZMod n') := by
  subst h
  rfl

/-- The transport of sites does not change the representatives `val` of the coordinates. -/
@[simp]
theorem val_cast_apply (h : n = n') (x : Site n) (σ : Fin 4) : (x.cast h σ).val = (x σ).val := by
  subst h
  rfl

/-- The transport of sites is additive. -/
@[simp]
theorem cast_add (h : n = n') (x y : Site n) : (x + y).cast h = x.cast h + y.cast h := by
  subst h
  rfl

/-- The transport of sites maps the unit vector `e_μ` to the unit vector `e_μ`. -/
@[simp]
theorem cast_unit (h : n = n') (μ : Fin 4) : (unit n μ).cast h = unit n' μ := by
  subst h
  rfl

/-- The transport of the neighbour `x + e_μ` is the neighbour of the transport. -/
theorem cast_add_unit (h : n = n') (x : Site n) (μ : Fin 4) :
    (x + unit n μ).cast h = x.cast h + unit n' μ := by
  rw [cast_add, cast_unit]

/-- The transport of sites is subtractive. -/
@[simp]
theorem cast_sub (h : n = n') (x y : Site n) : (x - y).cast h = x.cast h - y.cast h := by
  subst h
  rfl

/-- Transporting a site there and back gives the site. -/
@[simp]
theorem cast_symm_cast (h : n = n') (x : Site n) : (x.cast h).cast h.symm = x := by
  subst h
  rfl

/-- Transporting a site back and there gives the site. -/
@[simp]
theorem cast_cast_symm (h : n = n') (x : Site n') : (x.cast h.symm).cast h = x := by
  subst h
  rfl

/-- A statement about all the sites of the lattice with `n'` sites per side is a statement about
the transports of the sites of the lattice with `n = n'` sites per side. -/
theorem forall_cast (h : n = n') {P : Site n' → Prop} : (∀ y, P y) ↔ ∀ x : Site n, P (x.cast h) :=
  ⟨fun hP _ ↦ hP _, fun hP y ↦ cast_cast_symm h y ▸ hP _⟩

/-- A sum over the sites of the lattice with `n'` sites per side is the sum over the transports of
the sites of the lattice with `n = n'` sites per side. -/
theorem sum_cast [NeZero n] [NeZero n'] {M : Type*} [AddCommMonoid M] (h : n = n')
    (f : Site n' → M) : ∑ y, f y = ∑ x : Site n, f (x.cast h) := by
  subst h
  rfl

/-- The image of a set of sites under the transport is the preimage under the transport back. -/
theorem image_cast (h : n = n') (A : Set (Site n)) :
    cast h '' A = cast h.symm ⁻¹' A := by
  ext y
  refine ⟨?_, fun hy ↦ ⟨_, hy, cast_cast_symm h y⟩⟩
  rintro ⟨x, hx, rfl⟩
  rwa [Set.mem_preimage, cast_symm_cast]

/-- A site lies in the transport of a set of sites if and only if the site transported back lies
in the set. -/
theorem mem_image_cast {h : n = n'} {A : Set (Site n)} {y : Site n'} :
    y ∈ cast h '' A ↔ y.cast h.symm ∈ A := by
  rw [image_cast, Set.mem_preimage]

/-- A transported site lies in the transport of a set of sites if and only if the site lies in
the set. -/
@[simp]
theorem cast_mem_image_cast {h : n = n'} {A : Set (Site n)} {x : Site n} :
    x.cast h ∈ cast h '' A ↔ x ∈ A :=
  (cast_injective h).mem_set_image

/-- The transport of sites is onto. -/
theorem cast_surjective (h : n = n') : Function.Surjective (cast h) :=
  fun y ↦ ⟨y.cast h.symm, cast_cast_symm h y⟩

/-- Every site is a transported site. -/
@[simp]
theorem range_cast (h : n = n') : Set.range (cast h) = Set.univ :=
  (cast_surjective h).range_eq

/-- The transport of all the sites is all the sites. -/
theorem image_cast_univ (h : n = n') : cast h '' (Set.univ : Set (Site n)) = Set.univ := by
  rw [Set.image_univ, range_cast]

/-- **The transport of sites along an equality of sizes, as an equivalence**, with inverse the
transport along the reversed equality.  It is preferred to `Equiv.cast (congrArg Site h)` because
it applies as `Site.cast`, the simp normal form of the transport of sites (`castEquiv_apply`). -/
def castEquiv (h : n = n') : Site n ≃ Site n' where
  toFun := cast h
  invFun := cast h.symm
  left_inv := cast_symm_cast h
  right_inv := cast_cast_symm h

@[simp]
theorem castEquiv_apply (h : n = n') (x : Site n) : castEquiv h x = x.cast h :=
  rfl

@[simp]
theorem castEquiv_symm (h : n = n') : (castEquiv h).symm = castEquiv h.symm :=
  rfl

@[simp]
theorem castEquiv_rfl : castEquiv (rfl : n = n) = Equiv.refl _ :=
  rfl

@[simp]
theorem castEquiv_trans {n'' : ℕ} (h : n = n') (h' : n' = n'') :
    (castEquiv h).trans (castEquiv h') = castEquiv (h.trans h') :=
  Equiv.ext (cast_cast h h')

/-- **The transport of the positive bonds `(μ, x)` along an equality of sizes**, as an
equivalence: the direction is kept and the site is transported (`castEquiv`). -/
def bondCastEquiv (h : n = n') : Fin 4 × Site n ≃ Fin 4 × Site n' :=
  (Equiv.refl _).prodCongr (castEquiv h)

@[simp]
theorem bondCastEquiv_apply (h : n = n') (b : Fin 4 × Site n) :
    bondCastEquiv h b = (b.1, b.2.cast h) :=
  rfl

@[simp]
theorem bondCastEquiv_symm (h : n = n') : (bondCastEquiv h).symm = bondCastEquiv h.symm :=
  rfl

@[simp]
theorem bondCastEquiv_rfl : bondCastEquiv (rfl : n = n) = Equiv.refl _ :=
  rfl

@[simp]
theorem bondCastEquiv_trans {n'' : ℕ} (h : n = n') (h' : n' = n'') :
    (bondCastEquiv h).trans (bondCastEquiv h') = bondCastEquiv (h.trans h') :=
  Equiv.ext fun b ↦ Prod.ext rfl (cast_cast h h' b.2)

end Site

/-! ### Configurations along an equality of sizes -/

namespace Config

variable {n n' : ℕ}

/-- A configuration of the lattice with `n` sites per side as a configuration of the lattice
with `n' = n` sites per side. -/
def cast (h : n = n') (U : Config N n) : Config N n' := h ▸ U

/-- The transport along `rfl` is the identity. -/
@[simp]
theorem cast_rfl (U : Config N n) : U.cast rfl = U := rfl

/-- The transports along two equalities of sizes compose. -/
@[simp]
theorem cast_cast {n'' : ℕ} (h : n = n') (h' : n' = n'') (U : Config N n) :
    (U.cast h).cast h' = U.cast (h.trans h') := by
  subst h h'
  rfl

/-- The value of a transported configuration at a site is its value at the transported site. -/
theorem cast_apply [NeZero n] (h : n = n') (U : Config N n) (μ : Fin 4) (x : Site n') :
    U.cast h μ x = U μ fun σ ↦ ((x σ).val : ZMod n) := by
  subst h
  simp only [cast_rfl, ZMod.natCast_zmod_val]

/-- The transported configuration at the transported site is the configuration at the site. -/
@[simp]
theorem cast_apply_cast (h : n = n') (U : Config N n) (μ : Fin 4) (x : Site n) :
    U.cast h μ (x.cast h) = U μ x := by
  subst h
  rfl

/-- The value of a transported configuration at a site is its value at the site transported back;
unlike `Config.cast_apply` it needs no `NeZero`. -/
theorem cast_apply_eq (h : n = n') (U : Config N n) (μ : Fin 4) (x : Site n') :
    U.cast h μ x = U μ (x.cast h.symm) := by
  subst h
  rfl

/-- The transport of the trivial configuration is trivial. -/
@[simp]
theorem cast_one (h : n = n') : (1 : Config N n).cast h = 1 := by
  subst h
  rfl

/-- The transport of a gauge transform is the gauge transform of the transport by the transported
gauge transformation. -/
theorem cast_gauge (h : n = n') (U : Config N n) (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (U.gauge u).cast h = (U.cast h).gauge fun y ↦ u (y.cast h.symm) := by
  subst h
  rfl

end Config

/-! ### `1`-forms along an equality of sizes -/

namespace Form1

variable {n n' : ℕ}

/-- **A `1`-form of the lattice with `n` sites per side as a `1`-form of the lattice with
`n' = n` sites per side.** -/
def cast (h : n = n') (A : Form1 N n) : Form1 N n' :=
  h ▸ A

/-- The transport along `rfl` is the identity. -/
@[simp]
theorem cast_rfl (A : Form1 N n) : Form1.cast rfl A = A :=
  rfl

/-- The transports along two equalities of sizes compose. -/
@[simp]
theorem cast_cast {n'' : ℕ} (h : n = n') (h' : n' = n'') (A : Form1 N n) :
    Form1.cast h' (Form1.cast h A) = Form1.cast (h.trans h') A := by
  subst h h'
  rfl

/-- The value of a transported `1`-form at a site is its value at the transported site. -/
theorem cast_apply [NeZero n] (h : n = n') (A : Form1 N n) (μ : Fin 4) (x : Site n') :
    Form1.cast h A μ x = A μ fun σ ↦ ((x σ).val : ZMod n) := by
  subst h
  simp only [cast_rfl, ZMod.natCast_zmod_val]

/-- The transported `1`-form at the transported site is the `1`-form at the site. -/
@[simp]
theorem cast_apply_cast (h : n = n') (A : Form1 N n) (μ : Fin 4) (x : Site n) :
    Form1.cast h A μ (x.cast h) = A μ x := by
  subst h
  rfl

/-- The value of a transported `1`-form at a site is its value at the site transported back;
unlike `Form1.cast_apply` it needs no `NeZero`. -/
theorem cast_apply_eq (h : n = n') (A : Form1 N n) (μ : Fin 4) (x : Site n') :
    Form1.cast h A μ x = A μ (x.cast h.symm) := by
  subst h
  rfl

/-- A sum over the bonds of a function of the values of a transported `1`-form is the sum over the
bonds of the function of the values of the `1`-form. -/
theorem sum_cast_apply [NeZero n] [NeZero n'] {M : Type*} [AddCommMonoid M] (h : n = n')
    (A : Form1 N n) (f : Matrix (Fin N) (Fin N) ℂ → M) :
    ∑ b : Fin 4 × Site n', f (Form1.cast h A b.1 b.2) = ∑ b : Fin 4 × Site n, f (A b.1 b.2) := by
  subst h
  rfl

/-- The transport of `1`-forms along an equality of sizes, as a complex linear equivalence. -/
def castₗ (h : n = n') : Form1 N n ≃ₗ[ℂ] Form1 N n' where
  toFun := Form1.cast h
  invFun := Form1.cast h.symm
  map_add' A B := by subst h; rfl
  map_smul' c A := by subst h; rfl
  left_inv A := by subst h; rfl
  right_inv A := by subst h; rfl

@[simp]
theorem castₗ_apply (h : n = n') (A : Form1 N n) : castₗ h A = Form1.cast h A :=
  rfl

/-- The transport of a conjugated `1`-form is the conjugation of the transport by the transported
gauge transformation. -/
theorem cast_adF1 (h : n = n') (u : Site n → (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N n) :
    Form1.cast h (AdF1 u A) = AdF1 (fun x ↦ u (x.cast h.symm)) (Form1.cast h A) := by
  subst h
  rfl

end Form1

/-! ### Plaquettes along an equality of sizes -/

section Plaquettes

variable {n n' : ℕ}

/-- The holonomy of the plaquette `p_{μν}(x)` of a transported configuration at the transported
site is the holonomy of the plaquette of the configuration. -/
@[simp]
theorem plaq_cast (h : n = n') (U : Config N n) (μ ν : Fin 4) (x : Site n) :
    plaq (U.cast h) μ ν (x.cast h) = plaq U μ ν x := by
  subst h
  rfl

/-- The term of the action of a plaquette of a transported configuration at the transported site
is the term of the plaquette of the configuration. -/
@[simp]
theorem actionTerm_cast (h : n = n') (U : Config N n) (μ ν : Fin 4) (x : Site n) :
    actionTerm (U.cast h) μ ν (x.cast h) = actionTerm U μ ν x := by
  subst h
  rfl

/-- The action of a transported configuration is the action of the configuration. -/
@[simp]
theorem action_cast [NeZero n] [NeZero n'] (h : n = n') (U : Config N n) :
    action (U.cast h) = action U := by
  simp only [action, Site.sum_cast h, actionTerm_cast]

end Plaquettes

end CoreLean
