module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup
public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Star
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# Regular functions on the general linear group and the Zariski closure of a subgroup

The *regular functions* on `GL_n(R)` (`GL n R`, the units of `Matrix n n R`) are the polynomials
in the entries of `g` and of `g⁻¹`: the coordinate ring `R[GL_n] = R[x_ij, det⁻¹]`, here as a
subalgebra of the continuous functions on `GL_n(R)` for a topological commutative ring `R`.  The
*Zariski closure* of a subgroup `H` of `GL_n(R)` is the set of the common zeros of the regular
functions that vanish on `H`.  It is a subgroup, closed if `R` is T₁.

For a compact group `H` of unitary matrices, the Zariski closure of `H` in `GL_n(ℂ)` is its
complexification `H_ℂ`: a closed subgroup of `GL_n(ℂ)` whose unitary elements are those of `H`
(`ForMathlib/LinearAlgebra/Matrix/GeneralLinearGroup/ZariskiClosureUnitary.lean`) and whose Lie
algebra is `𝔨 + i𝔨` (`ForMathlib/Analysis/Matrix/ComplexificationLieAlgebra.lean`).  The
decomposition `H_ℂ = H exp(i𝔨)` is not proved in these files.

## Main definitions

* `Matrix.GeneralLinearGroup.entry i j`, `Matrix.GeneralLinearGroup.invEntry i j`: the functions
  `g ↦ g i j` and `g ↦ g⁻¹ i j` on `GL_n(R)`, as continuous maps.
* `Matrix.GeneralLinearGroup.regularFunctions n R`: the subalgebra of `C(GL_n(R), R)` that they
  generate.
* `Matrix.GeneralLinearGroup.zariskiClosure H`: the Zariski closure of a subgroup `H` of
  `GL_n(R)`, a subgroup; `Matrix.GeneralLinearGroup.closedZariskiClosure H`: the same as a
  `ClosedSubgroup`, for a T₁ ring.

## Main statements

* `Matrix.GeneralLinearGroup.comp_mem_regularFunctions`: a continuous self-map of `GL_n(R)` that
  pulls the coordinates `entry i j`, `invEntry i j` back to regular functions pulls every regular
  function back to a regular function.
* `comp_mul_left_mem_regularFunctions`, `comp_mul_right_mem_regularFunctions`,
  `comp_inv_mem_regularFunctions`, `star_comp_star_mem_regularFunctions`: the regular functions
  are invariant under the translations, the inversion, and `f ↦ star ∘ f ∘ star`.
* `Matrix.GeneralLinearGroup.exists_sum_mul_eq_apply_mul` (the comultiplication): for a regular
  function `f`, `f (g * h) = ∑ i, a i g * b i h` with regular functions `a i`, `b i`.
* `Matrix.GeneralLinearGroup.le_zariskiClosure`, `isClosed_zariskiClosure`,
  `zariskiClosure_mono`, `zariskiClosure_zariskiClosure`, `star_mem_zariskiClosure`.

## Implementation notes

The regular functions are functions, not polynomials: this is all that the Zariski closure
needs, and the invariance properties are one induction on the generators
(`Algebra.adjoin_induction`).  Mathlib has no algebraic groups; a Mathlib candidate for the
part of the theory that the closed linear groups need.
-/

open Matrix

namespace Matrix.GeneralLinearGroup

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R]

/-! ### Regular functions -/

/-- The coordinate function `g ↦ g i j` on `GL_n(R)`. -/
def entry (i j : n) : C(GL n R, R) :=
  ⟨fun g ↦ (g : Matrix n n R) i j, Units.continuous_val.matrix_elem i j⟩

/-- The coordinate function `g ↦ g⁻¹ i j` on `GL_n(R)`. -/
def invEntry (i j : n) : C(GL n R, R) :=
  ⟨fun g ↦ ((g⁻¹ : GL n R) : Matrix n n R) i j,
    Units.continuous_coe_inv.matrix_elem i j⟩

omit [IsTopologicalRing R] in
@[simp]
theorem entry_apply (i j : n) (g : GL n R) : entry i j g = (g : Matrix n n R) i j :=
  rfl

omit [IsTopologicalRing R] in
@[simp]
theorem invEntry_apply (i j : n) (g : GL n R) :
    invEntry i j g = ((g⁻¹ : GL n R) : Matrix n n R) i j :=
  rfl

variable (n R) in
/-- **The regular functions on `GL_n(R)`**: the subalgebra of the continuous functions generated
by the entries of `g` and of `g⁻¹`. -/
def regularFunctions : Subalgebra R C(GL n R, R) :=
  Algebra.adjoin R
    (Set.range (fun p : n × n ↦ entry p.1 p.2) ∪ Set.range (fun p : n × n ↦ invEntry p.1 p.2))

theorem entry_mem_regularFunctions (i j : n) : entry i j ∈ regularFunctions n R :=
  Algebra.subset_adjoin (Or.inl ⟨(i, j), rfl⟩)

theorem invEntry_mem_regularFunctions (i j : n) : invEntry i j ∈ regularFunctions n R :=
  Algebra.subset_adjoin (Or.inr ⟨(i, j), rfl⟩)

/-- A continuous self-map `φ` of `GL_n(R)` for which the functions `g ↦ (φ g) i j` and
`g ↦ (φ g)⁻¹ i j` are regular pulls every regular function back to a regular function. -/
theorem comp_mem_regularFunctions {φ : C(GL n R, GL n R)}
    (hφ : ∀ i j, (entry i j).comp φ ∈ regularFunctions n R)
    (hφ' : ∀ i j, (invEntry i j).comp φ ∈ regularFunctions n R)
    {f : C(GL n R, R)} (hf : f ∈ regularFunctions n R) :
    f.comp φ ∈ regularFunctions n R := by
  have h : regularFunctions n R ≤
      (regularFunctions n R).comap (ContinuousMap.compRightAlgHom R R φ) := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨p, rfl⟩ | ⟨p, rfl⟩)
    exacts [hφ p.1 p.2, hφ' p.1 p.2]
  exact h hf

/-- The left translates of a regular function are regular. -/
theorem comp_mul_left_mem_regularFunctions (a : GL n R) {f : C(GL n R, R)}
    (hf : f ∈ regularFunctions n R) :
    f.comp ⟨fun g ↦ a * g, continuous_const.mul continuous_id⟩ ∈ regularFunctions n R := by
  refine comp_mem_regularFunctions (fun i j ↦ ?_) (fun i j ↦ ?_) hf
  · have h : (entry i j).comp ⟨fun g ↦ a * g, continuous_const.mul continuous_id⟩ =
        ∑ k, (a : Matrix n n R) i k • entry k j := by
      ext g
      simp [Matrix.mul_apply]
    rw [h]
    exact sum_mem fun k _ ↦ Subalgebra.smul_mem _ (entry_mem_regularFunctions k j) _
  · have h : (invEntry i j).comp ⟨fun g ↦ a * g, continuous_const.mul continuous_id⟩ =
        ∑ k, ((a⁻¹ : GL n R) : Matrix n n R) k j • invEntry i k := by
      ext g
      simp [Matrix.mul_apply, mul_comm]
    rw [h]
    exact sum_mem fun k _ ↦ Subalgebra.smul_mem _ (invEntry_mem_regularFunctions i k) _

/-- The right translates of a regular function are regular. -/
theorem comp_mul_right_mem_regularFunctions (a : GL n R) {f : C(GL n R, R)}
    (hf : f ∈ regularFunctions n R) :
    f.comp ⟨fun g ↦ g * a, continuous_id.mul continuous_const⟩ ∈ regularFunctions n R := by
  refine comp_mem_regularFunctions (fun i j ↦ ?_) (fun i j ↦ ?_) hf
  · have h : (entry i j).comp ⟨fun g ↦ g * a, continuous_id.mul continuous_const⟩ =
        ∑ k, (a : Matrix n n R) k j • entry i k := by
      ext g
      simp [Matrix.mul_apply, mul_comm]
    rw [h]
    exact sum_mem fun k _ ↦ Subalgebra.smul_mem _ (entry_mem_regularFunctions i k) _
  · have h : (invEntry i j).comp ⟨fun g ↦ g * a, continuous_id.mul continuous_const⟩ =
        ∑ k, ((a⁻¹ : GL n R) : Matrix n n R) i k • invEntry k j := by
      ext g
      simp [Matrix.mul_apply]
    rw [h]
    exact sum_mem fun k _ ↦ Subalgebra.smul_mem _ (invEntry_mem_regularFunctions k j) _

/-- The composition of a regular function with the inversion is regular. -/
theorem comp_inv_mem_regularFunctions {f : C(GL n R, R)}
    (hf : f ∈ regularFunctions n R) :
    f.comp ⟨fun g ↦ g⁻¹, continuous_inv⟩ ∈ regularFunctions n R := by
  refine comp_mem_regularFunctions (fun i j ↦ ?_) (fun i j ↦ ?_) hf
  · exact invEntry_mem_regularFunctions i j
  · convert entry_mem_regularFunctions (R := R) i j using 1
    ext g
    simp

/-- **The comultiplication of the regular functions**: for a regular function `f` on `GL_n(R)`,
the function `(g, h) ↦ f (g * h)` is a finite sum of products `a i g * b i h` of regular
functions. -/
theorem exists_sum_mul_eq_apply_mul {f : C(GL n R, R)} (hf : f ∈ regularFunctions n R) :
    ∃ (m : ℕ) (a b : Fin m → C(GL n R, R)),
      (∀ i, a i ∈ regularFunctions n R) ∧ (∀ i, b i ∈ regularFunctions n R) ∧
        ∀ g h, f (g * h) = ∑ i, a i g * b i h := by
  -- stated with an arbitrary finite index type first
  suffices h : ∃ (ι : Type) (_ : Fintype ι) (a b : ι → C(GL n R, R)),
      (∀ i, a i ∈ regularFunctions n R) ∧ (∀ i, b i ∈ regularFunctions n R) ∧
        ∀ g h, f (g * h) = ∑ i, a i g * b i h by
    obtain ⟨ι, _, a, b, ha, hb, hab⟩ := h
    refine ⟨Fintype.card ι, a ∘ (Fintype.equivFin ι).symm, b ∘ (Fintype.equivFin ι).symm,
      fun i ↦ ha _, fun i ↦ hb _, fun g h ↦ ?_⟩
    rw [hab, ← (Fintype.equivFin ι).symm.sum_comp]
    rfl
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ := hf
    · refine ⟨ULift (Fin (Fintype.card n)), inferInstance,
        fun k ↦ entry p.1 ((Fintype.equivFin n).symm k.down),
        fun k ↦ entry ((Fintype.equivFin n).symm k.down) p.2,
        fun _ ↦ entry_mem_regularFunctions _ _, fun _ ↦ entry_mem_regularFunctions _ _,
        fun g h ↦ ?_⟩
      rw [← (Equiv.ulift.symm.trans (Equiv.refl _)).sum_comp,
        ← (Fintype.equivFin n).sum_comp]
      simp [Matrix.mul_apply]
    · refine ⟨ULift (Fin (Fintype.card n)), inferInstance,
        fun k ↦ invEntry ((Fintype.equivFin n).symm k.down) p.2,
        fun k ↦ invEntry p.1 ((Fintype.equivFin n).symm k.down),
        fun _ ↦ invEntry_mem_regularFunctions _ _, fun _ ↦ invEntry_mem_regularFunctions _ _,
        fun g h ↦ ?_⟩
      rw [← (Equiv.ulift.symm.trans (Equiv.refl _)).sum_comp,
        ← (Fintype.equivFin n).sum_comp]
      simp [Matrix.mul_apply, mul_comm]
  | algebraMap r =>
    exact ⟨Unit, inferInstance, fun _ ↦ algebraMap R _ r, fun _ ↦ 1,
      fun _ ↦ Subalgebra.algebraMap_mem _ r, fun _ ↦ one_mem _, fun g h ↦ by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨ι₁, _, a₁, b₁, ha₁, hb₁, h₁⟩ := h₁
    obtain ⟨ι₂, _, a₂, b₂, ha₂, hb₂, h₂⟩ := h₂
    exact ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim a₁ a₂, Sum.elim b₁ b₂, by simpa using ⟨ha₁, ha₂⟩,
      by simpa using ⟨hb₁, hb₂⟩, fun g h ↦ by simp [h₁, h₂]⟩
  | mul f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨ι₁, _, a₁, b₁, ha₁, hb₁, h₁⟩ := h₁
    obtain ⟨ι₂, _, a₂, b₂, ha₂, hb₂, h₂⟩ := h₂
    refine ⟨ι₁ × ι₂, inferInstance, fun p ↦ a₁ p.1 * a₂ p.2, fun p ↦ b₁ p.1 * b₂ p.2,
      fun p ↦ mul_mem (ha₁ _) (ha₂ _), fun p ↦ mul_mem (hb₁ _) (hb₂ _), fun g h ↦ ?_⟩
    simp only [ContinuousMap.mul_apply, h₁, h₂, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The function `g ↦ star (f (star g))` is regular for a regular function `f`: the regular
functions are invariant under the conjugate-linear involution of the functions on `GL_n(R)`
that belongs to `g ↦ star g`. -/
theorem star_comp_star_mem_regularFunctions [StarRing R] [ContinuousStar R]
    {f : C(GL n R, R)} (hf : f ∈ regularFunctions n R) :
    (⟨fun g ↦ star (f (star g)), by fun_prop⟩ : C(GL n R, R)) ∈ regularFunctions n R := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf =>
    obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ := hf
    · convert entry_mem_regularFunctions (R := R) p.2 p.1 using 1
      ext g
      simp [Matrix.star_apply]
    · convert invEntry_mem_regularFunctions (R := R) p.2 p.1 using 1
      ext g
      simp [← star_inv, Matrix.star_apply]
  | algebraMap r =>
    convert Subalgebra.algebraMap_mem (regularFunctions n R) (star r) using 1
    ext g
    simp
  | add f₁ f₂ _ _ h₁ h₂ =>
    convert add_mem h₁ h₂ using 1
    ext g
    simp
  | mul f₁ f₂ _ _ h₁ h₂ =>
    convert mul_mem h₁ h₂ using 1
    ext g
    simp

/-! ### The Zariski closure of a subgroup -/

/-- **The Zariski closure of a subgroup** `H` of `GL_n(R)`: the common zeros of the regular
functions that vanish on `H`.  It is a subgroup of `GL_n(R)`. -/
def zariskiClosure (H : Subgroup (GL n R)) : Subgroup (GL n R) where
  carrier := {g | ∀ f ∈ regularFunctions n R, (∀ h ∈ H, f h = 0) → f g = 0}
  one_mem' f _ hf := hf 1 H.one_mem
  mul_mem' {v w} hv hw f hf hfH := by
    -- `H * w` lies in the closure, then `v * w` does
    have hHw : ∀ h ∈ H, f (h * w) = 0 := fun h hh ↦
      hw _ (comp_mul_left_mem_regularFunctions h hf) fun h' hh' ↦ hfH _ (H.mul_mem hh hh')
    exact hv _ (comp_mul_right_mem_regularFunctions w hf) hHw
  inv_mem' {v} hv f hf hfH :=
    hv _ (comp_inv_mem_regularFunctions hf) fun h hh ↦ hfH _ (H.inv_mem hh)

variable {H K : Subgroup (GL n R)} {g : GL n R}

theorem mem_zariskiClosure :
    g ∈ zariskiClosure H ↔ ∀ f ∈ regularFunctions n R, (∀ h ∈ H, f h = 0) → f g = 0 :=
  Iff.rfl

theorem le_zariskiClosure (H : Subgroup (GL n R)) : H ≤ zariskiClosure H :=
  fun _ hg _ _ hfH ↦ hfH _ hg

theorem zariskiClosure_mono (h : H ≤ K) : zariskiClosure H ≤ zariskiClosure K :=
  fun _ hg f hf hfK ↦ hg f hf fun _ hh ↦ hfK _ (h hh)

@[simp]
theorem zariskiClosure_zariskiClosure (H : Subgroup (GL n R)) :
    zariskiClosure (zariskiClosure H) = zariskiClosure H :=
  le_antisymm (fun _ hg f hf hfH ↦ hg f hf fun _ hh ↦ hh f hf hfH) (le_zariskiClosure _)

/-- The Zariski closure of a subgroup of `GL_n(R)` is closed, for a T₁ ring `R`. -/
theorem isClosed_zariskiClosure [T1Space R] (H : Subgroup (GL n R)) :
    IsClosed (zariskiClosure H : Set (GL n R)) := by
  have h : (zariskiClosure H : Set (GL n R)) =
      ⋂ f ∈ {f ∈ regularFunctions n R | ∀ h ∈ H, f h = 0}, f ⁻¹' {0} := by
    ext g
    simp [mem_zariskiClosure]
  rw [h]
  exact isClosed_biInter fun f _ ↦ isClosed_singleton.preimage f.continuous

/-- The Zariski closure of a subgroup of `GL_n(R)`, for a T₁ ring `R`, as a closed subgroup. -/
def closedZariskiClosure [T1Space R] (H : Subgroup (GL n R)) :
    ClosedSubgroup (GL n R) :=
  ⟨zariskiClosure H, isClosed_zariskiClosure H⟩

@[simp]
theorem closedZariskiClosure_toSubgroup [T1Space R] (H : Subgroup (GL n R)) :
    (closedZariskiClosure H).toSubgroup = zariskiClosure H :=
  rfl

@[simp]
theorem mem_closedZariskiClosure [T1Space R] :
    g ∈ closedZariskiClosure H ↔ g ∈ zariskiClosure H :=
  Iff.rfl

/-- The Zariski closure of a subgroup of `GL_n(R)` closed under `star` is closed under `star`. -/
theorem star_mem_zariskiClosure [StarRing R] [ContinuousStar R] (hH : ∀ h ∈ H, star h ∈ H)
    (hg : g ∈ zariskiClosure H) : star g ∈ zariskiClosure H := fun f hf hfH ↦ by
  have h := hg _ (star_comp_star_mem_regularFunctions hf) fun h hh ↦ by
    simp [hfH _ (hH h hh)]
  simpa using h

end Matrix.GeneralLinearGroup
