module

public import CoreLean.WilsonLoop.Cluster.WeightSums
public import CoreLean.WilsonLoop.Core.CovariantInsertion
public import CoreLean.WilsonLoop.Core.FamilyInsertions
public import CoreLean.WilsonLoop.Core.LabelNoLargeFields
public import CoreLean.WilsonLoop.Core.OuterVariables
public import CoreLean.WilsonLoop.Core.TaggedGroups
public import CoreLean.WilsonLoop.Core.TouchConnected
public import CoreLean.WilsonLoop.Proof.DressedLoopBounds

/-!
# Dressed loops — [WL] `def:dressed-loop`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:dressed-loops`) carries
the loops of an ensemble through the construction in the form of a *dressed loop*: on a labelled
term of `ϱ_k` (Core `def:density`(iv)), a function of the block field `V_k` and of the outer
variables of the term of the form (`eq:dressed-loop`)

`𝒲_k = Π_i κ^{(k)}(C_i, χ_i) · e^{𝓔_k} [Π_i f^{(i)}_k + Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)]`,

with the objects (a)–(e) of `sec:dressed-loops`: the *groups* of the term, made at the steps
`j ≤ k`, with their *insertions*; the *words* `w_k(𝔅)` of the families `𝔅` of pairwise compatible
groups with disjoint intervals; the *interactions* `Q_k(𝔅) = exp(-Σ_Γ φ_k(Γ))`, the sum over the
clusters `Γ` of the reference gas of the step incompatible with a member of `𝔅`; and the *scalar
exponent* `𝓔_k = E_const,k + Σ_{j ≤ k} Σ_X e^{(j)}_X`.  The class is existential in [WL]: a
function is a dressed loop if it has this form with objects which satisfy the clauses (i)–(vii)
of the definition.  This file defines the objects and the value of the form; the clauses, the
species of the groups and the class are in `Proof/DressedLoopClass.lean`.

## Main definitions

* `CoreLean.WilsonLoop.CubeSystem.groupGrid`, `CoreLean.WilsonLoop.TermGroup`: the grid `π_{j+1}`
  of the step `j + 1 ≤ k`, and a group made at one of the steps `1, …, k` (`TaggedGroup`).
* `CoreLean.WilsonLoop.GField.leadingWord`: the product `Π_c χ_c(U(γ_c))` of the leading words at
  a gauge field.
* `CoreTerm.loopTransport`, `CoreTerm.leadingWord`: the transports `π_c(U_k(b))` of the background
  of a term along the fine bonds of the loops, and the leading words `Π_i f^{(i)}_k`.
* `CoreLean.WilsonLoop.DressedLoopForm`: the objects (a)–(e) on a term `t` of the order `k`
  (`CoreTerm`): the groups with their compatibility, insertions and domains, the weights `θ(W)`,
  the constant `E_const,k`, the local terms and the numbers `c_W` subtracted at the production.
* `DressedLoopForm.madeGroups`, `DressedLoopForm.referenceGas`: the groups made at the step `k`,
  and the reference gas of the step, their hard-core gas with the activities `c_W`.
* `DressedLoopForm.regularGroups`: the groups which are not attached.
* `DressedLoopForm.clusterNumber`, `DressedLoopForm.IsReferenceCluster`: the numbers `φ_k(Γ)` of
  the multisets of groups of the term, the cluster weights of the reference gas (`0` on the
  multisets which are not clusters of it), and its clusters.
* `DressedLoopForm.insertionAt`: the insertions at the pair of the background and the outer
  variables at a field of the term.
* `DressedLoopForm.boundGroups`, `DressedLoopForm.insertionWeight`: the regular groups which are not
  cross groups with a traversal `𝔫` of the step in an interval, and
  `ν^{(k)}_𝔫 = Σ_{W ∋ 𝔫} e^{θ(W)} ‖Y_W‖` ([WL] (ii)).
* `DressedLoopForm.IsFamily`, `DressedLoopForm.word`, `DressedLoopForm.interaction`,
  `DressedLoopForm.exponent`: the families, `w_k(𝔅)` (`IsArcFamily.word` with the normalised
  traces), `Q_k(𝔅)` and `𝓔_k`.
* `DressedLoopForm.familySum`, `DressedLoopForm.value`: `Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)` and the right
  side of `eq:dressed-loop`.

## Main statements

* `DressedLoopForm.interaction_empty`, `DressedLoopForm.word_empty`: `Q_k(∅) = 1`, and the word of
  the empty family is the product of the leading words (`w_k(∅) = Π_i f^{(i)}_k`).
* `DressedLoopForm.value_eq_tsum`: the value is the sum over all the families.
* `DressedLoopForm.clusterNumber_map_val`, `DressedLoopForm.isReferenceCluster_map_val_iff`,
  `DressedLoopForm.clusterNumber_eq_zero_of_not_isReferenceCluster`: `φ_k` is the cluster weight of
  the reference gas on its clusters, and vanishes on the other multisets.

## Implementation notes

* **The groups** are the `TermGroup`s, groups `TaggedGroup (π_{j+1}) γ ℕ` made at the steps
  `j + 1 ∈ {1, …, k}` (at the step `0` no group is made), with the loops `γ_c` read on the fine
  lattice: a geometry (`InsertionGroup`), a tag which tells apart the groups of equal geometry (in
  [WL] they differ by their constituents, `def:groups-of-step`), and the size `σ(W) ≥ 1`, data
  fixed at the step at which `W` was made (`TaggedGroup.size`; the class bounds the geometric
  count `#_j(X_W) + n_j(W)/M` by `u_⋆ σ(W)`).  The groups of a term are a set of them; a family is
  a finite subset with pairwise compatible members whose intervals are disjoint
  (`IsInsertionFamily`).  The dependence set is `X^+_W`, the closed `ℓ^∞`-neighbourhood of radius
  `8M` of the domain (`dependenceSet`).
* **The reference gas.**  The interactions read the numbers `φ_k(Γ)` of the multisets `Γ` of
  groups of the term.  As in [WL] (`sec:reference-gas`, `eq:interaction-ratio`:
  `Q_k(D) = S^{∘,[D]}/S^∘ = exp(-Σ_{Γ ≁ D} Φ^∘(Γ))`), they are the cluster weights
  `Φ^∘(Γ) = φ^U(Γ) Π_{W ∈ Γ} c_W` of the reference gas of the step `k`, the hard-core gas of the
  groups made at the step `k` with the activities `c_W` (`DressedLoopForm.referenceGas`), with the
  same sign.  On a multiset with a group not made at the step `k` the number is `0`: it is the
  cluster weight of the gas of all the groups in which these have the activity `0`.  The local
  terms `e^{(j)}_X` are numbers of the multisets of groups of the step `j` (the clusters of the
  reference gas of that step), not yet tied to that gas.
* **Insertions.**  The insertion `Y_W` is a function of the pair on `X^+_W` and of the outer
  variables of the term (`CoreTerm.outerVariables`; [WL] (b): "a function of the block field `V_k`
  and of the outer variables of the term"), evaluated at the background of the term
  (`CoreTerm.backgroundConfig`) with its current at the spacing `a`.  The covariance law rotates
  the outer variables by the adjoint action (`CubeSystem.adLatticeForms`), as the fields of a term
  transform (`DensityTerm.ComponentForm.GaugeAction.StateCovariant`).
* **The transports** of the words are `π_i(U(b))` for the background `U` of the term on the torus
  (`CoreTerm.backgroundField`: `U_k` on `W⁺`, continued by the datum `V₀` of the layer `0`, so that
  on a large-field region the transports contain outer variables, as in [WL] (c)).

## References

* [WL] `sec:dressed-loops` (a)–(e), `eq:projective-norm`, `lem:word-norm`, `def:dressed-loop`,
  `eq:dressed-loop`, `eq:covariance-law`, `sec:reference-gas`.
* Core `def:density`.
-/

@[expose] public section

open Finset PiTensorProduct

open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ}

/-! ### The groups of a term -/

/-- **The grid `π_{j+1}` of the groups of the step `j + 1`**, for `j < k ≤ k_C` (Core
`def:localisation`(iv); `CubeSystem.pi`): the groups made at the step `j + 1` have their domains in
it ([WL] `sec:dressed-loops`(a)). -/
abbrev CubeSystem.groupGrid (C : CubeSystem) {k : ℕ} (hk : k ≤ C.k) (j : Fin k) :
    CubeGrid C.size :=
  C.pi (j + 1) (by omega)

variable (C) in
/-- **A group of a term of the order `k`** ([WL] `sec:dressed-loops`(a)): a group
`TaggedGroup (π_{j+1}) γ ℕ` made at one of the steps `j + 1 = 1, …, k`, on the loops `γ` read on
the fine lattice: its geometry (`InsertionGroup`), a tag in `ℕ` which tells apart the groups of
equal geometry, and its size `σ(W) ≥ 1`. -/
abbrev TermGroup {κ : Type*} (γ : κ → List (Bond C.size)) {k : ℕ} (hk : k ≤ C.k) : Type _ :=
  Σ j : Fin k, TaggedGroup (C.groupGrid hk j) γ ℕ

/-- **The fine length `L^j` of a traversal of the step of a group**, for a group made at the step
`j = W.1 + 1`. -/
abbrev termGroupScale {κ : Type*} {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k ≤ C.k}
    (W : TermGroup C γ hk) : ℕ :=
  C.L ^ ((W.1 : ℕ) + 1)

/-! ### The leading words -/

namespace GField

variable {κ : Type*} [Fintype κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c)) {n : ℕ}
  (γ : κ → List (Bond n))

/-- **The product of the leading words at a gauge field** ([WL] `sec:dressed-loops`(c)):
`Π_c χ_c(U(γ_c))`, the normalised traces of the transports `π_c(U(b))` of `U` around the paths
`γ_c`. -/
def leadingWord (U : GField G n) : ℂ :=
  ∏ c, ntrL ((γ c).map fun b ↦ (π c (U.val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ)).prod

end GField

/-! ### The transports of the background of a term -/

variable {k : ℕ} (t : CoreTerm C G k) {κ : Type*} [DecidableEq κ] {d : κ → ℕ}
  (π : ∀ c, UnitaryRep G (d c))
  (γ : κ → List (Bond C.size))

namespace CoreTerm

/-- **The transports of the background along the bonds** ([WL] `sec:dressed-loops`(c)): `π_c(U(b))`
for the background `U` of the term on the torus at the field `x` (`CoreTerm.backgroundField`). -/
def loopTransport (x : t.Field) (c : κ) (b : Bond C.size) : Matrix (Fin (d c)) (Fin (d c)) ℂ :=
  (π c ((t.backgroundField x).val b) : Matrix (Fin (d c)) (Fin (d c)) ℂ)

/-- **The leading words** ([WL] `sec:dressed-loops`(c)): `Π_i f^{(i)}_k = Π_i χ_i(U_k(C_i))`, the
product of the leading words at the background of the term on the torus. -/
def leadingWord [Fintype κ] (x : t.Field) : ℂ :=
  (t.backgroundField x).leadingWord π γ

end CoreTerm

/-! ### The form of a dressed loop -/

/-- **The objects of a dressed loop on a term** ([WL] `sec:dressed-loops`(a)–(e)), for a term `t`
of the order `k` and the loops `γ_c` (on the fine lattice) with the representations `π_c`: the
groups of the term, their compatibility (a symmetric relation under which groups whose intervals
share a bond are incompatible), the insertions `Y_W` as functions of the pair on the dependence set
`X^+_W` and of the outer variables of the term, the sets `𝒟_W` of pairs on which they are given,
the weights `θ(W)` of clause (i), the constant `E_const,k`, the local terms `e^{(j)}_X` of the
scalar exponent, and the numbers `c_W` subtracted at the production of the groups.  The numbers
`φ_k(Γ)` of the clusters of the reference gas are not data: they are the cluster weights of the
gas of the groups made at the step `k` with the activities `c_W` (`DressedLoopForm.clusterNumber`).

The clauses which the objects of a dressed loop satisfy are `DressedLoopForm.IsDressed`. -/
structure DressedLoopForm where
  /-- The groups of the term ([WL] (a)). -/
  groups : Set (TermGroup C γ t.label.ord_le)
  /-- The incompatibility of the groups of the term ([WL] (a): "The groups of a term carry a
  symmetric relation, their compatibility"). -/
  Incompatible : TermGroup C γ t.label.ord_le → TermGroup C γ t.label.ord_le → Prop
  /-- The incompatibility is symmetric. -/
  incompatible_symm : ∀ W W', Incompatible W W' → Incompatible W' W
  /-- "Two groups whose intervals share a bond are incompatible" ([WL] (a)). -/
  incompatible_of_not_disjoint : ∀ W W', ¬Disjoint W.2.places W'.2.places → Incompatible W W'
  /-- The insertion `Y_W` of a group ([WL] (b)), a tensor over its intervals, as a function of the
  pair `(U, J)` on its dependence set `X^+_W` and of the outer variables of the term. -/
  insertion : ∀ W : TermGroup C γ t.label.ord_le, PairOn N (W.2.dependenceSet (8 * C.M)) →
    ((j : ℕ) → Form1 N (C.cellNum j)) → ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1))
      (Fin (d I.1.1)) ℂ
  /-- The set `𝒟_W` of the pairs on `X^+_W` on which the insertion is given ([WL] (iii),
  `eq:production-space`). -/
  domain : ∀ W : TermGroup C γ t.label.ord_le, Set (PairOn N (W.2.dependenceSet (8 * C.M)))
  /-- The weights `θ(W)` of the groups ([WL] (i)). -/
  θ : TermGroup C γ t.label.ord_le → ℝ
  /-- The constant `E_const,k` of the scalar exponent ([WL] (e)). -/
  constant : ℂ
  /-- The local terms `e^{(j)}_X` of the step `j + 1`, indexed by the clusters `X` of its reference
  gas ([WL] (e), (iv)). -/
  localTerm : (j : Fin k) → Multiset (TaggedGroup (C.groupGrid t.label.ord_le j) γ ℕ) → ℂ
  /-- The attached groups ([WL] (ii): the groups attached to a large-field region or to its
  boundary layer, and the cross groups one of whose constituents is attached); the others are the
  *regular* groups. -/
  attached : Set (TermGroup C γ t.label.ord_le)
  /-- The atoms first attached in the ordinary step `m` ([WL] `sec:old-regions`: an attached group
  none of whose members was attached, whose domain had a cube of `𝒩_m` when it was made at the step
  `m`, or one of whose comparison regions left the small-field region of the step `m`) (data of
  the form; see `IsDressed`). -/
  atoms : ℕ → Set (TermGroup C γ t.label.ord_le)
  /-- The coefficients `b_W ≥ 0` of the bounds of the insertions of the deviation species by the
  deviation of the background at the group ([WL] (ii) `eq:per-insertion`).  [WL] fixes `b_W` at
  the step at which `W` was made; here it is free data of the form at the step `k`, constrained
  only by the clauses of `IsDressed` (the carrying of the groups from a step to the next is not
  formalised: a debt). -/
  perInsertionCoeff : TermGroup C γ t.label.ord_le → ℝ
  /-- The number `c_W` subtracted from the insertion of a group at its production ([WL]
  `def:dressed-loop`(vii), `sec:small-field-map`; `0` if nothing was subtracted), which enters the
  bounds `eq:production-clause`.  [WL] defines it by the construction of the step at which `W` was
  made; here it is data of the form, constrained only by the clauses of `IsDressed` (a debt).  As
  in [WL] (`sec:reference-gas`), the numbers `c_W` of the groups made at the step `k` are the
  activities of the reference gas of the step (`DressedLoopForm.referenceGas`), whose cluster
  weights are the numbers `φ_k(Γ)` of the interactions (`DressedLoopForm.clusterNumber`). -/
  subtracted : TermGroup C γ t.label.ord_le → ℂ
  /-- The space of the step `k` ([WL] (vii), (iii)): the pairs `(𝐔, 𝐉)` on the whole torus, with
  the outer variables, at which the insertions are bounded in `eq:sup-clause`.  [WL] defines it
  as the set of the points of the constructions of the term; here it is data of the form, which
  `IsDressed` requires to contain the backgrounds of the term, its reference data and the sets
  `𝒮_k(U)` of `eq:space-of-step` about the real configurations of the step
  (`CoreTerm.stepNbhdPoints`); its definition is a debt. -/
  stepSpace : Set (PairOn N (univ : Finset (Site C.size)) × ((j : ℕ) → Form1 N (C.cellNum j)))

namespace DressedLoopForm

variable {t π γ} (F : DressedLoopForm t γ (d := d))

/-- **The incompatibility of the groups as a hard-core gas** (with the activities `0`, which do
not enter): its clusters (`HardCoreGas.IsCluster`) are the clusters of [WL] `sec:reference-gas`.
A group is incompatible with itself, its intervals being nonempty. -/
def incompatibilityGas : HardCoreGas (TermGroup C γ t.label.ord_le) where
  Incompatible := F.Incompatible
  incompatible_refl W := F.incompatible_of_not_disjoint W W fun h ↦
    W.2.places_nonempty.ne_empty (disjoint_self.1 h)
  incompatible_symm := F.incompatible_symm
  activity _ := 0

/-- A group is incompatible with itself ([WL] (a): its intervals share a bond with themselves). -/
theorem incompatible_refl (W : TermGroup C γ t.label.ord_le) : F.Incompatible W W :=
  F.incompatibilityGas.incompatible_refl W

/-! ### The reference gas of the step -/

/-- **The groups made at the step `k`** ([WL] `def:dressed-loop`(vii)): the groups of the term made
at the step `k`, the polymers of the reference gas of the step. -/
def madeGroups : Set (TermGroup C γ t.label.ord_le) :=
  {W | W ∈ F.groups ∧ (W.1 : ℕ) + 1 = k}

@[simp]
theorem mem_madeGroups {W : TermGroup C γ t.label.ord_le} :
    W ∈ F.madeGroups ↔ W ∈ F.groups ∧ (W.1 : ℕ) + 1 = k :=
  Iff.rfl

theorem madeGroups_subset : F.madeGroups ⊆ F.groups := fun _ h ↦ h.1

/-- **The regular groups** ([WL] (ii), `prop:old-regions`): the groups of the term which are not
attached (`attached`). -/
def regularGroups : Set (TermGroup C γ t.label.ord_le) :=
  {W | W ∈ F.groups ∧ W ∉ F.attached}

@[simp]
theorem mem_regularGroups {W : TermGroup C γ t.label.ord_le} :
    W ∈ F.regularGroups ↔ W ∈ F.groups ∧ W ∉ F.attached :=
  Iff.rfl

theorem regularGroups_subset : F.regularGroups ⊆ F.groups := fun _ h ↦ h.1

/-- **The reference gas of the step `k`** ([WL] `sec:reference-gas`, `prop:rooted-sums`(iii)): the
hard-core gas of the groups made at the step `k`, with the incompatibility of the groups and the
activities `c_W` (`DressedLoopForm.subtracted`).  Its cluster weights are the numbers `φ_k(Γ)` of
the interactions (`clusterNumber_map_val`). -/
def referenceGas : HardCoreGas F.madeGroups :=
  (F.incompatibilityGas.comap Subtype.val).withActivity fun W ↦ F.subtracted W

@[simp]
theorem referenceGas_activity (W : F.madeGroups) : F.referenceGas.activity W = F.subtracted W :=
  rfl

@[simp]
theorem referenceGas_incompatible (W W' : F.madeGroups) :
    F.referenceGas.Incompatible W W' ↔ F.Incompatible W W' :=
  Iff.rfl

/-- **The numbers of the clusters of the reference gas** `φ_k(Γ)` ([WL] `def:dressed-loop`(d),
`sec:reference-gas`, `eq:interaction-ratio`): the cluster weight `φ^U(Γ) Π_{W ∈ Γ} c_W` of a
multiset of groups of the term, for the activities `c_W` of the groups made at the step `k` and `0`
of the others.  On the multisets of groups made at the step `k` it is the cluster weight of the
reference gas (`clusterNumber_map_val`), and it vanishes on the multisets which are not clusters of
the reference gas (`clusterNumber_eq_zero_of_not_isReferenceCluster`). -/
def clusterNumber (Γ : Multiset (TermGroup C γ t.label.ord_le)) : ℂ :=
  (F.incompatibilityGas.withActivity (F.madeGroups.indicator F.subtracted)).clusterWeight Γ

/-- **A cluster of the reference gas** ([WL] `sec:reference-gas`), as a multiset of groups of the
term: a cluster for the incompatibility of the groups, all of whose members are made at the step
`k`. -/
def IsReferenceCluster (Γ : Multiset (TermGroup C γ t.label.ord_le)) : Prop :=
  F.incompatibilityGas.IsCluster Γ ∧ ∀ W ∈ Γ, W ∈ F.madeGroups

/-- **`φ_k` is the cluster weight of the reference gas** on the multisets of groups made at the
step `k`. -/
theorem clusterNumber_map_val (Γ : Multiset F.madeGroups) :
    F.clusterNumber (Γ.map Subtype.val) = F.referenceGas.clusterWeight Γ :=
  F.referenceGas.clusterWeight_map _ Subtype.val Subtype.val_injective.injOn
    (fun _ _ _ _ ↦ Iff.rfl) fun W _ ↦ Set.indicator_of_mem W.2 _

/-- The clusters of the reference gas, as multisets of groups of the term, are its clusters. -/
theorem isReferenceCluster_map_val_iff (Γ : Multiset F.madeGroups) :
    F.IsReferenceCluster (Γ.map Subtype.val) ↔ F.referenceGas.IsCluster Γ := by
  rw [IsReferenceCluster, F.referenceGas.isCluster_map_iff _ Subtype.val fun _ _ _ _ ↦ Iff.rfl,
    and_iff_left_iff_imp]
  intro _ W hW
  obtain ⟨W, -, rfl⟩ := Multiset.mem_map.1 hW
  exact W.2

/-- A multiset of groups made at the step `k` is a multiset of the reference gas. -/
theorem exists_map_val_eq {Γ : Multiset (TermGroup C γ t.label.ord_le)}
    (h : ∀ W ∈ Γ, W ∈ F.madeGroups) : ∃ Γ' : Multiset F.madeGroups, Γ'.map Subtype.val = Γ := by
  lift Γ to Multiset F.madeGroups using h
  exact ⟨Γ, rfl⟩

/-- **`φ_k` vanishes off the clusters of the reference gas**: on a multiset with a group not made
at the step `k` one factor `c_W` is `0`, and on the other multisets which are not clusters the
Ursell function vanishes. -/
theorem clusterNumber_eq_zero_of_not_isReferenceCluster
    {Γ : Multiset (TermGroup C γ t.label.ord_le)} (h : ¬F.IsReferenceCluster Γ) :
    F.clusterNumber Γ = 0 := by
  by_cases hm : ∀ W ∈ Γ, W ∈ F.madeGroups
  · exact HardCoreGas.clusterWeight_eq_zero_of_not_isCluster _ fun hc ↦ h ⟨hc, hm⟩
  · obtain ⟨W, hW, hWm⟩ := not_forall₂.1 hm
    exact HardCoreGas.clusterWeight_eq_zero_of_mem _ hW (Set.indicator_of_notMem hWm _)

/-- **A family of groups of the term** ([WL] (a)): a finite set of groups of the term, pairwise
compatible, whose intervals are pairwise disjoint. -/
def IsFamily (𝔅 : Finset (TermGroup C γ t.label.ord_le)) : Prop :=
  (𝔅 : Set _) ⊆ F.groups ∧ IsInsertionFamily F.Incompatible (fun W ↦ W.2.places) 𝔅

theorem isFamily_empty : F.IsFamily ∅ :=
  ⟨by simp, isInsertionFamily_empty⟩

/-- A subset of a family is a family. -/
theorem IsFamily.mono {F : DressedLoopForm t γ (d := d)}
    {𝔅 𝔅' : Finset (TermGroup C γ t.label.ord_le)} (h : F.IsFamily 𝔅) (h' : 𝔅' ⊆ 𝔅) :
    F.IsFamily 𝔅' :=
  ⟨(Finset.coe_subset.2 h').trans h.1, Set.Pairwise.mono (Finset.coe_subset.2 h') h.2⟩

/-- The intervals of the members of a family are a family of arcs (`IsArcFamily`). -/
theorem IsFamily.isArcFamily {F : DressedLoopForm t γ (d := d)}
    {𝔅 : Finset (TermGroup C γ t.label.ord_le)} (h : F.IsFamily 𝔅) :
    IsArcFamily (fun W ↦ W.2.intervals) 𝔅 :=
  IsInsertionFamily.isArcFamily_geom (fun W : TermGroup C γ t.label.ord_le ↦ W.2.toInsertionGroup)
    h.2

/-- **The insertions at a field of the term** ([WL] (b), (iii)): `Y_W` at the pair
`(U|_{X^+_W}, J(U)|_{X^+_W})` of the background `U` of the term, with its current at the spacing
`a`, and at the outer variables of the term. -/
def insertionAt (a : ℂ) (hG : G.LieInput) (x : t.Field) (W : TermGroup C γ t.label.ord_le) :
    ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ :=
  F.insertion W (PairOn.ofCurrent a hG _ (t.backgroundConfig x)) (t.outerVariables x)

/-- **The groups of the insertion bound at a traversal** ([WL] `def:dressed-loop`(ii)): the regular
groups of the term which are not cross groups (the regular groups other than the cross species:
the deviation and the wrapping species) and the atoms first attached in the ordinary step `k`,
with the traversal `𝔫` of the step `k` (of `L^k` fine bonds) in an interval. -/
def boundGroups (𝔫 : κ × ℕ) : Set (TermGroup C γ t.label.ord_le) :=
  {W | W ∈ F.groups ∧ (W ∉ F.attached ∧ ¬W.2.IsCross ∨ W ∈ F.atoms k) ∧
    𝔫 ∈ W.2.traversalsAt (C.L ^ k)}

theorem boundGroups_subset (𝔫 : κ × ℕ) : F.boundGroups 𝔫 ⊆ F.groups := fun _ h ↦ h.1

/-- **The weighted insertions at a traversal** ([WL] `def:dressed-loop`(ii)):
`ν^{(k)}_𝔫 = Σ_{W ∋ 𝔫} e^{θ(W)} ‖Y_W‖`, the sum over the groups `boundGroups 𝔫`, with the
projective norms of the insertions at the field `x` (`eq:projective-norm`). -/
def insertionWeight (a : ℂ) (hG : G.LieInput) (x : t.Field) (𝔫 : κ × ℕ) : ℝ :=
  ∑' W, (F.boundGroups 𝔫).indicator (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W

/-- **The interaction of a family** ([WL] (d)): `Q_k(𝔅) = exp(-Σ_Γ φ_k(Γ))`, the sum over the
clusters `Γ` incompatible with a member of `𝔅`. -/
def interaction (𝔅 : Finset (TermGroup C γ t.label.ord_le)) : ℂ :=
  Complex.exp (-∑' Γ, {Γ : Multiset _ | ∃ q ∈ Γ, ∃ W ∈ 𝔅, F.Incompatible q W}.indicator
    F.clusterNumber Γ)

/-- **The scalar exponent** ([WL] (e)): `𝓔_k = E_const,k + Σ_{j ≤ k} Σ_X e^{(j)}_X`. -/
def exponent : ℂ :=
  F.constant + ∑ j, ∑' X, F.localTerm j X

/-- **`Q_k(∅) = 1`**: no cluster is incompatible with a member of the empty family. -/
@[simp]
theorem interaction_empty : F.interaction ∅ = 1 := by
  simp [interaction]

variable [Fintype κ]

variable (π) in
/-- **The word of a family** `w_k(𝔅)` ([WL] (c)): [WL]'s word `IsArcFamily.word` of the family,
with the normalised traces, the transports of the background and the insertions at the field. -/
def word (a : ℂ) (hG : G.LieInput) (x : t.Field) {𝔅 : Finset (TermGroup C γ t.label.ord_le)}
    (h : F.IsFamily 𝔅) : ℂ :=
  h.isArcFamily.word (fun _ ↦ ntrL) (t.loopTransport π x) fun W ↦ F.insertionAt a hG x W

variable (π) in
/-- **The term of a family** in `eq:dressed-loop`: `Q_k(𝔅) w_k(𝔅)` for a family, `0` for a set of
groups which is not a family. -/
def familyTerm (a : ℂ) (hG : G.LieInput) (x : t.Field) (𝔅 : Finset (TermGroup C γ t.label.ord_le)) :
    ℂ :=
  open scoped Classical in
  if h : F.IsFamily 𝔅 then F.interaction 𝔅 * F.word π a hG x h else 0

variable (π) in
/-- **The sum over the nonempty families** `Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)` ([WL] `eq:dressed-loop`). -/
def familySum (a : ℂ) (hG : G.LieInput) (x : t.Field) : ℂ :=
  ∑' 𝔅 : Finset (TermGroup C γ t.label.ord_le), {𝔅 | 𝔅.Nonempty}.indicator
    (F.familyTerm π a hG x) 𝔅

variable (π) in
/-- **The value of the form** ([WL] `eq:dressed-loop`):
`κ · e^{𝓔_k} [Π_i f^{(i)}_k + Σ_{𝔅 ≠ ∅} Q_k(𝔅) w_k(𝔅)]`, for the normalisation
`κ₀ = Π_i κ^{(k)}(C_i, χ_i)`. -/
def value (a : ℂ) (hG : G.LieInput) (κ₀ : ℂ) (x : t.Field) : ℂ :=
  κ₀ * Complex.exp F.exponent * (t.leadingWord π γ x + F.familySum π a hG x)

/-! #### The empty family -/

/-- **The word of the empty family is the product of the leading words** ([WL] (c):
`w_k(∅) = Π_i f^{(i)}_k`). -/
theorem word_empty (a : ℂ) (hG : G.LieInput) (x : t.Field) :
    F.word π a hG x F.isFamily_empty = t.leadingWord π γ x :=
  F.isFamily_empty.isArcFamily.word_empty _ _ _

/-- The term of the empty family is the product of the leading words. -/
@[simp]
theorem familyTerm_empty (a : ℂ) (hG : G.LieInput) (x : t.Field) :
    F.familyTerm π a hG x ∅ = t.leadingWord π γ x := by
  simp [familyTerm, F.isFamily_empty, word_empty]

/-- **The value as a sum over all the families** ([WL] `eq:dressed-loop`, the empty family carrying
the leading words), when the sum converges. -/
theorem value_eq_tsum (a : ℂ) (hG : G.LieInput) (κ₀ : ℂ) (x : t.Field)
    (hs : Summable (F.familyTerm π a hG x)) :
    F.value π a hG κ₀ x = κ₀ * Complex.exp F.exponent * ∑' 𝔅, F.familyTerm π a hG x 𝔅 := by
  classical
  rw [value, familySum, hs.tsum_eq_add_tsum_ite ∅, familyTerm_empty]
  congr 3
  ext 𝔅
  by_cases h : 𝔅 = ∅
  · simp [h]
  · simp [Set.indicator, Finset.nonempty_iff_ne_empty, h]

end DressedLoopForm

end CoreLean.WilsonLoop
