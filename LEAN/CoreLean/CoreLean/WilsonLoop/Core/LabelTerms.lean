module

public import CoreLean.WilsonLoop.Core.LowerCells

/-!
# The terms of the effective action of a label

The operation on small regions of large fields compares two effective actions, that of the label of
a term and that of the new label, term by term.  Core `def:left-behind` calls `𝒯_old` and `𝒯_new`
the sets of the terms of the two actions other than the action itself: at the scales `j < n` those
of `def:lower-cells`, the cell terms, the far regular terms, the terms of the second family and
their counterterms, the `𝐑`-terms, the boundary terms and the relic terms; and at the scale `n` the
regular terms one by one, with the counterterms of both families together.

This file gives the terms an index which does not depend on the label, so that the two sets can be
compared, and the value of a term at a pair.

## Main definitions

* `TermIndex C`: the indices of the terms.
* `TermArgument`: what a term is read at: a pair `(𝐔, 𝐉)`, the fluctuation fields, the pending
  variables, a rotation and the boundary fields.
* `TermAction.termAt`: the value of a term.
* `TermAction.terms`: the set of the terms of an action with its label.
* `TermAction.IsTermDefinedAt`, `TermAction.IsSameTerm`: a term is defined at an argument; the terms
  of two actions with one index have one function.
* `TermAction.commonTerms`, `TermAction.ownTerms`: the sets `𝒯_old ∩ 𝒯_new` and `𝒯_old \ 𝒯_new`.

## Main statements

* `TermAction.sum_termAt`: at a configuration with its current the terms add up to the effective
  action less the action and the constant, with the relic part (Core, the text after
  `def:lower-cells`).
* `TermAction.termAt_gauge`: a term which is invariant as a function of its family has one value at
  an argument and at its transform.

## Implementation notes

* **The same term.**  Core `def:left-behind`: "a term which belongs to both is the same function of
  a pair".  The Lean functions of the families are total; their values off the domains mean nothing.
  So two terms with one index are the same if they have the same value at every argument at which
  *both* are defined (`TermAction.IsTermDefinedAt`): the pairs of a regular term lie in the sets `𝔘`
  or `𝔓` of the family, those of the other terms in the domains which the families carry.
* **The invariance** is a hypothesis on the families at the pairs which are read
  (`TermAction.IsFamilyInvariantAt`), since the classes of the families give it for transformations
  with values in `G` and, for some families, at real pairs only.  The action is invariant under
  every complex transformation.

## References

* Core `def:left-behind`, `def:lower-cells`, `def:term-pieces`, `def:density`(ii), (iii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Blocks

noncomputable section

variable {N : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The indices of the terms of an effective action** (Core `def:left-behind`,
`def:lower-cells`).  They do not depend on the label. -/
inductive TermIndex (C : CubeSystem) : Type
  /-- The cell term `T_□` of a cube `□` of `π_j`. -/
  | cell (j : ℕ) (hj : j ≤ C.k) (Q : (C.pi j hj).Idx)
  /-- The regular term `𝐄^{(j)}(X, ·, z) - 𝐄^{(j)}(X, 1, z)`. -/
  | regular (j : ℕ) (hj : j ≤ C.k) (z : (C.cells j hj).Idx) (X : Finset (C.pi j hj).Idx)
  /-- The term `𝐄^{(j)}_c(X, ·, z) - 𝐄^{(j)}_c(X, 1, z)` of the second family. -/
  | second (j : ℕ) (hj : j ≤ C.k) (z : (C.cells j hj).Idx) (X : Finset (C.pi j hj).Idx)
  /-- The term of the coupling of the base point `z`: `-β^c_j A(φ_j h_z, ·)` for `j < n`, and
  `-(β_n + β^c_n) A(φ_n h_z, ·)` for `j = n`. -/
  | coupling (j : ℕ) (hj : j ≤ C.k) (z : (C.cells j hj).Idx)
  /-- The `𝐑`-term `𝐑^{(j)}(X, ·) - 𝐑^{(j)}(X, 1)`. -/
  | rTerm (j : ℕ) (hj : j ≤ C.k) (X : Finset (C.pi j hj).Idx)
  /-- The boundary term `𝐁^{(j)}(X, ·)`. -/
  | boundary (j : ℕ) (hj : j ≤ C.k) (X : Finset (C.pi j hj).Idx)
  /-- The relic term of the relic region `r = (m, X)`. -/
  | relic (r : ℕ × Finset (Site C.size)) (hr : r.1 ≤ C.k)

variable (N) in
/-- **What a term is read at** (Core `def:term-pieces`(iii), `def:other-terms`(ii)): a pair
`(𝐔, 𝐉)`, the fluctuation fields `F`, the pending variables `p`, a rotation `r`, and the boundary
fields `h_i`.  A term of the scale `j` reads the boundary field `(h_{i+1})_{i < j}` of
`IsBoundaryField`, and a term without fluctuation fields reads the pair only. -/
structure TermArgument (m : ℕ) (P : Type*) where
  /-- The configuration `𝐔`. -/
  config : Config N m
  /-- The second entry `𝐉`. -/
  entry : Form1 N m
  /-- The fluctuation fields. -/
  fields : ScaleForms N m
  /-- The pending variables. -/
  pending : P
  /-- The rotation. -/
  rotation : Site m → GLN
  /-- The boundary fields `h_i`. -/
  boundary : ScaleForms N m

namespace TermArgument

variable {m : ℕ} [NeZero m] {P : Type*} (A : TermArgument N m P)

/-- The pair of the argument on a set of sites. -/
def pairOn (S : Finset (Site m)) : PairOn N S := PairOn.ofConfig S A.config A.entry

/-- **The argument of a configuration with its current**, at the rotation `1`: that at which
`TermAction.eval` reads the terms. -/
def ofCurrent {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput) (U : Config N m)
    (F : ScaleForms N m) (p : P) (h : ScaleForms N m) : TermArgument N m P :=
  ⟨U, current a hG U, F, p, 1, h⟩

/-- **The transform of an argument by a gauge transformation `u`** (Core `def:other-terms`(ii)): of
the pair, of the rotation, `u r`, and of the boundary fields, `Ad_u h`. -/
def gauge (u : Site m → GLN) : TermArgument N m P :=
  ⟨A.config.gauge u, AdF1 u A.entry, A.fields, A.pending, u * A.rotation, adForms u A.boundary⟩

theorem pairOn_gauge (u : Site m → GLN) (S : Finset (Site m)) :
    (A.gauge u).pairOn S = (A.pairOn S).gauge u := rfl

end TermArgument

namespace TermAction

variable {C : CubeSystem} {P : Type*} (T T' : TermAction N C P) (D : DensityCouplings N C) {n : ℕ}
  (ℓ ℓ' : Label C n) {G : GaugeGroup N} (a : ℂ) (hG : G.LieInput)

/-! ### The value of a term -/

variable (n) in
/-- The coefficient of the term of the coupling of the scale `j`: `β^c_j` for `j < n`, where the
part with `β_j` belongs to the cell terms, and `β_n + β^c_n` for `j = n`. -/
def _root_.CoreLean.WilsonLoop.DensityCouplings.couplingCoeff (j : ℕ) : ℝ :=
  if j < n then D.βc j else D.β j + D.βc j

/-- **The value of a term at an argument** (Core `def:lower-cells`, `def:left-behind`). -/
def termAt : TermIndex C → TermArgument N C.size P → ℂ
  | .cell j hj Q, A => ∑ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites Q),
      ((if (C.cells j hj).centre z ∈ ℓ.innerΛ j hj then
          ∑ X ∈ ℓ.nearDomains hj Q z, (D.E j hj X (A.pairOn _) z -
            D.E j hj X (PairOn.ofCurrent a hG _ 1) z) else 0) -
        (D.β j : ℂ) * weightedAction (T.cutoff j * (C.cells j hj).hat z) A.config)
  | .regular j hj z X, A => D.E j hj X (A.pairOn _) z - D.E j hj X (PairOn.ofCurrent a hG _ 1) z
  | .second j hj z X, A => D.Ec j hj X (A.pairOn _) z - D.Ec j hj X (PairOn.ofCurrent a hG _ 1) z
  | .coupling j hj z, A =>
      -((D.couplingCoeff n j : ℂ) * weightedAction (T.cutoff j * (C.cells j hj).hat z) A.config)
  | .rTerm j hj X, A => T.R j hj X (A.pairOn _) - T.R j hj X (PairOn.ofCurrent a hG _ 1)
  | .boundary j hj X, A =>
      T.B j hj X (A.pairOn _) A.fields A.pending A.rotation fun i ↦ A.boundary (i + 1)
  | .relic r hr, A => (T.relic r hr).term {(T.relic r hr).cube} (A.pairOn _) A.fields A.pending
      A.rotation fun i ↦ A.boundary (i + 1)

/-- At a configuration with its current the value of a cell term is `TermAction.cellTerm`. -/
theorem termAt_cell_ofCurrent {j : ℕ} (hj : j ≤ C.k) (Q : (C.pi j hj).Idx) (U : Config N C.size)
    (F : ScaleForms N C.size) (p : P) (h : ScaleForms N C.size) :
    T.termAt D ℓ a hG (.cell j hj Q) (.ofCurrent a hG U F p h) = T.cellTerm D ℓ a hG hj Q U := rfl

/-! ### The set of the terms -/

open Classical in
/-- **The terms of the first family, of the scale `j`**, for the base points `z ∈ Λ_j^{∼-1}`: for
`j < n` the far ones, `d_j(X) > D_*(□_z)` with the cell `□_z` of `z`, as the others belong to the
cell terms, and for `j = n` all of them (Core `def:lower-cells`(ii), `def:left-behind`). -/
def regularIndices (j : ℕ) (hj : j ≤ C.k) :
    Finset (Σ _ : (C.cells j hj).Idx, Finset (C.pi j hj).Idx) :=
  ((C.cells j hj).pointsIn (ℓ.innerΛ j hj)).sigma fun z ↦
    if j < n then ℓ.farDomains hj (C.pointCube j hj (C.pi j hj) z) z else ℓ.baseDomains hj z

open Classical in
/-- **The terms of the scale `j + 1`** of an effective action. -/
def scaleTerms (j : Fin n) : Finset (TermIndex C) :=
  (if (j : ℕ) + 1 < n then univ.image (.cell (j + 1) (ℓ.succ_le_k j)) else ∅) ∪
  (regularIndices ℓ (j + 1) (ℓ.succ_le_k j)).image (fun q ↦ .regular _ (ℓ.succ_le_k j) q.1 q.2) ∪
  (((C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j))).sigma
    fun z ↦ ℓ.baseDomains (ℓ.succ_le_k j) z).image (fun q ↦ .second _ (ℓ.succ_le_k j) q.1 q.2) ∪
  univ.image (.coupling (j + 1) (ℓ.succ_le_k j)) ∪
  (T.rDomains ℓ j).image (.rTerm (j + 1) (ℓ.succ_le_k j)) ∪
  (ℓ.boundaryDomains j).image (.boundary (j + 1) (ℓ.succ_le_k j))

open Classical in
/-- **The set `𝒯` of the terms of an effective action other than the action** (Core
`def:left-behind`), with the relic terms. -/
def terms : Finset (TermIndex C) :=
  univ.biUnion (T.scaleTerms ℓ) ∪
    ℓ.relics.attach.image fun r ↦ .relic r.1 (ℓ.relic_scale_le_k r.2)

/-- The sum over the terms of one scale, kind by kind. -/
theorem sum_scaleTerms (j : Fin n) (f : TermIndex C → ℂ) :
    ∑ i ∈ T.scaleTerms ℓ j, f i =
      (if (j : ℕ) + 1 < n then ∑ Q, f (.cell (j + 1) (ℓ.succ_le_k j) Q) else 0) +
      ∑ q ∈ regularIndices ℓ (j + 1) (ℓ.succ_le_k j), f (.regular _ (ℓ.succ_le_k j) q.1 q.2) +
      ∑ z ∈ (C.cells (j + 1) (ℓ.succ_le_k j)).pointsIn (ℓ.innerΛ (j + 1) (ℓ.succ_le_k j)),
        ∑ X ∈ ℓ.baseDomains (ℓ.succ_le_k j) z, f (.second _ (ℓ.succ_le_k j) z X) +
      ∑ z, f (.coupling (j + 1) (ℓ.succ_le_k j) z) +
      ∑ X ∈ T.rDomains ℓ j, f (.rTerm (j + 1) (ℓ.succ_le_k j) X) +
      ∑ X ∈ ℓ.boundaryDomains j, f (.boundary (j + 1) (ℓ.succ_le_k j) X) := by
  classical
  unfold scaleTerms
  rw [sum_union, sum_union, sum_union, sum_union, sum_union]
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · congr 1
            · split_ifs
              · exact sum_image fun _ _ _ _ h ↦ by cases h; rfl
              · rfl
            · exact sum_image fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl
          · rw [sum_image fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl, sum_sigma]
        · exact sum_image fun _ _ _ _ h ↦ by cases h; rfl
      · exact sum_image fun _ _ _ _ h ↦ by cases h; rfl
    · exact sum_image fun _ _ _ _ h ↦ by cases h; rfl
  all_goals
    refine disjoint_left.2 fun i hi hi' ↦ ?_
    split_ifs at hi <;> aesop

/-- The scale of a term, and `0` for a relic term. -/
def _root_.CoreLean.WilsonLoop.TermIndex.scale : TermIndex C → ℕ
  | .cell j _ _ | .regular j _ _ _ | .second j _ _ _ | .coupling j _ _ | .rTerm j _ _
  | .boundary j _ _ => j
  | .relic _ _ => 0

theorem scale_of_mem_scaleTerms {j : Fin n} {i : TermIndex C} (hi : i ∈ T.scaleTerms ℓ j) :
    i.scale = j + 1 := by
  unfold scaleTerms at hi
  split_ifs at hi <;> aesop (add norm TermIndex.scale)

/-- The sum over all the terms. -/
theorem sum_terms (f : TermIndex C → ℂ) : ∑ i ∈ T.terms ℓ, f i =
    ∑ j, ∑ i ∈ T.scaleTerms ℓ j, f i +
      ∑ r ∈ ℓ.relics.attach, f (.relic r.1 (ℓ.relic_scale_le_k r.2)) := by
  classical
  rw [terms, sum_union, sum_biUnion, sum_image]
  · exact fun r _ r' _ h ↦ Subtype.ext (by cases r; cases r'; cases h; rfl)
  · exact fun j _ j' _ hne ↦ disjoint_left.2 fun i hi hi' ↦ hne (Fin.ext (by
      have := (T.scale_of_mem_scaleTerms ℓ hi).symm.trans (T.scale_of_mem_scaleTerms ℓ hi')
      omega))
  · refine disjoint_left.2 fun i hi hi' ↦ ?_
    obtain ⟨j, -, hj⟩ := mem_biUnion.1 hi
    obtain ⟨r, -, rfl⟩ := mem_image.1 hi'
    exact absurd (T.scale_of_mem_scaleTerms ℓ hj) (by simp [TermIndex.scale])

/-- **The terms add up to the effective action less the action and the constant, with the relic
part** (Core, the text after `def:lower-cells`: "the terms of the definition, with those at scale
`n`, add up to the exponent of the term less the action and the number"). -/
theorem sum_termAt (U : Config N C.size) (F : ScaleForms N C.size) (p : P)
    (h : ScaleForms N C.size) :
    ∑ i ∈ T.terms ℓ, T.termAt D ℓ a hG i (.ofCurrent a hG U F p h) =
      T.regularPart D ℓ a hG U + T.rPart ℓ a hG U + T.boundaryPart ℓ a hG U F p h +
        T.relicPart ℓ a hG U F p h := by
  classical
  rw [sum_terms]
  refine congrArg₂ (· + ·) ?_ rfl
  rw [regularPart, rPart, boundaryPart, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_scaleTerms]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ rfl) rfl
  have hj := ℓ.succ_le_k j
  -- the second family
  have h₂ : ∑ z ∈ (C.cells (j + 1) hj).pointsIn (ℓ.innerΛ (j + 1) hj),
      ∑ X ∈ ℓ.baseDomains hj z,
        T.termAt D ℓ a hG (.second (j + 1) hj z X) (.ofCurrent a hG U F p h) =
      ∑ z ∈ (C.cells (j + 1) hj).pointsIn (ℓ.innerΛ (j + 1) hj),
        ((D.Ec (j + 1) hj).sumIn a hG (ℓ.Λ (j + 1)) U z -
          (D.Ec (j + 1) hj).sumIn a hG (ℓ.Λ (j + 1)) 1 z) :=
    sum_congr rfl fun z _ ↦ sum_sub_distrib _ _
  by_cases hjn : (j : ℕ) + 1 < n
  · rw [T.regularSummand_eq_sum_cellTerm D ℓ a hG hj U, h₂, ite_eq_left hjn, sub_eq_add_neg,
      ← sum_neg_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl ?_) rfl)
      (sum_congr rfl fun z _ ↦ ?_)
    · rw [regularIndices, sum_sigma, ← sum_fiberwise _ (C.pointCube (j + 1) hj (C.pi (j + 1) hj))]
      refine sum_congr rfl fun Q _ ↦ ?_
      simp only [CubeGrid.mem_sites]
      refine sum_congr rfl fun z hz ↦ ?_
      rw [ite_eq_left hjn,
        show C.pointCube (j + 1) hj (C.pi (j + 1) hj) z = Q from (mem_filter.1 hz).2]
      rfl
    · simp only [termAt, DensityCouplings.couplingCoeff, ite_eq_left hjn]
      rfl
  · have hnum : 2 ≤ (C.cells (j + 1) hj).num := C.two_le_cellNum _
    rw [h₂, ite_eq_right hjn, zero_add, regularIndices, sum_sigma,
      CubeGrid.weightedAction_eq_sum_hat hnum (T.cutoff (j + 1)) U, mul_sum,
      sub_eq_add_neg, ← sum_neg_distrib, sum_add_distrib]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (sum_congr rfl fun z _ ↦ ?_) rfl)
      (sum_congr rfl fun z _ ↦ ?_)
    · rw [ite_eq_right hjn]
      exact sum_sub_distrib _ _
    · simp only [termAt, DensityCouplings.couplingCoeff, ite_eq_right hjn]
      rfl

/-! ### The terms of two actions -/

/-- **A term is defined at an argument**: the pairs which it reads lie in the sets `𝔘` of the first
family and `𝔓` of the second one, or the argument lies in the domain of the term.  The action is
defined everywhere. -/
def IsTermDefinedAt (𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)) :
    TermIndex C → TermArgument N C.size P → Prop
  | .cell j hj Q, A => ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites Q),
      (C.cells j hj).centre z ∈ ℓ.innerΛ j hj → ∀ X ∈ ℓ.nearDomains hj Q z, A.pairOn _ ∈ 𝔘 j hj X
  | .regular j hj _ X, A => A.pairOn _ ∈ 𝔘 j hj X
  | .second j hj _ X, A => A.pairOn _ ∈ 𝔓 j hj X
  | .coupling _ _ _, _ => True
  | .rTerm j hj X, A => A.pairOn _ ∈ (T.R j hj).domain X
  | .boundary j hj X, A => (A.pairOn _, A.rotation, fun i : Fin j ↦ A.boundary (i + 1)) ∈
      (T.B j hj).domain X A.fields A.pending
  | .relic r hr, A => (A.pairOn _, A.rotation, fun i : Fin r.1 ↦ A.boundary (i + 1)) ∈
      (T.relic r hr).term.domain {(T.relic r hr).cube} A.fields A.pending

/-- **The terms of two actions with one index are the same function of a pair** (Core
`def:left-behind`): they have the same value at every argument at which both are defined. -/
def IsSameTerm (𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj)) (i : TermIndex C) : Prop :=
  ∀ A, T.IsTermDefinedAt ℓ 𝔘 𝔓 i A → T'.IsTermDefinedAt ℓ' 𝔘 𝔓 i A →
    T.termAt D ℓ a hG i A = T'.termAt D ℓ' a hG i A

variable (𝔘 𝔓 : (j : ℕ) → (hj : j ≤ C.k) → PairSets N (C.pi j hj))

variable {T T' ℓ ℓ' a hG 𝔘 𝔓} in
theorem IsSameTerm.symm {i : TermIndex C} (h : T.IsSameTerm T' D ℓ ℓ' a hG 𝔘 𝔓 i) :
    T'.IsSameTerm T D ℓ' ℓ a hG 𝔘 𝔓 i := fun A h₁ h₂ ↦ (h A h₂ h₁).symm

/-- A regular term is one function for the two labels, since the density gives the family. -/
theorem isSameTerm_regular {j : ℕ} (hj : j ≤ C.k) (z : (C.cells j hj).Idx)
    (X : Finset (C.pi j hj).Idx) : T.IsSameTerm T' D ℓ ℓ' a hG 𝔘 𝔓 (.regular j hj z X) :=
  fun _ _ _ ↦ rfl

/-- So is a term of the second family. -/
theorem isSameTerm_second {j : ℕ} (hj : j ≤ C.k) (z : (C.cells j hj).Idx)
    (X : Finset (C.pi j hj).Idx) : T.IsSameTerm T' D ℓ ℓ' a hG 𝔘 𝔓 (.second j hj z X) :=
  fun _ _ _ ↦ rfl

/-- **`𝐑`-terms which are the same in the sense of Core `def:local-density`(L) are the same
function.** -/
theorem isSameTerm_rTerm {j : ℕ} (hj : j ≤ C.k) {X : Finset (C.pi j hj).Idx}
    (h : (T.R j hj).SameTermAt (T'.R j hj) X) :
    T.IsSameTerm T' D ℓ ℓ' a hG 𝔘 𝔓 (.rTerm j hj X) := fun _ _ _ ↦ by
  obtain ⟨hs, h⟩ := h
  exact congrArg₂ (· - ·) (h _).2 (h _).2

/-- **Cell terms are the same function if the layers, the near domains, the base points and the
cutoffs at the cell are**, as for a cell far from the components (Core `def:lower-cells`(ii)). -/
theorem isSameTerm_cell {j : ℕ} (hj : j ≤ C.k) {Q : (C.pi j hj).Idx}
    (hz : ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites Q),
      ((C.cells j hj).centre z ∈ ℓ.innerΛ j hj ↔ (C.cells j hj).centre z ∈ ℓ'.innerΛ j hj) ∧
        ℓ.nearDomains hj Q z = ℓ'.nearDomains hj Q z ∧
        T.cutoff j * (C.cells j hj).hat z = T'.cutoff j * (C.cells j hj).hat z) :
    T.IsSameTerm T' D ℓ ℓ' a hG 𝔘 𝔓 (.cell j hj Q) := fun _ _ _ ↦
  sum_congr rfl fun z hzQ ↦ by
    obtain ⟨h₁, h₂, h₃⟩ := hz z hzQ
    simp only [h₁, h₂, h₃]

open Classical in
/-- **The set `𝒯_old ∩ 𝒯_new`** (Core `def:left-behind`): the indices of terms of both actions
which are the same function of a pair. -/
def commonTerms : Finset (TermIndex C) :=
  (T.terms ℓ ∩ T'.terms ℓ').filter (T.IsSameTerm T' D ℓ ℓ' a hG 𝔘 𝔓)

open Classical in
/-- **The set `𝒯_old \ 𝒯_new`** (Core `def:left-behind`): the terms of the first action which are
not terms of the second one.  With the two actions exchanged it is `𝒯_new \ 𝒯_old`. -/
def ownTerms : Finset (TermIndex C) := T.terms ℓ \ T.commonTerms T' D ℓ ℓ' a hG 𝔘 𝔓

theorem commonTerms_subset : T.commonTerms T' D ℓ ℓ' a hG 𝔘 𝔓 ⊆ T.terms ℓ := by
  classical
  exact (filter_subset _ _).trans inter_subset_left

/-- The common terms do not depend on the order of the two actions. -/
theorem commonTerms_comm :
    T.commonTerms T' D ℓ ℓ' a hG 𝔘 𝔓 = T'.commonTerms T D ℓ' ℓ a hG 𝔘 𝔓 := by
  classical
  ext i
  simp only [commonTerms, mem_filter, mem_inter]
  exact ⟨fun h ↦ ⟨h.1.symm, h.2.symm⟩, fun h ↦ ⟨h.1.symm, h.2.symm⟩⟩

/-- The terms of an action are the common ones and its own. -/
theorem sum_commonTerms_add_sum_ownTerms (f : TermIndex C → ℂ) :
    ∑ i ∈ T.commonTerms T' D ℓ ℓ' a hG 𝔘 𝔓, f i + ∑ i ∈ T.ownTerms T' D ℓ ℓ' a hG 𝔘 𝔓, f i =
      ∑ i ∈ T.terms ℓ, f i := by
  classical
  rw [ownTerms, add_comm]
  exact sum_sdiff (T.commonTerms_subset T' D ℓ ℓ' a hG 𝔘 𝔓)

/-! ### Gauge invariance -/

/-- **The families are invariant under `u` at the pairs which a term reads.**  For a transformation
`u` with values in `G` this is a clause of the classes of the families (Core
`def:regular-terms`(ii), `def:derived-terms`(ii), `def:other-terms`(i), (ii)).  For a complex `u`
it is a hypothesis wherever it is used: it is proved so far only for the regular and the cell terms
and a `u` with values in `G`. -/
def IsFamilyInvariantAt (u : Site C.size → GLN) : TermIndex C → TermArgument N C.size P → Prop
  | .cell j hj Q, A => ∀ z ∈ (C.cells j hj).pointsIn ((C.pi j hj).sites Q),
      (C.cells j hj).centre z ∈ ℓ.innerΛ j hj → ∀ X ∈ ℓ.nearDomains hj Q z,
        D.E j hj X ((A.pairOn _).gauge u) z = D.E j hj X (A.pairOn _) z
  | .regular j hj z X, A => D.E j hj X ((A.pairOn _).gauge u) z = D.E j hj X (A.pairOn _) z
  | .second j hj z X, A => D.Ec j hj X ((A.pairOn _).gauge u) z = D.Ec j hj X (A.pairOn _) z
  | .coupling _ _ _, _ => True
  | .rTerm j hj X, A => T.R j hj X ((A.pairOn _).gauge u) = T.R j hj X (A.pairOn _)
  | .boundary j hj X, A => T.B j hj X ((A.pairOn _).gauge u) A.fields A.pending (u * A.rotation)
      (adForms u fun i ↦ A.boundary (i + 1)) =
        T.B j hj X (A.pairOn _) A.fields A.pending A.rotation fun i ↦ A.boundary (i + 1)
  | .relic r hr, A => (T.relic r hr).term {(T.relic r hr).cube} ((A.pairOn _).gauge u) A.fields
      A.pending (u * A.rotation) (adForms u fun i ↦ A.boundary (i + 1)) =
        (T.relic r hr).term {(T.relic r hr).cube} (A.pairOn _) A.fields A.pending A.rotation
          fun i ↦ A.boundary (i + 1)

variable {T D ℓ} in
/-- **A term has one value at an argument and at its transform** (Core `def:term-pieces`(iii): "by
the invariance of the term this is its value at the configuration …"), if its families are
invariant there; the part of the action is invariant under every complex transformation.  By this
a term may be read at the pair `(c₁, J(c₁))` of the third configuration in the place of the
representative `(R, 𝕁_R)`, and a cell term at the minimiser `c^♮` in the place of `W^♮`. -/
theorem termAt_gauge {u : Site C.size → GLN} {i : TermIndex C} {A : TermArgument N C.size P}
    (h : T.IsFamilyInvariantAt D ℓ u i A) :
    T.termAt D ℓ a hG i (A.gauge u) = T.termAt D ℓ a hG i A := by
  cases i with
  | cell j hj Q =>
    refine sum_congr rfl fun z hz ↦ congrArg₂ (· - ·) ?_
      (congrArg _ (weightedAction_gauge _ A.config u))
    split_ifs with hzΛ
    · exact sum_congr rfl fun X hX ↦ congrArg (· - _) (h z hz hzΛ X hX)
    · rfl
  | regular j hj z X => exact congrArg (· - _) h
  | second j hj z X => exact congrArg (· - _) h
  | coupling j hj z =>
    exact congrArg Neg.neg (congrArg _ (weightedAction_gauge _ A.config u))
  | rTerm j hj X => exact congrArg (· - _) h
  | boundary j hj X => exact h
  | relic r hr => exact h

variable {D} in
/-- **For a transformation with values in `G` the regular terms are invariant** at the pairs of the
sets of the family (Core `def:regular-terms`(ii)). -/
theorem isFamilyInvariantAt_regular {j : ℕ} {hj : j ≤ C.k} {E₀ κ : ℝ}
    (hE : (D.E j hj).IsRegular G (𝔘 j hj) E₀ κ) {X : Finset (C.pi j hj).Idx}
    (hX : X ∈ Cubes.domains (C.pi j hj).num) {z : (C.cells j hj).Idx}
    (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X)) {u : Site C.size → GLN}
    (hu : ∀ x, u x ∈ G.carrier) {A : TermArgument N C.size P} (hA : A.pairOn _ ∈ 𝔘 j hj X) :
    T.IsFamilyInvariantAt D ℓ u (.regular j hj z X) A :=
  hE.gauge_invariant X hX z hz _ hA u hu

variable {D} in
/-- **For a transformation with values in `G` a cell term is invariant** at the arguments at which
it is defined (Core `def:regular-terms`(ii), `def:lower-cells`(i)). -/
theorem isFamilyInvariantAt_cell {j : ℕ} {hj : j ≤ C.k} {E₀ κ : ℝ}
    (hE : (D.E j hj).IsRegular G (𝔘 j hj) E₀ κ) {Q : (C.pi j hj).Idx} {u : Site C.size → GLN}
    (hu : ∀ x, u x ∈ G.carrier) {A : TermArgument N C.size P}
    (hA : T.IsTermDefinedAt ℓ 𝔘 𝔓 (.cell j hj Q) A) :
    T.IsFamilyInvariantAt D ℓ u (.cell j hj Q) A := fun z hz hzΛ X hX ↦ by
  obtain ⟨hconn, hzX, -, -⟩ := Label.mem_nearDomains.1 hX
  exact hE.gauge_invariant X (Cubes.mem_domains.2 hconn) z (CubeGrid.mem_pointsIn.2 hzX) _
    (hA z hz hzΛ X hX) u hu

end TermAction

end

end CoreLean.WilsonLoop
