module

public import CoreLean.WilsonLoop.Proof.DressedLoop
public import CoreLean.WilsonLoop.Proof.HistoryVolume
public import CoreLean.WilsonLoop.Proof.StepNeighbourhood
public import CoreLean.WilsonLoop.Proof.StepRemainder

/-!
# The class of dressed loops — [WL] `def:dressed-loop`

The clauses (i)–(vii) of [WL] `def:dressed-loop` on the objects of a dressed loop
(`DressedLoopForm`, `Proof/DressedLoop.lean`), and the class of dressed loops of a step: a function
on the fields of a term is a dressed loop if it is the value `eq:dressed-loop` of objects which
satisfy the clauses.

## Main definitions

* `TermGroup.comparisonRegion`, `TermGroup.insertionDeviation`, `TermGroup.stepReachIndex`,
  `TermGroup.extent`, `TermGroup.Embeds`, `TermGroup.sizeWeight`: the notions of
  `Proof/ComparisonRegion.lean` for the groups of a term, with the radii `C_box M (t + 1)`.
* `DressedLoopForm.IsDeviationSpecies`, `DressedLoopForm.IsWrappingSpecies`,
  `DressedLoopForm.IsCrossSpecies`: the species of the regular groups ([WL] (ii)), with the groups
  `deviationGroups 𝔫`, `wrappingGroups 𝔫` at a traversal and `crossGroups j` made at a step.
* `DressedLoopForm.wrappingWeight`, `DressedLoopForm.crossWeight`: the weighted norms
  `e^{θ + ν σ + ν_e ext} ‖Y_W‖` and `e^{θ + (15/16) ν σ} ‖Y_W‖` of the wrapping and the cross
  species.
* `DressedLoopForm.ordinaryBoundGroups`, `DressedLoopForm.ordinaryInsertionWeight`: the regular
  groups which are not cross groups at a traversal, and the part of `ν^{(k)}_𝔫` over them.
* `DressedLoopForm.attachedFamilyWeight`: the weight `Π_{D ∈ 𝔅} e^{θ(D)} ‖Y_D‖` of a family of
  attached groups (`eq:carry-product`).
* `DressedLoopForm.insertionSup`, `DressedLoopForm.stepNorm`: the supremum of an insertion over a
  set of pairs, and `‖Y_W‖_{(k)}`, that over the space of the step ([WL] (vii)).
* `TermGroup.IsMadeAt`, `DressedLoopForm.productionSize`, `DressedLoopForm.productionWeight`: a
  group made at the step `k` at a traversal of the step or a cube of `π_k`, the size
  `S_W = ‖Y_W‖_{(k)} + |c_W|` at the production and `e^{θ + ν σ + ν_e ext} S_W ℓ_W`
  ([WL] (vii)).
* `DressedLoopForm.IsDressedCore` collects the common clauses of `def:dressed-loop` for the
  constants and bounds of `Proof/DressedLoopBounds.lean`. `DressedLoopForm.IsDressed` adds the
  insertion domain conditions and `eq:covariance-law` for all gauge transformations.
* `CoreLean.WilsonLoop.IsDressedLoop`: a function on the fields of a term is a dressed loop of
  the step `k`: it is the value of a form with the clauses on the support of the term.
* `DressedLoopForm.leading`: the form without groups.

## Main statements

* `TermGroup.exists_stepReachIndex_le`: **[WL] `prop:carried-real`(ii)**, the reach of a group
  decreases from a step to the next.
* `DressedLoopForm.IsDressedCore.norm_interaction_le` bounds `|Q_k(𝔅)|` by `Π_{W ∈ 𝔅} e^{θ(W)}`
  from the incompatible cluster sums in [WL] `def:dressed-loop`(i).
* In `DressedLoopForm.IsDressedCore`, `enorm_insertionAt_le_stepNorm` and
  `enorm_insertion_le_stepNorm_of_mem_stepNbhd` bound insertions at the backgrounds and on
  `𝒮_k(U)` by the supremum over the space of the step. The bounds `tsum_stepNorm_made_le`,
  `tsum_stepNorm_cross_made_le` and `tsum_stepNorm_wrapping_made_le` use `ℓ_W ≥ 1` and
  `S_W ≥ ‖Y_W‖_{(k)}` in `eq:production-clause` and `eq:species-production`, as in
  `prop:carried-real` and `lem:cross-wrapping`.

## Implementation notes

* **What is formalised of the clauses.**  `IsDressed` holds the absolute convergence of the sum
  over the families, clause (i) (the interactions), the part of clause (iii) which does not refer to
  the space of the step (the insertion of `W` is a function of the pair `(U, J(U))` on the
  dependence set `X^+_W` and of the outer variables, defined on a gauge invariant set `𝒟_W` which
  contains the pairs of the backgrounds of the term and the reference data, and covariant there,
  `eq:covariance-law`), clause (iv) with the bounds `eq:scalar-bounds` (`|E_const,k|` and the local
  terms, for the numbers `DressedLoopBounds` which the statements about the run form from
  `eq:step-remainder` and `eq:class-parameters`, `Proof/StepRemainder.lean`), and the geometric part
  of clause (vii) (connected domains; incompatible groups have domains which meet).  Of clause
  (ii) it holds `eq:insertion-bound` for the regular groups which are not cross groups (the
  deviation and the wrapping species) and the atoms first attached in the ordinary step `k`, with
  the four terms of [WL] (`insertionBound`), that there are no attached groups on the term without
  large-field regions, and, for the deviation species, the per-insertion bound `eq:per-insertion`
  by the deviation `eq:insertion-deviation` of the background in the comparison regions
  (`InsertionGroup.comparisonRegion`, `Proof/ComparisonRegion.lean`) with the tails
  `eq:tail-clause`, from which `lem:tail-to-sum` gives the first term of `eq:insertion-bound` with
  its weights (`Proof/DressedLoopTail.lean`), the weighted bound of the wrapping species by the
  last term of `eq:insertion-bound`, and the cross bound `eq:cross-bound` of the cross species made
  at each step `j ≤ k` (with the rate `λ = 15/16`, `crossSizeRate`).  Of (vii) it holds
  `eq:sup-clause` for the deviation species on the term without large-field regions, with the
  supremum over a space of the step which is data of the form (`DressedLoopForm.stepSpace`),
  required to contain the backgrounds of the term, the reference data, and the sets `𝒮_k(U)` of
  `eq:space-of-step` about the real configurations of the step (`CoreTerm.stepNbhdPoints`,
  `Proof/StepNeighbourhood.lean`), on which the estimates of Schwarz are made, and the bounds
  `eq:production-clause`, `eq:species-production` of the groups made at the step `k`, with the
  numbers `c_W` subtracted at the production which are data of the form
  (`DressedLoopForm.subtracted`).  Of the attached groups it holds the bound `eq:carry-product` of
  their families, which [WL] proves at every step (`prop:old-regions`(iv), Supplement
  `S-prop:attached`(ii)) and reads in `lem:term-bound`, in the form in which `lem:term-bound` reads
  it, at the fields of the support with the norms `e^{θ(D)} ‖Y_D‖` there
  (`DressedLoopForm.attachedFamilyWeight`), which the weighted masses `μ_k(D)` of
  `eq:attached-mass` bound; and of the local terms, besides `eq:scalar-bounds`, their cost per cube
  of side `M R_n` of the region of large fields (Supplement `S-prop:attached`(iii) as the proof of
  `lem:term-bound` reads it).  Not yet formalised,
  each a debt (ledger): of (ii), the definition of the regular, attached and atom groups (interior
  groups, `𝒩_j`, the members of a group), of which the form records only the sets, the descent of
  the groups (the cross bound is stated for the cross groups made at the step `j`, which [WL]
  states for those which descend from them), the bounds of the weighted masses `μ_k(D)` of the
  attached groups (`eq:attached-mass`, `eq:carry-product` with them, which the steps of the
  induction read, and `S-prop:attached`(i)), which need the space of the step; the
  definition of the space of the step (the points of the constructions of the term: the pairs
  whose restrictions to the domains of the term lie in the sets `𝔈_k(Y; θρ^♯)` of Core
  `def:evaluation-pairs`, with the anchor conditions of the relic regions and the bound
  `(7/8) 𝔯_k L^{-k}` of the complex part; the Core's roots and admissible domains of these sets are
  still parameters, ledger #89), so that `lem:space-inclusion`(ii) cannot yet be stated, the
  holomorphy of (iii) on it and on the sets `𝒮_n(U)`, and `eq:insertion-bound` there; the
  definition of the numbers `c_W` by the small-field map of the step (`sec:small-field-map`); and
  the torus consistency (vi). The clauses bound the size of the dressed loop on every term
  (`Proof/LargeFieldTermBound.lean`). The induction reads further inputs, and the gauge law for
  groups bound to components of the second class is stronger here (`sec:old-regions`). Clause (v)
  (uniformity) is the order of quantifiers in the statements of `Proof/DressedLoopRun.lean`.
* **Sizes.**  The size `σ(W)` of a group is data of the group (`TaggedGroup.size`, `σ(W) ≥ 1`),
  fixed at the step at which it is made, and the clauses weight the groups with it.  The bound
  `#_j(X_W) + n_j(W)/M ≤ u_⋆ σ(W)` of (vii) is the clause `geomSize_le`, with [WL]'s unit constant
  `u_⋆ = 2⁸ K_D Λ_*` (`unitConstant`); the groups of an ordinary step have the size
  `#_j(X_W) + n_j(W)/M` and satisfy it with `u_⋆ = 1`, those which the `𝐑`-operation makes need
  `u_⋆` (Supplement `S-eq:operation-group-size`).
* **Clause (ii).**  A traversal `𝔫 = (c, m)` of the step `k` is the run of `L^k` fine bonds of the
  loop `γ_c` at the positions `p` with `⌊p / L^k⌋ = m`, and `W ∋ 𝔫` if `𝔫` is one of the traversals
  of the step `k` of the positions of the intervals of `W` (`InsertionGroup.traversalsAt`).  The
  distances are fine `ℓ^∞`-distances divided by `L^k` (`Proof/DeviationQuantity.lean`).  The sum
  `ν_𝔫` runs over the regular groups which are not cross groups (a regular cross group belongs to
  the cross species; [WL]: a cross group one of whose constituents is attached is itself
  attached) and over the atoms of the step `k` (`DressedLoopForm.atoms`).  The atoms and the
  attached groups are data of the form: [WL] defines them from the regions of the term and the
  members of the groups, which `InsertionGroup` does not record; the clause constrains them only
  by the fields of `IsDressed` (a debt of the gate).  The collar of the marks has `2𝗊_k` layers,
  with [WL]'s range `𝗊_k` of the step or a bound of it (`DressedLoopBounds.collarRange`; the run
  takes `⌊R_k/8⌋ + 1`, `cubeRange`), a number of the bounds at the step since
  `𝗊_k = ⌈(r_m + R_K + 1)/M⌉` (`stepRange`, `lem:regions`(iii)) grows with the range `r_m` of
  the mean of the step as the coupling tends to `0`.
* **The gate.**  Until the open clauses are formalised (the remaining bounds of (ii), the
  holomorphy of (iii), the torus consistency (vi) and the remaining bounds of (vii)), no
  analytic conclusion (a bound on a dressed loop, on the numerator or on the step factors) may take
  `IsDressedLoop`, `DressedLoopForm.IsDressed`, `ParameterConstants.TubeSetting.IsDressedAt` or
  `ParameterConstants.TubeSetting.IsEnsembleDressedAt` as a hypothesis: it would rest on a class
  which does not yet carry the bounds which make [WL]'s conclusions true.
  The exceptions are the conclusions which read only clauses which are present: on the terms
  without large fields, which have no attached groups, and the bound of the size of the dressed
  loop on every term ([WL] `lem:term-bound`, `Proof/LargeFieldTermBound.lean`), which reads the
  interactions (i), the regular groups through `eq:insertion-bound` and `eq:cross-bound`, the
  families of attached groups through `eq:carry-product`, and the scalar parts (iv).
  `ParameterConstants.TubeSetting.exists_stoppingTermsData_of_isDressed` uses it: its hypothesis is
  explicitly on the terms with `Label.NoLargeFields` only, and of the class it reads only
  `IsDressed.norm_constant_le` (`eq:scalar-bounds`) and `IsDressed.localTerm_eq_zero`.
  `ZeroCouplingSetting.WLConstruction.IsDressedAtStopping.exists_trivialTermBound` (the bounds on
  the term `ℓ₀`) uses it for `IsEnsembleDressedAt`: through that theorem and
  `ParameterConstants.ChainRunSetting.exists_norm_familySum_stoppingIndex_le`, whose hypothesis is
  `Label.NoLargeFields` too, it reads the class only on terms whose set of attached groups is empty
  (`IsDressed.attached_eq_empty`).
* **The local terms** ([WL] (iv)) are indexed by the clusters of the reference gas of the step `j`
  which contain a group that is not interior on the term (`sec:old-regions`: a domain cube in the
  collar `𝒩_m` of `2 q_m` layers of cubes of `π_m` about `Λ_m^c`, or a member of an earlier
  generation not interior at its own step; the regions have lifetimes).  Interior groups are not
  yet defined in Lean, so the clause asks only that there be no local terms on the term without
  large-field regions (`IsDressed.localTerm_eq_zero`); the indexing "near the large-field region"
  is a debt.  The indices are multisets of groups of the step, not tied to the reference gas.
* **The form holds on the support.**  `IsDressedLoop` asks the identity `eq:dressed-loop` at the
  fields at which the integrand of the term does not vanish, where the factor of a term of the
  numerator is defined (`ParameterConstants.TubeSetting.carriedLoop_eq_div`).

## References

* [WL] `def:dressed-loop`, `eq:insertion-bound`, `eq:per-insertion`, `eq:tail-clause`,
  `eq:cross-bound`, `eq:sup-clause`, `eq:production-clause`, `eq:species-production`,
  `prop:carried-real`, `lem:cross-wrapping`.
-/

@[expose] public section

open Finset PiTensorProduct

open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ}

variable {k : ℕ} (t : CoreTerm C G k) {κ : Type*} [DecidableEq κ] {d : κ → ℕ}
  (π : ∀ c, UnitaryRep G (d c))
  (γ : κ → List (Bond C.size))

/-! ### The comparison regions of the groups of a term -/

namespace TermGroup

variable {κ : Type*} {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k ≤ C.k} (W : TermGroup C γ hk)

/-- The fine length `L^j` of a traversal of the step of a group is the side `M L^j` of its grid
divided by `M`. -/
theorem termGroupScale_eq_side_div : termGroupScale W = (C.groupGrid hk W.1).side / C.M := by
  rw [CubeSystem.pi_side, CubeSystem.M, Nat.mul_div_cancel_left _ (pow_pos C.L_pos _)]

variable [DecidableEq κ]

/-- The traversals of the step of a group which meet it are those of `L^j` fine bonds. -/
theorem traversals_eq_traversalsAt : W.2.traversals C.M = W.2.traversalsAt (termGroupScale W) := by
  rw [termGroupScale_eq_side_div, InsertionGroup.traversals_eq_traversalsAt]

/-- **The comparison region of a group** at a traversal of its step
(`InsertionGroup.comparisonRegion`), with the radii `R_t = C_box M (t + 1)` of [WL]. -/
def comparisonRegion (𝔪 : κ × ℕ) : Finset (Site C.size) :=
  W.2.comparisonRegion C.M (boxConstant * C.M) 𝔪

/-- **The deviation of the background at a group** `Dev_𝔪(W; U)` ([WL] `eq:insertion-deviation`;
`InsertionGroup.insertionDeviation`). -/
def insertionDeviation (𝔪 : κ × ℕ) (U : GField G C.size) : ℝ :=
  W.2.insertionDeviation C.M (boxConstant * C.M) 𝔪 U

/-- **The reach of a group at a traversal of a later step** `t^{(k)}_𝔫(W)`, for a traversal of
`s'` fine bonds (`InsertionGroup.stepReachIndex`). -/
def stepReachIndex (s' : ℕ) (𝔫 : κ × ℕ) : ℕ :=
  W.2.stepReachIndex C.M (boxConstant * C.M) s' 𝔫

/-- **The extent of a group** `ext(W)` (`InsertionGroup.extent`). -/
def extent : ℝ :=
  W.2.extent C.M (boxConstant * C.M)

/-- **A group embeds in the torus** (`InsertionGroup.Embeds`), with the smallest period `N^{(j)}`
of the torus in the units of the step `j` of the group. -/
def Embeds : Prop :=
  W.2.Embeds C.M (boxConstant * C.M) (C.cellNum ((W.1 : ℕ) + 1))

/-- **The weight of the size and the extent of a group** `ν σ(W) + ν_e ext(W)` ([WL]
`def:dressed-loop`(ii)), with the extent rate `ν_e = ν/(2 C_box Λ_*)`, both taken at the step at
which `W` was made. -/
def sizeWeight (ν Λ : ℝ) : ℝ :=
  ν * W.2.size + extentRate ν Λ * W.extent

theorem sizeWeight_nonneg {ν Λ : ℝ} (hν : 0 ≤ ν) (hΛ : 0 ≤ Λ) : 0 ≤ W.sizeWeight ν Λ := by
  have := W.2.extent_nonneg C.M (boxConstant * C.M)
  have := W.2.size_nonneg
  unfold sizeWeight extent extentRate
  positivity

/-- **A group made at the step `k` is at a place** `p` ([WL] `def:dressed-loop`(vii)): the places
are the traversals `𝔫` of the step `k` (`Sum.inl 𝔫`) and the cubes `q` of `π_k` (`Sum.inr q`); a
group made at the step `k` is at a traversal in one of its intervals, and at a cube contained in
its domain `X_W`. -/
def IsMadeAt (p : (κ × ℕ) ⊕ (C.pi k hk).Idx) : Prop :=
  (W.1 : ℕ) + 1 = k ∧ p.elim (fun 𝔫 ↦ 𝔫 ∈ W.2.traversalsAt (C.L ^ k))
    fun q ↦ (C.pi k hk).sites q ⊆ (C.groupGrid hk W.1).unionSites W.2.domain

@[simp]
theorem isMadeAt_inl_iff (𝔫 : κ × ℕ) :
    W.IsMadeAt (.inl 𝔫) ↔ (W.1 : ℕ) + 1 = k ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k) :=
  Iff.rfl

@[simp]
theorem isMadeAt_inr_iff (q : (C.pi k hk).Idx) :
    W.IsMadeAt (.inr q) ↔
      (W.1 : ℕ) + 1 = k ∧ (C.pi k hk).sites q ⊆ (C.groupGrid hk W.1).unionSites W.2.domain :=
  Iff.rfl

/-- **The reach decreases from a step to the next** ([WL] `def:dressed-loop`(ii)): a traversal
`𝔫'` of the step `m + 1` in an interval of `W`, made at a step `j ≤ m`, contains a traversal `𝔫`
of the step `m` in an interval of `W` with `t^{(m+1)}_{𝔫'}(W) ≤ t^{(m)}_𝔫(W)`
(`InsertionGroup.exists_stepReachIndex_le`, which says why the inequality is not claimed for
every `𝔫 ⊂ 𝔫'`). -/
theorem exists_stepReachIndex_le {m : ℕ} (hm : (W.1 : ℕ) + 1 ≤ m) {𝔫' : κ × ℕ}
    (h𝔫' : 𝔫' ∈ W.2.traversalsAt (C.L ^ (m + 1))) :
    ∃ 𝔫 ∈ W.2.traversalsAt (C.L ^ m), TraversalLiesIn (C.L ^ m) (C.L ^ (m + 1)) 𝔫 𝔫' ∧
      W.stepReachIndex (C.L ^ (m + 1)) 𝔫' ≤ W.stepReachIndex (C.L ^ m) 𝔫 := by
  have hR : 0 < boxConstant * C.M := by
    have := C.L_pos
    unfold boxConstant CubeSystem.M
    positivity
  exact W.2.exists_stepReachIndex_le
    (by rw [← termGroupScale_eq_side_div]; exact pow_dvd_pow _ hm)
    (pow_dvd_pow _ m.le_succ) (pow_pos C.L_pos _) hR h𝔫'

end TermGroup

/-! ### The clauses -/

namespace DressedLoopForm

variable {t π γ} (F : DressedLoopForm t γ (d := d))

/-- **A group of the deviation species** ([WL] `def:dressed-loop`(ii)): a regular group of the
term with one interval which embeds in the torus (`InsertionGroup.Embeds`, with the radii
`C_box M (t + 1)` and the smallest period `N^{(j)}` of the torus in the units of the step `j` of
the group). -/
def IsDeviationSpecies (W : TermGroup C γ t.label.ord_le) : Prop :=
  W ∈ F.groups ∧ W ∉ F.attached ∧ W.Embeds

/-- **The groups of the deviation species at a traversal** `𝔫` of the step `k` of the term: those
with `𝔫` in an interval. -/
def deviationGroups (𝔫 : κ × ℕ) : Set (TermGroup C γ t.label.ord_le) :=
  {W | F.IsDeviationSpecies W ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}

/-- **The weighted coefficient of a group in the tail clause** ([WL] `eq:tail-clause`):
`e^{ν σ(W) + ν_e ext(W)} β_W` with `β_W = b_W ℓ_W L^{2j}`, the size `σ(W)`, the extent `ext(W)`
and the number `ℓ_W` of the cubes of the domain taken at the step `j` at which `W` was made. -/
def tailCoeff {Λ : ℝ} (c : DressedLoopConstants Λ) (W : TermGroup C γ t.label.ord_le) : ℝ :=
  Real.exp (W.sizeWeight c.ν Λ) *
    (F.perInsertionCoeff W * W.2.domain.card * (termGroupScale W : ℝ) ^ 2)

/-- **A group of the wrapping species** ([WL] `def:dressed-loop`(ii)): a regular group of the term
with one interval which does not embed in the torus. -/
def IsWrappingSpecies (W : TermGroup C γ t.label.ord_le) : Prop :=
  W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross ∧ ¬W.Embeds

/-- **The groups of the wrapping species at a traversal** `𝔫` of the step `k` of the term: those
with `𝔫` in an interval. -/
def wrappingGroups (𝔫 : κ × ℕ) : Set (TermGroup C γ t.label.ord_le) :=
  {W | F.IsWrappingSpecies W ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}

/-- **A regular group with one interval is of the deviation or of the wrapping species** ([WL]
`def:dressed-loop`(ii): "the groups with one interval which are not attached to a large-field
region are of two species"). -/
theorem isDeviationSpecies_or_isWrappingSpecies {W : TermGroup C γ t.label.ord_le}
    (hW : W ∈ F.groups) (ha : W ∉ F.attached) (hc : ¬W.2.IsCross) :
    F.IsDeviationSpecies W ∨ F.IsWrappingSpecies W := by
  by_cases he : W.Embeds
  · exact .inl ⟨hW, ha, he⟩
  · exact .inr ⟨hW, ha, hc, he⟩

/-- **A group of the cross species** ([WL] `def:dressed-loop`(ii)): a regular cross group of the
term (a cross group one of whose constituents is attached is itself attached). -/
def IsCrossSpecies (W : TermGroup C γ t.label.ord_le) : Prop :=
  W ∈ F.groups ∧ W ∉ F.attached ∧ W.2.IsCross

/-- **The groups of the cross species made at the step `j`** ([WL] `eq:cross-bound`; the step of
a group of `π_{i+1}` is `i + 1`). -/
def crossGroups (j : ℕ) : Set (TermGroup C γ t.label.ord_le) :=
  {W | F.IsCrossSpecies W ∧ (W.1 : ℕ) + 1 = j}

/-- **The supremum of an insertion over a set of pairs**, in `ℝ≥0∞` (`⊤` if the insertion is
unbounded there): the supremum of `‖Y_W‖` at the restrictions to `X^+_W` of the pairs of `S` on
the torus, with their outer variables. -/
def insertionSup
    (S : Set (PairOn N (univ : Finset (Site C.size)) × ((j : ℕ) → Form1 N (C.cellNum j))))
    (W : TermGroup C γ t.label.ord_le) : ℝ≥0∞ :=
  ⨆ p ∈ S, ‖F.insertion W (p.1.restrict (subset_univ _)) p.2‖ₑ

/-- Bound the insertion supremum by bounding the insertion at each restricted pair. -/
theorem insertionSup_le {S : Set (PairOn N (univ : Finset (Site C.size)) ×
    ((j : ℕ) → Form1 N (C.cellNum j)))} {W : TermGroup C γ t.label.ord_le} {b : ℝ≥0∞}
    (h : ∀ p ∈ S, ‖F.insertion W (p.1.restrict (subset_univ _)) p.2‖ₑ ≤ b) :
    F.insertionSup S W ≤ b :=
  iSup₂_le h

/-- The supremum of an insertion grows with the set of pairs. -/
theorem insertionSup_mono {S S' : Set (PairOn N (univ : Finset (Site C.size)) ×
    ((j : ℕ) → Form1 N (C.cellNum j)))} (h : S ⊆ S') (W : TermGroup C γ t.label.ord_le) :
    F.insertionSup S W ≤ F.insertionSup S' W :=
  biSup_mono h

/-- **The supremum of an insertion over the space of the step** `‖Y_W‖_{(k)}` ([WL]
`def:dressed-loop`(vii)): `insertionSup` over the space of the step `F.stepSpace`. -/
def stepNorm (W : TermGroup C γ t.label.ord_le) : ℝ≥0∞ :=
  F.insertionSup F.stepSpace W

/-- **The supremum over a larger set of pairs bounds `‖Y_W‖_{(k)}`** (for the inclusion of the
spaces of two steps, [WL] `lem:space-inclusion`). -/
theorem stepNorm_mono {S} (h : F.stepSpace ⊆ S) (W : TermGroup C γ t.label.ord_le) :
    F.stepNorm W ≤ F.insertionSup S W :=
  F.insertionSup_mono h W

/-- **The weighted norm of a group of the wrapping species** ([WL] `def:dressed-loop`(ii)):
`e^{θ(W) + ν σ(W) + ν_e ext(W)} ‖Y_W‖` at the field `x`, the summand of the weighted bound of the
wrapping species. -/
def wrappingWeight {Λ : ℝ} (c : DressedLoopConstants Λ) (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (W : TermGroup C γ t.label.ord_le) : ℝ :=
  Real.exp (F.θ W + W.sizeWeight c.ν Λ) * ‖F.insertionAt a hG x W‖

/-- **The weighted norm of a group of the cross species** ([WL] `eq:cross-bound`):
`e^{θ(W) + (15/16) ν σ(W)} ‖Y_W‖` at the field `x`. -/
def crossWeight {Λ : ℝ} (c : DressedLoopConstants Λ) (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (W : TermGroup C γ t.label.ord_le) : ℝ :=
  Real.exp (F.θ W + crossSizeRate * c.ν * W.2.size) * ‖F.insertionAt a hG x W‖

/-- **The ordinary groups at a traversal**: the groups of the term which are regular (not
attached) and not cross groups, i.e. of the deviation or the wrapping species
(`isDeviationSpecies_or_isWrappingSpecies`), and meet the traversal `𝔫` of the step.  [WL]
`prop:old-regions`(ii) bounds them as on `ℓ₀`. -/
def ordinaryBoundGroups (𝔫 : κ × ℕ) : Set (TermGroup C γ t.label.ord_le) :=
  {W | W ∈ F.groups ∧ W ∉ F.attached ∧ ¬W.2.IsCross ∧ 𝔫 ∈ W.2.traversalsAt (C.L ^ k)}

theorem ordinaryBoundGroups_subset_boundGroups (𝔫 : κ × ℕ) :
    F.ordinaryBoundGroups 𝔫 ⊆ F.boundGroups 𝔫 :=
  fun _ h ↦ ⟨h.1, .inl ⟨h.2.1, h.2.2.1⟩, h.2.2.2⟩

/-- **The weighted insertions of the ordinary groups at a traversal**: the part of
`ν^{(k)}_𝔫 = Σ_{W ∋ 𝔫} e^{θ(W)} ‖Y_W‖` over the regular groups which are not cross groups. -/
def ordinaryInsertionWeight (a : ℂ) (hG : G.LieInput) (x : t.Field) (𝔫 : κ × ℕ) : ℝ :=
  ∑' W, (F.ordinaryBoundGroups 𝔫).indicator
    (fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) W

/-- **The weight of a family of attached groups** ([WL] `eq:carry-product`, read at a field of the
term): `Π_{D ∈ 𝔅} e^{θ(D)} ‖Y_D‖` at the field `x` for a family `𝔅` of attached groups of the term
(`DressedLoopForm.IsFamily`, its members pairwise compatible), and `0` for the other finite sets of
groups.  At the real points of the support it is at most the product of the weighted masses
`μ_k(D) = e^{c_sh + θ(D) + λ_c ν σ(D)} ‖Y_D‖_{[k]}` of [WL] `eq:attached-mass` ([WL], before
`eq:attached-weight`: "since `e^{θ(W)} ‖Y_W‖ ≤ μ_n(W)` at the real points of the support"). -/
def attachedFamilyWeight (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (𝔅 : Finset (TermGroup C γ t.label.ord_le)) : ℝ :=
  {𝔅 : Finset _ | (𝔅 : Set _) ⊆ F.attached ∧ F.IsFamily 𝔅}.indicator
    (fun 𝔅 ↦ ∏ W ∈ 𝔅, Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖) 𝔅

theorem attachedFamilyWeight_nonneg (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (𝔅 : Finset (TermGroup C γ t.label.ord_le)) : 0 ≤ F.attachedFamilyWeight a hG x 𝔅 :=
  Set.indicator_nonneg (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) _

/-- The empty family has the weight `1`. -/
@[simp]
theorem attachedFamilyWeight_empty (a : ℂ) (hG : G.LieInput) (x : t.Field) :
    F.attachedFamilyWeight a hG x ∅ = 1 := by
  simp [attachedFamilyWeight, F.isFamily_empty]

/-- **Without attached groups only the empty family has a weight**. -/
theorem attachedFamilyWeight_of_attached_eq_empty (h : F.attached = ∅) (a : ℂ)
    (hG : G.LieInput) (x : t.Field) :
    F.attachedFamilyWeight a hG x = ({∅} : Set (Finset (TermGroup C γ t.label.ord_le))).indicator 1
    := by
  ext 𝔅
  by_cases h𝔅 : 𝔅 = ∅
  · simp [h𝔅]
  · rw [Set.indicator_of_notMem h𝔅]
    refine Set.indicator_of_notMem (fun h' ↦ h𝔅 ?_) _
    exact Finset.coe_eq_empty.1 (Set.subset_empty_iff.1 (h ▸ h'.1))

/-- **The size of a group at its production** `S_W = ‖Y_W‖_{(k)} + |c_W|` ([WL]
`def:dressed-loop`(vii)), with the number `c_W` subtracted from its insertion at its production. -/
def productionSize (W : TermGroup C γ t.label.ord_le) : ℝ≥0∞ :=
  F.stepNorm W + ‖F.subtracted W‖ₑ

/-- The two contributions to the production size ([WL] `def:dressed-loop`(vii)). -/
theorem productionSize_eq (W : TermGroup C γ t.label.ord_le) :
    F.productionSize W = F.stepNorm W + ‖F.subtracted W‖ₑ := rfl

/-- Weighted step supremum in [WL] `eq:species-sums`, including the extent weight. -/
def stepWeight {Λ : ℝ} (c : DressedLoopConstants Λ) (W : TermGroup C γ t.label.ord_le) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ)) * F.stepNorm W

/-- **The weighted size of a group at its production** ([WL] `eq:production-clause`):
`e^{θ(W) + ν σ(W) + ν_e ext(W)} S_W ℓ_W`, with the number `ℓ_W = #_j(X_W)` of the cubes of the
domain. -/
def productionWeight {Λ : ℝ} (c : DressedLoopConstants Λ) (W : TermGroup C γ t.label.ord_le) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ) * W.2.domain.card) * F.productionSize W

/-- **The weighted size at the production bounds the weighted supremum** ([WL], the proofs of
`prop:carried-real` and `lem:cross-wrapping`: "with `ℓ_W ≥ 1` and `S_W ≥ ‖Y_W‖_{(k)}`"):
`e^{θ(W) + ν σ(W) + ν_e ext(W)} ‖Y_W‖_{(k)} ≤ e^{θ(W) + ν σ(W) + ν_e ext(W)} S_W ℓ_W`. -/
theorem stepNorm_le_productionWeight {Λ : ℝ} (c : DressedLoopConstants Λ)
    (W : TermGroup C γ t.label.ord_le) :
    ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ)) * F.stepNorm W ≤
      F.productionWeight c W := by
  have hℓ : (1 : ℝ) ≤ W.2.domain.card := by exact_mod_cast W.2.domain_nonempty.card_pos
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_self_add
  exact le_mul_of_one_le_right (Real.exp_pos _).le hℓ

/-- **The weighted suprema of a set of groups at a place are bounded by their weighted sizes at
the production**: the summed form of `stepNorm_le_productionWeight`. -/
theorem tsum_stepNorm_le_tsum_productionWeight {Λ : ℝ} (c : DressedLoopConstants Λ)
    (s : Set (TermGroup C γ t.label.ord_le)) :
    ∑' W, s.indicator (fun W ↦ ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ)) *
        F.stepNorm W) W ≤ ∑' W, s.indicator (F.productionWeight c) W :=
  tsum_le_tsum fun _ ↦ Set.indicator_le_indicator (F.stepNorm_le_productionWeight c _)

variable [Fintype κ]

variable (π) in
/-- The common clauses of [WL] `def:dressed-loop` for the constants `c`, the bounds `b` at the
step and the current spacing `a`. `IsDressed` adds the insertion domains and `eq:covariance-law`.

* the sum over the families converges absolutely at the fields of the support of the term;
* (i) the weights satisfy `0 ≤ θ(W) ≤ ν σ(W)/16`, and `Σ_{Γ ≁ W} |φ_k(Γ)| ≤ θ(W)` for every group
  `W`, the sum converging, for the cluster weights `φ_k(Γ)` of the reference gas of the step
  (`DressedLoopForm.clusterNumber`);
* (ii) `eq:insertion-bound` for the regular groups which are not cross groups and the atoms first
  attached in the ordinary step `k`: at every field of the support and every traversal `𝔫` of the
  step, `ν^{(k)}_𝔫 = Σ_{W ∋ 𝔫} e^{θ(W)} ‖Y_W‖` converges and is at most `insertionBound` at the
  background of the term; there are no attached groups on the term without large-field regions; an
  atom is attached, first attached at one step, no earlier than the step at which it was made.
  The groups of the deviation species satisfy `eq:per-insertion` and `eq:tail-clause`: their
  comparison regions lie in `Ω_k`, `e^{θ(W)} ‖Y_W‖ ≤ b_W Dev_𝔪(W; U_k)` at every traversal `𝔪`
  of the step of `W` in its interval, with `b_W ≥ 0`, and for every traversal `𝔫` of the step `k`
  and every `t ≥ 1`, `Σ_{W ∋ 𝔫, t^{(k)}_𝔫(W) ≥ t} e^{ν σ(W) + ν_e ext(W)} β_W ≤ C_χ ρ̃_k L^{2k} W_t`
  (`b.devCoeff = C_χ ρ̃_k`), the sum converging.
  The attached groups and the atoms are data of the form, which [WL] defines from the regions of
  the term and the members of the groups: until those are formalised, they are constrained only by
  these fields (a debt of the gate), and the atoms are not required to be attached at an ordinary
  step.  The groups of the wrapping species satisfy the last term of `eq:insertion-bound` with
  weights: `Σ_{W ∋ 𝔫} e^{θ(W) + ν σ(W) + ν_e ext(W)} ‖Y_W‖ ≤ b.wrapBound` (`wrappingWeight`), the
  sum converging.  The groups
  of the cross species made at a step `j ≤ k` satisfy `eq:cross-bound`:
  `Σ_W e^{θ(W) + (15/16) ν σ(W)} ‖Y_W‖ ≤ 2^{k-j+1} A^×_j` (`crossWeight`, with the growth
  factor `b.crossGrowth j`, which the run takes `2^{k-j+1}`, and `b.crossBound j = A^×_j`), and
  `≤ A^×_j` on the term without large-field regions, the sum converging.
  The families of attached groups satisfy `eq:carry-product` at the fields of the support:
  `Σ_𝔅 Π_{D ∈ 𝔅} e^{θ(D)} ‖Y_D‖ ≤ e^{C_fam V}` (`attachedFamilyWeight`), the sum over the families
  of attached groups, including the empty one, converging, with the total history volume
  `V = P(𝕋) = Σ_{n ≤ k} L⁴ |Z_n|_n` of the label (`Label.historyVolume`), which is the sum of the
  history volumes of the components of `Z_k` (`Label.sum_historyVolume_largeComponents`);
* (iv) `eq:scalar-bounds`: `|E_const,k| ≤ Σ_{j ≤ k} ε_j` (`b.constBound`); the local terms of the
  step `j + 1` converge absolutely, there are none on the term without large-field regions, and
  at every traversal `𝔫` of the step those whose index has a member with `𝔫` in an interval sum
  to at most `C_lt τ̂_{j+1}²` (`b.localBound (j + 1)`); and those of the step `n = j + 1` cost at
  most `C_□ Λ_* M R_n τ̂_n²` per cube of side `M R_n` of `Z_n`. The proof of `lem:term-bound`
  counts `#_n(Z_n)` cubes (`CubeSystem.rCubeCount`) and takes `C_□` to be a fixed multiple
  of `C_lt` (see `DressedLoopConstants.Cblock`).
* (vii) the domain of every group is connected through cubes which touch, its geometric count is at
  most `u_⋆` times its size, `#_j(X_W) + n_j(W)/M ≤ u_⋆ σ(W)` (`unitConstant`), and the domains of
  two incompatible groups have a point in common (their sites are within distance one); the space of
  the step contains the pairs of the backgrounds of the term, with its outer variables, the
  reference data, and the sets `𝒮_k(U)` of `eq:space-of-step` of the radius `𝖺_k`
  (`b.stepRadius`) about the real configurations `(U, o)` of the step, with their outer variables
  (`CoreTerm.stepNbhdPoints`; the first two are separate clauses: the pair of a background with
  its current lies in `𝒮_k(U)` only on the terms without large-field regions and for `γ` small,
  `ParameterConstants.ChainRunSetting.exists_ofCurrent_mem_stepNbhd`, and the reference data only
  for a positive radius, `CoreTerm.trivial_mem_stepNbhdPoints`), and on the term without
  large-field regions the groups of the deviation species satisfy `eq:sup-clause`:
  `Σ_{W ∋ 𝔫} e^{θ(W) + λ_c ν σ(W) + ν_e ext(W)} ‖Y_W‖_{(k)} ≤ C_c ρ_k` (`b.supBound`), and the
  groups made at the step `k` satisfy `eq:production-clause` and `eq:species-production`: at every
  traversal of the step `k` and every cube of `π_k` (`TermGroup.IsMadeAt`), the sum of
  `e^{θ(W) + ν σ(W) + ν_e ext(W)} S_W ℓ_W` (`productionWeight`) over the groups made at the step
  `k` at it is at most `2 C_{S'} ρ_k` (`b.productionBound`), over those of the cross species at most
  `2 C_{S'} ρ_k e^{-ν_× d_k/M}` (`b.crossProductionBound`), and over those of the wrapping species
  at most `2 C_{S'} ρ_k e^{-c_att N^{(k)}_min/M}` (`b.wrapProductionBound`). -/
structure IsDressedCore (c : DressedLoopConstants Λ) (b : DressedLoopBounds) (a : ℂ)
    (hG : G.LieInput) : Prop where
  summable_familyTerm : ∀ x, t.integrand x ≠ 0 → Summable fun 𝔅 ↦ ‖F.familyTerm π a hG x 𝔅‖
  θ_nonneg : ∀ W ∈ F.groups, 0 ≤ F.θ W
  θ_le : ∀ W ∈ F.groups, F.θ W ≤ c.ν * W.2.size / 16
  summable_clusterNumber : Summable fun Γ ↦ ‖F.clusterNumber Γ‖
  tsum_incompatible_le : ∀ W ∈ F.groups,
    ∑' Γ, {Γ : Multiset _ | ∃ q ∈ Γ, F.Incompatible q W}.indicator
      (fun Γ ↦ ‖F.clusterNumber Γ‖) Γ ≤ F.θ W
  summable_insertionWeight : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫 : κ × ℕ,
    Summable ((F.boundGroups 𝔫).indicator fun W ↦ Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖)
  insertionWeight_le : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫 : κ × ℕ,
    F.insertionWeight a hG x 𝔫 ≤ insertionBound c b t.label γ (t.backgroundField x) 𝔫
  attached_eq_empty : t.label.NoLargeFields → F.attached = ∅
  atoms_subset_attached : ∀ m, F.atoms m ⊆ F.attached
  made_le_of_mem_atoms : ∀ m, ∀ W ∈ F.atoms m, (W.1 : ℕ) + 1 ≤ m
  eq_of_mem_atoms : ∀ m m', ∀ W ∈ F.atoms m, W ∈ F.atoms m' → m = m'
  /-- The weights of the families of attached groups are summable at the fields of the support:
  derived in [WL] (`eq:carry-product`, from the weighted masses `μ_k(D)` of `eq:attached-mass` and
  Supplement `S-prop:attached`(ii)); a field until `μ_k(D)` is formalised. -/
  summable_attachedFamilyWeight : ∀ x, t.integrand x ≠ 0 →
    Summable (F.attachedFamilyWeight a hG x)
  /-- **[WL] `eq:carry-product`**, read at a field of the support: the families of attached groups
  weigh at most `e^{C_fam V}`.  Derived in [WL] (`prop:old-regions`(iv), from `eq:attached-mass`
  and Supplement `S-eq:carry-bound`); a field until `μ_k(D)` is formalised. -/
  tsum_attachedFamilyWeight_le : ∀ x, t.integrand x ≠ 0 →
    ∑' 𝔅, F.attachedFamilyWeight a hG x 𝔅 ≤ Real.exp (c.Cfam * t.label.historyVolume univ)
  perInsertionCoeff_nonneg : ∀ W, F.IsDeviationSpecies W → 0 ≤ F.perInsertionCoeff W
  comparisonRegion_subset : ∀ W, F.IsDeviationSpecies W → ∀ 𝔪 ∈ W.2.traversals C.M,
    W.comparisonRegion 𝔪 ⊆ t.label.Ω k
  perInsertion_le : ∀ x, t.integrand x ≠ 0 → ∀ W, F.IsDeviationSpecies W →
    ∀ 𝔪 ∈ W.2.traversals C.M, Real.exp (F.θ W) * ‖F.insertionAt a hG x W‖ ≤
      F.perInsertionCoeff W * W.insertionDeviation 𝔪 (t.backgroundField x)
  summable_tailCoeff : ∀ 𝔫 : κ × ℕ, Summable ((F.deviationGroups 𝔫).indicator (F.tailCoeff c))
  tsum_tailCoeff_le : ∀ (𝔫 : κ × ℕ) (r : ℕ), 1 ≤ r →
    ∑' W, {W | W ∈ F.deviationGroups 𝔫 ∧
        r ≤ W.stepReachIndex (C.L ^ k) 𝔫}.indicator
      (F.tailCoeff c) W ≤ b.devCoeff * ((C.L ^ k : ℕ) : ℝ) ^ 2 * tailSum c.tailRate r
  summable_wrappingWeight : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫 : κ × ℕ,
    Summable ((F.wrappingGroups 𝔫).indicator (F.wrappingWeight c a hG x))
  tsum_wrappingWeight_le : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫 : κ × ℕ,
    ∑' W, (F.wrappingGroups 𝔫).indicator (F.wrappingWeight c a hG x) W ≤ b.wrapBound
  summable_crossWeight : ∀ x, t.integrand x ≠ 0 → ∀ j : ℕ,
    Summable ((F.crossGroups j).indicator (F.crossWeight c a hG x))
  tsum_crossWeight_le : ∀ x, t.integrand x ≠ 0 → ∀ j ≤ k,
    ∑' W, (F.crossGroups j).indicator (F.crossWeight c a hG x) W ≤
      b.crossGrowth j * b.crossBound j
  tsum_crossWeight_le_of_noLargeFields : t.label.NoLargeFields → ∀ x, t.integrand x ≠ 0 →
    ∀ j ≤ k, ∑' W, (F.crossGroups j).indicator (F.crossWeight c a hG x) W ≤ b.crossBound j
  norm_constant_le : ‖F.constant‖ ≤ b.constBound
  summable_localTerm : ∀ j, Summable fun X ↦ ‖F.localTerm j X‖
  localTerm_eq_zero : t.label.NoLargeFields → ∀ j X, F.localTerm j X = 0
  tsum_localTerm_le : ∀ (j : Fin k) (𝔫 : κ × ℕ),
    ∑' X, {X : Multiset _ | ∃ W ∈ X, 𝔫 ∈ W.traversals C.M}.indicator
      (fun X ↦ ‖F.localTerm j X‖) X ≤ b.localBound (j + 1 : ℕ)
  /-- **The local terms per cube** ([WL], the proof of `lem:term-bound`, and `eq:lifetime-cost`;
  Supplement `S-prop:attached`(iii)): the local terms of the step `n = j + 1` cost at most
  `C_□ Λ_* M R_n τ̂_n²` per cube of side `M R_n` of `Z_n`. Here `c.Cblock * b.localBound n`
  accounts for `C_□ Λ_* τ̂_n²`. This remains a field until the localisation argument of [WL]
  is formalised. The count `#_n(Z_n)`
  (`CubeSystem.rCubeCount`) counts the cubes of `𝗋_n` contained in `Z_n`, which are the cubes of
  which `Z_n` consists when it is a union of them (`Label.ConfinedRelics.isUnion_r_Z`, for the
  labels of the construction; Core `lem:region-cascade`(i)), and then
  `#_n(Z_n) (M R_n)⁴ = |Z_n|_n` (`CubeSystem.rCubeCount_mul_eq_pointCount`); the inductive step
  re-establishes the clause through that. -/
  tsum_localTerm_le_rCubeCount : ∀ j : Fin k, ∑' X, ‖F.localTerm j X‖ ≤
    c.Cblock * (C.M * C.R (j + 1)) * b.localBound (j + 1 : ℕ) *
      C.rCubeCount (j + 1) (t.label.Z (j + 1))
  isConnected_domain : ∀ W ∈ F.groups,
    Cubes.IsTouchConn W.2.domain
  /-- `#_j(X_W) + n_j(W)/M ≤ u_⋆ σ(W)` with `u_⋆ = unitConstant Λ` (`def:dressed-loop`(vii)). -/
  geomSize_le : ∀ W ∈ F.groups, W.2.geomSize C.M ≤ unitConstant Λ * W.2.size
  domains_meet : ∀ W ∈ F.groups, ∀ W' ∈ F.groups, F.Incompatible W W' →
    ¬Disjoint (siteNbhd ((C.groupGrid t.label.ord_le W.1).unionSites W.2.domain) 1)
      ((C.groupGrid t.label.ord_le W'.1).unionSites W'.2.domain)
  ofCurrent_mem_stepSpace : ∀ x, t.integrand x ≠ 0 →
    (PairOn.ofCurrent a hG univ (t.backgroundConfig x), t.outerVariables x) ∈ F.stepSpace
  reference_mem_stepSpace : (PairOn.trivial, 0) ∈ F.stepSpace
  stepNbhdPoints_subset_stepSpace : t.stepNbhdPoints c.βd c.cF b.stepRadius ⊆ F.stepSpace
  tsum_stepNorm_le : t.label.NoLargeFields → ∀ 𝔫 : κ × ℕ,
    ∑' W, (F.deviationGroups 𝔫).indicator (fun W ↦ ENNReal.ofReal
      (Real.exp (F.θ W + supSizeRate * c.ν * W.2.size + extentRate c.ν Λ * W.extent)) *
        F.stepNorm W) W ≤ ENNReal.ofReal b.supBound
  tsum_productionWeight_le : t.label.NoLargeFields → ∀ p,
    ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal b.productionBound
  tsum_productionWeight_cross_le : t.label.NoLargeFields → ∀ p,
    ∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal b.crossProductionBound
  tsum_productionWeight_wrapping_le : t.label.NoLargeFields → ∀ p,
    ∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAt p}.indicator (F.productionWeight c) W ≤
      ENNReal.ofReal b.wrapProductionBound

variable (π) in
/-- The formalised clauses of [WL] `def:dressed-loop`. In addition to `IsDressedCore`, the
insertion domains are gauge invariant and contain the background pairs on the support and the
reference pair. We require `eq:covariance-law` for every gauge transformation, with the outer
variables rotated by the adjoint action. For groups bound to components of the second class,
`sec:old-regions` only requires transformations equal to one at their anchors. -/
structure IsDressed (c : DressedLoopConstants Λ) (b : DressedLoopBounds) (a : ℂ)
    (hG : G.LieInput) : Prop extends F.IsDressedCore π c b a hG where
  isGaugeInvariant_domain : ∀ W ∈ F.groups, PairOn.IsGaugeInvariant G (F.domain W)
  ofCurrent_mem_domain : ∀ W ∈ F.groups, ∀ x, t.integrand x ≠ 0 →
    PairOn.ofCurrent a hG _ (t.backgroundConfig x) ∈ F.domain W
  trivial_mem_domain : ∀ W ∈ F.groups, PairOn.trivial ∈ F.domain W
  insertion_gauge : ∀ W ∈ F.groups, ∀ (v : GaugeTransform G.carrier C.size) q o, q ∈ F.domain W →
    F.insertion W (GaugeTransform.map G.carrier.subtype v • q)
        (C.adLatticeForms (fun y ↦ (v y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) o) =
      insertionConj ℂ γ (v.repUnits fun c ↦ (π c).toGL) W.2.intervals (F.insertion W q o)

variable {F} {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

namespace IsDressedCore

/-- **No atoms without large-field regions** ([WL] `def:dressed-loop`(ii)).
Atoms are attached and there are no attached groups on the term without large-field regions. -/
theorem atoms_eq_empty (h : F.IsDressedCore π c b a hG) (hZ : t.label.NoLargeFields) (m : ℕ) :
    F.atoms m = ∅ :=
  Set.subset_empty_iff.1 ((h.atoms_subset_attached m).trans (h.attached_eq_empty hZ).le)

/-- **The supremum over the space of the step bounds the insertion at the background**
([WL] `def:dressed-loop`(vii)). The pair of the background of the term at a field of its support,
with its outer variables, is a point of the space of the step. -/
theorem enorm_insertionAt_le_stepNorm (h : F.IsDressedCore π c b a hG) {x : t.Field}
    (hx : t.integrand x ≠ 0) (W : TermGroup C γ t.label.ord_le) :
    ‖F.insertionAt a hG x W‖ₑ ≤ F.stepNorm W := by
  have := le_iSup₂ (f := fun p (_ : p ∈ F.stepSpace) ↦
    ‖F.insertion W (p.1.restrict (subset_univ _)) p.2‖ₑ) _ (h.ofCurrent_mem_stepSpace x hx)
  rwa [PairOn.restrict_ofCurrent] at this

/-- **The supremum over the space of the step bounds the supremum over the sets `𝒮_k(U)`** ([WL]
`def:dressed-loop`(iii): "The space of the step `k` contains the sets `𝒮_k(U)`"), the sets on which
the estimates of Schwarz are made (`sec:new-deviation`, `sec:carried-complex`). -/
theorem insertionSup_stepNbhdPoints_le_stepNorm (h : F.IsDressedCore π c b a hG)
    (W : TermGroup C γ t.label.ord_le) :
    F.insertionSup (t.stepNbhdPoints c.βd c.cF b.stepRadius) W ≤ F.stepNorm W :=
  F.insertionSup_mono h.stepNbhdPoints_subset_stepSpace W

/-- **The insertions on the sets `𝒮_k(U)` are bounded by `‖Y_W‖_{(k)}`**: at a pair `q` of
`𝒮_k(U)` about a real configuration `(U, o)` of the step, with the outer variables `o`,
`‖Y_W(q|_{X^+_W}, o)‖ ≤ ‖Y_W‖_{(k)}` ([WL] `sec:carried-complex`(a), `sec:new-deviation`). -/
theorem enorm_insertion_le_stepNorm_of_mem_stepNbhd (h : F.IsDressedCore π c b a hG)
    {V : GField G C.size} {o : (j : ℕ) → Form1 N (C.cellNum j)} (hV : (V, o) ∈ t.realPoints)
    {q : PairOn N (univ : Finset (Site C.size))}
    (hq : q ∈ stepNbhd G C.toScales c.βd c.cF k b.stepRadius V.toConfig univ)
    (W : TermGroup C γ t.label.ord_le) :
    ‖F.insertion W (q.restrict (subset_univ _)) o‖ₑ ≤ F.stepNorm W :=
  le_iSup₂ (f := fun p (_ : p ∈ F.stepSpace) ↦
    ‖F.insertion W (p.1.restrict (subset_univ _)) p.2‖ₑ) (q, o)
    (h.stepNbhdPoints_subset_stepSpace (t.mk_mem_stepNbhdPoints hV hq))

/-- **The weighted suprema of the groups made at the step** ([WL] `eq:production-clause`, read
with `ℓ_W ≥ 1` and `S_W ≥ ‖Y_W‖_{(k)}` as in the proof of `prop:carried-real`): on the term without
large-field regions, at a traversal of the step `k` or a cube of `π_k`,
`Σ_{W at p} e^{θ(W) + ν σ(W) + ν_e ext(W)} ‖Y_W‖_{(k)} ≤ 2 C_{S'} ρ_k`. -/
theorem tsum_stepNorm_made_le (h : F.IsDressedCore π c b a hG) (hZ : t.label.NoLargeFields) (p) :
    ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAt p}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ)) * F.stepNorm W) W ≤
        ENNReal.ofReal b.productionBound :=
  (F.tsum_stepNorm_le_tsum_productionWeight c _).trans (h.tsum_productionWeight_le hZ p)

/-- **The weighted suprema of the cross species made at the step** ([WL] `eq:species-production`,
read as in the proof of `lem:cross-wrapping`(ii)): on the term without large-field regions,
`Σ_{W at p} e^{θ(W) + ν σ(W) + ν_e ext(W)} ‖Y_W‖_{(k)} ≤ 2 C_{S'} ρ_k e^{-ν_× d_k/M}`. -/
theorem tsum_stepNorm_cross_made_le (h : F.IsDressedCore π c b a hG) (hZ : t.label.NoLargeFields)
    (p) :
    ∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAt p}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ)) * F.stepNorm W) W ≤
        ENNReal.ofReal b.crossProductionBound :=
  (F.tsum_stepNorm_le_tsum_productionWeight c _).trans (h.tsum_productionWeight_cross_le hZ p)

/-- **The weighted suprema of the wrapping species made at the step** ([WL]
`eq:species-production`, read as in the proof of `lem:cross-wrapping`(ii)): on the term without
large-field regions,
`Σ_{W at p} e^{θ(W) + ν σ(W) + ν_e ext(W)} ‖Y_W‖_{(k)} ≤ 2 C_{S'} ρ_k e^{-c_att N^{(k)}_min/M}`. -/
theorem tsum_stepNorm_wrapping_made_le (h : F.IsDressedCore π c b a hG)
    (hZ : t.label.NoLargeFields) (p) :
    ∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAt p}.indicator
      (fun W ↦ ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ)) * F.stepNorm W) W ≤
        ENNReal.ofReal b.wrapProductionBound :=
  (F.tsum_stepNorm_le_tsum_productionWeight c _).trans (h.tsum_productionWeight_wrapping_le hZ p)

/-- **The numbers of the clusters incompatible with a set of groups** are bounded by the sum of the
weights of the groups ([WL] `def:dressed-loop`(i)): a cluster incompatible with a member of `𝔅` is
incompatible with one of them, and the clusters incompatible with `W` carry at most `θ(W)`. -/
theorem tsum_incompatible_family_le (h : F.IsDressedCore π c b a hG)
    {𝔅 : Finset (TermGroup C γ t.label.ord_le)} (h𝔅 : (𝔅 : Set _) ⊆ F.groups) :
    ∑' Γ, {Γ : Multiset _ | ∃ q ∈ Γ, ∃ W ∈ 𝔅, F.Incompatible q W}.indicator
      (fun Γ ↦ ‖F.clusterNumber Γ‖) Γ ≤ ∑ W ∈ 𝔅, F.θ W := by
  have hs W : Summable ({Γ : Multiset _ | ∃ q ∈ Γ, F.Incompatible q W}.indicator
      fun Γ ↦ ‖F.clusterNumber Γ‖) :=
    h.summable_clusterNumber.indicator _
  calc _ ≤ ∑' Γ, ∑ W ∈ 𝔅, {Γ : Multiset _ | ∃ q ∈ Γ, F.Incompatible q W}.indicator
          (fun Γ ↦ ‖F.clusterNumber Γ‖) Γ := by
        refine (h.summable_clusterNumber.indicator _).tsum_le_tsum (fun Γ ↦ ?_)
          (summable_sum fun W _ ↦ hs W)
        by_cases hΓ : ∃ q ∈ Γ, ∃ W ∈ 𝔅, F.Incompatible q W
        · obtain ⟨q, hq, W, hW, hqW⟩ := hΓ
          rw [Set.indicator_of_mem (s := {Γ : Multiset _ | ∃ q ∈ Γ, ∃ W ∈ 𝔅, F.Incompatible q W})
            ⟨q, hq, W, hW, hqW⟩]
          refine le_trans ?_ (Finset.single_le_sum (f := fun W ↦
            {Γ : Multiset _ | ∃ q ∈ Γ, F.Incompatible q W}.indicator
              (fun Γ ↦ ‖F.clusterNumber Γ‖) Γ)
            (fun W _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _) hW)
          rw [Set.indicator_of_mem (s := {Γ : Multiset _ | ∃ q ∈ Γ, F.Incompatible q W})
            ⟨q, hq, hqW⟩]
        · rw [Set.indicator_of_notMem hΓ]
          exact Finset.sum_nonneg fun W _ ↦ Set.indicator_nonneg (fun _ _ ↦ norm_nonneg _) _
    _ = ∑ W ∈ 𝔅, ∑' Γ, {Γ : Multiset _ | ∃ q ∈ Γ, F.Incompatible q W}.indicator
          (fun Γ ↦ ‖F.clusterNumber Γ‖) Γ :=
        Summable.tsum_finsetSum fun W _ ↦ hs W
    _ ≤ ∑ W ∈ 𝔅, F.θ W := Finset.sum_le_sum fun W hW ↦ h.tsum_incompatible_le W (h𝔅 hW)

/-- **The bound of the interactions** ([WL] `def:dressed-loop`(i)):
`|Q_k(𝔅)| ≤ Π_{W ∈ 𝔅} e^{θ(W)}` for a set of groups of the term. -/
theorem norm_interaction_le (h : F.IsDressedCore π c b a hG)
    {𝔅 : Finset (TermGroup C γ t.label.ord_le)} (h𝔅 : (𝔅 : Set _) ⊆ F.groups) :
    ‖F.interaction 𝔅‖ ≤ ∏ W ∈ 𝔅, Real.exp (F.θ W) := by
  rw [interaction, Complex.norm_exp, ← Real.exp_sum]
  refine Real.exp_le_exp.2 (((Complex.re_le_norm _).trans_eq (norm_neg _)).trans ?_)
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · simpa only [norm_indicator_eq_indicator_norm] using h.summable_clusterNumber.indicator _
  · simpa only [norm_indicator_eq_indicator_norm] using h.tsum_incompatible_family_le h𝔅

end IsDressedCore

namespace IsDressed

/- Lean reserves inherited field names. Export the specialisations so that qualified
applications such as `IsDressed.θ_le h` still work as well as `h.θ_le`. -/
namespace Projections
variable (self : F.IsDressed π c b a hG)
include self

theorem summable_familyTerm : type_of% self.summable_familyTerm := self.summable_familyTerm
theorem θ_nonneg : type_of% self.θ_nonneg := self.θ_nonneg
theorem θ_le : type_of% self.θ_le := self.θ_le
theorem summable_clusterNumber : type_of% self.summable_clusterNumber := self.summable_clusterNumber
theorem tsum_incompatible_le : type_of% self.tsum_incompatible_le := self.tsum_incompatible_le
theorem summable_insertionWeight : type_of% self.summable_insertionWeight :=
  self.summable_insertionWeight
theorem insertionWeight_le : type_of% self.insertionWeight_le := self.insertionWeight_le
theorem attached_eq_empty : type_of% self.attached_eq_empty := self.attached_eq_empty
theorem atoms_subset_attached : type_of% self.atoms_subset_attached := self.atoms_subset_attached
theorem made_le_of_mem_atoms : type_of% self.made_le_of_mem_atoms := self.made_le_of_mem_atoms
theorem eq_of_mem_atoms : type_of% self.eq_of_mem_atoms := self.eq_of_mem_atoms
theorem summable_attachedFamilyWeight : type_of% self.summable_attachedFamilyWeight :=
  self.summable_attachedFamilyWeight
theorem tsum_attachedFamilyWeight_le : type_of% self.tsum_attachedFamilyWeight_le :=
  self.tsum_attachedFamilyWeight_le
theorem perInsertionCoeff_nonneg : type_of% self.perInsertionCoeff_nonneg :=
  self.perInsertionCoeff_nonneg
theorem comparisonRegion_subset : type_of% self.comparisonRegion_subset :=
  self.comparisonRegion_subset
theorem perInsertion_le : type_of% self.perInsertion_le := self.perInsertion_le
theorem summable_tailCoeff : type_of% self.summable_tailCoeff := self.summable_tailCoeff
theorem tsum_tailCoeff_le : type_of% self.tsum_tailCoeff_le := self.tsum_tailCoeff_le
theorem summable_wrappingWeight : type_of% self.summable_wrappingWeight :=
  self.summable_wrappingWeight
theorem tsum_wrappingWeight_le : type_of% self.tsum_wrappingWeight_le := self.tsum_wrappingWeight_le
theorem summable_crossWeight : type_of% self.summable_crossWeight := self.summable_crossWeight
theorem tsum_crossWeight_le : type_of% self.tsum_crossWeight_le := self.tsum_crossWeight_le
theorem tsum_crossWeight_le_of_noLargeFields : type_of% self.tsum_crossWeight_le_of_noLargeFields :=
  self.tsum_crossWeight_le_of_noLargeFields
theorem norm_constant_le : type_of% self.norm_constant_le := self.norm_constant_le
theorem summable_localTerm : type_of% self.summable_localTerm := self.summable_localTerm
theorem localTerm_eq_zero : type_of% self.localTerm_eq_zero := self.localTerm_eq_zero
theorem tsum_localTerm_le : type_of% self.tsum_localTerm_le := self.tsum_localTerm_le
theorem tsum_localTerm_le_rCubeCount : type_of% self.tsum_localTerm_le_rCubeCount :=
  self.tsum_localTerm_le_rCubeCount
theorem isConnected_domain : type_of% self.isConnected_domain := self.isConnected_domain
theorem geomSize_le : type_of% self.geomSize_le := self.geomSize_le
theorem domains_meet : type_of% self.domains_meet := self.domains_meet
theorem ofCurrent_mem_stepSpace : type_of% self.ofCurrent_mem_stepSpace :=
  self.ofCurrent_mem_stepSpace
theorem reference_mem_stepSpace : type_of% self.reference_mem_stepSpace :=
  self.reference_mem_stepSpace
theorem stepNbhdPoints_subset_stepSpace : type_of% self.stepNbhdPoints_subset_stepSpace :=
  self.stepNbhdPoints_subset_stepSpace
theorem tsum_stepNorm_le : type_of% self.tsum_stepNorm_le := self.tsum_stepNorm_le
theorem tsum_productionWeight_le : type_of% self.tsum_productionWeight_le :=
  self.tsum_productionWeight_le
theorem tsum_productionWeight_cross_le : type_of% self.tsum_productionWeight_cross_le :=
  self.tsum_productionWeight_cross_le
theorem tsum_productionWeight_wrapping_le : type_of% self.tsum_productionWeight_wrapping_le :=
  self.tsum_productionWeight_wrapping_le

end Projections
export Projections (summable_familyTerm θ_nonneg θ_le summable_clusterNumber tsum_incompatible_le
  summable_insertionWeight insertionWeight_le attached_eq_empty atoms_subset_attached
  made_le_of_mem_atoms eq_of_mem_atoms summable_attachedFamilyWeight tsum_attachedFamilyWeight_le
  perInsertionCoeff_nonneg comparisonRegion_subset perInsertion_le summable_tailCoeff
  tsum_tailCoeff_le summable_wrappingWeight tsum_wrappingWeight_le summable_crossWeight
  tsum_crossWeight_le tsum_crossWeight_le_of_noLargeFields norm_constant_le summable_localTerm
  localTerm_eq_zero tsum_localTerm_le tsum_localTerm_le_rCubeCount isConnected_domain geomSize_le
  domains_meet ofCurrent_mem_stepSpace reference_mem_stepSpace stepNbhdPoints_subset_stepSpace
  tsum_stepNorm_le tsum_productionWeight_le tsum_productionWeight_cross_le
  tsum_productionWeight_wrapping_le)

variable (h : F.IsDressed π c b a hG)
include h

theorem atoms_eq_empty : type_of% (@h.toIsDressedCore.atoms_eq_empty) :=
  h.toIsDressedCore.atoms_eq_empty
theorem enorm_insertionAt_le_stepNorm :
    type_of% (@h.toIsDressedCore.enorm_insertionAt_le_stepNorm) :=
  h.toIsDressedCore.enorm_insertionAt_le_stepNorm
theorem insertionSup_stepNbhdPoints_le_stepNorm :
    type_of% (@h.toIsDressedCore.insertionSup_stepNbhdPoints_le_stepNorm) :=
  h.toIsDressedCore.insertionSup_stepNbhdPoints_le_stepNorm
theorem enorm_insertion_le_stepNorm_of_mem_stepNbhd :
    type_of% (@h.toIsDressedCore.enorm_insertion_le_stepNorm_of_mem_stepNbhd) :=
  h.toIsDressedCore.enorm_insertion_le_stepNorm_of_mem_stepNbhd
theorem tsum_stepNorm_made_le : type_of% (@h.toIsDressedCore.tsum_stepNorm_made_le) :=
  h.toIsDressedCore.tsum_stepNorm_made_le
theorem tsum_stepNorm_cross_made_le : type_of% (@h.toIsDressedCore.tsum_stepNorm_cross_made_le) :=
  h.toIsDressedCore.tsum_stepNorm_cross_made_le
theorem tsum_stepNorm_wrapping_made_le :
    type_of% (@h.toIsDressedCore.tsum_stepNorm_wrapping_made_le) :=
  h.toIsDressedCore.tsum_stepNorm_wrapping_made_le
theorem tsum_incompatible_family_le : type_of% (@h.toIsDressedCore.tsum_incompatible_family_le) :=
  h.toIsDressedCore.tsum_incompatible_family_le
theorem norm_interaction_le : type_of% (@h.toIsDressedCore.norm_interaction_le) :=
  h.toIsDressedCore.norm_interaction_le

end IsDressed

end DressedLoopForm

/-! ### The form without groups -/

namespace DressedLoopForm

/-- **The form without groups**: no groups, no clusters, `𝓔_k = 0`.  Its value is the normalised
product of the leading words; it is the form of the observable at the step `0` ([WL], the remark
after `def:dressed-loop`: "At `k = 0` there are no groups, the product `κ^{(0)}` is empty, and
`𝓔_0 = 0`"). -/
def leading : DressedLoopForm t γ (d := d) where
  groups := ∅
  Incompatible _ _ := True
  incompatible_symm _ _ h := h
  incompatible_of_not_disjoint _ _ _ := trivial
  insertion _ _ _ := 0
  domain _ := Set.univ
  θ _ := 0
  constant := 0
  localTerm _ _ := 0
  attached := ∅
  atoms _ := ∅
  perInsertionCoeff _ := 0
  subtracted _ := 0
  stepSpace := Set.univ

variable {t γ} in
/-- The form without groups has no clusters: `φ_0 = 0`. -/
@[simp]
theorem clusterNumber_leading : (leading t γ (d := d)).clusterNumber = 0 :=
  funext fun _ ↦ clusterNumber_eq_zero_of_not_isReferenceCluster _ fun h ↦
    have ⟨W, hW⟩ := Multiset.exists_mem_of_ne_zero h.1.ne_zero
    (h.2 W hW).1

variable {t γ} [Fintype κ] {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ}
  {hG : G.LieInput}

/-- A nonempty set of groups is not a family of the form without groups. -/
theorem familyTerm_leading_of_nonempty (x : t.Field) {𝔅 : Finset (TermGroup C γ t.label.ord_le)}
    (h𝔅 : 𝔅.Nonempty) : (leading t γ).familyTerm π a hG x 𝔅 = 0 := by
  obtain ⟨W, hW⟩ := h𝔅
  unfold familyTerm
  split_ifs with h
  · exact (Set.notMem_empty W (h.1 hW)).elim
  · rfl

/-- The form without groups has no nonempty families. -/
@[simp]
theorem familySum_leading (x : t.Field) : (leading t γ).familySum π a hG x = 0 := by
  refine (tsum_congr fun 𝔅 ↦ ?_).trans tsum_zero
  by_cases h𝔅 : 𝔅.Nonempty
  · rw [Set.indicator_of_mem h𝔅, familyTerm_leading_of_nonempty π x h𝔅]
  · exact Set.indicator_of_notMem h𝔅 _

/-- **The value of the form without groups** is the normalised product of the leading words. -/
@[simp]
theorem value_leading (κ₀ : ℂ) (x : t.Field) :
    (leading t γ).value π a hG κ₀ x = κ₀ * t.leadingWord π γ x := by
  rw [value, familySum_leading]
  simp [exponent, leading]

/-- **The form without groups satisfies the clauses**, with every constant, nonnegative bounds
(`DressedLoopBounds.Nonneg`) and an insertion bound which is nonnegative on the support (given by
`insertionBound_nonneg`, or `insertionBound_nonneg_of_Z_eq_empty` without large-field region):
all their sums are empty ([WL], the remark after `def:dressed-loop`). -/
theorem isDressed_leading (hb : b.Nonneg)
    (hins : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫,
      0 ≤ insertionBound c b t.label γ (t.backgroundField x) 𝔫) :
    (leading t γ (d := d)).IsDressed π c b a hG where
  summable_familyTerm x _ := summable_of_ne_finset_zero (s := {∅}) fun 𝔅 h𝔅 ↦ by
    rw [familyTerm_leading_of_nonempty π x (Finset.nonempty_iff_ne_empty.2
      (Finset.notMem_singleton.1 h𝔅)), norm_zero]
  θ_nonneg _ h := (Set.notMem_empty _ h).elim
  θ_le _ h := (Set.notMem_empty _ h).elim
  summable_clusterNumber := by simp
  tsum_incompatible_le _ h := (Set.notMem_empty _ h).elim
  summable_insertionWeight _ _ _ := by simp [boundGroups, leading]
  insertionWeight_le x hx 𝔫 := by
    simpa [insertionWeight, boundGroups, leading] using hins x hx 𝔫
  attached_eq_empty _ := rfl
  atoms_subset_attached _ := le_rfl
  made_le_of_mem_atoms _ _ h := (Set.notMem_empty _ h).elim
  eq_of_mem_atoms _ _ _ h := (Set.notMem_empty _ h).elim
  perInsertionCoeff_nonneg _ h := (Set.notMem_empty _ h.1).elim
  comparisonRegion_subset _ h := (Set.notMem_empty _ h.1).elim
  perInsertion_le _ _ _ h := (Set.notMem_empty _ h.1).elim
  summable_tailCoeff _ := by simp [deviationGroups, IsDeviationSpecies, leading]
  tsum_tailCoeff_le _ r _ := by
    simpa [deviationGroups, IsDeviationSpecies, leading] using
      mul_nonneg (mul_nonneg hb.devCoeff (sq_nonneg _)) (tailSum_nonneg c.tailRate r)
  isGaugeInvariant_domain _ h := (Set.notMem_empty _ h).elim
  ofCurrent_mem_domain _ h := (Set.notMem_empty _ h).elim
  trivial_mem_domain _ h := (Set.notMem_empty _ h).elim
  insertion_gauge _ h := (Set.notMem_empty _ h).elim
  norm_constant_le := by simpa [leading] using hb.constBound
  summable_localTerm _ := by simp [leading]
  localTerm_eq_zero _ _ _ := rfl
  tsum_localTerm_le j _ := by simpa [leading] using hb.localBound (j + 1 : ℕ)
  tsum_localTerm_le_rCubeCount j := by
    simp only [leading, norm_zero, tsum_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg c.Cblock_nonneg (by positivity))
      (hb.localBound _)) (Nat.cast_nonneg _)
  summable_attachedFamilyWeight x _ := by
    rw [attachedFamilyWeight_of_attached_eq_empty (leading t γ) rfl a hG x]
    exact summable_of_ne_finset_zero (s := {∅}) fun 𝔅 h𝔅 ↦
      Set.indicator_of_notMem (by simpa using h𝔅) _
  tsum_attachedFamilyWeight_le x _ := by
    rw [attachedFamilyWeight_of_attached_eq_empty (leading t γ) rfl a hG x,
      tsum_eq_single ∅ fun 𝔅 h𝔅 ↦ Set.indicator_of_notMem h𝔅 _]
    simpa using Real.one_le_exp (mul_nonneg c.Cfam_nonneg (Nat.cast_nonneg _))
  isConnected_domain _ h := (Set.notMem_empty _ h).elim
  geomSize_le _ h := (Set.notMem_empty _ h).elim
  domains_meet _ h := (Set.notMem_empty _ h).elim
  ofCurrent_mem_stepSpace _ _ := Set.mem_univ _
  reference_mem_stepSpace := Set.mem_univ _
  stepNbhdPoints_subset_stepSpace := Set.subset_univ _
  tsum_stepNorm_le _ _ := by simp [deviationGroups, IsDeviationSpecies, leading]
  summable_wrappingWeight _ _ _ := by simp [wrappingGroups, IsWrappingSpecies, leading]
  tsum_wrappingWeight_le _ _ _ := by
    simpa [wrappingGroups, IsWrappingSpecies, leading] using hb.wrapBound
  summable_crossWeight _ _ _ := by simp [crossGroups, IsCrossSpecies, leading]
  tsum_crossWeight_le _ _ j _ := by
    simpa [crossGroups, IsCrossSpecies, leading] using
      mul_nonneg (hb.crossGrowth j) (hb.crossBound j)
  tsum_crossWeight_le_of_noLargeFields _ _ _ j _ := by
    simpa [crossGroups, IsCrossSpecies, leading] using hb.crossBound j
  tsum_productionWeight_le _ _ := by simp [leading]
  tsum_productionWeight_cross_le _ _ := by simp [IsCrossSpecies, leading]
  tsum_productionWeight_wrapping_le _ _ := by simp [IsWrappingSpecies, leading]

end DressedLoopForm

variable [Fintype κ] (c : DressedLoopConstants Λ) (b : DressedLoopBounds) (a : ℂ)
  (hG : G.LieInput) (κ₀ : ℂ)

/-- **A dressed loop of the step `k`** on the term `t` ([WL] `def:dressed-loop`), for the loops
`γ_c` with the representations `π_c`, the constants `c`, the numbers `b` of the bounds at the step,
the spacing `a` of the current and the normalisation `κ₀ = Π_i κ^{(k)}(C_i, χ_i)`: a function of
the fields of the term which, at every field of the support of the term, is the value
`eq:dressed-loop` of objects (a)–(e) satisfying the clauses of the definition
(`DressedLoopForm.IsDressed`, of which the module docstring lists the clauses not yet
formalised). -/
def IsDressedLoop (W : t.Field → ℂ) : Prop :=
  ∃ F : DressedLoopForm t γ (d := d), F.IsDressed π c b a hG ∧
    ∀ x, t.integrand x ≠ 0 → W x = F.value π a hG κ₀ x

end CoreLean.WilsonLoop
