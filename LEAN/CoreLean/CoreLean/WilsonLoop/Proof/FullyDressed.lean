module

public import CoreLean.WilsonLoop.Core.PairFamilies
public import CoreLean.WilsonLoop.Proof.DressedLoopClass

/-!
# The strong class of dressed loops — [WL] `def:dressed-loop`, `thm:inductive-step`

The proof of [WL] `thm:inductive-step` reads more of a dressed loop of the step `k` than the
clauses of `def:dressed-loop` at the step `k` (`DressedLoopForm.IsDressed`): the Schwarz estimates
of `sec:new-deviation` and `sec:carried-complex` need the insertions holomorphic on the sets
`𝒟_W = ⋃_U 𝒮_j(U)|_{X^+_W}` of `eq:production-space`, about the real configurations of the step
`j` at which `W` was made; `prop:carried-sup`, `prop:old-regions` and `lem:cross-wrapping`(ii),
(iii) need the production clauses `eq:production-clause` and `eq:species-production` of every step
`j ≤ k`, with the sizes `S_W` which the groups had there; and the subtraction at the reference
data needs the insertions of the deviation species to vanish there.  This file states the class
with these clauses, `FullDressedLoopForm.IsFullyDressed`, on the objects of a dressed loop with
the data of the earlier steps which these clauses read (`FullDressedLoopForm`), its forgetful map
to the class of [WL] and its base case.

## Main definitions

* `CoreLean.WilsonLoop.TermGroup.IsMadeAtStep`: a group made at the step `j` is at a traversal of
  the step `j` or a cube of `π_j` (`TermGroup.IsMadeAt` at the step `k`).
* `CoreLean.WilsonLoop.FullDressedLoopForm`: the objects of a dressed loop with the real
  configurations of the steps `j ≤ k` and the sizes `S_W` of the groups at their production.
* `TermGroup.productionNbhd`: the set `𝒮_{j(W)}(V)|_{X^+_W}` of the production of a group.
* `FullDressedLoopForm.productionSpace`, `FullDressedLoopForm.productionSup`: the pairs of `𝒟_W`
  with their outer variables, and the supremum of `‖Y_W‖` there.
* `FullDressedLoopForm.productionMadeWeight` multiplies `madeWeight` by `e^{θ(W)}` to give
  `e^{θ(W) + ν σ(W) + ν_e ext(W)} S_W ℓ_W` in both production clauses.
* `DressedLoopForm.HasProductionTheta`: the choice `θ(W) = ν σ(W)/16` of [WL] `sec:assembly`.
* `FullDressedLoopForm.IsFullyDressedCore` adds the common conditions on earlier steps and
  reference values to `DressedLoopForm.IsDressedCore`.
* `FullDressedLoopForm.IsFullyDressed`: the strong class of [WL] `def:dressed-loop`.
* `FullDressedLoopForm.IsFullyDressedAtEndpoint`: the strong class with that choice.
* `FullDressedLoopForm.IsFullyDressedFormOf`: a form in the strong class whose value is a given
  function on the support.
* `FullDressedLoopForm.IsEndpointFormOf`: the same value witness with the production exponent.
* `FullDressedLoopForm.RegularPartIn`: the regular groups of a form are regular groups of another
  form, with the same data ([WL] `prop:old-regions`(ii)).
* `CoreLean.WilsonLoop.IsFullyDressedLoop`: a function of the fields of the term which is the
  value of a form of the strong class.

## Main statements

* `TermGroup.productionNbhd_eq_stepNbhd` identifies the production neighbourhood with the
  step neighbourhood at the order of production ([WL] `eq:production-space`).
* `FullDressedLoopForm.IsFullyDressed.isDressed`, `IsFullyDressedLoop.isDressedLoop`: the strong
  class lies in the class of [WL].
* `FullDressedLoopForm.IsFullyDressed.isFullyDressedCore` forgets the gauge and insertion
  domain conditions and the estimates and holomorphy on the production domains.
* `FullDressedLoopForm.isFullyDressed_leading`: the base case, the form without groups.
* `FullDressedLoopForm.RegularPartIn.θ_eq` and `tsum_madeWeight_le`, `tsum_madeWeight_cross_le`,
  `tsum_madeWeight_wrapping_le` transfer the exponent and production bounds from a flat witness.
* `FullDressedLoopForm.RegularPartIn.tsum_mul_madeWeight_le`: the comparison of the sums of
  `w(W) e^{ν σ(W) + ν_e ext(W)} S_W ℓ_W` over the regular groups of the two forms, for every set of
  groups and every multiplier `w`.
* `FullDressedLoopForm.RegularPartIn.tsum_mul_madeWeight_le_productionBound`, with its versions
  for the cross and the wrapping species: the bounds of the flat form at every step `j ≤ k`, for a
  multiplier at most `e^{θ₀(W)}`, with `θ₀` the exponent of the flat form.

## Implementation notes

* **The clauses.**  Writing `j(W) ≤ k` for the step at which `W` was made, the clauses beyond
  those of `IsDressed` (with the bounds `bs k` of the step `k`) are those of the plan of the
  inductive step: (1) `1 ≤ σ(W)` and `#_j(X_W) + n_j(W)/M ≤ u_⋆ σ(W)`, which are
  `TaggedGroup.one_le_size` and `IsDressed.geomSize_le`; (2) the real configurations
  `realConf j`, `j ≤ k`, are invariant under the gauge transformations with values in `G`, contain
  at `j = k` those of the term (`CoreTerm.realPoints`), among them the reference data, and on the
  term without large-field regions decrease with `j` ([WL] `lem:background-averages`, which is
  stated for that term only: a background of a later step is one of every earlier step); (3)
  `𝒟_W ⊆ domain W` and `Y_W` is holomorphic on each set `𝒮_{j(W)}(U)|_{X^+_W}`
  (`PairOn.HolomorphicOn`), with the radius `𝖺_{j(W)}` of the bounds `bs (j(W))`; (4)
  `sup_{𝒟_W} ‖Y_W‖ + |c_W| ≤ S_W`; (5) `eq:production-clause` and `eq:species-production` at every
  step `1 ≤ j ≤ k`, for the groups made at the step `j`, with the bounds `bs j`, on the term
  without large-field regions; (6) the insertions of the deviation species vanish at the reference
  data.
* **Data of the earlier steps.**  The real configurations of a step `j < k` and the sizes `S_W` are
  those of the term of the step `j` from which `t` descends, which the term does not record; they
  are data of the form (`FullDressedLoopForm extends DressedLoopForm`), constrained by the clauses.
  The size `S_W` is data, and not the supremum over `𝒟_W`, so that the clause (4) can later be
  joined by the bound over the whole space of the step `j(W)` of [WL] (`def:dressed-loop`(vii)).
* **Two sizes, two production clauses at the step `k`.**  The size recorded at the production
  (`madeSize`, with `productionMadeWeight`) is not the size read off the form at the step `k`
  (`DressedLoopForm.productionSize`, with `productionWeight`, a supremum over the space of the
  step `k`, which is data of the form); no inequality relates them yet.  `IsDressed` states
  `eq:production-clause` at the step `k` with the latter, the strong class at every step `j ≤ k`
  with the former, so that at `j = k` the clause is stated twice, once with each size.  The two
  become one when the space of the step is defined (plan item 7: restrictions of the points of the
  constructions of the term), and then `productionSize W ≤ madeSize W` for `j(W) = k`.
* **The weights `θ`.** [WL] `def:dressed-loop`(i) allows `0 ≤ θ(W) ≤ ν σ(W)/16`. In
  `sec:assembly` the construction takes the upper endpoint for all groups, including carried ones.
  Since `TaggedGroup.size` is fixed at production, this keeps the same weight in
  `eq:generation-production` and `eq:carried-pointwise` ([WL] `prop:carried-sup`). The construction
  uses `IsEndpointFormOf` for its forms and flat witnesses. The class `IsFullyDressedFormOf`
  allows the whole interval.
* **Multipliers on the regular part.**  `RegularPartIn` does not compare the exponents `θ` of the
  two forms, so the transferred bounds ask for a domination of the multiplier by the exponential
  of the flat form.  For two forms with the choice of `sec:assembly` it holds with equality
  (`RegularPartIn.θ_eq`), which gives `RegularPartIn.tsum_madeWeight_le` and its versions.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `def:dressed-loop`(iii),
  (vii), `eq:production-space`, `eq:production-clause`, `eq:species-production`,
  `lem:background-averages`, `thm:inductive-step`, `cor:dressed-every-step`.
-/

@[expose] public section

open Finset PiTensorProduct

open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {Λ : ℝ}

/-! ### Groups made at an earlier step -/

namespace TermGroup

variable {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k ≤ C.k}
  (W : TermGroup C γ hk)

/-- **A group made at the step `j` is at a place** `p` of that step ([WL] `def:dressed-loop`(vii),
`eq:production-clause` at the step `j`): the places are the traversals `𝔫` of the step `j`
(`Sum.inl 𝔫`) and the cubes `q` of `π_j` (`Sum.inr q`); a group made at the step `j` is at a
traversal in one of its intervals, and at a cube contained in its domain `X_W`. -/
def IsMadeAtStep (j : ℕ) (hj : j ≤ C.k) (p : (κ × ℕ) ⊕ (C.pi j hj).Idx) : Prop :=
  (W.1 : ℕ) + 1 = j ∧ p.elim (fun 𝔫 ↦ 𝔫 ∈ W.2.traversalsAt (C.L ^ j))
    fun q ↦ (C.pi j hj).sites q ⊆ (C.groupGrid hk W.1).unionSites W.2.domain

/-- At the step `k` of the term, `IsMadeAtStep` is `IsMadeAt`. -/
theorem isMadeAtStep_iff_isMadeAt (p : (κ × ℕ) ⊕ (C.pi k hk).Idx) :
    W.IsMadeAtStep k hk p ↔ W.IsMadeAt p :=
  Iff.rfl

/-- **The set `𝒮_j(V)|_{X^+_W}` of the production of a group** ([WL] `eq:production-space`): the
pairs on the dependence set `X^+_W` near the configuration `V`, in the space of the step
`j = j(W)` at which `W` was made, with the constants `β_d`, `c_F` of `c` and the radius `𝖺_j` of
the bounds `bs j` of the step `j`. -/
def productionNbhd (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds)
    (V : GField G C.size) : Set (PairOn N (W.2.dependenceSet (8 * C.M))) :=
  stepNbhd G C.toScales c.βd c.cF (W.1 + 1) (bs (W.1 + 1)).stepRadius V.toConfig
    (W.2.dependenceSet (8 * C.M))

end TermGroup

/-- The production neighbourhood of a group made at step `n` is the step neighbourhood
at radius `𝖺_n` on its dependence set ([WL] `eq:production-space`, `eq:space-of-step`). -/
theorem TermGroup.productionNbhd_eq_stepNbhd {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}
    {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k n : ℕ} {hk : k ≤ C.k}
    (W : TermGroup C γ hk) {Λ : ℝ} {b : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
    {V : GField G C.size} (hn : (W.1 : ℕ) + 1 = n) :
    W.productionNbhd b bs V =
      stepNbhd G C.toScales b.βd b.cF n (bs n).stepRadius V.toConfig
        (W.2.dependenceSet (8 * C.M)) := by
  subst n
  rw [TermGroup.productionNbhd]

/-- Membership on the dependence set of a group made at step `n` ([WL] `eq:production-space`,
`eq:space-of-step`), with the step radius at that order. -/
theorem TermGroup.mem_productionNbhd_iff {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}
    {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k n : ℕ} {hk : k ≤ C.k}
    (W : TermGroup C γ hk) {Λ : ℝ} {b : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
    {V : GField G C.size} {p : PairOn N (W.2.dependenceSet (8 * C.M))}
    (hn : (W.1 : ℕ) + 1 = n) :
    p ∈ W.productionNbhd b bs V ↔
      p ∈ stepNbhd G C.toScales b.βd b.cF n (bs n).stepRadius V.toConfig
        (W.2.dependenceSet (8 * C.M)) := by
  rw [W.productionNbhd_eq_stepNbhd hn]

/-! ### The objects of a dressed loop with the data of the earlier steps -/

variable {k : ℕ} (t : CoreTerm C G k) {κ : Type*} [DecidableEq κ] {d : κ → ℕ}
  (π : ∀ c, UnitaryRep G (d c)) (γ : κ → List (Bond C.size))

/-- **The objects of a dressed loop with the data of the earlier steps** ([WL]
`def:dressed-loop`(iii), (vii)): the objects of a dressed loop on the term (`DressedLoopForm`),
with the real configurations of the steps `j ≤ k` and their outer variables (`realConf j`), about
which the insertions of the groups made at the step `j` are given, and the sizes `S_W` of the
groups at their production.  The class `FullDressedLoopForm.IsFullyDressed` constrains them. -/
structure FullDressedLoopForm extends DressedLoopForm t γ (d := d) where
  /-- The real configurations of the step `j`, with their outer variables, about which the
  insertions of the groups made at the step `j` are given ([WL] `def:dressed-loop`(iii)).  The
  class bounds them from below only: at `j = k` they contain the real points of the term, and on
  the term without large-field regions those of every later step. -/
  realConf : ℕ → Set (GField G C.size × ((j : ℕ) → Form1 N (C.cellNum j)))
  /-- The size `S_W = ‖Y_W‖_{(j)} + |c_W|` of a group at the step `j = j(W)` at which it was made
  ([WL] `def:dressed-loop`(vii)), recorded at that step.  It is not
  `DressedLoopForm.productionSize`, the size read off the form at the current step `k` (the
  supremum over the space of the step `k`, `DressedLoopForm.stepSpace`, plus `|c_W|`): the two
  are not related in general, since the space of the step `k` is data of the form and need not lie
  in the domain `𝒟_W` of the production (`productionSpace`), which bounds `madeSize` from below
  (`IsFullyDressed.productionSup_add_le`).  [WL] has `S_W = ‖Y_W‖_{(k)} + |c_W|` for `j(W) = k`. -/
  madeSize : TermGroup C γ t.label.ord_le → ℝ≥0∞

namespace DressedLoopForm

variable {t γ} {ν : ℝ}

/-- The choice of [WL] `sec:assembly` in `def:dressed-loop`(i). Only groups of the form
are constrained. The size is the one recorded at production. -/
def HasProductionTheta (F : DressedLoopForm t γ (d := d)) (ν : ℝ) : Prop :=
  ∀ W ∈ F.groups, F.θ W = ν * W.2.size / 16

/-- A carried group keeps its interaction exponent across steps ([WL] `prop:carried-sup`).
Equality of the recorded sizes suffices, even for groups of different orders. -/
theorem HasProductionTheta.θ_eq_of_size_eq {k' : ℕ} {t' : CoreTerm C G k'}
    {F : DressedLoopForm t γ (d := d)} {F' : DressedLoopForm t' γ (d := d)}
    (h : F.HasProductionTheta ν) (h' : F'.HasProductionTheta ν)
    {W : TermGroup C γ t.label.ord_le} {W' : TermGroup C γ t'.label.ord_le}
    (hW : W ∈ F.groups) (hW' : W' ∈ F'.groups) (hs : W.2.size = W'.2.size) :
    F.θ W = F'.θ W' := by
  rw [h W hW, h' W' hW', hs]

end DressedLoopForm

namespace FullDressedLoopForm

variable {t π γ} (F : FullDressedLoopForm t γ (d := d))

/-- **The domain `𝒟_W` of the production of a group, with the outer variables** ([WL]
`eq:production-space`): the pairs `(q, o)` with `q` in the set `𝒮_j(U)|_{X^+_W}` about a real
configuration `(U, o)` of the step `j = j(W)` at which `W` was made
(`TermGroup.productionNbhd`). -/
def productionSpace (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds)
    (W : TermGroup C γ t.label.ord_le) :
    Set (PairOn N (W.2.dependenceSet (8 * C.M)) × ((j : ℕ) → Form1 N (C.cellNum j))) :=
  {p | ∃ V, (V, p.2) ∈ F.realConf (W.1 + 1) ∧ p.1 ∈ W.productionNbhd c bs V}

variable {F} in
/-- A pair in the local production neighbourhood of a real configuration at the step where
`W` was made belongs to the production space with the same outer variables
([WL] `def:dressed-loop`(iii), `eq:production-space`). -/
theorem mem_productionSpace_of_mem_productionNbhd
    {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds}
    {W : TermGroup C γ t.label.ord_le} {U : GField G C.size}
    {o : ∀ i, Form1 N (C.cellNum i)}
    {q : PairOn N (W.2.dependenceSet (8 * C.M))}
    (hU : (U, o) ∈ F.realConf (W.1 + 1)) (hq : q ∈ W.productionNbhd c bs U) :
    (q, o) ∈ F.productionSpace c bs W :=
  ⟨U, hU, hq⟩

/-- **The supremum of an insertion over the domain of its production** `sup_{𝒟_W} ‖Y_W‖`, in
`ℝ≥0∞`. -/
def productionSup (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds)
    (W : TermGroup C γ t.label.ord_le) : ℝ≥0∞ :=
  ⨆ p ∈ F.productionSpace c bs W, ‖F.insertion W p.1 p.2‖ₑ

/-- The insertion at a pair of the domain of its production is at most the supremum there. -/
theorem enorm_insertion_le_productionSup (c : DressedLoopConstants Λ)
    (bs : ℕ → DressedLoopBounds) {W : TermGroup C γ t.label.ord_le} {p}
    (hp : p ∈ F.productionSpace c bs W) : ‖F.insertion W p.1 p.2‖ₑ ≤ F.productionSup c bs W :=
  le_iSup₂ (f := fun p (_ : p ∈ F.productionSpace c bs W) ↦ ‖F.insertion W p.1 p.2‖ₑ) p hp

/-- The factor `e^{ν σ(W) + ν_e ext(W)} S_W ℓ_W` of [WL] `eq:production-clause`, with the size
`S_W` at production and the number `ℓ_W = #_j(X_W)` of cubes of the domain. Clause (5) multiplies
this by the interaction weight `e^{θ(W)}` in `productionMadeWeight`. -/
def madeWeight (c : DressedLoopConstants Λ) (W : TermGroup C γ t.label.ord_le) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (W.sizeWeight c.ν Λ) * W.2.domain.card) * F.madeSize W

/-- The full weight of a group made at step `j(W)` in [WL] `eq:production-clause` and
`eq:species-production`, with the interaction exponent of the form. -/
def productionMadeWeight (c : DressedLoopConstants Λ) (W : TermGroup C γ t.label.ord_le) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (F.θ W)) * F.madeWeight c W

/-- The summand in [WL] `eq:production-clause`, with the same exponential and cube count
as `DressedLoopForm.productionWeight` and the recorded size `S_W`. -/
theorem productionMadeWeight_eq (c : DressedLoopConstants Λ) (W : TermGroup C γ t.label.ord_le) :
    F.productionMadeWeight c W =
      ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ) * W.2.domain.card) * F.madeSize W := by
  rw [Real.exp_add, mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  rfl

section

variable [Fintype κ]

variable (π) in
/-- The common clauses of the strong class of [WL] `def:dressed-loop`. These retain the
inclusions of real configurations, the bounds `eq:production-clause` and
`eq:species-production` at every step on the term without large fields, and vanishing of
deviation insertions at the reference data. Gauge invariance of the real configurations and
conditions on the individual production domains are imposed separately in `IsFullyDressed`. -/
structure IsFullyDressedCore (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds) (a : ℂ)
    (hG : G.LieInput) : Prop extends F.toDressedLoopForm.IsDressedCore π c (bs k) a hG where
  realConf_anti : t.label.NoLargeFields → ∀ i j, i ≤ j → j ≤ k → F.realConf j ⊆ F.realConf i
  realPoints_subset : t.realPoints ⊆ F.realConf k
  tsum_madeWeight_le : t.label.NoLargeFields → ∀ j (hj : j ≤ k) p,
    ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) p}.indicator
      (F.productionMadeWeight c) W ≤ ENNReal.ofReal (bs j).productionBound
  tsum_madeWeight_cross_le : t.label.NoLargeFields → ∀ j (hj : j ≤ k) p,
    ∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) p}.indicator
      (F.productionMadeWeight c) W ≤ ENNReal.ofReal (bs j).crossProductionBound
  tsum_madeWeight_wrapping_le : t.label.NoLargeFields → ∀ j (hj : j ≤ k) p,
    ∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) p}.indicator
      (F.productionMadeWeight c) W ≤ ENNReal.ofReal (bs j).wrapProductionBound
  insertion_trivial : ∀ W, F.IsDeviationSpecies W → F.insertion W PairOn.trivial 0 = 0

variable (π) in
/-- **The strong class of dressed loops** (the induction statement of [WL] `thm:inductive-step`,
`cor:dressed-every-step`), for the constants `c`, the bounds `bs j` of the steps `j ≤ k`, the
spacing `a` of the current: the clauses of [WL] `def:dressed-loop` at the step `k`
(`DressedLoopForm.IsDressed` with the bounds `bs k`) and

* the real configurations `realConf j` of the steps `j ≤ k` are invariant under the gauge
  transformations with values in `G`, the outer variables rotating by the adjoint action, contain
  at `j = k` those of the term (`CoreTerm.realPoints`), and on the term without large-field
  regions decrease with `j` ([WL] `lem:background-averages`, stated for that term);
* ([WL] `def:dressed-loop`(iii), `eq:production-space`) for every group `W`, made at the step
  `j = j(W)`, the pairs of `𝒟_W` lie in its domain, and the insertion is holomorphic on every set
  `𝒮_j(U)|_{X^+_W}` about a real configuration `(U, o)` of the step `j`, at the outer variables `o`;
* ([WL] `def:dressed-loop`(vii)) `sup_{𝒟_W} ‖Y_W‖ + |c_W| ≤ S_W`;
* ([WL] `eq:production-clause`, `eq:species-production` at every step `j ≤ k`) on the term without
  large-field regions, at every traversal of the step `j` and every cube of `π_j`, the weights
  `e^{θ(W) + ν σ(W) + ν_e ext(W)} S_W ℓ_W` of the groups made at the step `j` there sum to at most
  `2 C_{S'} ρ_j` (`(bs j).productionBound`), those of the cross species to at most
  `2 C_{S'} ρ_j e^{-ν_× d_j/M}` and those of the wrapping species to at most
  `2 C_{S'} ρ_j e^{-c_att N^{(j)}_min/M}`;
* ([WL] `def:dressed-loop`(ii)) the insertions of the deviation species vanish at the reference
  data. -/
structure IsFullyDressed (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds) (a : ℂ)
    (hG : G.LieInput) : Prop extends F.toDressedLoopForm.IsDressed π c (bs k) a hG where
  realConf_anti : t.label.NoLargeFields → ∀ i j, i ≤ j → j ≤ k → F.realConf j ⊆ F.realConf i
  realPoints_subset : t.realPoints ⊆ F.realConf k
  smul_mem_realConf : ∀ j ≤ k, ∀ p ∈ F.realConf j, ∀ w : GaugeTransform G.carrier C.size,
    (w • p.1, C.adLatticeForms (fun y ↦ (w y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) p.2) ∈ F.realConf j
  productionSpace_subset_domain : ∀ W ∈ F.groups, ∀ p ∈ F.productionSpace c bs W,
    p.1 ∈ F.domain W
  holomorphicOn_insertion : ∀ W ∈ F.groups, ∀ p ∈ F.realConf (W.1 + 1),
    PairOn.HolomorphicOn G (W.productionNbhd c bs p.1) fun q ↦ F.insertion W q p.2
  productionSup_add_le : ∀ W ∈ F.groups,
    F.productionSup c bs W + ‖F.subtracted W‖ₑ ≤ F.madeSize W
  tsum_madeWeight_le : t.label.NoLargeFields → ∀ j (hj : j ≤ k) p,
    ∑' W, {W | W ∈ F.groups ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) p}.indicator
      (F.productionMadeWeight c) W ≤ ENNReal.ofReal (bs j).productionBound
  tsum_madeWeight_cross_le : t.label.NoLargeFields → ∀ j (hj : j ≤ k) p,
    ∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) p}.indicator
      (F.productionMadeWeight c) W ≤ ENNReal.ofReal (bs j).crossProductionBound
  tsum_madeWeight_wrapping_le : t.label.NoLargeFields → ∀ j (hj : j ≤ k) p,
    ∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) p}.indicator
      (F.productionMadeWeight c) W ≤ ENNReal.ofReal (bs j).wrapProductionBound
  insertion_trivial : ∀ W, F.IsDeviationSpecies W → F.insertion W PairOn.trivial 0 = 0

namespace IsFullyDressed

variable {F} {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- In the strong class of [WL] `def:dressed-loop`, retain the common clauses, including
`eq:production-clause` and `eq:species-production`, independently of the gauge law. -/
theorem isFullyDressedCore (h : F.IsFullyDressed π c bs a hG) :
    F.IsFullyDressedCore π c bs a hG where
  toIsDressedCore := h.toIsDressed.toIsDressedCore
  realConf_anti := h.realConf_anti
  realPoints_subset := h.realPoints_subset
  tsum_madeWeight_le := h.tsum_madeWeight_le
  tsum_madeWeight_cross_le := h.tsum_madeWeight_cross_le
  tsum_madeWeight_wrapping_le := h.tsum_madeWeight_wrapping_le
  insertion_trivial := h.insertion_trivial

/-- **The strong class lies in the class of [WL]** (`def:dressed-loop` at the step `k`, with the
bounds of the step `k`). -/
theorem isDressed (h : F.IsFullyDressed π c bs a hG) :
    F.toDressedLoopForm.IsDressed π c (bs k) a hG :=
  h.toIsDressed

/-- On the term without large-field regions, the real configurations of the term are real
configurations of every step `j ≤ k`. -/
theorem realPoints_subset_realConf (h : F.IsFullyDressed π c bs a hG)
    (hℓ : t.label.NoLargeFields) {j : ℕ} (hj : j ≤ k) : t.realPoints ⊆ F.realConf j :=
  h.realPoints_subset.trans (h.realConf_anti hℓ j k hj le_rfl)

/-- On the term without large-field regions, the reference data is a real configuration of every
step `j ≤ k`. -/
theorem one_mem_realConf (h : F.IsFullyDressed π c bs a hG) (hℓ : t.label.NoLargeFields)
    {j : ℕ} (hj : j ≤ k) : ((1 : GField G C.size), 0) ∈ F.realConf j :=
  h.realPoints_subset_realConf hℓ hj t.one_mem_realPoints

/-- On the term without large-field regions, the background of the term at a field of its
support, with its outer variables, is a real configuration of every step `j ≤ k` ([WL]
`lem:background-averages`). -/
theorem mem_realConf_of_integrand_ne_zero (h : F.IsFullyDressed π c bs a hG)
    (hℓ : t.label.NoLargeFields) {j : ℕ} (hj : j ≤ k) {x : t.Field} (hx : t.integrand x ≠ 0) :
    (t.backgroundField x, t.outerVariables x) ∈ F.realConf j :=
  h.realPoints_subset_realConf hℓ hj (t.mem_realPoints_of_integrand_ne_zero hx)

/-- **The insertion on the domain of its production is at most its size** `S_W`. -/
theorem enorm_insertion_le_madeSize (h : F.IsFullyDressed π c bs a hG)
    {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.groups) {p}
    (hp : p ∈ F.productionSpace c bs W) : ‖F.insertion W p.1 p.2‖ₑ ≤ F.madeSize W :=
  (F.enorm_insertion_le_productionSup c bs hp).trans
    (le_self_add.trans (h.productionSup_add_le W hW))

/-- **The number subtracted at the production of a group is at most its size** `S_W`. -/
theorem enorm_subtracted_le_madeSize (h : F.IsFullyDressed π c bs a hG)
    {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.groups) : ‖F.subtracted W‖ₑ ≤ F.madeSize W :=
  le_add_self.trans (h.productionSup_add_le W hW)

end IsFullyDressed

/-! ### The base case -/

variable (t γ) in
/-- **The form without groups, with its history**: the form without groups
(`DressedLoopForm.leading`), the real configurations of the term at every step and the sizes `0`.
It is the form of the observable at the step `0` ([WL], the remark after `def:dressed-loop`). -/
@[simps! toDressedLoopForm realConf madeSize]
def leading : FullDressedLoopForm t γ (d := d) where
  toDressedLoopForm := .leading t γ
  realConf _ := t.realPoints
  madeSize _ := 0

variable {c : DressedLoopConstants Λ} {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

variable (π) in
/-- **The form without groups is in the strong class** ([WL], the remark after
`def:dressed-loop`: "the clauses (i)–(vii) hold at `k = 0` with every constant, since all their
sums are empty"), for bounds of the step `k` which are nonnegative and an insertion bound which is
nonnegative on the support (as `DressedLoopForm.isDressed_leading`). -/
theorem isFullyDressed_leading (hb : (bs k).Nonneg)
    (hins : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫,
      0 ≤ insertionBound c (bs k) t.label γ (t.backgroundField x) 𝔫) :
    (leading t γ (d := d)).IsFullyDressed π c bs a hG where
  toIsDressed := DressedLoopForm.isDressed_leading π hb hins
  realConf_anti _ _ _ _ _ := subset_rfl
  realPoints_subset := subset_rfl
  smul_mem_realConf _ _ _ hp w := t.smul_mem_realPoints hp w
  productionSpace_subset_domain _ h := (Set.notMem_empty _ h).elim
  holomorphicOn_insertion _ h := (Set.notMem_empty _ h).elim
  productionSup_add_le _ h := (Set.notMem_empty _ h).elim
  tsum_madeWeight_le _ _ _ _ := by simp [DressedLoopForm.leading]
  tsum_madeWeight_cross_le _ _ _ _ := by
    simp [DressedLoopForm.leading, DressedLoopForm.IsCrossSpecies]
  tsum_madeWeight_wrapping_le _ _ _ _ := by
    simp [DressedLoopForm.leading, DressedLoopForm.IsWrappingSpecies]
  insertion_trivial _ _ := rfl

/-! ### Fully dressed forms of a function -/

variable (π c bs a hG) in
/-- [WL] `def:dressed-loop`(i) with the choice of `sec:assembly`: `θ(W) = ν σ(W)/16`
at production and every later step, for all groups of the form. -/
structure IsFullyDressedAtEndpoint : Prop extends F.IsFullyDressed π c bs a hG where
  /-- The interaction exponent of each group is fixed by its recorded size. -/
  hasProductionTheta : F.toDressedLoopForm.HasProductionTheta c.ν

variable (π) in
/-- The form without groups satisfies the endpoint choice of [WL] `sec:assembly`. -/
theorem isFullyDressedAtEndpoint_leading (hb : (bs k).Nonneg)
    (hins : ∀ x, t.integrand x ≠ 0 → ∀ 𝔫,
      0 ≤ insertionBound c (bs k) t.label γ (t.backgroundField x) 𝔫) :
    (leading t γ (d := d)).IsFullyDressedAtEndpoint π c bs a hG where
  toIsFullyDressed := isFullyDressed_leading π hb hins
  hasProductionTheta _ h := (Set.notMem_empty _ h).elim

variable (π c bs a hG) in
/-- **A fully dressed form of `W`** ([WL] `def:dressed-loop`, in the strong class): `F` is in the
strong class (`IsFullyDressed`) and its value with the normalisation `κ₀` is `W` at every field of
the support. -/
structure IsFullyDressedFormOf (κ₀ : ℂ) (W : t.Field → ℂ) : Prop where
  /-- The form is in the strong class. -/
  isFullyDressed : F.IsFullyDressed π c bs a hG
  /-- The value of the form is `W` on the support. -/
  value_eq : ∀ x, t.integrand x ≠ 0 → W x = F.value π a hG κ₀ x

variable (π c bs a hG) in
/-- A value witness of [WL] `def:dressed-loop` with the choice of `sec:assembly`.
Forgetting the choice preserves the form, the normalisation and the equality on the support. -/
structure IsEndpointFormOf (κ₀ : ℂ) (W : t.Field → ℂ) : Prop
    extends F.IsFullyDressedFormOf π c bs a hG κ₀ W where
  /-- The construction takes the upper endpoint for each group. -/
  hasProductionTheta : F.toDressedLoopForm.HasProductionTheta c.ν

variable {F} in
/-- Forget the value identity of an endpoint witness ([WL] `sec:assembly`). -/
theorem IsEndpointFormOf.isFullyDressedAtEndpoint {κ₀ : ℂ} {W : t.Field → ℂ}
    (h : F.IsEndpointFormOf π c bs a hG κ₀ W) : F.IsFullyDressedAtEndpoint π c bs a hG :=
  ⟨h.isFullyDressed, h.hasProductionTheta⟩

end

/-! ### The regular groups of a term among the groups of another -/

/-- **The regular groups of `F` are regular groups of `F₀`, with the same data** ([WL]
`prop:old-regions`(ii): "the regular groups of the term at the step `k + 1` are among the groups
of `ℓ₀` with the same insertions, and they satisfy … with the constants of `ℓ₀`"), for forms on
two terms of the same order: every regular group of `F` (`DressedLoopForm.regularGroups`, the
groups which are not attached) is a regular group of `F₀`, with the same insertion (the same
function of the pair on its dependence set and of the outer variables), the same flat value `c_W`,
the same coefficient `b_W` of `eq:per-insertion` and the same size `S_W` at its production.  The
domain, the intervals, the size and the extent are those of the group itself (`TermGroup`).
For forms with the production choice, the size determines `θ` (`RegularPartIn.θ_eq`). -/
structure RegularPartIn {t₀ : CoreTerm C G k} (F₀ : FullDressedLoopForm t₀ γ (d := d)) :
    Prop where
  regularGroups_subset : F.regularGroups ⊆ F₀.regularGroups
  insertion_eq : ∀ W ∈ F.regularGroups, F.insertion W = F₀.insertion W
  subtracted_eq : ∀ W ∈ F.regularGroups, F.subtracted W = F₀.subtracted W
  perInsertionCoeff_eq : ∀ W ∈ F.regularGroups, F.perInsertionCoeff W = F₀.perInsertionCoeff W
  madeSize_eq : ∀ W ∈ F.regularGroups, F.madeSize W = F₀.madeSize W

/-- The regular groups of a form are among its own groups. -/
theorem RegularPartIn.refl : F.RegularPartIn F where
  regularGroups_subset := subset_rfl
  insertion_eq _ _ := rfl
  subtracted_eq _ _ := rfl
  perInsertionCoeff_eq _ _ := rfl
  madeSize_eq _ _ := rfl

namespace RegularPartIn

/-! ### Transfer of the production weights

The sums of the weights `e^{ν σ(W) + ν_e ext(W)} S_W ℓ_W` over the regular groups, for an arbitrary
multiplier `w(W)` in the place of `e^{θ(W)}`. -/

section Multiplier

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {Λ : ℝ} {k : ℕ} {t t₀ : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] {d : κ → ℕ} {γ : κ → List (Bond C.size)}
  {F : FullDressedLoopForm t γ (d := d)} {F₀ : FullDressedLoopForm t₀ γ (d := d)}

/-- Regular parts compose ([WL] `prop:old-regions`(ii), the induction on the step). -/
theorem trans {t₁ : CoreTerm C G k} {F₁ : FullDressedLoopForm t₁ γ (d := d)}
    (h : F.RegularPartIn F₀) (h₀ : F₀.RegularPartIn F₁) : F.RegularPartIn F₁ where
  regularGroups_subset := h.regularGroups_subset.trans h₀.regularGroups_subset
  insertion_eq W hW := (h.insertion_eq W hW).trans (h₀.insertion_eq W (h.regularGroups_subset hW))
  subtracted_eq W hW :=
    (h.subtracted_eq W hW).trans (h₀.subtracted_eq W (h.regularGroups_subset hW))
  perInsertionCoeff_eq W hW :=
    (h.perInsertionCoeff_eq W hW).trans (h₀.perInsertionCoeff_eq W (h.regularGroups_subset hW))
  madeSize_eq W hW := (h.madeSize_eq W hW).trans (h₀.madeSize_eq W (h.regularGroups_subset hW))

variable (c : DressedLoopConstants Λ) (h : F.RegularPartIn F₀)

include h

/-- The factor `e^{ν σ(W) + ν_e ext(W)} S_W ℓ_W` of [WL] `eq:production-clause` is the same in
the two forms at a regular group (`prop:old-regions`(ii)).  The exponents `θ` do not enter. -/
theorem madeWeight_eq {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.regularGroups) :
    F.madeWeight c W = F₀.madeWeight c W := by
  rw [madeWeight, madeWeight, h.madeSize_eq W hW]

/-- **The production of the regular groups is at most that of the flat form** ([WL]
`prop:old-regions`(ii)), over the groups of any set `P` and with any multiplier `w`. -/
theorem tsum_mul_madeWeight_le (P : Set (TermGroup C γ t.label.ord_le))
    (w : TermGroup C γ t.label.ord_le → ℝ≥0∞) :
    ∑' W, (F.regularGroups ∩ P).indicator (fun W ↦ w W * F.madeWeight c W) W ≤
      ∑' W, (F₀.regularGroups ∩ P).indicator (fun W ↦ w W * F₀.madeWeight c W) W := by
  refine tsum_le_tsum (Set.indicator_le' (fun W hW ↦ ?_) fun _ _ ↦ zero_le)
  have hW₀ : W ∈ F₀.regularGroups ∩ P := ⟨h.regularGroups_subset hW.1, hW.2⟩
  rw [Set.indicator_of_mem hW₀, h.madeWeight_eq c hW.1]

/-- The comparison with the full weight of the flat form, for a multiplier at most `e^{θ₀(W)}`
on the groups of the sum and a set `B` of groups of the flat form containing them. -/
theorem tsum_mul_madeWeight_le_productionMadeWeight {P B : Set (TermGroup C γ t.label.ord_le)}
    (hB : F₀.regularGroups ∩ P ⊆ B) {w : TermGroup C γ t.label.ord_le → ℝ≥0∞}
    (hw : ∀ W ∈ F.regularGroups, W ∈ P → w W ≤ ENNReal.ofReal (Real.exp (F₀.θ W))) :
    ∑' W, (F.regularGroups ∩ P).indicator (fun W ↦ w W * F.madeWeight c W) W ≤
      ∑' W, B.indicator (F₀.productionMadeWeight c) W := by
  refine tsum_le_tsum (Set.indicator_le' (fun W hW ↦ ?_) fun _ _ ↦ zero_le)
  rw [Set.indicator_of_mem (hB ⟨h.regularGroups_subset hW.1, hW.2⟩), h.madeWeight_eq c hW.1]
  exact mul_le_mul_left (hw W hW.1 hW.2) _

variable {c} [Fintype κ] {π : ∀ c, UnitaryRep G (d c)} {bs : ℕ → DressedLoopBounds} {a : ℂ}
  {hG : G.LieInput} (h₀ : F₀.IsFullyDressed π c bs a hG) (hZ : t₀.label.NoLargeFields)
  {w : TermGroup C γ t.label.ord_le → ℝ≥0∞}
  (hw : ∀ W ∈ F.regularGroups, w W ≤ ENNReal.ofReal (Real.exp (F₀.θ W)))

include h₀ hZ hw

/-- **[WL] `eq:production-clause` for the regular groups of any term, with the flat bound**
(`prop:old-regions`(ii)): at every step `j ≤ k`, every traversal and every cube of `π_j`, for a
multiplier at most `e^{θ₀(W)}`, with `θ₀` the exponent of the flat form, which may be any choice
in the interval of `def:dressed-loop`(i). -/
theorem tsum_mul_madeWeight_le_productionBound (j : ℕ) (hj : j ≤ k) (p) :
    ∑' W, (F.regularGroups ∩ {W | W.IsMadeAtStep j (hj.trans t.label.ord_le) p}).indicator
      (fun W ↦ w W * F.madeWeight c W) W ≤ ENNReal.ofReal (bs j).productionBound := by
  refine le_trans ?_ (h₀.tsum_madeWeight_le hZ j hj p)
  refine h.tsum_mul_madeWeight_le_productionMadeWeight c ?_ fun W hW _ ↦ hw W hW
  exact fun _ hW ↦ ⟨F₀.regularGroups_subset hW.1, hW.2⟩

/-- The cross part of [WL] `eq:species-production` for the regular groups of any term, with the
flat bound (`prop:old-regions`(ii)) and a multiplier at most `e^{θ₀(W)}`. -/
theorem tsum_mul_madeWeight_le_crossProductionBound (j : ℕ) (hj : j ≤ k) (p) :
    ∑' W, (F.regularGroups ∩
        {W | W.2.IsCross ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) p}).indicator
      (fun W ↦ w W * F.madeWeight c W) W ≤ ENNReal.ofReal (bs j).crossProductionBound := by
  refine le_trans ?_ (h₀.tsum_madeWeight_cross_le hZ j hj p)
  refine h.tsum_mul_madeWeight_le_productionMadeWeight c ?_ fun W hW _ ↦ hw W hW
  exact fun _ hW ↦ ⟨⟨hW.1.1, hW.1.2, hW.2.1⟩, hW.2.2⟩

/-- The wrapping part of [WL] `eq:species-production` for the regular groups of any term, with
the flat bound (`prop:old-regions`(ii)) and a multiplier at most `e^{θ₀(W)}`. -/
theorem tsum_mul_madeWeight_le_wrapProductionBound (j : ℕ) (hj : j ≤ k) (p) :
    ∑' W, (F.regularGroups ∩ {W | (¬W.2.IsCross ∧ ¬W.Embeds) ∧
        W.IsMadeAtStep j (hj.trans t.label.ord_le) p}).indicator
      (fun W ↦ w W * F.madeWeight c W) W ≤ ENNReal.ofReal (bs j).wrapProductionBound := by
  refine le_trans ?_ (h₀.tsum_madeWeight_wrapping_le hZ j hj p)
  refine h.tsum_mul_madeWeight_le_productionMadeWeight c ?_ fun W hW _ ↦ hw W hW
  exact fun _ hW ↦ ⟨⟨hW.1.1, hW.1.2, hW.2.1⟩, hW.2.2⟩

end Multiplier

/-! ### The production bounds with the exponent of the form -/

variable {c : DressedLoopConstants Λ}

variable {F} {t₀ : CoreTerm C G k} {F₀ : FullDressedLoopForm t₀ γ (d := d)}
  (h : F.RegularPartIn F₀)

include h

/-- The interaction exponents agree on regular groups of two forms with the production
choice ([WL] `prop:old-regions`(ii)). -/
theorem θ_eq {ν : ℝ} (hF : F.toDressedLoopForm.HasProductionTheta ν)
    (h₀ : F₀.toDressedLoopForm.HasProductionTheta ν)
    {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.regularGroups) :
    F.θ W = F₀.θ W :=
  hF.θ_eq_of_size_eq h₀ hW.1 (h.regularGroups_subset hW).1 rfl

/-- The summands in [WL] `eq:production-clause` and `eq:species-production` agree on the
regular groups, including the factor `e^{θ(W)}` (`prop:old-regions`(ii)). -/
theorem productionMadeWeight_eq (hF : F.toDressedLoopForm.HasProductionTheta c.ν)
    (h₀ : F₀.toDressedLoopForm.HasProductionTheta c.ν)
    {W : TermGroup C γ t.label.ord_le} (hW : W ∈ F.regularGroups) :
    F.productionMadeWeight c W = F₀.productionMadeWeight c W := by
  rw [FullDressedLoopForm.productionMadeWeight_eq, FullDressedLoopForm.productionMadeWeight_eq,
    h.θ_eq hF h₀ hW, h.madeSize_eq W hW]

/-- Restrict a flat production bound to regular groups ([WL] `prop:old-regions`(ii)). -/
theorem tsum_productionMadeWeight_le (hF : F.toDressedLoopForm.HasProductionTheta c.ν)
    (h₀ : F₀.toDressedLoopForm.HasProductionTheta c.ν)
    {A B : Set (TermGroup C γ t.label.ord_le)} (hA : A ⊆ F.regularGroups) (hAB : A ⊆ B) :
    ∑' W, A.indicator (F.productionMadeWeight c) W ≤
      ∑' W, B.indicator (F₀.productionMadeWeight c) W := by
  have hsum := h.tsum_mul_madeWeight_le_productionMadeWeight c (P := A)
    (w := fun W ↦ ENNReal.ofReal (Real.exp (F.θ W)))
    (Set.inter_subset_right.trans hAB) fun W hW _ ↦ by rw [h.θ_eq hF h₀ hW]
  rwa [Set.inter_eq_right.2 hA] at hsum

/-- Compare the sums at a place for any species determined by the group geometry among
regular groups ([WL] `prop:old-regions`(ii), `eq:species-production`). -/
theorem tsum_species_production_le (hF : F.toDressedLoopForm.HasProductionTheta c.ν)
    (h₀ : F₀.toDressedLoopForm.HasProductionTheta c.ν)
    (P : TermGroup C γ t.label.ord_le → Prop) (j : ℕ) (hj : j ≤ k) (p) :
    ∑' W, {W | (W ∈ F.groups ∧ W ∉ F.attached ∧ P W) ∧
        W.IsMadeAtStep j (hj.trans t.label.ord_le) p}.indicator (F.productionMadeWeight c) W ≤
      ∑' W, {W | (W ∈ F₀.groups ∧ W ∉ F₀.attached ∧ P W) ∧
        W.IsMadeAtStep j (hj.trans t.label.ord_le) p}.indicator (F₀.productionMadeWeight c) W := by
  refine h.tsum_productionMadeWeight_le hF h₀
    (fun _ hW ↦ ⟨hW.1.1, hW.1.2.1⟩) ?_
  rintro W ⟨⟨hW, ha, hs⟩, hp⟩
  obtain ⟨hW₀, ha₀⟩ := h.regularGroups_subset (a := W) ⟨hW, ha⟩
  exact ⟨⟨hW₀, ha₀, hs⟩, hp⟩

variable [Fintype κ] {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  (hF : F.toDressedLoopForm.HasProductionTheta c.ν)
  (h₀ : F₀.IsFullyDressedAtEndpoint π c bs a hG) (hZ : t₀.label.NoLargeFields)

include hF h₀ hZ

/-- The regular groups satisfy [WL] `eq:production-clause` at every production step with the
flat bound, including on terms with large fields (`prop:old-regions`(ii)). -/
theorem tsum_madeWeight_le (j : ℕ) (hj : j ≤ k) (p) :
    ∑' W, {W | W ∈ F.regularGroups ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) p}.indicator
      (F.productionMadeWeight c) W ≤ ENNReal.ofReal (bs j).productionBound :=
  h.tsum_mul_madeWeight_le_productionBound h₀.toIsFullyDressed hZ
    (fun W hW ↦ by rw [h.θ_eq hF h₀.hasProductionTheta hW]) j hj p

/-- The cross part of [WL] `eq:species-production` for regular groups on any term
(`prop:old-regions`(ii)). -/
theorem tsum_madeWeight_cross_le (j : ℕ) (hj : j ≤ k) (p) :
    ∑' W, {W | F.IsCrossSpecies W ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) p}.indicator
      (F.productionMadeWeight c) W ≤ ENNReal.ofReal (bs j).crossProductionBound := by
  have hset : {W | F.IsCrossSpecies W ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) p} =
      F.regularGroups ∩ {W | W.2.IsCross ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) p} := by
    ext W
    simp only [DressedLoopForm.IsCrossSpecies, DressedLoopForm.mem_regularGroups,
      Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
  rw [hset]
  exact h.tsum_mul_madeWeight_le_crossProductionBound h₀.toIsFullyDressed hZ
    (fun W hW ↦ by rw [h.θ_eq hF h₀.hasProductionTheta hW]) j hj p

/-- The wrapping part of [WL] `eq:species-production` for regular groups on any term
(`prop:old-regions`(ii)). -/
theorem tsum_madeWeight_wrapping_le (j : ℕ) (hj : j ≤ k) (p) :
    ∑' W, {W | F.IsWrappingSpecies W ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) p}.indicator
      (F.productionMadeWeight c) W ≤ ENNReal.ofReal (bs j).wrapProductionBound := by
  have hset : {W | F.IsWrappingSpecies W ∧ W.IsMadeAtStep j (hj.trans t.label.ord_le) p} =
      F.regularGroups ∩ {W | (¬W.2.IsCross ∧ ¬W.Embeds) ∧
        W.IsMadeAtStep j (hj.trans t.label.ord_le) p} := by
    ext W
    simp only [DressedLoopForm.IsWrappingSpecies, DressedLoopForm.mem_regularGroups,
      Set.mem_ofPred_eq, Set.mem_inter_iff, and_assoc]
  rw [hset]
  exact h.tsum_mul_madeWeight_le_wrapProductionBound h₀.toIsFullyDressed hZ
    (fun W hW ↦ by rw [h.θ_eq hF h₀.hasProductionTheta hW]) j hj p

end RegularPartIn

end FullDressedLoopForm

/-! ### Fully dressed loops -/

variable [Fintype κ] (c : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds) (a : ℂ)
  (hG : G.LieInput) (κ₀ : ℂ)

/-- **A dressed loop of the step `k` in the strong class** on the term `t`: a function of the
fields of the term which, at every field of the support, is the value `eq:dressed-loop` of a form
with the data of the earlier steps in the strong class (`FullDressedLoopForm.IsFullyDressedFormOf`,
for the bounds `bs j` of the steps `j ≤ k`). -/
def IsFullyDressedLoop (W : t.Field → ℂ) : Prop :=
  ∃ F : FullDressedLoopForm t γ (d := d), F.IsFullyDressedFormOf π c bs a hG κ₀ W

variable {t π γ c bs a hG κ₀} in
/-- **A dressed loop in the strong class is a dressed loop** ([WL] `def:dressed-loop`, with the
bounds of the step `k`). -/
theorem IsFullyDressedLoop.isDressedLoop {W : t.Field → ℂ}
    (h : IsFullyDressedLoop t π γ c bs a hG κ₀ W) :
    IsDressedLoop t π γ c (bs k) a hG κ₀ W :=
  let ⟨F, hF⟩ := h
  ⟨F.toDressedLoopForm, hF.isFullyDressed.isDressed, hF.value_eq⟩

end CoreLean.WilsonLoop
