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
* `FullDressedLoopForm.IsFullyDressed`: the strong class.
* `FullDressedLoopForm.IsFullyDressedFormOf`: a form in the strong class whose value is a given
  function on the support.
* `FullDressedLoopForm.RegularPartIn`: the regular groups of a form are regular groups of another
  form, with the same data ([WL] `prop:old-regions`(ii)).
* `CoreLean.WilsonLoop.IsFullyDressedLoop`: a function of the fields of the term which is the
  value of a form of the strong class.

## Main statements

* `FullDressedLoopForm.IsFullyDressed.isDressed`, `IsFullyDressedLoop.isDressedLoop`: the strong
  class lies in the class of [WL].
* `FullDressedLoopForm.isFullyDressed_leading`: the base case, the form without groups.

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
* **The weights `θ`.**  Each `TermGroup` carries its production step `j(W)`. The form records
  one `DressedLoopForm.θ W` per group, fixed at that step ([WL] `prop:carried-sup`).
  Clause (i) gives `0 ≤ θ(W) ≤ ν σ(W)/16`. Clause (5) keeps `e^{θ(W)}` at every step `j ≤ k`,
  so that `eq:generation-production` uses the same weight as `eq:carried-pointwise`.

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
`eq:species-production`, with the interaction exponent fixed at production. -/
def productionMadeWeight (c : DressedLoopConstants Λ) (W : TermGroup C γ t.label.ord_le) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (F.θ W)) * F.madeWeight c W

/-- The summand in [WL] `eq:production-clause`, with the same exponential and cube count
as `DressedLoopForm.productionWeight` and the recorded size `S_W`. -/
theorem productionMadeWeight_eq (c : DressedLoopConstants Λ) (W : TermGroup C γ t.label.ord_le) :
    F.productionMadeWeight c W =
      ENNReal.ofReal (Real.exp (F.θ W + W.sizeWeight c.ν Λ) * W.2.domain.card) * F.madeSize W := by
  rw [Real.exp_add, mul_assoc, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
  rfl

variable [Fintype κ]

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
/-- **A fully dressed form of `W`** ([WL] `def:dressed-loop`, in the strong class): `F` is in the
strong class (`IsFullyDressed`) and its value with the normalisation `κ₀` is `W` at every field of
the support. -/
structure IsFullyDressedFormOf (κ₀ : ℂ) (W : t.Field → ℂ) : Prop where
  /-- The form is in the strong class. -/
  isFullyDressed : F.IsFullyDressed π c bs a hG
  /-- The value of the form is `W` on the support. -/
  value_eq : ∀ x, t.integrand x ≠ 0 → W x = F.value π a hG κ₀ x

/-! ### The regular groups of a term among the groups of another -/

/-- **The regular groups of `F` are regular groups of `F₀`, with the same data** ([WL]
`prop:old-regions`(ii): "the regular groups of the term at the step `k + 1` are among the groups
of `ℓ₀` with the same insertions, and they satisfy … with the constants of `ℓ₀`"), for forms on
two terms of the same order: every regular group of `F` (`DressedLoopForm.regularGroups`, the
groups which are not attached) is a regular group of `F₀`, with the same insertion (the same
function of the pair on its dependence set and of the outer variables), the same flat value `c_W`,
the same coefficient `b_W` of `eq:per-insertion` and the same size `S_W` at its production.  The
domain, the intervals, the size and the extent are those of the group itself (`TermGroup`). -/
structure RegularPartIn {t₀ : CoreTerm C G k} (F₀ : FullDressedLoopForm t₀ γ (d := d)) :
    Prop where
  regularGroups_subset : F.regularGroups ⊆ F₀.regularGroups
  insertion_eq : ∀ W ∈ F.regularGroups, F.insertion W = F₀.insertion W
  subtracted_eq : ∀ W ∈ F.regularGroups, F.subtracted W = F₀.subtracted W
  perInsertionCoeff_eq : ∀ W ∈ F.regularGroups, F.perInsertionCoeff W = F₀.perInsertionCoeff W
  madeSize_eq : ∀ W ∈ F.regularGroups, F.madeSize W = F₀.madeSize W

omit [Fintype κ] in
/-- The regular groups of a form are among its own groups. -/
theorem RegularPartIn.refl : F.RegularPartIn F where
  regularGroups_subset := subset_rfl
  insertion_eq _ _ := rfl
  subtracted_eq _ _ := rfl
  perInsertionCoeff_eq _ _ := rfl
  madeSize_eq _ _ := rfl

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
