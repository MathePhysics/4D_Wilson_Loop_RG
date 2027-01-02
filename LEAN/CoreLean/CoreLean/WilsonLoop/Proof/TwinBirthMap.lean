module

public import CoreLean.WilsonLoop.Core.ReplayedTerms
public import CoreLean.WilsonLoop.Core.StepGluing
public import CoreLean.WilsonLoop.Proof.RunMarks

/-!
# Birth scales for replaying a history — [WL] `lem:matched-decomposition`

## Main definitions

`CubeSystem.birthMap` assigns a scale to each site of a replay with trivial first step.
The default is two. An operation at order `j` of old order below two postpones birth on
its marked components to `j + 1`, except that a remaining component which fuses at the
next step must already be born at `j`. Later actions take precedence.

## Main statements

* `Label.operationIndex_castSucc` shows that the last operation preserves earlier marks.
* `CubeSystem.lt_birthMap_iff` describes the sites still unborn at a given step.
* `ParameterConstants.TubeSetting.birthMap_collar` gives the free collar for gluing that step.

## Implementation notes

The label version of [WL] `lem:matched-decomposition` uses these scales to prescribe the
choices of the twin. Supplement `S-def:matched-terms`(iii) defines the birth of a component
by descent through relics, independently of this sitewise prescription. The marks record
the step before treatment. Only the first class disappears at that order. Its components can be
grouped together since they prescribe the same birth. Replay uses the final history
throughout. A prefix alone cannot detect fusion at the step following its last order.

## References

Core `def:treated-components`, `lem:operation-gluing`, `lem:step-gluing`, the new label
after `lem:r-integrals`. [WL] `lem:matched-decomposition`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Density

variable {C : CubeSystem} {n : ℕ} {hn : n ≤ C.k}

/-- By freeness (Core `def:treated-components`(v)), a large-field site within two
layers of a small and old component belongs to the same component. -/
theorem Label.IsSmallOld.mem_unionSites_of_near {ℓ : Label C n} {x : Site C.size}
    {Q : OperationParams} {X : Finset (C.pi n hn).Idx}
    (hX : ℓ.IsSmallOld Q X) (hx : x ∈ (C.pi n hn).unionSites X) {y : Site C.size}
    (hy : y ∈ ℓ.Z n) (h : Near 2 ((C.r n hn).cubeOf x) ((C.r n hn).cubeOf y)) :
    y ∈ (C.pi n hn).unionSites X := by
  have hy' := Label.mem_unionSites_compAt hy
  by_cases he : ℓ.compAt y = X
  · exact he ▸ hy'
  have hd := hX.free _ (Label.compAt_mem_largeComponents hy) he
  exact (disjoint_left.1 hd (mem_enlargeIter.2
    ⟨_, mem_unionSites.1 (unionSites_subset_cover (C.pi_side_dvd_r hn) X hx), h.mono (by omega)⟩)
    (subset_enlargeIter _ _ (mem_unionSites.1
      (unionSites_subset_cover (C.pi_side_dvd_r hn) _ hy')))).elim

/-! ### Answers recorded in a mark -/

namespace Density

/-- Whether the step cube lies in `Λ` (Core `def:local-density`). -/
def HistoryMark.inΛ : HistoryMark → Bool
  | ((_, _, b), _) => b

/-- The step answer is recorded before any operation takes place. -/
@[simp]
theorem StepMarks.historyMark_mark (a : Bool × Bool × Bool) :
    StepMarks.historyMark.mark a = (a, none) := rfl

/-- Read the answer for `Λ`, independently of the operation mark. -/
@[simp]
theorem HistoryMark.inΛ_mk (u r b : Bool) (o : Option (Bool × Bool × SignedPerm (Fin 4))) :
    HistoryMark.inΛ ((u, r, b), o) = b := rfl

/-- The trivial mark lies in `Λ`. -/
@[simp]
theorem HistoryMark.inΛ_trivial : HistoryMark.inΛ .trivial = true := rfl

namespace OperationMarks

variable {A : Type} {a₀ : A} (m : OperationMarks A a₀)

/-- A plain mark joined with the answers of a first-class component
(Core `lem:operation-gluing`). -/
def IsFirstClass (a : A) : Prop :=
  ∃ b ∈ m.plain, ∃ o, m.mark b o = a ∧ o.2.1 = true

variable {m}

/-- A plain mark records no first-class treatment. -/
theorem not_isFirstClass_of_mem_plain {a : A} (ha : a ∈ m.plain) : ¬m.IsFirstClass a := by
  rintro ⟨b, hb, o, rfl, -⟩
  exact m.mark_notMem b hb o ha

/-- On a joined mark the first-class predicate reads precisely the second answer. -/
theorem isFirstClass_mark_iff {b : A} (hb : b ∈ m.plain) {o : Bool × Bool × SignedPerm (Fin 4)} :
    m.IsFirstClass (m.mark b o) ↔ o.2.1 = true := by
  refine ⟨?_, fun ho ↦ ⟨b, hb, o, rfl, ho⟩⟩
  rintro ⟨b', hb', o', h, ho'⟩
  have he := m.injOn_mark (x₁ := (b', o')) (x₂ := (b, o)) ⟨hb', trivial⟩ ⟨hb, trivial⟩ h
  rwa [← (Prod.mk.inj he).2]

/-- The concrete test on history marks decides first-class membership. -/
theorem isFirstClass_historyMark_iff {a : HistoryMark} :
    historyMark.IsFirstClass a ↔ a.2.map (·.2.1) = some true := by
  rcases a with ⟨a, _ | o⟩
  · exact iff_of_false (not_isFirstClass_of_mem_plain (StepMarks.historyMark_mem_plain a))
      (by simp)
  · exact (isFirstClass_mark_iff (StepMarks.historyMark_mem_plain a) (o := o)).trans
      (by simp)

instance (a : HistoryMark) : Decidable (historyMark.IsFirstClass a) :=
  decidable_of_iff _ isFirstClass_historyMark_iff.symm

end OperationMarks

end Density

/-- The operation records exactly the first-class components of its choice. -/
theorem Label.isFirstClass_operationAnswers_iff {ℓ : Label C n}
    {S : Finset (Finset (C.pi n hn).Idx)} {Q : OperationParams}
    {p : ℓ.Orientations S × ℓ.SmallOldChoice Q S} {X : Finset (C.pi n hn).Idx}
    {A : Type} {a₀ : A} {m : OperationMarks A a₀} {a : A} (ha : a ∈ m.plain) :
    m.IsFirstClass (m.mark a (Label.operationAnswers p X)) ↔ X ∈ p.2.choice.first := by
  rw [OperationMarks.isFirstClass_mark_iff ha]
  exact decide_eq_true_iff

namespace Label

open CubeSystem

/-- The operation at order `n + 1` preserves every earlier mark (Core
`lem:operation-gluing`), including the history of a second-class component
(Supplement `def:matched-terms`(iii)). -/
@[simp]
theorem operationIndex_castSucc {hk : n < C.k}
    {A : Type} {a₀ : A} {P : OperationParams} {ℓ : Label C (n + 1)}
    {S : Finset (Finset (C.pi (n + 1) ℓ.ord_le).Idx)} (m : Density.OperationMarks A a₀)
    (marks : C.HistorySlot (n + 1) hk → A) (p : ℓ.Orientations S × ℓ.SmallOldChoice P S)
    (q : C.HistorySlot n hk.le) :
    ℓ.operationIndex m marks p (HistorySlot.castSucc q) = marks (HistorySlot.castSucc q) :=
  Label.operationIndex_of_forall_not fun _ _ he ↦ absurd he (Nat.succ_lt_succ q.1.isLt).ne

end Label

namespace CubeSystem

variable (𝔥 : C.HistorySlot n hn → HistoryMark)

/-- Read the mark over a site at order `j` (Core `def:local-density`), trivial off `[1,n]`. -/
def markAt : ℕ → Site C.size → HistoryMark
  | 0, _ => .trivial
  | j + 1, x => if h : j < n then 𝔥 ⟨⟨j, h⟩, (C.s (j + 1) (h.trans_le hn)).cubeOf x⟩
    else .trivial

/-- The large fields of a step, from its answer about `Λ` (Core `lem:step-gluing`). -/
def stepSites (j : ℕ) : Finset (Site C.size) :=
  univ.filter fun x ↦ HistoryMark.inΛ (markAt 𝔥 j x) = false

/-- Sites marked first class by the operation (Core `lem:operation-gluing`). -/
def firstSites (j : ℕ) : Finset (Site C.size) :=
  univ.filter fun x ↦ OperationMarks.historyMark.IsFirstClass (markAt 𝔥 j x)

section

variable {𝔥} {j : ℕ} {x : Site C.size}

/-- There is no step at order zero. -/
@[simp]
theorem markAt_zero : markAt 𝔥 0 x = .trivial := rfl

/-- Within the history read the slot of the step cube containing the site. -/
theorem markAt_succ_of_lt (h : j < n) :
    markAt 𝔥 (j + 1) x = 𝔥 ⟨⟨j, h⟩, (C.s (j + 1) (h.trans_le hn)).cubeOf x⟩ := by
  rw [markAt, dite_eq_left h]

/-- A slot beyond the last step contributes the trivial mark. -/
theorem markAt_succ_of_le (h : n ≤ j) : markAt 𝔥 (j + 1) x = .trivial := by
  rw [markAt, dite_eq_right h.not_gt]

/-- The large-field sites are precisely the sites marked outside `Λ`. -/
@[simp]
theorem mem_stepSites : x ∈ stepSites 𝔥 j ↔ HistoryMark.inΛ (markAt 𝔥 j x) = false := by
  simp [stepSites]

/-- The first-class sites are precisely those with a first-class operation mark. -/
@[simp]
theorem mem_firstSites :
    x ∈ firstSites 𝔥 j ↔ OperationMarks.historyMark.IsFirstClass (markAt 𝔥 j x) := by
  simp [firstSites]

/-- No step has produced large fields at order zero. -/
@[simp]
theorem stepSites_zero : stepSites 𝔥 0 = ∅ := by
  ext x
  simp

/-- No operation has treated a component at order zero. -/
@[simp]
theorem firstSites_zero : firstSites 𝔥 0 = ∅ := by
  ext x
  simp [OperationMarks.not_isFirstClass_of_mem_plain OperationMarks.historyMark.trivial_mem]

end

/-- A region assigned one birth by an operation ([WL] `lem:matched-decomposition`):
the first class together, or a single remaining component (left or second class). -/
def BirthRegion (j : ℕ) (E : Finset (Site C.size)) : Prop :=
  E = firstSites 𝔥 j ∨ ∃ (hj : j ≤ C.k) (Y : Finset (C.r j hj).Idx),
    Y ∈ touchComponents (C.remainingCubes .historyMark 𝔥 j hj) ∧ E = (C.r j hj).unionSites Y

/-- One component at the next step meets the surviving large fields both in and outside
`E` ([WL] `lem:matched-decomposition`). The next operation has yet to act. -/
def Fuses (j : ℕ) (E : Finset (Site C.size)) : Prop :=
  ∃ (hj : j + 1 ≤ C.k) (Y : Finset (C.r (j + 1) hj).Idx),
    Y ∈ touchComponents ((C.r (j + 1) hj).meeting (stepSites 𝔥 (j + 1))) ∧
    ¬Disjoint ((C.r (j + 1) hj).unionSites Y) ((stepSites 𝔥 j \ firstSites 𝔥 j) ∩ E) ∧
    ¬Disjoint ((C.r (j + 1) hj).unionSites Y) ((stepSites 𝔥 j \ firstSites 𝔥 j) \ E)

open Classical in
/-- The scale prescribed by one action ([WL] `lem:matched-decomposition`). -/
noncomputable def birthOrder (j : ℕ) (E : Finset (Site C.size)) : ℕ :=
  if Fuses 𝔥 j E then j else j + 1

/-- A prescription at order `j` on a region containing `x`
([WL] `lem:matched-decomposition`). -/
def ActsOn (O : Set ℕ) (j : ℕ) (E : Finset (Site C.size)) (x : Site C.size) : Prop :=
  j ≤ n ∧ j ∈ O ∧ BirthRegion 𝔥 j E ∧ x ∈ E

open Classical in
/-- Birth in the twin, using the operations at orders in `O` ([WL] `lem:matched-decomposition`).
Taking the maximum implements the last action rule since each order gives `j` or `j + 1`. -/
noncomputable def birthMap (O : Set ℕ) (x : Site C.size) : ℕ :=
  max 2 (((range (n + 2)).filter fun b ↦
    ∃ j E, ActsOn 𝔥 O j E x ∧ birthOrder 𝔥 j E = b).sup id)

variable {𝔥} {E : Finset (Site C.size)} {i j : ℕ} {O : Set ℕ} {x : Site C.size}

/-- A fusion at the next step requires birth at this order. -/
theorem birthOrder_of_fuses (h : Fuses 𝔥 j E) : birthOrder 𝔥 j E = j :=
  ite_eq_left h

/-- Without fusion the birth is postponed to the next order. -/
theorem birthOrder_of_not_fuses (h : ¬Fuses 𝔥 j E) : birthOrder 𝔥 j E = j + 1 :=
  ite_eq_right h

/-- The first class is erased at once (Core, the label after `lem:r-integrals`). -/
@[simp]
theorem birthOrder_firstSites : birthOrder 𝔥 j (firstSites 𝔥 j) = j + 1 := by
  apply birthOrder_of_not_fuses
  rintro ⟨_, _, _, h, -⟩
  obtain ⟨x, -, hx⟩ := not_disjoint_iff.1 h
  obtain ⟨hx, hx'⟩ := mem_inter.1 hx
  exact (mem_sdiff.1 hx).2 hx'

/-- A prescription never precedes its action. -/
theorem le_birthOrder : j ≤ birthOrder 𝔥 j E := by
  by_cases h : Fuses 𝔥 j E
  · exact (birthOrder_of_fuses h).ge
  · rw [birthOrder_of_not_fuses h]
    exact Nat.le_succ _

/-- A prescription postpones birth by at most one step. -/
theorem birthOrder_le_succ : birthOrder 𝔥 j E ≤ j + 1 := by
  by_cases h : Fuses 𝔥 j E
  · rw [birthOrder_of_fuses h]
    exact Nat.le_succ _
  · exact (birthOrder_of_not_fuses h).le

/-- Both bounds on the birth prescribed by a single action. -/
theorem birthOrder_bounds : j ≤ birthOrder 𝔥 j E ∧ birthOrder 𝔥 j E ≤ j + 1 :=
  ⟨le_birthOrder, birthOrder_le_succ⟩

/-- Beyond the default, a later birth is witnessed by an action at the site. -/
theorem lt_birthMap_iff_exists_actsOn : i < birthMap 𝔥 O x ↔ i < 2 ∨
    ∃ j E, ActsOn 𝔥 O j E x ∧ i < birthOrder 𝔥 j E := by
  classical
  rw [birthMap, lt_max_iff, Finset.lt_sup_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨b, hb, hib⟩
    obtain ⟨j, E, act, rfl⟩ := (mem_filter.1 hb).2
    exact ⟨j, E, act, hib⟩
  · rintro ⟨j, E, act, hi⟩
    have hb : birthOrder 𝔥 j E < n + 2 :=
      birthOrder_le_succ.trans_lt (Nat.succ_lt_succ (Nat.lt_succ_of_le act.1))
    exact ⟨_, mem_filter.2 ⟨mem_range.2 hb, j, E, act, rfl⟩, hi⟩

/-- The unborn sites at step `i` ([WL] `lem:matched-decomposition`): all sites below two,
and the sites on which some action prescribes a later birth. -/
theorem lt_birthMap_iff : i < birthMap 𝔥 O x ↔ i < 2 ∨
    ∃ j ≤ n, j ∈ O ∧ ∃ E, BirthRegion 𝔥 j E ∧ x ∈ E ∧ i < birthOrder 𝔥 j E := by
  simp only [lt_birthMap_iff_exists_actsOn, ActsOn, and_assoc, exists_and_left]

/-- Every site in the twin starts at order two or later. -/
theorem two_le_birthMap : 2 ≤ birthMap 𝔥 O x :=
  lt_birthMap_iff.2 (.inl one_lt_two)

/-- Every action on a site gives a lower bound on its birth. -/
theorem BirthRegion.birthOrder_le_birthMap (hE : BirthRegion 𝔥 j E) (hj : j ≤ n)
    (ho : j ∈ O) (hx : x ∈ E) : birthOrder 𝔥 j E ≤ birthMap 𝔥 O x :=
  le_of_not_gt fun h ↦
    (lt_irrefl _) (lt_birthMap_iff_exists_actsOn.2 (.inr ⟨j, E, ⟨hj, ho, hE, hx⟩, h⟩))

/-- At the last action on a site, use exactly its prescription
([WL] `lem:matched-decomposition`). -/
theorem BirthRegion.birthMap_eq (hE : BirthRegion 𝔥 j E) (hj : j ≤ n) (ho : j ∈ O)
    (hx : x ∈ E) (h2 : 2 ≤ j)
    (hlast : ∀ k ≤ n, k ∈ O → ∀ F, BirthRegion 𝔥 k F → x ∈ F → k < j ∨ k = j ∧ F = E) :
    birthMap 𝔥 O x = birthOrder 𝔥 j E := by
  refine le_antisymm (le_of_not_gt ?_) (hE.birthOrder_le_birthMap hj ho hx)
  rintro h
  rcases lt_birthMap_iff_exists_actsOn.1 h with h | ⟨k, F, act, hlt⟩
  · exact (h2.trans le_birthOrder).not_gt h
  obtain ⟨hk, hkO, hF, hxF⟩ := act
  rcases hlast k hk hkO F hF hxF with hkj | ⟨rfl, rfl⟩
  · exact hlt.not_ge (birthOrder_le_succ.trans (hkj.trans_le le_birthOrder))
  · exact (lt_irrefl _) hlt

/-- Off the actions the twin starts at two ([WL] `lem:matched-decomposition`). -/
theorem birthMap_eq_two (hx : ∀ j ≤ n, j ∈ O → ∀ E, BirthRegion 𝔥 j E → x ∉ E) :
    birthMap 𝔥 O x = 2 := by
  refine le_antisymm (le_of_not_gt fun h ↦ ?_) two_le_birthMap
  rcases lt_birthMap_iff_exists_actsOn.1 h with h | ⟨j, E, act, -⟩
  · exact (lt_irrefl _) h
  · obtain ⟨hj, ho, hE, hxE⟩ := act
    exact hx j hj ho E hE hxE

/-- The mark read at a site is that of its slot (Core `def:local-density`). -/
theorem markAt_of_mem {q : C.HistorySlot n hn} (hq : (q.1 : ℕ) + 1 = j) (hx : x ∈ q.sites) :
    markAt 𝔥 j x = 𝔥 q := by
  subst j
  rcases q with ⟨⟨i, hi⟩, c⟩
  have hx : (C.s (i + 1) (hi.trans_le hn)).cubeOf x = c := mem_sites.1 hx
  subst c
  rw [markAt_succ_of_lt hi]

/-! ### Reading the marks of a run -/

/-- Facts about the marks used for the collar ([WL] `lem:matched-decomposition`).
The surviving sites grow into the next step. At an action, two layers around a marked
region contain no other large field, by Core `def:treated-components`(v). -/
structure RecordsBirths (P : ℕ → OperationParams) (𝔥 : C.HistorySlot n hn → HistoryMark)
    (Z : Finset (Site C.size)) : Prop where
  /-- The large fields left by the final treatment are exactly `Z`. -/
  last : stepSites 𝔥 n \ firstSites 𝔥 n = Z
  /-- Sites surviving treatment are still large fields at the next step. -/
  grow : ∀ i < n, stepSites 𝔥 i \ firstSites 𝔥 i ⊆ stepSites 𝔥 (i + 1)
  /-- Each nonempty birth region is active and contains every large field within two layers. -/
  free : ∀ j (hj : j ≤ n), ∀ E, BirthRegion 𝔥 j E → ∀ x ∈ E,
    (P j).IsActive C j ∧ ∀ y ∈ stepSites 𝔥 j,
      Near 2 ((C.r j (hj.trans hn)).cubeOf x) ((C.r j (hj.trans hn)).cubeOf y) → y ∈ E

variable {P : ℕ → OperationParams} {hk : n < C.k} {ℓ : Label C n}

/-- The answer for `Λ` recovers the large fields of the step (Core `lem:step-gluing`). -/
theorem stepSites_index (p : ℓ.StepTermIndex hk) (𝔥 : C.HistorySlot n hk.le → HistoryMark) :
    stepSites (p.index .historyMark 𝔥) (n + 1) = (C.r (n + 1) hk).unionSites p.newΛᶜ := by
  ext x
  let q := HistorySlot.last hk ((C.s (n + 1) hk).cubeOf x)
  have hx : x ∈ q.sites := mem_sites_cubeOf x
  rw [mem_stepSites, markAt_of_mem (j := n + 1) (q := q) rfl hx, mem_unionSites, mem_compl]
  dsimp only [q]
  rw [p.index_last]
  simp [Label.StepTermIndex.answers, parent_cubeOf (C.s_side_dvd_r hk)]

/-- Earlier scales of an extended index (Core `def:local-density`). -/
theorem markAt_castSucc {𝔥 : C.HistorySlot n hk.le → HistoryMark}
    {𝔥' : C.HistorySlot (n + 1) hk → HistoryMark}
    (h : ∀ q, 𝔥' (HistorySlot.castSucc q) = 𝔥 q) (hj : j ≤ n) :
    markAt 𝔥' j = markAt 𝔥 j := by
  funext x
  cases j with
  | zero => simp
  | succ j =>
    rw [markAt_succ_of_lt (Nat.lt_succ_of_lt hj), markAt_succ_of_lt hj]
    exact h ⟨⟨j, hj⟩, _⟩

/-- Extending a history preserves its earlier step answers. -/
theorem stepSites_castSucc {𝔥 : C.HistorySlot n hk.le → HistoryMark}
    {𝔥' : C.HistorySlot (n + 1) hk → HistoryMark}
    (h : ∀ q, 𝔥' (HistorySlot.castSucc q) = 𝔥 q) (hj : j ≤ n) :
    stepSites 𝔥' j = stepSites 𝔥 j := by
  ext x
  rw [mem_stepSites, mem_stepSites, markAt_castSucc h hj]

/-- Extending a history preserves its earlier first-class answers. -/
theorem firstSites_castSucc {𝔥 : C.HistorySlot n hk.le → HistoryMark}
    {𝔥' : C.HistorySlot (n + 1) hk → HistoryMark}
    (h : ∀ q, 𝔥' (HistorySlot.castSucc q) = 𝔥 q) (hj : j ≤ n) :
    firstSites 𝔥' j = firstSites 𝔥 j := by
  ext x
  rw [mem_firstSites, mem_firstSites, markAt_castSucc h hj]

section Operation

variable {S : Finset (Finset (C.pi n hn).Idx)} {Q : OperationParams}
  (hS : S ⊆ ℓ.smallOldComponents Q) (hp : OperationMarks.historyMark.PlainAt 𝔥)
  (p : ℓ.Orientations S × ℓ.SmallOldChoice Q S)

include hS hp in
/-- First-class marks recover precisely the erased sites (Core `lem:operation-gluing`). -/
theorem firstSites_operationIndex :
    firstSites (ℓ.operationIndex .historyMark 𝔥 p) n = p.2.choice.firstRegion := by
  ext x
  rw [p.2.choice.mem_firstRegion]
  constructor
  · intro hx
    have h1 : 1 ≤ n := by
      by_contra! h
      obtain rfl := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
      simp at hx
    obtain ⟨q, hq, hxq⟩ := C.exists_slot_of_site hn h1 x
    rw [mem_firstSites, markAt_of_mem hq hxq] at hx
    by_cases h : ∃ X ∈ S, q.sites ⊆ (C.pi n hn).unionSites X
    · obtain ⟨X, hX, hqX⟩ := h
      rw [Label.operationIndex_of_mem hS hq hX hqX,
        Label.isFirstClass_operationAnswers_iff (hp q hq)] at hx
      exact ⟨X, hx, hqX hxq⟩
    · rw [Label.operationIndex_of_forall_not fun X hX _ hqX ↦ h ⟨X, hX, hqX⟩] at hx
      exact (OperationMarks.not_isFirstClass_of_mem_plain (hp q hq) hx).elim
  · rintro ⟨X, hX, hx⟩
    have hXS := p.2.treated_subset (p.2.choice.first_subset hX)
    have hu := Label.mem_smallOldComponents.1 (hS hXS)
    obtain ⟨q, hq, hxq⟩ := C.exists_slot_of_site hn hu.one_le x
    rw [mem_firstSites, markAt_of_mem hq hxq, Label.operationIndex_of_mem hS hq hXS
      ((q.sites_subset_iff_of_mem hxq hu.isUnion_r).2 hx),
      Label.isFirstClass_operationAnswers_iff (hp q hq)]
    exact hX

/-- A treatment preserves the answer about `Λ` at every slot (Core `lem:operation-gluing`). -/
theorem inΛ_operationIndex (q : C.HistorySlot n hn) :
    HistoryMark.inΛ (ℓ.operationIndex .historyMark 𝔥 p q) = HistoryMark.inΛ (𝔥 q) := by
  rw [Label.operationIndex, Function.map_piecewiseFamily HistoryMark.inΛ]
  exact Function.piecewiseFamily_eq (fun _ _ ↦ rfl) fun _ ↦ rfl

/-- A treatment preserves all step answers (Core `lem:operation-gluing`). -/
theorem stepSites_operationIndex (j : ℕ) :
    stepSites (ℓ.operationIndex .historyMark 𝔥 p) j = stepSites 𝔥 j := by
  cases j with
  | zero => simp
  | succ j =>
    ext x
    rw [mem_stepSites, mem_stepSites]
    rcases lt_or_ge j n with hj | hj
    · rw [markAt_succ_of_lt hj, markAt_succ_of_lt hj, inΛ_operationIndex]
    · rw [markAt_succ_of_le hj, markAt_succ_of_le hj]

include hS hp in
private theorem free_operationIndex (hE : BirthRegion (ℓ.operationIndex .historyMark 𝔥 p) n E)
    (hx : x ∈ E) :
    Q.IsActive C n ∧ ∀ y ∈ ℓ.Z n,
      Near 2 ((C.r n hn).cubeOf x) ((C.r n hn).cubeOf y) → y ∈ E := by
  rcases hE with rfl | ⟨_, Y, hY, rfl⟩
  · rw [firstSites_operationIndex hS hp] at hx ⊢
    obtain ⟨X, hX, hx⟩ := p.2.choice.mem_firstRegion.1 hx
    have hu := p.2.treatsSmallOld X (p.2.choice.first_subset hX)
    exact ⟨hu.isActive, fun y hy h ↦ p.2.choice.mem_firstRegion.2
      ⟨X, hX, hu.mem_unionSites_of_near hx hy h⟩⟩
  · obtain ⟨X, hX, -, rfl⟩ := (Label.mem_touchComponents_remainingCubes_operationIndex hS hp).1 hY
    have hu := Label.mem_smallOldComponents.1 (hS hX)
    rw [hu.unionSites_cover] at hx ⊢
    exact ⟨hu.isActive, fun _ hy h ↦ hu.mem_unionSites_of_near hx hy h⟩

end Operation

private theorem recordsBirths_succ {𝔥 : C.HistorySlot n hk.le → HistoryMark}
    {Z : Finset (Site C.size)} (h : RecordsBirths P 𝔥 Z)
    {ℓ : Label C (n + 1)} {𝔥' : C.HistorySlot (n + 1) hk → HistoryMark}
    (hc : ∀ q, 𝔥' (HistorySlot.castSucc q) = 𝔥 q)
    (hr : ∀ j (hj : j ≤ C.k), C.remainingCubes .historyMark 𝔥' j hj =
      C.remainingCubes .historyMark 𝔥 j hj)
    (hs : stepSites 𝔥' (n + 1) = ℓ.Z (n + 1)) (hg : Z ⊆ ℓ.Z (n + 1))
    {S : Finset (Finset (C.pi (n + 1) hk).Idx)} (hS : S ⊆ ℓ.smallOldComponents (P (n + 1)))
    (hp : OperationMarks.historyMark.PlainAt 𝔥')
    (p : ℓ.Orientations S × ℓ.SmallOldChoice (P (n + 1)) S)
    (hLR : 27 < C.L * C.R (n + 1)) :
    RecordsBirths P (ℓ.operationIndex .historyMark 𝔥' p)
      ((ℓ.rLabel p.2.choice hLR).Z (n + 1)) := by
  have hc' (q) : ℓ.operationIndex .historyMark 𝔥' p (HistorySlot.castSucc q) = 𝔥 q :=
    (Label.operationIndex_castSucc .historyMark 𝔥' p q).trans (hc q)
  have hs' := (stepSites_operationIndex (𝔥 := 𝔥') p _).trans hs
  refine ⟨by rw [hs', firstSites_operationIndex hS hp, Label.rLabel_Z_self], ?_, ?_⟩
  · intro i hi
    have hi' := Nat.le_of_lt_succ hi
    rw [stepSites_castSucc hc' hi', firstSites_castSucc hc' hi']
    rcases Nat.eq_or_lt_of_le hi' with rfl | hi
    · rw [hs']
      exact h.last.subset.trans hg
    · rw [stepSites_castSucc hc' hi]
      exact h.grow i hi
  · intro j hj E hE x hx
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · rw [hs']
      exact free_operationIndex hS hp p hE hx
    · have hj' := Nat.le_of_lt_succ hj
      simp only [BirthRegion, firstSites_castSucc hc' hj',
        Label.remainingCubes_operationIndex_of_lt hj, hr] at hE
      rw [stepSites_castSucc hc' hj']
      exact h.free j hj' E hE x hx

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

private theorem recordsBirths_stepOpt {ϱ : Density C G n} {𝔥 : ϱ.TermMarks hk.le}
    (h : ∀ t, RecordsBirths P (𝔥 t) ((ϱ.term t).label.Z n))
    {c : DensityConstants C G} (σ : Option (ϱ.StepData c hk)) (a : ℝ)
    (i : ((ϱ.stepOpt σ).mulFactor a).Index)
    {S : Finset (Finset (C.pi (n + 1) hk).Idx)}
    (hS : S ⊆ (((ϱ.stepOpt σ).mulFactor a).term i).label.smallOldComponents (P (n + 1)))
    (p : (((ϱ.stepOpt σ).mulFactor a).term i).label.Orientations S ×
      (((ϱ.stepOpt σ).mulFactor a).term i).label.SmallOldChoice (P (n + 1)) S)
    (hLR : 27 < C.L * C.R (n + 1)) :
    RecordsBirths P ((((ϱ.stepOpt σ).mulFactor a).term i).label.operationIndex .historyMark
      (stepOptIndex .historyMark 𝔥 a σ i) p)
      (((((ϱ.stepOpt σ).mulFactor a).term i).label.rLabel p.2.choice hLR).Z (n + 1)) := by
  cases σ with
  | none => exact i.elim
  | some σ =>
    obtain ⟨t, q⟩ := i
    refine recordsBirths_succ (h t) (q.index_castSucc .historyMark (𝔥 t))
      (fun _ _ ↦ Label.StepTermIndex.remainingCubes_index StepMarks.historyMark_mem_plain)
      ?_ ?_ hS (plainAt_stepOptIndex (a := a) StepMarks.historyMark_mem_plain (some σ) ⟨t, q⟩) p hLR
    · rw [stepSites_index, label_term_mulFactor_stepOpt_some, Label.Z, Label.step_Λ_succ,
        Label.StepTermIndex.newΛ_choice, unionSites_compl]
    · rw [label_term_mulFactor_stepOpt_some]
      exact Label.Z_subset_Z_step _ _

/-- Every term of the run satisfies the growth and freeness conditions, including
when first-class treatments occur (Core `def:treated-components`, `lem:r-integrals`). -/
theorem _root_.CoreLean.WilsonLoop.RunData.recordsBirths_run (𝔇 : RunData C G)
    {ϱ₀ : Density C G 0} (f₀ : ∀ i, (ϱ₀.term i).ComponentForm) (a : ℕ → ℝ) :
    ∀ (n : ℕ) (hn : n ≤ C.k) (t : (𝔇.run f₀ a n hn).Index),
      RecordsBirths (fun j ↦ (𝔇.op j).toOperationParams) (𝔇.runMarks f₀ a n hn t)
        (((𝔇.run f₀ a n hn).term t).label.Z n) := by
  intro n hn
  induction n with
  | zero =>
    intro t
    refine ⟨by simp, by simp, ?_⟩
    intro j hj E hE x hx
    obtain rfl := Nat.eq_zero_of_le_zero hj
    rcases hE with rfl | ⟨_, Y, hY, rfl⟩
    · simp at hx
    · obtain ⟨c, hc, -⟩ := mem_touchComponents.1 hY
      obtain ⟨q, -⟩ := mem_remainingCubes.1 hc
      exact q.1.elim0
  | succ n ih =>
    rintro ⟨⟨i, _⟩, p⟩
    exact recordsBirths_stepOpt (ih (Nat.le_of_succ_le hn))
      (𝔇.stepData (𝔇.runForm f₀ a n _) hn) (a n) i
      (Density.markedOldComponents_subset i) p (C.lt_L_mul_R_of_le_L 𝔇.hL _)

/-! ### The collar of the unborn region -/

variable {Z : Finset (Site C.size)} (h : RecordsBirths P 𝔥 Z)
  (hP : ∀ i j, i ≤ j → j ≤ n → (P i).IsActive C i → (P j).IsActive C j →
    (P i).oldOrder i ≤ (P j).oldOrder j)

-- Replay uses precisely the orders whose old order is below two.
local notation "youngOrders" => (Set.ofPred fun k : ℕ ↦ OperationParams.oldOrder (P k) k < 2)

include h hP in
/-- No already born large field can be within two cubes of an unborn site
([WL] `lem:matched-decomposition`). An intervening erasure would itself postpone birth. -/
theorem RecordsBirths.lt_birthMap_of_near (hi : i ≤ n) {y : Site C.size}
    (hx : i < birthMap 𝔥 youngOrders x) (hy : y ∈ stepSites 𝔥 i)
    (hxy : Near 2 ((C.r i (hi.trans hn)).cubeOf x) ((C.r i (hi.trans hn)).cubeOf y)) :
    i < birthMap 𝔥 youngOrders y := by
  rcases lt_birthMap_iff_exists_actsOn.1 hx with hi2 | ⟨j, E, act, hb⟩
  · exact hi2.trans_le two_le_birthMap
  obtain ⟨hj, ho, hE, hxE⟩ := act
  have hij : i ≤ j := Nat.le_of_lt_succ (hb.trans_le birthOrder_le_succ)
  obtain ⟨ha, hf⟩ := h.free j hj E hE x hxE
  by_contra hborn
  -- Outside the unborn region, the site survives until the action on E.
  have hyj : y ∈ stepSites 𝔥 j := by
    suffices ∀ k, i ≤ k → k ≤ j → y ∈ stepSites 𝔥 k from this j hij le_rfl
    intro k hik
    induction k, hik using Nat.le_induction with
    | base => exact fun _ ↦ hy
    | succ k hik ih =>
      intro hkj
      have hk := Nat.lt_of_succ_le hkj
      refine h.grow k (hk.trans_le hj) (mem_sdiff.2 ⟨ih hk.le, fun hyk ↦ ?_⟩)
      have hF : BirthRegion 𝔥 k (firstSites 𝔥 k) := .inl rfl
      have hak := (h.free k (hk.le.trans hj) _ hF y hyk).1
      have hko := (hP k j hk.le hj hak ha).trans_lt ho
      have act : ActsOn 𝔥 youngOrders k (firstSites 𝔥 k) y := ⟨hk.le.trans hj, hko, hF, hyk⟩
      refine hborn (lt_birthMap_iff_exists_actsOn.2 (.inr ⟨k, _, act, ?_⟩))
      rw [birthOrder_firstSites]
      exact Nat.lt_succ_of_le hik
  have hd := C.r_side_dvd_r_of_le hij (hj.trans hn)
  have hnear := CubeGrid.Near.parent hd hxy
  rw [parent_cubeOf hd, parent_cubeOf hd] at hnear
  exact hborn (hb.trans_le (hE.birthOrder_le_birthMap hj ho (hf y hyj hnear)))

include h hP in
/-- **The free collar for replay** ([WL] `lem:matched-decomposition`, Core `lem:step-gluing`):
enlarge the cubes meeting the unborn region by one layer. -/
theorem RecordsBirths.birthMap_collar (hi : i ≤ n) :
    HasFreeCollar (enlarge ((C.r i (hi.trans hn)).meeting
      {x | i < birthMap 𝔥 youngOrders x}))
      ((C.r i (hi.trans hn)).meeting (stepSites 𝔥 i)) := by
  refine disjoint_left.2 fun c hc hc' ↦ ?_
  obtain ⟨y, hy, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hc
  obtain ⟨hc, hnot⟩ := mem_sdiff.1 hc'
  obtain ⟨d, hd, hdy⟩ := mem_enlarge.1 hc
  obtain ⟨e, he, hed⟩ := mem_enlarge.1 hd
  obtain ⟨x, hx, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 he
  have hy' := h.lt_birthMap_of_near hP hi (mem_filter.1 hx).2 hy (Cubes.Near.trans hed hdy)
  exact hnot (mem_shrink.2 fun _ hnear ↦ mem_enlarge.2
    ⟨_, mem_meeting_iff_exists_cubeOf_eq.2 ⟨y, mem_filter.2 ⟨mem_univ _, hy'⟩, rfl⟩, hnear⟩)

end CubeSystem

open CubeSystem

/-- **The collar at every step of a history of the tube** ([WL] `lem:matched-decomposition`,
last sentence, for labels). Only monotonicity at active orders is needed. -/
theorem ParameterConstants.TubeSetting.birthMap_collar {L : ℕ} {PC : ParameterConstants L}
    {S : PC.TubeSetting} {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
    {𝔇 : RunData S.cubeSystem G} (hR : S.IsRunData 𝔇) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (hn : n ≤ S.k) (t : (S.historyDensity 𝔇 β x n hn).Index) {i : ℕ} (hi : i ≤ n) :
    HasFreeCollar (enlarge ((S.cubeSystem.r i (hi.trans hn)).meeting
      {y | i < birthMap (S.historyMarks 𝔇 β x n hn t) {k | (𝔇.op k).oldOrder k < 2} y}))
      ((S.cubeSystem.r i (hi.trans hn)).meeting (stepSites (S.historyMarks 𝔇 β x n hn t) i)) := by
  have h := 𝔇.recordsBirths_run (Density.initialForm (S.parameterSystem x).coupling)
    (historyCoeff β x) n hn t
  exact h.birthMap_collar (fun _ _ hij hj ↦ hR.oldOrder_mono hij (hj.trans hn)) hi

end CoreLean.WilsonLoop
