module

public import CoreLean.WilsonLoop.Core.ConstructionCredit
public import CoreLean.WilsonLoop.Core.UntreatedChain

/-!
# The chain of a component on which the operation may act

Core (`BALABAN_CORE.tex`), `def:treated-components`(iv), and the hypothesis of `lem:untreated-factor` that no operation of the orders `h + 1, …, n - 1` has acted on the component: the marks of the operations are kept in the index
of the term, and a component `X` on which the operation of the order `n` may act has none of these orders. So the operations of the lineage of the term treat components which miss `X`.

* `StepFrame.IsStepChild.exists_formed`, `StepFrame.IsOperationChild.exists_term`: a child of a term, with its index.
* `StepFrame.Run.exists_untreatedChain_after`, `StepFrame.Run.exists_untreatedChain`: the chain from the term of the order `h`, before and after the last step.
-/

@[expose] public section

open Finset

open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Cubes CubeGrid Label CoreTerm DensityTerm.ComponentForm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G}

namespace StepFrame

/-- **A child of a term by a step**: it is the new term of the step, the marks of the earlier orders are the old ones, and it has no mark of an operation at the new order. -/
theorem IsStepChild.exists_formed {n : ℕ} {hk : n < C.k} {K : StepConsts G} {a : ℝ} {ϱ : IndexedDensity C G n hk.le} {ϱ' : IndexedDensity C G (n + 1) hk} {i : ϱ.density.Index} {i' : ϱ'.density.Index}
    (h : Φ.IsStepChild K a i i') : (∃ (p : (ϱ.formed i).1.label.StepTermIndex hk) (d : Φ.StepTermData hk K ϱ.density.couplings (ϱ.formed i) p), ϱ'.formed i' = d.formed a) ∧
      (∀ q : C.HistorySlot n hk.le, ϱ'.index i' q.castSucc = ϱ.index i q) ∧ Density.OperationMarks.historyMark.PlainAt (ϱ'.index i') := by
  obtain ⟨p, hp, hidx⟩ := h
  refine ⟨⟨p, hp⟩, fun q ↦ ?_, fun q hq ↦ ?_⟩
  · rw [hidx]
    exact Density.HistoryIndexing.stepIndex_castSucc _ _ _ _ q
  · obtain ⟨⟨m, hm⟩, c⟩ := q
    obtain rfl : m = n := by simpa using hq
    rw [hidx]
    refine (Set.mem_of_eq_of_mem (Density.HistoryIndexing.stepIndex_last _ _ i p c) ?_)
    exact Density.StepMarks.historyMark_mem_plain _

/-- **A child of a term by an operation**: it is a new term of the operation for a choice without a first class among the components on which the operation may act, the marks of the earlier orders and those outside the components on which the operation may act are the old ones, and the cubes of the treated components have a mark which stays. -/
theorem IsOperationChild.exists_term {n : ℕ} {hn : n ≤ C.k} {hL : 28 ≤ C.L} {K : StepConsts G} {op : ℕ → ROperationParams} {s : LumpedNumbers} {ϱ ϱ' : IndexedDensity C G n hn} (H : Φ.IsOperationOf hL K op s ϱ ϱ') {i : ϱ.density.Index} {i' : ϱ'.density.Index}
    (hpl : ∀ l, Density.OperationMarks.historyMark.PlainAt (ϱ.index l)) (h : IsOperationChild (op n) i i') :
    ∃ (r : Finset (C.pi n (ϱ.formed i).1.label.ord_le).Idx → SignedPerm (Fin 4)) (ρ : (ϱ.formed i).1.label.RChoice), ρ.TreatsSmallOld (op n).toOperationParams ∧ ρ.treatable = ϱ.oldComponents (op n) i ∧ ρ.first = ∅ ∧ Φ.IsOperationTermOf hL K op s ϱ.density.couplings (ϱ.formed i) r ρ (ϱ'.formed i') ∧
      (∀ q : C.HistorySlot n hn, (∀ X ∈ ϱ.oldComponents (op n) i, (q.1 : ℕ) + 1 = n → ¬q.sites ⊆ (C.pi n hn).unionSites X) → ϱ'.index i' q = ϱ.index i q) ∧
        ∀ q : C.HistorySlot n hn, (q.1 : ℕ) + 1 = n → ∀ X ∈ ρ.treated, q.sites ⊆ (C.pi n hn).unionSites X → Density.OperationMarks.historyMark.IsRemaining (ϱ'.index i' q) := by
  obtain ⟨p₁, rfl, hp₁, hi₁⟩ := h
  obtain ⟨p, hp, hi, ht⟩ := H.exists_part i'
  have hS : ∀ l, ϱ.oldComponents (op n) l ⊆ (ϱ.density.term l).label.smallOldComponents (op n).toOperationParams := fun l ↦ filter_subset _ _
  -- the index without a first class
  have hform : ∀ p : Σ i, (ϱ.density.term i).label.Orientations (ϱ.oldComponents (op n) i) × (ϱ.density.term i).label.SmallOldChoice (op n).toOperationParams (ϱ.oldComponents (op n) i), p.2.2.choice.first = ∅ →
      ∃ r', operationIndex ϱ (op n) p = (ϱ.density.term p.1).label.operationIndex Density.OperationMarks.historyMark (ϱ.index p.1) (r', p.2.2) := fun p hp ↦ by
    refine ⟨fun X ↦ if X.1 ∈ p.2.2.choice.treated \ p.2.2.choice.first then p.2.1 X else 1, funext fun q ↦ ?_⟩
    exact ite_eq_right (by rw [hp]; rintro ⟨X, hX, -⟩; exact notMem_empty X hX)
  obtain ⟨r₁, h₁⟩ := hform p₁ hp₁
  obtain ⟨r₂, h₂⟩ := hform p hp
  have he : p.1 = p₁.1 := ϱ.injective_index (funext fun q ↦ (Label.index_eq_of_operationIndex_eq (hS p.1) (hS p₁.1) (hpl _) (hpl _) (by
    rw [← h₁, ← h₂, ← hi, ← hi₁])).1)
  obtain ⟨l, r, ρ⟩ := p
  obtain rfl : l = p₁.1 := he
  refine ⟨_, ρ.choice, ρ.treatsSmallOld, ρ.treatable_eq, hp, ht, fun q hq ↦ ?_, fun q hq X hX hqX ↦ ?_⟩
  · rw [hi, h₂]
    exact Label.operationIndex_of_forall_not hq
  · rw [hi, h₂]
    exact (Label.isRemaining_operationIndex_iff (hS _) (hpl _) hq).2 ⟨X, ρ.treated_subset hX, hqX, by rw [hp]; exact notMem_empty X⟩

/-- The new index is that of the term from which it is formed, at all marks, for a part of the operation without a first class. -/
theorem operationIndex_of_first_eq_empty {n : ℕ} {hn : n ≤ C.k} {P : ROperationParams} {ϱ : IndexedDensity C G n hn}
    {p : Σ i, (ϱ.density.term i).label.Orientations (ϱ.oldComponents P i) × (ϱ.density.term i).label.SmallOldChoice P.toOperationParams (ϱ.oldComponents P i)} (hp : p.2.2.choice.first = ∅) :
    operationIndex ϱ P p = (ϱ.density.term p.1).label.operationIndex Density.OperationMarks.historyMark (ϱ.index p.1) (fun X ↦ if X.1 ∈ p.2.2.choice.treated \ p.2.2.choice.first then p.2.1 X else 1, p.2.2) :=
  funext fun q ↦ ite_eq_right (by rw [hp]; rintro ⟨X, hX, -⟩; exact notMem_empty X hX)

/-- **The cubes of the components on which the operation may act have a mark of the operation**, also of those which it leaves untreated. -/
theorem isRemaining_of_mem_oldComponents {n : ℕ} {hn : n ≤ C.k} {P : ROperationParams} {ϱ : IndexedDensity C G n hn} (hpl : ∀ l, Density.OperationMarks.historyMark.PlainAt (ϱ.index l))
    {p : Σ i, (ϱ.density.term i).label.Orientations (ϱ.oldComponents P i) × (ϱ.density.term i).label.SmallOldChoice P.toOperationParams (ϱ.oldComponents P i)} (hp : p.2.2.choice.first = ∅)
    {q : C.HistorySlot n hn} (hq : (q.1 : ℕ) + 1 = n) {X : Finset (C.pi n hn).Idx} (hX : X ∈ ϱ.oldComponents P p.1) (hqX : q.sites ⊆ (C.pi n hn).unionSites X) :
    Density.OperationMarks.historyMark.IsRemaining (operationIndex ϱ P p q) := by
  rw [operationIndex_of_first_eq_empty hp]
  exact (Label.isRemaining_operationIndex_iff (filter_subset _ _) (hpl _) hq).2 ⟨X, hX, hqX, by rw [hp]; exact notMem_empty X⟩

/-- Two parts of the operation without a first class and with the same index belong to the same term. -/
theorem fst_eq_of_operationIndex_eq {n : ℕ} {hn : n ≤ C.k} {P : ROperationParams} {ϱ : IndexedDensity C G n hn} (hpl : ∀ l, Density.OperationMarks.historyMark.PlainAt (ϱ.index l))
    {p p' : Σ i, (ϱ.density.term i).label.Orientations (ϱ.oldComponents P i) × (ϱ.density.term i).label.SmallOldChoice P.toOperationParams (ϱ.oldComponents P i)} (hp : p.2.2.choice.first = ∅) (hp' : p'.2.2.choice.first = ∅)
    (h : operationIndex ϱ P p = operationIndex ϱ P p') : p.1 = p'.1 := by
  rw [operationIndex_of_first_eq_empty hp, operationIndex_of_first_eq_empty hp'] at h
  exact ϱ.injective_index (funext fun q ↦ (Label.index_eq_of_operationIndex_eq (filter_subset _ _) (filter_subset _ _) (hpl _) (hpl _) (congrFun h q)).1)

namespace Run

variable {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hk : n < C.k} {𝓡 : Φ.Run op hL s₀ K n hk.le} {ϱ : IndexedDensity C G (n + 1) hk}

/-- **The term of the order `j` of the lineage agrees with the last one near `X`**: its label is that of the last term cut off in `X`, and its index is a part of the last one. -/
structure AgreesNear (𝓡 : Φ.Run op hL s₀ K n hk.le) (ϱ : IndexedDensity C G (n + 1) hk) (i : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index) (i' : ϱ.density.Index) (S : Finset (Site C.size)) (j : ℕ) (hj : j ≤ n) : Prop where
  label : (ϱ.density.term i').label.ExtendsIn ((𝓡.after j hj).density.term (i j hj)).label S
  index : ∀ (m : ℕ) (hm : m < j) (c : (C.s (m + 1) ((Nat.succ_le_of_lt hm).trans (hj.trans hk.le))).Idx), (𝓡.after j hj).index (i j hj) ⟨⟨m, hm⟩, c⟩ = ϱ.index i' ⟨⟨m, by omega⟩, c⟩

/-- **One order of the lineage** of a component `X` on which the operation may act: the agreement with the last term passes to the order below, and a chain up to the order below continues to this order. -/
theorem AgreesNear.pred {i : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index} {i' : ϱ.density.Index} (hi : 𝓡.IsLineage i) (hw : ∀ j < C.k, 8 ≤ (op (j + 1)).width) {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : X ∈ ϱ.oldComponents (op (n + 1)) i') {j : ℕ} (hj : j < n) (hhj : (op (n + 1)).oldOrder (n + 1) ≤ j + 1) (h : AgreesNear 𝓡 ϱ i i' ((C.pi (n + 1) hk).unionSites X) (j + 1) hj) :
    AgreesNear 𝓡 ϱ i i' ((C.pi (n + 1) hk).unionSites X) j hj.le ∧ ∀ (m : ℕ) (t₀ : FormedTerm C G m) (b : ((𝓡.after j hj.le).formed (i j hj.le)).1.Field → t₀.1.Field),
      Φ.UntreatedChain hL K ((C.pi (n + 1) hk).unionSites X) t₀ ((𝓡.after j hj.le).formed (i j hj.le)) b →
        ∃ b', Φ.UntreatedChain hL K ((C.pi (n + 1) hk).unionSites X) t₀ ((𝓡.after (j + 1) hj).formed (i (j + 1) hj)) b' := by
  obtain ⟨hXm, hXr⟩ := mem_filter.1 hX
  have hXo : (ϱ.density.term i').label.IsSmallOld (op (n + 1)).toOperationParams X := Label.mem_smallOldComponents.1 hXm
  obtain ⟨l, hstep, hop⟩ := hi j hj
  obtain ⟨⟨p, d, hd⟩, hidx, -⟩ := hstep.exists_formed
  have hpl : ∀ l, Density.OperationMarks.historyMark.PlainAt ((𝓡.fresh j hj).index l) := fun l ↦ by
    obtain ⟨π, hπ, hπi, -⟩ := (𝓡.isStepOf j hj).exists_index
    exact (IsStepChild.exists_formed (Φ := Φ) (K := K) ⟨(π l).2, hπ l, hπi l⟩).2.2
  obtain ⟨r, ρ, hρ, -, hfirst, ⟨D, w, F, hF, 𝒜, S', hS', hweights, hkept, -, hform⟩, hidx', hmark⟩ := hop.exists_term (𝓡.isOperationOf j hj) hpl
  -- the labels
  have hlab : ((𝓡.after (j + 1) hj).density.term (i (j + 1) hj)).label = ((𝓡.fresh j hj).formed l).1.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL (j + 1)) := congrArg (fun t : FormedTerm C G (j + 1) ↦ t.1.label) hform
  have hlab' : ((𝓡.fresh j hj).formed l).1.label = stepLabel d.T p.region p.R p.newΛ := congrArg (fun t : FormedTerm C G (j + 1) ↦ t.1.label) hd
  have h1 := h.label
  rw [hlab] at h1
  -- the treated components miss `X`
  have hdisj : Disjoint ((C.pi (n + 1) hk).unionSites X) ρ.region := by
    refine disjoint_left.2 fun x hxX hxρ ↦ ?_
    obtain ⟨X₁, hX₁, hx⟩ := ρ.mem_region.1 hxρ
    obtain ⟨Z, hZm, hZ⟩ := hXo.exists_component hhj (by omega) h1
    have hX₁m : X₁ ∈ (((𝓡.fresh j hj).formed l).1.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL (j + 1))).largeComponents :=
      (Label.mem_largeComponents_rLabel (ρ := ρ) (hLR := C.lt_L_mul_R_of_le_L hL (j + 1))).2 ⟨ρ.treated_subset hX₁, by rw [hfirst]; exact notMem_empty X₁⟩
    obtain rfl := Label.IsSmallOld.eq_component h1 hZm hZ hX₁m hx hxX
    obtain ⟨q, hq, hxq⟩ := C.exists_slot_of_site (hj.trans_le hk.le) (Nat.succ_pos j) x
    have hqX₁ := (q.sites_subset_iff_of_mem hxq (hρ X₁ hX₁).isUnion_r).2 hx
    have hrem := hmark q hq X₁ hX₁ hqX₁
    obtain ⟨⟨m, hm⟩, c⟩ := q
    obtain rfl : m = j := by simpa using hq
    rw [h.index m hm c] at hrem
    exact hXr ⟨⟨m, by omega⟩, c⟩ (hqX₁.trans (hZ.subset.trans inter_subset_right)) hhj (by simpa using hj) hrem
  have h2 := h1.of_rLabel hdisj
  refine ⟨⟨?_, fun m hm c ↦ ?_⟩, fun m t₀ b hc ↦ ?_⟩
  · rw [hlab'] at h2
    exact h2.of_step
  · rw [← h.index m (by omega) c, hidx' ⟨⟨m, by omega⟩, c⟩ fun _ _ h ↦ absurd h (by simpa using hm.ne)]
    exact (hidx ⟨⟨m, hm⟩, c⟩).symm
  · have hrel : ((𝓡.fresh j hj).formed l).1.label.relicsAt (j + 1) = ∅ := by
      rw [hlab']
      exact Label.relicsAt_step _ _
    have hterm := (𝓡.after_isConstructed j hj.le).isStepDensity.isDensity.term (i j hj.le)
    have hterm' := (𝓡.fresh_isConstructed j hj).isStepDensity.isDensity.term l
    have hchain : ∃ b₁, Φ.UntreatedChain hL K ((C.pi (n + 1) hk).unionSites X) t₀ ((𝓡.fresh j hj).formed l) b₁ := by
      rw [hd]
      exact ⟨_, .step (hj.trans_le hk.le) d _ hterm hc⟩
    obtain ⟨b₁, hb₁⟩ := hchain
    rw [hform]
    exact ⟨_, .operation D hF hS' hterm' hrel hρ hdisj (hw j (hj.trans hk)) hweights hkept hb₁⟩

/-- **The terms of the lineage agree with the last one near a component on which the operation may act**, at the orders `h ≤ j ≤ n`. -/
theorem agreesNear_of_isLineage {i : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index} {i' : ϱ.density.Index} (hi : 𝓡.IsLineage i) (hi' : Φ.IsStepChild K (Φ.stepFactor ϱ) (i n le_rfl) i')
    (hw : ∀ j < C.k, 8 ≤ (op (j + 1)).width) {X : Finset (C.pi (n + 1) hk).Idx} (hX : X ∈ ϱ.oldComponents (op (n + 1)) i') :
    ∀ j (hj : j ≤ n), (op (n + 1)).oldOrder (n + 1) ≤ j → AgreesNear 𝓡 ϱ i i' ((C.pi (n + 1) hk).unionSites X) j hj := by
  obtain ⟨⟨p, d, hd⟩, hidx, -⟩ := hi'.exists_formed
  have hlab : (ϱ.density.term i').label = stepLabel d.T p.region p.R p.newΛ := congrArg (fun t : FormedTerm C G (n + 1) ↦ t.1.label) hd
  have htop : AgreesNear 𝓡 ϱ i i' ((C.pi (n + 1) hk).unionSites X) n le_rfl := by
    refine ⟨?_, fun m hm c ↦ (hidx ⟨⟨m, hm⟩, c⟩).symm⟩
    have h : (ϱ.density.term i').label.ExtendsIn (ϱ.density.term i').label ((C.pi (n + 1) hk).unionSites X) := ⟨le_rfl, fun _ _ ↦ ⟨rfl, rfl, rfl⟩, fun _ _ _ ↦ Iff.rfl⟩
    refine Label.ExtendsIn.of_step (σ := .ofCascade p.region p.R p.newΛ) (hLR := d.T.hLR) ?_
    convert h using 1
    exact hlab.symm
  -- the agreement at all the orders
  have hall : ∀ e j (hj : j ≤ n), j + e = n → (op (n + 1)).oldOrder (n + 1) ≤ j → AgreesNear 𝓡 ϱ i i' ((C.pi (n + 1) hk).unionSites X) j hj := fun e ↦ by
    induction e with
    | zero =>
      rintro j hj rfl -
      exact htop
    | succ e ih =>
      intro j hj he hhj
      exact (AgreesNear.pred hi hw hX (by omega) (by omega) (ih (j + 1) (by omega) (by omega) (by omega))).1
  exact fun j hj ↦ hall (n - j) j hj (by omega)

/-- **The chain of a component on which the operation may act, before the last step**: the term of the order `n` of the lineage is formed from that of the order `h` by steps and by operations which do not treat the component, and the label of the
fresh term extends that of the order `h` in the component. -/
theorem exists_untreatedChain_after {i : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index} {i' : ϱ.density.Index} (hi : 𝓡.IsLineage i) (hi' : Φ.IsStepChild K (Φ.stepFactor ϱ) (i n le_rfl) i')
    (hw : ∀ j < C.k, 8 ≤ (op (j + 1)).width) {X : Finset (C.pi (n + 1) hk).Idx} (hX : X ∈ ϱ.oldComponents (op (n + 1)) i') :
    ∃ hh : (op (n + 1)).oldOrder (n + 1) ≤ n, (ϱ.density.term i').label.ExtendsIn ((𝓡.after _ hh).density.term (i _ hh)).label ((C.pi (n + 1) hk).unionSites X) ∧
      ∃ b, Φ.UntreatedChain hL K ((C.pi (n + 1) hk).unionSites X) ((𝓡.after _ hh).formed (i _ hh)) ((𝓡.after n le_rfl).formed (i n le_rfl)) b := by
  have hXo : (ϱ.density.term i').label.IsSmallOld (op (n + 1)).toOperationParams X := Label.mem_smallOldComponents.1 (mem_filter.1 hX).1
  have hh : (op (n + 1)).oldOrder (n + 1) ≤ n := Nat.le_of_lt_succ hXo.oldOrder_lt
  have hall := agreesNear_of_isLineage hi hi' hw hX
  have hchain : ∀ j (hj : j ≤ n), (op (n + 1)).oldOrder (n + 1) ≤ j → ∃ b, Φ.UntreatedChain hL K ((C.pi (n + 1) hk).unionSites X) ((𝓡.after _ hh).formed (i _ hh)) ((𝓡.after j hj).formed (i j hj)) b := fun j hj hhj ↦ by
    induction j, hhj using Nat.le_induction with
    | base => exact ⟨_, .refl⟩
    | succ j hhj ih =>
      obtain ⟨b, hb⟩ := ih (by omega)
      exact (AgreesNear.pred hi hw hX hj (by omega) (hall (j + 1) hj (by omega))).2 _ _ b hb
  exact ⟨hh, (hall _ hh le_rfl).label, hchain n le_rfl hh⟩

/-- **The chain of a component on which the operation may act** (Core, the hypothesis of `lem:untreated-factor`): the term of the fresh density is formed from the term of the order `h` of its lineage by steps and by operations
which do not treat the component. -/
theorem exists_untreatedChain {i : ∀ j (hj : j ≤ n), (𝓡.after j hj).density.Index} {i' : ϱ.density.Index} (hi : 𝓡.IsLineage i) (hi' : Φ.IsStepChild K (Φ.stepFactor ϱ) (i n le_rfl) i')
    (hw : ∀ j < C.k, 8 ≤ (op (j + 1)).width) {X : Finset (C.pi (n + 1) hk).Idx} (hX : X ∈ ϱ.oldComponents (op (n + 1)) i') :
    ∃ hh : (op (n + 1)).oldOrder (n + 1) ≤ n, (ϱ.density.term i').label.ExtendsIn ((𝓡.after _ hh).density.term (i _ hh)).label ((C.pi (n + 1) hk).unionSites X) ∧
      ∃ b, Φ.UntreatedChain hL K ((C.pi (n + 1) hk).unionSites X) ((𝓡.after _ hh).formed (i _ hh)) (ϱ.formed i') b := by
  obtain ⟨hh, hext, b, hb⟩ := exists_untreatedChain_after hi hi' hw hX
  obtain ⟨⟨p, d, hd⟩, -, -⟩ := hi'.exists_formed
  refine ⟨hh, hext, ?_⟩
  rw [hd]
  exact ⟨_, .step hk d _ ((𝓡.after_isConstructed n le_rfl).isStepDensity.isDensity.term (i n le_rfl)) hb⟩

end Run

end StepFrame

end CoreLean.WilsonLoop

end
