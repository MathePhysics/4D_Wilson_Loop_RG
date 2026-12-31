module

public import CoreLean.WilsonLoop.Core.LabelAgreeAbove
public import CoreLean.WilsonLoop.Core.ReplayedTerms

/-!
# The terms which replay a term with large fields born later, at a scale depending on the site

A term `t'` of a density *replays* a term `t` *with the birth scale `b`*
(`Density.ReplaysWith b O E 𝔥 t' t`) if their labels and their indices agree above `b`
(`Label.AgreeAbove`, `CubeSystem.MarksAgreeAbove`), and `t'` has no large fields and only trivial
marks below `b`.  The operations of the orders in `O` have acted on `t` and not on `t'`: their relic
regions, their marks, and the sites which they have added to the sets `Ω_j` (in `E j`) are left out
of the comparison.  At a constant `b` this is `Density.ReplaysFrom` (`Core/ReplayedTerms.lean`).

The label version of [WL] `lem:matched-decomposition` uses this relation between a term of
run B on which an operation of the old order `1` has acted and its twin.

**The step of the Core** (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-operation`) keeps the
relation (`Density.exists_replaysWith_stepOpt`): where the large fields are not yet born the
replaying term makes the trivial choice, and elsewhere the choice of `t`.  This needs a union of
cubes of `𝗋_{n+1}` which separates the sites whose large fields are born later from the other large
fields of `t` (`Label.IsUnbornRegion`).

## Main definitions

* `Density.ReplaysWith b O E 𝔥 t' t`: `t'` replays `t` with the birth scale `b`.

## Main statements

* `Density.ReplaysWith.of_replaysFrom`, `Density.replaysFrom_iff_replaysWith`: the constant case.
* `Density.ReplaysWith.exists_step`, `Density.exists_replaysWith_stepOpt`: the step.
* `Density.exists_replaysFrom_stepOpt`: the step for the relation from a constant scale on.

## References

* Core `def:step-regions`, `lem:step-gluing`, `def:step-operation`, `def:local-density`.
* [WL] `lem:matched-decomposition`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

namespace Density

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {e : ℕ} {b : Site C.size → ℕ}
  {O : Set ℕ} {E : ℕ → Set (Site C.size)}

/-- **The term `t'` replays the term `t` with the birth scale `b`** ([WL]
`lem:matched-decomposition`): at every site `x` the labels and the indices agree at the scales
`j ≥ b(x)`, and `t'` has no large fields and only trivial marks at the scales `j < b(x)`.  The relic
regions and the marks of the operations of the orders in `O` are those of `t` alone, and the sets
`Ω_j` are not compared at the sites of `E j`. -/
structure ReplaysWith (b : Site C.size → ℕ) (O : Set ℕ) (E : ℕ → Set (Site C.size))
    {ϱ : Density C G n} {hn : n ≤ C.k} (𝔥 : ϱ.TermMarks hn) (t' t : ϱ.Index) : Prop where
  /-- The labels agree above `b`. -/
  agreeAbove : (ϱ.term t).label.AgreeAbove b O E (ϱ.term t').label
  /-- The replaying term has no large fields below `b`. -/
  label_isTrivialBelowAt : (ϱ.term t').label.IsTrivialBelowAt b
  /-- The indices agree above `b`. -/
  marks : CubeSystem.MarksAgreeAbove b O .historyMark (𝔥 t) (𝔥 t')
  /-- The replaying term has trivial marks below `b`. -/
  marks_isTrivialBelowAt : CubeSystem.IsTrivialBelowAt b .trivial (𝔥 t')

/-- **A term which replays `t` from the scale `e` on replays it with the constant birth scale `e`**,
if no operation of an order in `O` has acted on `t`: its marks are plain at these orders, and it has
no relic region of them. -/
theorem ReplaysWith.of_replaysFrom {ϱ : Density C G n} {hn : n ≤ C.k} {𝔥 : ϱ.TermMarks hn}
    {t' t : ϱ.Index} (h : ReplaysFrom e 𝔥 t' t) (hO : OperationMarks.historyMark.PlainOn O (𝔥 t))
    (hr : ∀ r ∈ (ϱ.term t).label.relics, r.1 ∉ O) :
    ReplaysWith (fun _ ↦ e) O E 𝔥 t' t where
  agreeAbove := h.agreeFrom.agreeAbove hr
  label_isTrivialBelowAt := Label.isTrivialBelowAt_const_iff.2 h.Z_eq_empty
  marks := h.marks.marksAgreeAbove hO
  marks_isTrivialBelowAt := CubeSystem.isTrivialBelowAt_const_iff.2 h.isTrivialBelow

/-- **`ReplaysFrom` is `ReplaysWith` at a constant birth scale**, with no operation left out and no
exceptions. -/
theorem replaysFrom_iff_replaysWith {ϱ : Density C G n} {hn : n ≤ C.k} {𝔥 : ϱ.TermMarks hn}
    {t' t : ϱ.Index} :
    ReplaysFrom e 𝔥 t' t ↔ ReplaysWith (fun _ ↦ e) ∅ (fun _ ↦ ∅) 𝔥 t' t :=
  ⟨fun h ↦ .of_replaysFrom h (fun _ hq ↦ absurd hq (Set.notMem_empty _))
      fun _ _ ↦ Set.notMem_empty _,
    fun h ↦ ⟨Label.agreeFrom_iff_agreeAbove.2 h.agreeAbove,
      Label.isTrivialBelowAt_const_iff.1 h.label_isTrivialBelowAt,
      CubeSystem.marksAgreeFrom_iff_marksAgreeAbove.2 h.marks,
      CubeSystem.isTrivialBelowAt_const_iff.1 h.marks_isTrivialBelowAt⟩⟩

/-- Every term of the order `0` replays itself, whatever the birth scale. -/
theorem replaysWith_self_of_ord_eq_zero {ϱ : Density C G 0} {h0 : 0 ≤ C.k} (𝔥 : ϱ.TermMarks h0)
    (t : ϱ.Index) : ReplaysWith b O E 𝔥 t t where
  agreeAbove := ⟨fun _ _ _ _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl, fun _ _ _ ↦ Iff.rfl, by simp⟩
  label_isTrivialBelowAt j hj x _ := by
    rw [Nat.le_zero.1 hj, Label.Λ_zero]
    exact mem_univ x
  marks := ⟨fun q ↦ q.1.elim0, fun q ↦ q.1.elim0⟩
  marks_isTrivialBelowAt q := q.1.elim0

variable [CompactSpace G.carrier] [NeZero N]

/-- **The step of a replaying term** (Core `def:step-regions`, `lem:step-gluing`): if `t'` replays
`t` with the birth scale `b`, every term `(t, p)` of `F T ϱ` is replayed by a term `(t', p')`, if
some union `K` of cubes of `𝗋_{n+1}` separates the sites whose large fields are born after the
order `n + 1` (`Label.IsUnbornRegion`).  The index `p'` has the sets of `p` outside `K` and is
trivial in `K`. -/
theorem ReplaysWith.exists_step {ϱ : Density C G n} {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    {t' t : ϱ.Index} (h : ReplaysWith b O E 𝔥 t' t) {c : DensityConstants C G}
    (σ : ϱ.StepData c hk) (a : ℝ) (p : (ϱ.term t).label.StepTermIndex hk)
    {K : Finset (C.r (n + 1) hk).Idx}
    (hK : ((ϱ.term t).label.step p.choice (σ.setting t).hLR).IsUnbornRegion b K) :
    ∃ p' : (ϱ.term t').label.StepTermIndex hk,
      ReplaysWith b O E (stepOptIndex .historyMark 𝔥 a (some σ)) ⟨t', p'⟩ ⟨t, p⟩ := by
  obtain ⟨p', hp⟩ := h.agreeAbove.exists_isTrivializedOn h.label_isTrivialBelowAt hK
  have hKΛ : K ⊆ p'.newΛ := hp.newΛ_eq ▸ subset_union_right
  exact ⟨p', h.agreeAbove.step hK hp,
    h.label_isTrivialBelowAt.step (hLR := (σ.setting t').hLR) hK.mem_of_lt hKΛ,
    h.marks.stepIndex StepMarks.historyMark_mem_plain hK hp,
    h.marks_isTrivialBelowAt.stepIndex hK.mem_of_lt hKΛ⟩

/-- **The step keeps the terms which are replayed with the birth scale `b`** (Core
`def:step-regions`, `lem:step-gluing`; [WL] `lem:matched-decomposition`): if every term of `ϱ` whose
marks satisfy `Q` is replayed with the birth scale `b`, so is every term `i` of `F T ϱ` whose marks
at the orders up to `n` satisfy `Q`, if some union `K` of cubes of `𝗋_{n+1}` separates the sites
whose large fields are born after the order `n + 1` for the label of `i`
(`Label.IsUnbornRegion`).  In an induction over the orders `Q` says that the marks are those of an
earlier order of a given term, from whose marks `b` is formed. -/
theorem exists_replaysWith_stepOpt {ϱ : Density C G n} {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    {Q : (C.HistorySlot n hk.le → HistoryMark) → Prop}
    (h : ∀ t, Q (𝔥 t) → ∃ t', ReplaysWith b O E 𝔥 t' t) {c : DensityConstants C G}
    (σ : Option (ϱ.StepData c hk)) (a : ℝ) (i : ((ϱ.stepOpt σ).mulFactor a).Index)
    (hi : Q fun q ↦ stepOptIndex .historyMark 𝔥 a σ i q.castSucc)
    (hK : ∃ K, (((ϱ.stepOpt σ).mulFactor a).term i).label.IsUnbornRegion b K) :
    ∃ i', ReplaysWith b O E (stepOptIndex .historyMark 𝔥 a σ) i' i := by
  cases σ with
  | none => exact i.elim
  | some σ =>
    obtain ⟨t, p⟩ := i
    obtain ⟨K, hK⟩ := hK
    have hQ : (fun q ↦ stepOptIndex .historyMark 𝔥 a (some σ) ⟨t, p⟩ q.castSucc) = 𝔥 t :=
      funext fun q ↦ p.index_castSucc .historyMark (𝔥 t) q
    obtain ⟨t', ht'⟩ := h t (hQ ▸ hi)
    obtain ⟨p', hp'⟩ := ht'.exists_step σ a p hK
    exact ⟨⟨t', p'⟩, hp'⟩

/-- **The step keeps the terms which are replayed from the scale `e` on** (Core
`def:step-regions`): if every term of `ϱ` whose marks are plain at the orders `O` is replayed from
`e` on, so is every such term of `F T ϱ`.  It is `exists_replaysWith_stepOpt` at the constant birth
scale `e`: below `e` the replaying term takes the trivial index `(𝕋, ∅, 𝕋)`, and from `e` on the
index with the sets of the term (`Label.exists_isUnbornRegion_const`). -/
theorem exists_replaysFrom_stepOpt {ϱ : Density C G n} {hk : n < C.k} {𝔥 : ϱ.TermMarks hk.le}
    {O : Set ℕ}
    (h : ∀ t, OperationMarks.historyMark.PlainOn O (𝔥 t) → ∃ t', ReplaysFrom e 𝔥 t' t)
    {c : DensityConstants C G} (σ : Option (ϱ.StepData c hk)) (a : ℝ)
    (i : ((ϱ.stepOpt σ).mulFactor a).Index)
    (hi : OperationMarks.historyMark.PlainOn O (stepOptIndex .historyMark 𝔥 a σ i)) :
    ∃ i', ReplaysFrom e (stepOptIndex .historyMark 𝔥 a σ) i' i := by
  simp only [replaysFrom_iff_replaysWith] at h ⊢
  exact exists_replaysWith_stepOpt h σ a i (fun q hq ↦ hi q.castSucc hq)
    (Label.exists_isUnbornRegion_const _ e)

end Density

end WilsonLoop

end CoreLean
