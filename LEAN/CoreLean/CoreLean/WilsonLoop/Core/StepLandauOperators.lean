import CoreLean.WilsonLoop.Core.RegularFieldLandauOperators
import CoreLean.WilsonLoop.Core.StepUnitData
import CoreLean.WilsonLoop.Core.TorusProblemBridge

/-!
# `thm:landau-operators` at the fields of `𝔘(α)` of a sequence of domains

In the proof of `thm:unit-lattice` of the Balaban Core ("The background"), the configuration `U`
of a step lies in the set `𝔘(ε)` of the old sequence, and `thm:landau-operators` applies to the
old sequence regarded with the block size `M₁` (`lem:plaquette-fields`). The argument is carried
out on upstream's sequences `SeqDom` in `Core/RegularFieldLandauOperators.lean`
(`exists_holdsAt_and_retainedLandauRealAt_reblock_of_regularField`); this file states its
consequences for every sequence of domains (the old sequence of a step is the truncation
`D.truncate n`).

## Main definitions

* `LandauOperatorsConstants.HoldsOnRegularFields`, `HoldsOnRegularFieldsReblock`: the conclusion
  of `thm:landau-operators` (`LandauOperatorsConstants.HoldsAt`) at the fields of `𝔘(α)`,
  `α ≤ a`, of every sequence of domains with the block size `L^e ≥ M_c`, on the sequence, or on
  the sequence regarded with the block size `L^m`.

## Main statements

* `CoreLean.WilsonLoop.exists_holdsOnRegularFieldsReblock`: there are constants depending on `L`
  and `G` only for which `HoldsOnRegularFieldsReblock` holds.
* `CoreLean.WilsonLoop.exists_holdsOnRegularFields`: the same on the sequence itself;
  `HoldsOnRegularFields.oldSeq` and `HoldsOnRegularFields.stepData` state it on upstream's old
  sequence of a step and at the data `stepData` of the step, the form in which upstream's
  `first_bound_at`, `landau_first_identity` and `unit_current_le` consume it.

The remark of the Core quoted above, that the conclusion of `thm:landau-operators` does not depend
on the block size of the sequence at a fixed product `R M`, is
`WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock_iff` (`Core/ReblockInvariance.lean`).

## Implementation notes

Our `𝔘(α)` is upstream's `RegularField` (`restrict_univ_mem_regularFields_iff`), so the
statements here are those of `Core/RegularFieldLandauOperators.lean` on the sequence `D.toSeqDom`
of `D`. From the sequence regarded with the block size `L^{m₁}` back to the sequence itself
(`HoldsOnRegularFields.of_reblock`) is the invariance of the conclusion under the block size,
`WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock_iff`.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): `thm:landau-operators`,
  `lem:plaquette-fields`, the proof of `thm:unit-lattice` ("The background", "The kernel of the
  form").
-/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

open Lattices

namespace WilsonLoop

namespace LandauOperatorsConstants

open WalkLocal

variable [NeZero N] {G : GaugeGroup N} (K : LandauOperatorsConstants) (hG : G.LieInput)

/-- The conclusion of `thm:landau-operators` along an equality of sequences, at a configuration
transported to their fine lattices. -/
theorem holdsAt_cast_congr {S S' : SeqDom} (h : S = S') {n : ℕ} (U : Config N n)
    (hn : n = SequenceAverages.N0 S) (hn' : n = SequenceAverages.N0 S') (γ : ℝ) :
    K.HoldsAt hG S (U.cast hn) γ ↔ K.HoldsAt hG S' (U.cast hn') γ := by
  subst h
  rfl

variable [CompactSpace G.carrier]

/-- **`thm:landau-operators` at the fields of `𝔘(α)`, with the block size `L^m`**: for every
sequence of domains `D` with `S.L = L` and the block size `L^e ≥ M_c`, and every torus field `U`
whose restriction lies in `𝔘(α)` with `0 ≤ α ≤ a`, `m ≤ e` and the conclusion of
`thm:landau-operators` with the constants `K` holds at `(U, J(U))` with the current constant
`L³ α`, for the sequence of `D` regarded with the block size `L^m` (`retainedBaseReblock`). -/
def HoldsOnRegularFieldsReblock (L m Mc : ℕ) (a : ℝ) : Prop :=
  ∀ ⦃S : Scales⦄, S.L = L → ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
    (D : DomainSeq S e he R), Mc ≤ S.L ^ e → ∀ ⦃α : ℝ⦄, 0 ≤ α → α ≤ a →
    ∀ U : GField G S.size, SupportField.restrict Finset.univ U ∈ regularFields D Finset.univ hG α →
    ∃ hm : m ≤ e, K.HoldsAt hG (retainedBaseReblock D.toSeqDom m hm (retained_base_cells hm))
      (U.toConfig.cast D.size_eq_N0) ((L : ℝ) ^ 3 * α)

/-- **`thm:landau-operators` at the fields of `𝔘(α)`**: for every sequence of domains `D` with
`S.L = L` and the block size `L^e ≥ M_c`, and every torus field `U` whose restriction lies in
`𝔘(α)` with `0 ≤ α ≤ a`, the conclusion of `thm:landau-operators` with the constants `K` holds at
`(U, J(U))` with the current constant `L³ α`, for the sequence of `D`. -/
def HoldsOnRegularFields (L Mc : ℕ) (a : ℝ) : Prop :=
  ∀ ⦃S : Scales⦄, S.L = L → ∀ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄ [NeZero R]
    (D : DomainSeq S e he R), Mc ≤ S.L ^ e → ∀ ⦃α : ℝ⦄, 0 ≤ α → α ≤ a →
    ∀ U : GField G S.size, SupportField.restrict Finset.univ U ∈ regularFields D Finset.univ hG α →
    K.HoldsAt hG D.toSeqDom (U.toConfig.cast D.size_eq_N0) ((L : ℝ) ^ 3 * α)

variable {K hG}

omit [CompactSpace G.carrier] in
/-- The conclusion with the block size `L^m` gives the conclusion on the sequence itself, by the
invariance under the block size. -/
theorem HoldsOnRegularFields.of_reblock {L m Mc : ℕ} {a : ℝ}
    (h : K.HoldsOnRegularFieldsReblock hG L m Mc a) : K.HoldsOnRegularFields hG L Mc a := by
  intro S hS e he R _ D hM α hα hαa U hU
  obtain ⟨hm, h⟩ := h hS D hM hα hαa U hU
  exact (K.holdsAt_retainedBaseReblock_iff hG _ hm _ _ _).1 h

omit [CompactSpace G.carrier] in
/-- **At the old sequence of a step**: at a field `U` of the set `𝔘(α)` of the old sequence
`𝕋 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_n` (`D.truncate n`), the conclusion holds on upstream's old sequence
`oldSeq D.toSeqDom n`. -/
theorem HoldsOnRegularFields.oldSeq {L Mc : ℕ} {a : ℝ} (h : K.HoldsOnRegularFields hG L Mc a)
    {S : Scales} (hS : S.L = L) {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) (hM : Mc ≤ S.L ^ e) (n : ℕ) {α : ℝ} (hα : 0 ≤ α) (hαa : α ≤ a)
    (U : GField G S.size)
    (hU : SupportField.restrict Finset.univ U ∈ regularFields (D.truncate n) Finset.univ hG α) :
    K.HoldsAt hG (RetainedUnit.oldSeq D.toSeqDom n) (U.toConfig.cast (D.size_eq_N0_oldSeq n))
      ((L : ℝ) ^ 3 * α) :=
  (K.holdsAt_cast_congr hG (D.oldSeq_toSeqDom n).symm _ _ _ _).1
    (h hS (D.truncate n) hM hα hαa U hU)

omit [CompactSpace G.carrier] in
/-- **At the data of a step**: at a field `U` of the set `𝔘(α)` of the old sequence, the
conclusion holds on the sequence and at the configuration of the data `stepData` of the step at
`U` (whose current is `J(U)` when the current of the data is, `stepData_J_current`). -/
theorem HoldsOnRegularFields.stepData {L Mc : ℕ} {a : ℝ} (h : K.HoldsOnRegularFields hG L Mc a)
    {S : Scales} (hS : S.L = L) {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
    (D : DomainSeq S e he R) (hM : Mc ≤ S.L ^ e) (r : ℝ) {n : ℕ} (hn : n + 1 ≤ S.k) {α : ℝ}
    (hα : 0 ≤ α) (hαa : α ≤ a) (U : GField G S.size)
    (hU : SupportField.restrict Finset.univ U ∈ regularFields (D.truncate n) Finset.univ hG α)
    (J : Form1 N S.size) :
    K.HoldsAt hG (D.stepData r n hn U.toConfig J).S (D.stepData r n hn U.toConfig J).U
      ((L : ℝ) ^ 3 * α) :=
  h.oldSeq hS D hM n hα hαa U hU

end LandauOperatorsConstants

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ}

omit [NeZero N] in
/-- **`𝔘_W(α)` is antitone in the domains**: a field of the set `𝔘_W(α)` of a sequence of
domains `D` lies in that of every sequence `D'` of the same scales whose domains are contained in
those of `D`, in particular of a truncation of `D` (`regularFields_subset_truncate`). -/
theorem regularFields_subset_of_Ω_subset (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R')
    (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (W : Finset (Site S.size)) (hG : G.LieInput) (α : ℝ) :
    regularFields D W hG α ⊆ regularFields D' W hG α := fun _ ⟨hp, hb⟩ ↦
  ⟨fun j hj p hpW ↦ hp j hj p (plaquettesIn_mono (Finset.inter_subset_inter_left (hΩ j)) hpW),
    fun j hj b hbW hb' ↦ hb j hj b hbW (bondsIn_mono (hΩ j) hb')⟩

omit [NeZero N] in
/-- A field of the set `𝔘_W(α)` of a sequence of domains lies in that of each truncation. -/
theorem regularFields_subset_truncate (D : DomainSeq S e he R) (n : ℕ) (W : Finset (Site S.size))
    (hG : G.LieInput) (α : ℝ) : regularFields D W hG α ⊆ regularFields (D.truncate n) W hG α :=
  regularFields_subset_of_Ω_subset D _ (D.truncate_Ω_subset n) W hG α

omit [NeZero N] in
/-- **The current of the data of a step at `(U, J(U))` is the current of its configuration**:
the data `stepData` of a step at a configuration `U` of the torus and its current `J(U)` (with the
fine spacing `a₀` of the scales) carry the current of their configuration, read on the fine
lattice of the old sequence with upstream's spacing `aC`. -/
theorem stepData_J_current (hG : G.LieInput) [NeZero R] (D : DomainSeq S e he R) (r : ℝ) {n : ℕ}
    (hn : n + 1 ≤ S.k) (U : Config N S.size) :
    (D.stepData r n hn U (current (S.spacing 0 : ℂ) hG U)).J =
      current (PairConcrete.aC (D.stepData r n hn U (current (S.spacing 0 : ℂ) hG U)).S) hG
        (D.stepData r n hn U (current (S.spacing 0 : ℂ) hG U)).U := by
  rw [stepData_J, Form1.cast_current]
  change current _ hG _ = current ((SequenceAverages.a0 D.toSeqDom : ℝ) : ℂ) hG _
  rw [D.a0_toSeqDom]
  rfl

end DomainSeq

open RetainedUnit WalkLocal RetainedGauge LandauOperatorsConstants DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **`thm:landau-operators` at the fields of `𝔘(α)`, with the block size `M₁`** (the step "The
background" of the proof of `thm:unit-lattice`, with `α` in the place of the Core's
`ε = B₃ ε₁`): there are the constants `K` of `thm:landau-operators`, a block size `L^{m₁}`, a
number `a > 0` and a block size `M_c ≥ L`, depending on `L` and `G` only, such that for every
sequence of domains `D` with the block size `L^e ≥ M_c` and every torus field `U` of `𝔘(α)` of
`D` with `0 ≤ α ≤ a`, the conclusion of `thm:landau-operators` holds at `(U, J(U))` with the
current constant `L³ α`, for the sequence regarded with the block size `L^{m₁}`
(`HoldsOnRegularFieldsReblock`): `exists_holdsAt_and_retainedLandauRealAt_reblock_of_regularField`
on the sequence of `D`. -/
theorem exists_holdsOnRegularFieldsReblock
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hG : G.LieInput)
    (L : ℕ) :
    ∃ K : LandauOperatorsConstants, ∃ m₁ : ℕ, ∃ a > (0 : ℝ), ∃ Mc ≥ L,
      K.HoldsOnRegularFieldsReblock hG L m₁ Mc a := by
  obtain ⟨K, m₁, a, ha, Mc, hMc, h⟩ :=
    exists_holdsAt_and_retainedLandauRealAt_reblock_of_regularField G.isClosed_mats hconn hG L
  refine ⟨K, m₁, a, ha, Mc, hMc, fun S hS e he R _ D hM α hα hαa U hU ↦ ?_⟩
  obtain ⟨hm, h, -⟩ := h D.toSeqDom hS hM _ hα hαa
    ((restrict_univ_mem_regularFields_iff hG hα U).1 hU)
  exact ⟨hm, h⟩

/-- **`thm:landau-operators` at the fields of `𝔘(α)`**: there are the constants `K` of
`thm:landau-operators`, a number `a > 0` and a block size `M_c ≥ L`, depending on `L` and `G`
only, such that for every sequence of domains `D` with the block size `L^e ≥ M_c` and every torus
field `U` of `𝔘(α)` of `D` with `0 ≤ α ≤ a`, the conclusion of `thm:landau-operators` holds at
`(U, J(U))` with the current constant `L³ α`, for the sequence of `D`
(`HoldsOnRegularFields`). Applied to `D.truncate n` this is the theorem on the old sequence of a
step (`HoldsOnRegularFields.oldSeq`, `HoldsOnRegularFields.stepData`), the form in which the proof
of `thm:unit-lattice` uses it (upstream's `first_bound_at`, `landau_first_identity`,
`unit_current_le`).

It follows from `exists_holdsOnRegularFieldsReblock` by the invariance under the block size,
`WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock_iff`. -/
theorem exists_holdsOnRegularFields
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hG : G.LieInput)
    (L : ℕ) :
    ∃ K : LandauOperatorsConstants, ∃ a > (0 : ℝ), ∃ Mc ≥ L, K.HoldsOnRegularFields hG L Mc a :=
  let ⟨K, _, a, ha, Mc, hMc, h⟩ := exists_holdsOnRegularFieldsReblock hconn hG L
  ⟨K, a, ha, Mc, hMc, HoldsOnRegularFields.of_reblock h⟩

end WilsonLoop

end CoreLean
