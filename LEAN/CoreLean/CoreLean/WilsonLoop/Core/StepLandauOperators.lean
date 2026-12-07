import CoreLean.RetainedCriticalReference
import CoreLean.RetainedLandauOperatorsFinal
import CoreLean.RetainedPlaquetteFieldsUniform
import CoreLean.WilsonLoop.Core.StepUnitData
import CoreLean.WilsonLoop.Core.TorusProblemBridge

/-!
# `thm:landau-operators` at the fields of `𝔘(α)` — Landau gauge, block size, regular fields

In the proof of `thm:unit-lattice` of the Balaban Core ("The background"), the configuration `U`
of a step lies in the set `𝔘(ε)` of the old sequence; `lem:plaquette-fields` then makes the old
sequence, regarded with the block size `M₁`, a sequence with separation at least `R₁` on whose
wide class `U` is regular to the second order with the constant `C_pf ε`; with the current
bounded by `ε a_j^{-3}` the pair `(U, J(U))` is regular, and `thm:landau-operators` applies to the
old sequence regarded with the block size `M₁`. "The operators … do not involve the block size,
which enters only the hypotheses of the two theorems." This file carries out that argument on
upstream's statements, for every sequence of domains (the old sequence of a step is the
truncation `D.truncate n`).

## Main definitions

* `CoreLean.WilsonLoop.LandauOperatorsConstants`: the constants `δ₁`, `B₁`, `B₁(β)`, `B'₁(ε, β)`
  of `thm:landau-operators`.
* `CoreLean.WilsonLoop.LandauOperatorsConstants.HoldsAt`: upstream's conclusion
  `RetainedLandauOperatorsAt` of `thm:landau-operators` with these constants at a pair `(U, J(U))`.
* `LandauOperatorsConstants.HoldsOnRegularFields`, `HoldsOnRegularFieldsReblock`: the conclusion
  at the fields of `𝔘(α)`, `α ≤ a`, of every sequence of domains with the block size `L^e ≥ M_c`,
  on the sequence, or on the sequence regarded with the block size `L^m`.

## Main statements

* `CoreLean.WilsonLoop.exists_holdsOnRegularFieldsReblock`: there are constants depending on `L`
  and `G` only for which `HoldsOnRegularFieldsReblock` holds. Free of `sorry`.
* `CoreLean.WilsonLoop.exists_holdsOnRegularFields`: the same on the sequence itself;
  `HoldsOnRegularFields.oldSeq` and `HoldsOnRegularFields.stepData` state it on upstream's old
  sequence of a step and at the data `stepData` of the step, the form in which upstream's
  `first_bound_at`, `landau_first_identity` and `unit_current_le` consume it.
* `CoreLean.WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock_iff`: the conclusion of
  `thm:landau-operators` does not depend on the block size of the sequence, at a fixed product
  `R M`. This is the remark of the Core quoted above; it is the one open (`sorry`) step here.

## Implementation notes

The chain is: `restrict_univ_mem_regularFields_iff` (our `𝔘(α)` is upstream's `RegularField`),
`RetainedVariational.retained_regularField_mono` (from `α` to the constant `a`),
`RetainedVariational.retained_plaquette_fields` (`lem:plaquette-fields`, at the box grid `m₁` above
the `M₁` of `thm:landau-operators`), whose conclusion on the truncation at the depth `k` of the
reblocked sequence is the regularity for the reblocked sequence (`SeqDom.toDomSeq_truncate_k`);
`retained_critical_reference_current_norm` for the bound of the current; and
`retained_landau_operators` (`thm:landau-operators`) on the reblocked sequence.

The numbers: with the numbers `a₂, M₁, R₁, ϱ_b` of `thm:landau-operators` (taken at `ā₀ = c_pair =
c'₄ = c_rs = c_div = 1`, which upstream's `retained_landau_operators` allows) and
`m₁, R₂, ρ, c_box, C_pf` of `lem:plaquette-fields`, the smallness constant is
`a = min (a₂ / (L^{m₁} C_pf + L³)) (c_box / ((20L + 3R₂) L^{m₁} L³))` and the block size bound
`M_c` is a sum of the lower bounds which the two statements put on `M` and `R M`.

On the open invariance under the block size: the sequence regarded with the block size `L^m`
(`retainedBaseReblock`) has the fields `L`, `k`, `m_𝕋` and `Ω` of the sequence, but its
fine-lattice model `toDomSeq` is not definitionally that of the sequence (its field `RM` is
`R L^{M - m} L^m`, not `R L^M`), so `Iff.rfl` does not close the statement. Measured piece by
piece, `Qseq`, `Qpseq`, `QseqStar`, `Gp`, `constraintOp`, `RsD`, `DeltaAD`, `dirichletDeltaPi`,
`dirichletPcal`, `dirichletGpi`, `retainedLayerInverseL`, `pairLB`, `C2` and
`RetainedPropagatorInvertible` agree by `rfl` at the two sequences, while `dirichletHpi` (even
assembled with `congrArg₂` from parts which agree by `rfl`), `dirichletHpiTransposeCurrent`,
`dirichletDelta2`, `dirichletG1Operator`, `dirichletG1` and `RetainedLandauCurrentClauses` exceed
the recursion or heartbeat limits of the elaborator; the structures `RetainedLandauGreenBounds`
and `BlockHolderCutoff` take the sequence as a parameter and transport by rebuilding the
anonymous constructor.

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

/-! ### Additions to upstream's API -/

namespace Lattices.SeqDom

/-- The fine lattice model of the truncation of a sequence at its depth `k` is that of the
sequence. -/
theorem toDomSeq_truncate_k (S : SeqDom) : (S.truncate S.k).toDomSeq = S.toDomSeq := by
  refine Blocks.DomSeq.ext rfl rfl rfl ?_ rfl
  funext j
  ext x
  change S.ef x ∈ (if j ≤ S.k then S.Ω j else ∅) ↔ S.ef x ∈ S.Ω j
  split_ifs with h
  · rfl
  · simp [S.Ω_top j (by omega)]

end Lattices.SeqDom

namespace WalkLocal

variable [NeZero N] {S : SeqDom}

/-- **The conclusion of `thm:landau-operators` does not depend on the block size**: it is the same
for a sequence and for the sequence regarded with a smaller block size `L^m` and the separation
`R L^{M - m}` (`retainedBaseReblock`), which has the same product `R M`. The Core states this in the
proof of `thm:unit-lattice`: "the operators of Definitions `def:operators` and
`def:landau-operators` do not involve the block size, which enters only the hypotheses of the two
theorems".

Open (`sorry`); see the implementation notes of the file for what blocks the proof by
definitional unfolding. The statement is true: the two sequences have the same scales, domains,
Dirichlet sets and spacings, and a scan of the constants on which `RetainedLandauOperatorsAt`
depends finds none which reads the block size `mM`, the separation `R` or their product `RM`
(the fields in which the two sequences differ). -/
theorem retainedLandauOperatorsAt_retainedBaseReblock_iff {G : GaugeGroup N} (hG : G.LieInput)
    {m : ℕ} (hm : m ≤ S.mM) (hC : RetainedBaseCells S m) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (X J : Form1 N (SequenceAverages.N0 S))
    (γ δ B : ℝ) (Bβ : ℝ → ℝ) (Bmix : ℝ → ℝ → ℝ) :
    RetainedLandauOperatorsAt (S := retainedBaseReblock S m hm hC) hG ΩD U X J γ δ B Bβ Bmix ↔
      RetainedLandauOperatorsAt (S := S) hG ΩD U X J γ δ B Bβ Bmix := by
  sorry

end WalkLocal


namespace WilsonLoop

/-! ### The constants of `thm:landau-operators` -/

/-- **The constants `δ₁`, `B₁`, `B₁(β)` and `B'₁(ε, β)` of `thm:landau-operators`** (as in
`thm:propagators`), with the signs which the theorem gives them. -/
structure LandauOperatorsConstants where
  /-- The rate `δ₁` of the exponential decay of the kernels. -/
  δ : ℝ
  /-- The constant `B₁` of the bounds. -/
  B : ℝ
  /-- The constants `B₁(β)` of the Hölder bounds. -/
  Bβ : ℝ → ℝ
  /-- The constants `B'₁(ε, β)` of the bounds of the sources with a Hölder norm. -/
  Bmix : ℝ → ℝ → ℝ
  δ_pos : 0 < δ
  B_nonneg : 0 ≤ B
  Bβ_nonneg : ∀ β, 0 ≤ β → β < 1 → 0 ≤ Bβ β
  Bmix_nonneg : ∀ ε β, 0 < ε → ε ≤ 1 → 0 ≤ β → β < 1 → 0 ≤ Bmix ε β

namespace LandauOperatorsConstants

open WalkLocal

variable [NeZero N] {G : GaugeGroup N} (K : LandauOperatorsConstants) (hG : G.LieInput)

/-- **The conclusion of `thm:landau-operators` with the constants `K`** at the pair `(U, J(U))`
of a configuration `U` of the fine lattice of the sequence `S` and its current, with `X = 0`, the
torus as the Dirichlet domain, and the current constant `γ`: upstream's
`RetainedLandauOperatorsAt`. -/
def HoldsAt (S : SeqDom) (U : Config N (SequenceAverages.N0 S)) (γ : ℝ) : Prop :=
  RetainedLandauOperatorsAt (S := S) hG univ U 0 (current (PairConcrete.aC S) hG U) γ K.δ K.B K.Bβ
    K.Bmix

/-- The conclusion of `thm:landau-operators` does not depend on the block size
(`WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock_iff`, open). -/
theorem holdsAt_retainedBaseReblock_iff (S : SeqDom) {m : ℕ} (hm : m ≤ S.mM)
    (hC : RetainedBaseCells S m) (U : Config N (SequenceAverages.N0 S)) (γ : ℝ) :
    K.HoldsAt hG (retainedBaseReblock S m hm hC) U γ ↔ K.HoldsAt hG S U γ :=
  retainedLandauOperatorsAt_retainedBaseReblock_iff hG hm hC univ U 0 _ γ _ _ _ _

/-- The conclusion along an equality of sequences, at a configuration transported to their fine
lattices. -/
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
invariance under the block size (open). -/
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
(`HoldsOnRegularFieldsReblock`).

`lem:plaquette-fields` applies to the sequence; the pair is regular on the wide class of the
block size `L^{m₁}` with the constants `(C_pf a, 0)` and `γ = L³ α`, and `thm:landau-operators`
applies to it. -/
theorem exists_holdsOnRegularFieldsReblock
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hG : G.LieInput)
    (L : ℕ) :
    ∃ K : LandauOperatorsConstants, ∃ m₁ : ℕ, ∃ a > (0 : ℝ), ∃ Mc ≥ L,
      K.HoldsOnRegularFieldsReblock hG L m₁ Mc a := by
  classical
  by_cases hL : ∃ R₀ : SeqDom, R₀.L = L
  swap
  · refine ⟨⟨1, 0, fun _ ↦ 0, fun _ _ ↦ 0, one_pos, le_rfl, fun _ _ _ ↦ le_rfl,
      fun _ _ _ _ _ _ ↦ le_rfl⟩, 0, 1, one_pos, L, le_rfl, ?_⟩
    intro S hS e he R _ D
    exact absurd ⟨D.toSeqDom, hS⟩ hL
  obtain ⟨R₀, hR₀⟩ := hL
  have hL3 : 3 ≤ L := hR₀ ▸ R₀.three_le_L
  have hGc := G.isClosed_mats
  -- `thm:landau-operators`
  obtain ⟨M₁, R₁, -, -, ϱb, a₂, δ, B, ha₂, hδ, hB, -, -, -, -, -, -, Bβ, Bmix, hBβ, hLandau⟩ :=
    retained_landau_operators R₀ G hGc hG hconn (ā₀ := 1) (cPair := 1) (c₄ := 1) (cRS := 1)
      (cDiv := 1) one_pos one_pos one_pos one_pos one_pos
  let K : LandauOperatorsConstants := ⟨δ, B, Bβ, Bmix, hδ, hB,
    fun β h₀ h₁ ↦ (hBβ β 1 h₀ h₁ one_pos le_rfl).1,
    fun ε β hε hε₁ h₀ h₁ ↦ (hBβ β ε h₀ h₁ hε hε₁).2.2⟩
  -- `lem:plaquette-fields`, with the box grid above `M₁`
  obtain ⟨m₁, R₂, ρ, cBox, BBox, hm₁, -, -, -, hcBox, -, -, hPlaq⟩ :=
    RetainedVariational.retained_plaquette_fields R₀ hG hGc hconn M₁
  obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, hPlaq⟩ := hPlaq
  rw [hR₀] at hLandau hPlaq
  set Cpf := RetainedVariational.retainedPlaquetteCoefficient L R₂ BBox
  have hCpf : 1 ≤ Cpf := le_max_left _ _
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  set b : ℝ := (20 * (L : ℝ) + 3 * R₂) * (L : ℝ) ^ m₁ * (L : ℝ) ^ 3
  have hb : 0 < b := by positivity
  have hden : 0 < (L : ℝ) ^ m₁ * Cpf + (L : ℝ) ^ 3 := by positivity
  set a : ℝ := min (a₂ / ((L : ℝ) ^ m₁ * Cpf + (L : ℝ) ^ 3)) (cBox / b)
  have ha : 0 < a := lt_min (div_pos ha₂ hden) (div_pos hcBox hb)
  refine ⟨K, m₁, a, ha, L + (10 * L ^ m₁ + 1) + (⌈ρ⌉₊ + 6 * L * R₂ * L ^ m₁) + L ^ m₁ * R₁ +
    (⌈ϱb⌉₊ + 4 * L), by omega, ?_⟩
  intro S hS e he R _ D hM α hα hαa U hU
  rw [hS] at hM
  -- the block size `L^e` is large
  have h10 : 10 * L ^ m₁ < L ^ e := by omega
  have hm : m₁ ≤ e := by
    by_contra! h
    have := Nat.pow_le_pow_right (by omega : 0 < L) h.le
    omega
  refine ⟨hm, ?_⟩
  have hR : 1 ≤ R := NeZero.one_le
  have hLe : L ^ e ≤ R * L ^ e := Nat.le_mul_of_pos_left _ (by omega)
  have hmT : L ^ e ≤ L ^ S.mT := Nat.pow_le_pow_right (by omega) he
  have hTL : D.toSeqDom.L = L := hS
  -- `𝔘(α)` is upstream's regularity
  have hU' := (restrict_univ_mem_regularFields_iff hG hα U).1 hU
  -- `lem:plaquette-fields` on the sequence, at the constant `a`
  have hP := hPlaq D.toSeqDom hS hm ?_ ?_
  rotate_left
  · rw [toSeqDom_R, toSeqDom_mM, hTL]
    refine max_le ((Nat.le_ceil ρ).trans ?_) ?_ <;> norm_cast <;> omega
  · rw [toSeqDom_mT, hTL]
    omega
  set T := retainedBaseReblock D.toSeqDom m₁ hm (retained_base_cells hm)
  have hW := (T.toDomSeq_truncate_k ▸ (hP.2.1 _ a ha
    (RetainedVariational.retained_regularField_mono hG _ _ hαa hU')
    ((mul_le_mul_of_nonneg_left (min_le_right _ _) hb.le).trans
      (mul_div_cancel₀ _ hb.ne').le)).1 T.k le_rfl).of_two_true false
  clear hP hPlaq
  have hTL' : T.L = L := hS
  have hTmM : T.mM = m₁ := retainedBaseReblock_mM ..
  have hTmT : T.mT = S.mT := retainedBaseReblock_mT ..
  have hTR : T.R = R * L ^ (e - m₁) :=
    (retainedBaseReblock_R _ _ _).trans (by rw [toSeqDom_R, toSeqDom_mM, hTL])
  have hTRM : T.R * T.L ^ T.mM = R * L ^ e :=
    (retainedBaseReblock_R_mul_pow_mM _ _ _).trans (by rw [toSeqDom_R, toSeqDom_mM, hTL])
  -- `thm:landau-operators` on the reblocked sequence, at `(U, J(U))`
  refine hLandau T hS ?_ ?_ ?_ ?_ univ (Or.inl rfl) (fun _ _ ↦ Or.inl rfl) _ (Cpf * a)
    (by positivity) hU'.1 hW 0 _ 0 _ le_rfl (by positivity) (regCovFieldOn_zero _ _)
    (fun _ _ ↦ GaugeGroup.lie_subset_lieC G.zero_mem_lie)
    (fun i x ↦ GaugeGroup.lie_subset_lieC (current_mem_lie_of_isGField hG (by simp) hU'.1 i x))
    (fun i x ↦ ?_) ?_
  · rw [hTL', hTmM]
    exact hm₁.trans (Nat.lt_pow_self (by omega : 1 < L)).le
  · rw [hTR]
    refine le_mul_of_one_le_of_le hR
      (Nat.le_of_mul_le_mul_left ?_ (pow_pos (by omega : 0 < L) m₁))
    rw [← pow_add, Nat.add_sub_cancel' hm]
    omega
  · rw [hTRM]
    exact (Nat.le_ceil ϱb).trans (by norm_cast; omega)
  · rw [hTL', hTmM, hTmT]
    omega
  · refine (retained_critical_reference_current_norm hG _ hU' ?_ i x).trans_eq (by rw [hTL])
    rw [toSeqDom_R, toSeqDom_mM, hTL]
    omega
  · rw [hTL', hTmM, add_zero]
    have h₁ : ((L : ℝ) ^ m₁ * Cpf + (L : ℝ) ^ 3) * a ≤ a₂ :=
      (le_div_iff₀' hden).1 (min_le_left _ _)
    nlinarith [pow_pos hLpos 3]

/-- **`thm:landau-operators` at the fields of `𝔘(α)`**: there are the constants `K` of
`thm:landau-operators`, a number `a > 0` and a block size `M_c ≥ L`, depending on `L` and `G`
only, such that for every sequence of domains `D` with the block size `L^e ≥ M_c` and every torus
field `U` of `𝔘(α)` of `D` with `0 ≤ α ≤ a`, the conclusion of `thm:landau-operators` holds at
`(U, J(U))` with the current constant `L³ α`, for the sequence of `D`
(`HoldsOnRegularFields`). Applied to `D.truncate n` this is the theorem on the old sequence of a
step (`HoldsOnRegularFields.oldSeq`, `HoldsOnRegularFields.stepData`), the form in which the proof
of `thm:unit-lattice` uses it (upstream's `first_bound_at`, `landau_first_identity`,
`unit_current_le`).

It rests on the invariance under the block size,
`WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock_iff`. -/
theorem exists_holdsOnRegularFields
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hG : G.LieInput)
    (L : ℕ) :
    ∃ K : LandauOperatorsConstants, ∃ a > (0 : ℝ), ∃ Mc ≥ L, K.HoldsOnRegularFields hG L Mc a :=
  let ⟨K, _, a, ha, Mc, hMc, h⟩ := exists_holdsOnRegularFieldsReblock hconn hG L
  ⟨K, a, ha, Mc, hMc, HoldsOnRegularFields.of_reblock h⟩

end WilsonLoop

end CoreLean
