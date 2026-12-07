import CoreLean.Hessian
import CoreLean.RetainedUnitForm
import CoreLean.WilsonLoop.Core.CoordinateSetting
import CoreLean.WilsonLoop.Core.RegularDataBridge
import CoreLean.WilsonLoop.Core.RegularFields
import CoreLean.WilsonLoop.Core.SequenceTruncate
import CoreLean.WilsonLoop.Core.StepBackground
import CoreLean.WilsonLoop.Core.StepSetting
import CoreLean.WilsonLoop.Core.UnitForm

/-!
# The data of the form of the unit lattice of a step

In the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`) from the scale `n` to the scale `n + 1`, the form of the unit lattice
`Δ^{(n)}` (`def:unit-form`, `Core/UnitForm.lean`) is the form of the *old* sequence
`𝕋 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_n`, on the unit lattice `T^{(n)}` of `T^{(n+1)}`, with the set `𝖼(𝒪)` of the
positive bonds of `T^{(n+1)}` with an end in `𝒪 = Ω_{n+1}` and the layer `Γ_{n+1}` of the new
sequence.  This file provides these data at every pair of the fine lattice
(`DomainSeq.stepData`), the background pair `(U_{n+1}, J(U_{n+1}))` of the step, and the
identification of the average `V^{(n)} = M^n(U_{n+1})` of the data with the field
`evaluationConfig` of `Core/StepBackground.lean`.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.stepCoordinateSets D n hn`: the sets of the coordinates of the
  step, `𝖼(𝒪)` and `𝖻(𝒪) ∪ {b_0(c) | c ∈ 𝖼(𝒪)}`, whose star bonds are `𝖻^*(𝒪)`.
* `CoreLean.WilsonLoop.DomainSeq.stepData D r n hn U J`: the data of the form of the unit lattice
  of the step at the pair `(U, J)`, with `𝖺 = 1`.
* `CoreLean.WilsonLoop.DomainSeq.stepBackground`, `stepCurrent`, `stepBackgroundData`: the
  background `(U_{n+1}, J(U_{n+1}))`, with the minimiser of the torus, and the data of the form
  there.

## Main statements

* `CoreLean.RetainedUnit.oldSeq_eq_truncate`: upstream's old sequence of a step
  (`RetainedUnit.oldSeq`) is upstream's truncation (`Lattices.SeqDom.truncate`);
  `CoreLean.WilsonLoop.DomainSeq.oldSeq_toSeqDom`: the old sequence of a step of the order `n`,
  `RetainedUnit.oldSeq D.toSeqDom n`, is the sequence of `D.truncate n`.
* `CoreLean.WilsonLoop.DomainSeq.starBonds_stepCoordinateSets`: the star bonds of the coordinate
  sets are `𝖻^*(𝒪)`.
* `CoreLean.WilsonLoop.DomainSeq.config_stepData_toConfig`: the average `V^{(n)}` of the data at
  a gauge field `U` is `M^n(U)`; `CoreLean.WilsonLoop.DomainSeq.config_stepData_stepBackground`:
  at the background it is `evaluationConfig`, `M^n(U_{n+1})`.
* `CoreLean.WilsonLoop.DomainSeq.stepData_pair_of_truncate`: a property of the pairs of the
  sequence of `D.truncate n` holds for the pair of the data of the step.

## Implementation notes

* **The parameters.**  The pair of the old sequence is upstream's concrete pair (`pairData`) with
  the averages `M` of the Core (`Average.InBall r`, `Average.logU`), the constraint parameter
  `𝖺 = 1` (`thm:propagators`) and the Dirichlet domain `𝕋`.  The pair is given on the fine lattice
  of the scales and read on upstream's fine lattice along `size_eq_N0`.
* **The bonds `𝖻'`.**  The set `𝖻'` of the coordinate sets is `𝖻(𝒪)` together with the central
  bonds of `𝖼(𝒪)`, which `def:coordinate-setting`(i) requires in `𝖻'`.  The central bonds lie in
  `𝖻(𝒪)` (their ends lie in the cells of the ends of `c`), so that this is `𝖻(𝒪)`; that fact is
  not used here, and the star bonds are `𝖻^*(𝒪)` without it.
* **The background** is the minimiser of the torus (the support `W = 𝕋`), as in
  `def:step-setting`(iii): the form reads the operators of the whole torus at it.

## References

* Core, `def:step-setting`, `def:coordinate-setting`(i), `def:unit-form`, `thm:propagators`,
  `eq:evaluation-field`.
-/

open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open Lattices SequenceAverages MultiscaleAverages

/-! ### The old sequence -/

/-- **Upstream's old sequence of a step is upstream's truncation**: `RetainedUnit.oldSeq S n`
(`RetainedUnitForm.lean`) and `Lattices.SeqDom.truncate S n` (`RetainedGaugeTruncation.lean`),
both `Ω'_j = Ω_j` for `j ≤ n` and `Ω'_j = ∅` for `j > n`, are the same sequence. -/
theorem _root_.CoreLean.RetainedUnit.oldSeq_eq_truncate (S : SeqDom) (n : ℕ) :
    RetainedUnit.oldSeq S n = S.truncate n :=
  rfl

namespace DomainSeq

open RetainedUnit

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]

/-- **The old sequence of a step of the order `n`** (Core, `def:step-setting`),
`𝕋 ⊃ Ω_1 ⊃ ⋯ ⊃ Ω_n`, upstream's `RetainedUnit.oldSeq D.toSeqDom n`, is the sequence of
`D.truncate n`. -/
theorem oldSeq_toSeqDom (n : ℕ) : oldSeq D.toSeqDom n = (D.truncate n).toSeqDom :=
  (oldSeq_eq_truncate _ n).trans (D.toSeqDom_truncate n).symm

/-- The fine lattice of the scales is upstream's fine lattice of the old sequence. -/
theorem size_eq_N0_oldSeq (n : ℕ) : S.size = SequenceAverages.N0 (oldSeq D.toSeqDom n) :=
  D.size_eq_N0

/-- **Upstream's lattice `T^{(n)}` of `D.toSeqDom` is the unit lattice of `T^{(n+1)}`**, with
`L · cellNum (n + 1)` sites per side.  It is also the lattice of the level `n` of the old sequence
(whose parameters are those of `D.toSeqDom`). -/
theorem nn_toSeqDom_eq_L_mul_cellNum {n : ℕ} (hn : n + 1 ≤ S.k) :
    nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n = S.L * S.cellNum (n + 1) :=
  (D.cellNum_eq_nn (by omega)).symm.trans (S.L_mul_cellNum_succ (by omega)).symm

/-! ### The sets of the coordinates of a step -/

/-- **The sets of the coordinates of a step** (Core, `def:coordinate-setting`(i) in the setting of
`def:step-setting`): the set `𝖼(𝒪)` of the positive bonds of `T^{(n+1)}` with an end in
`𝒪 = Ω_{n+1}`, and the bonds of `𝖻(𝒪)` together with the central bonds of `𝖼(𝒪)`, on the unit
lattice of `T^{(n+1)}`. -/
def stepCoordinateSets (n : ℕ) (hn : n + 1 ≤ S.k) : CoordinateSets S.L (S.cellNum (n + 1)) where
  coarse := S.bondsMeeting (n + 1) hn (D.Ω (n + 1))
  fine := (S.bondsMeeting n (by omega) (D.Ω (n + 1))).map (S.unitBond n hn).toEmbedding ∪
    (S.bondsMeeting (n + 1) hn (D.Ω (n + 1))).image (unitCentralBond S.L)
  unitCentralBond_mem _ hc := mem_union_right _ (mem_image_of_mem _ hc)

omit [NeZero R] in
@[simp]
theorem coarse_stepCoordinateSets (n : ℕ) (hn : n + 1 ≤ S.k) :
    (D.stepCoordinateSets n hn).coarse = S.bondsMeeting (n + 1) hn (D.Ω (n + 1)) :=
  rfl

omit [NeZero R] in
/-- **The star bonds of the sets of the coordinates of a step are `𝖻^*(𝒪)`.** -/
theorem starBonds_stepCoordinateSets (n : ℕ) (hn : n + 1 ≤ S.k) :
    (D.stepCoordinateSets n hn).starBonds = S.unitStarBonds n hn (D.Ω (n + 1)) := by
  ext b
  obtain ⟨b, rfl⟩ := (S.unitBond n hn).surjective b
  simp only [CoordinateSets.mem_starBonds, Scales.mem_unitStarBonds, Scales.mem_stepStarBonds,
    stepCoordinateSets, mem_union, mem_map_equiv, Equiv.symm_apply_apply, mem_image,
    ← Scales.unitBond_centralBondAt (hn := hn), ne_eq, Equiv.apply_eq_iff_eq]
  constructor
  · rintro ⟨h | ⟨c, hc, hcb⟩, hne⟩
    · exact ⟨h, hne⟩
    · exact absurd hcb (hne c hc)
  · rintro ⟨h, hne⟩
    exact ⟨Or.inl h, hne⟩

end DomainSeq

/-! ### The data of the form of a step at a pair -/

namespace DomainSeq

variable [NeZero N] {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
  [NeZero R] (r : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The data of the form of the unit lattice of a step at a pair `(U, J)`** of the fine lattice
(Core, `def:unit-form`): the old sequence, the pair read on its fine lattice, `𝖺 = 1`, the scale
`n`, the sets of the coordinates of the step (`𝖼(𝒪)`) and the layer `Γ_{n+1}` of the new
sequence. -/
def stepData (U : Config N S.size) (J : Form1 N S.size) :
    UnitFormData N S.L (S.cellNum (n + 1)) where
  S := RetainedUnit.oldSeq D.toSeqDom n
  r := r
  U := U.cast (D.size_eq_N0_oldSeq n)
  J := Form1.cast (D.size_eq_N0_oldSeq n) J
  aa := 1
  n := n
  nn_eq := D.nn_toSeqDom_eq_L_mul_cellNum hn
  sets := D.stepCoordinateSets n hn
  gaugeSites := D.layer (n + 1) hn

omit [NeZero N] in
/-- **The pair of a step is a pair of the truncated sequence**: the old sequence is the sequence
of `D.truncate n` (`oldSeq_toSeqDom`), so a property of the pairs `pairData` of the
sequence of `D.truncate n` with `𝖺 = 1`, at the configuration `U` read on its fine lattice and at
every current, holds for the pair of the data of the step at `(U, J)`.  The property is a family
`P` over the sequences, so that it can be transported along the equality of the sequences. -/
theorem stepData_pair_of_truncate {U : Config N S.size} {J : Form1 N S.size}
    (P : ∀ S' : SeqDom, PairConcrete.Data S' N → Prop)
    (hP : ∀ J' : Form1 N (SequenceAverages.N0 (D.truncate n).toSeqDom),
      P _ (pairData (D.truncate n).toSeqDom r (U.cast (D.truncate n).size_eq_N0) J' 1)) :
    P _ (D.stepData r n hn U J).pair := by
  have key : ∀ S' : SeqDom, (D.truncate n).toSeqDom = S' → ∀ (e' : S.size = SequenceAverages.N0 S')
      (J' : Form1 N (SequenceAverages.N0 S')), P S' (pairData S' r (U.cast e') J' 1) := by
    rintro _ rfl e' J'
    exact hP J'
  exact key _ (D.oldSeq_toSeqDom n).symm _ _

omit [NeZero N] in
@[simp]
theorem stepData_S (U : Config N S.size) (J : Form1 N S.size) :
    (D.stepData r n hn U J).S = RetainedUnit.oldSeq D.toSeqDom n :=
  rfl

omit [NeZero N] in
@[simp]
theorem stepData_U (U : Config N S.size) (J : Form1 N S.size) :
    (D.stepData r n hn U J).U = U.cast (D.size_eq_N0_oldSeq n) :=
  rfl

omit [NeZero N] in
@[simp]
theorem stepData_J (U : Config N S.size) (J : Form1 N S.size) :
    (D.stepData r n hn U J).J = Form1.cast (D.size_eq_N0_oldSeq n) J :=
  rfl

omit [NeZero N] in
@[simp]
theorem stepData_r (U : Config N S.size) (J : Form1 N S.size) : (D.stepData r n hn U J).r = r :=
  rfl

omit [NeZero N] in
@[simp]
theorem stepData_sets (U : Config N S.size) (J : Form1 N S.size) :
    (D.stepData r n hn U J).sets = D.stepCoordinateSets n hn :=
  rfl

end DomainSeq

/-! ### The background of a step -/

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R) [NeZero R]
  (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ)

/-- **The configuration `U_{n+1}` about which a step expands** (Core, `def:step-setting`(iii)):
the minimal configuration of the torus for the data `V` in the axial gauge
(`stepBackgroundField` with the support `W = 𝕋`). -/
def stepBackground (V : Data G S) : Config N S.size :=
  (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V).toConfig

/-- **The current `J(U_{n+1})` of the background** (Core, `def:unit-form`, `eq:current`), with the
fine spacing `a₀`. -/
def stepCurrent (V : Data G S) : Form1 N S.size :=
  current (S.spacing 0 : ℂ) hG (D.stepBackground hr hG 𝔱 a₀v a₁v V)

omit [NeZero N] [NeZero R] in
theorem stepBackground_eq (V : Data G S) :
    D.stepBackground hr hG 𝔱 a₀v a₁v V = (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V).toConfig :=
  rfl

omit [NeZero N] [NeZero R] in
theorem stepCurrent_eq (V : Data G S) :
    D.stepCurrent hr hG 𝔱 a₀v a₁v V =
      current (S.spacing 0 : ℂ) hG (D.stepBackground hr hG 𝔱 a₀v a₁v V) :=
  rfl

/-- **The data of the form of the unit lattice of a step at the background**
`(U_{n+1}, J(U_{n+1}))` (Core, `def:unit-form`). -/
def stepBackgroundData (n : ℕ) (hn : n + 1 ≤ S.k) (V : Data G S) :
    UnitFormData N S.L (S.cellNum (n + 1)) :=
  D.stepData r n hn (D.stepBackground hr hG 𝔱 a₀v a₁v V) (D.stepCurrent hr hG 𝔱 a₀v a₁v V)

omit [NeZero N] in
/-- The data of a step at the background are the data of the step at the pair
`(U_{n+1}, J(U_{n+1}))`. -/
theorem stepBackgroundData_eq (n : ℕ) (hn : n + 1 ≤ S.k) (V : Data G S) :
    D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V =
      D.stepData r n hn (D.stepBackground hr hG 𝔱 a₀v a₁v V) (D.stepCurrent hr hG 𝔱 a₀v a₁v V) :=
  rfl

omit [NeZero N] in
/-- **The average `V^{(n)}` of the data of a step at a gauge field `U` is `M^n(U)`**, the
average of the order `n` of `U` (`fieldAverage`) read on the unit lattice of `T^{(n+1)}`, at every
current. -/
theorem config_stepData_toConfig (n : ℕ) (hn : n + 1 ≤ S.k) (U : GField G S.size)
    (J : Form1 N S.size) :
    (D.stepData r n hn U.toConfig J).config =
      ((fieldAverage S hr n (by omega) U).cast
        (S.L_mul_cellNum_succ (by omega)).symm).toConfig := by
  rw [← GField.cast_cast (Scales.cellNum_eq_nn (by omega)),
    GField.toConfig_cast _ ((fieldAverage S hr n _ _).cast _),
    toConfig_fieldAverage_cast hr S (by omega), GField.toConfig_cast]
  rfl

omit [NeZero N] in
/-- **The average `V^{(n)}` of the data of a step at the background is `M^n(U_{n+1})`**
(`eq:evaluation-field`, `evaluationConfig`), at every current. -/
theorem config_stepData_stepBackground (n : ℕ) (hn : n + 1 ≤ S.k) (V : Data G S)
    (J : Form1 N S.size) :
    (D.stepData r n hn (D.stepBackground hr hG 𝔱 a₀v a₁v V) J).config =
      evaluationConfig hr D univ hG 𝔱 a₀v a₁v n hn V :=
  D.config_stepData_toConfig hr n hn _ J

end DomainSeq

end WilsonLoop

end CoreLean
