module

public import CoreLean.WilsonLoop.Core.StepUnitData

/-!
# The setting of a step and the points of a step

In the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), a step of the renormalisation group from
the scale `n` to the scale `n + 1` is taken in the setting of `def:step-setting`: a sequence of
domains with separation `R ≥ 27` and block size `M = L^e ≥ M_c`, data regular on the torus with a
constant `ε₁`, `4 B_3 ε₁ ≤ a^v_1`, and the background `U_{n+1}`, the minimiser of
`thm:minimiser`.  The statements about the steps (`prop:unit-linearising`(iv),
`thm:unit-lattice`, …) hold at the steps whose data are small enough.  This file states the
hypotheses of the setting, bundles the objects of a step into a structure, and defines the
filters on the points of a step of the steps with small data.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting`: the hypotheses of `def:step-setting` on the
  sequence and the data, with the minimal orbit of the torus (`MinimalOrbit`, for
  `thm:minimiser`).
* `CoreLean.WilsonLoop.StepPoint`: a point of a step, bundling the objects over which the
  statements about the steps are quantified (the scales, the sequence of domains, the transport
  rule, the order, the data and the numbers), with its setting `StepPoint.IsStepSetting`, its
  block size `StepPoint.blockSize`, its sequence in upstream's coordinates `StepPoint.seqDom`,
  the background `StepPoint.background`, its current `StepPoint.current` and the data of the form
  `StepPoint.backgroundData`.
* `CoreLean.WilsonLoop.StepPoint.smallSteps`, `CoreLean.WilsonLoop.StepPoint.smallRegularSteps`:
  the filters on the points of a step of the steps whose data are small enough (`L ≤ M_c`,
  `1 ≤ B_3`, `2 B_3 a^v_1 ≤ α`, resp. `0 ≤ B_3`, `ε₁ ≤ a^v_1`, `2 B_3 ε₁ ≤ α`, for the numbers
  `α > 0`).
* `CoreLean.WilsonLoop.StepPoint.blockSmallSteps`: the filter of the steps for a block size
  `M_c ≥ L` with data small on the scale of the blocks (`M ε₁ ≤ a₉`, for the numbers `a₉ > 0`), the
  form of `thm:unit-lattice`.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.mem_regularFields_stepBackgroundField`,
  `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isMinimal_stepBackgroundField`: the background
  `U_{n+1}` lies in `𝔘(B_3 ε₁)` and is minimal in `𝔘(a^v_0) ∩ 𝔙(V)` (`thm:minimiser`(i));
  `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.mem_regularFields_max_stepBackgroundField`: it
  lies in `𝔘(max(B_3, 0) ε₁)` for all numbers `a^v_0, a^v_1, B_3`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isAxialGauge_stepBackgroundField`: the background
  is in the axial gauge of its transport rule (`def:axial-gauge`).
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.hasSmallPlaquettes_stepBackgroundField`: the
  plaquettes of the background `U_{n+1}` in `Ω_i` are at most `B_3 ε₁ (a₀/a_i)²`
  (`thm:minimiser`(i)).
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.nonneg`,
  `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.max_mul_nonneg`: `ε₁ ≥ 0` and
  `max(B₃, 0) ε₁ ≥ 0`, from the regularity of the data (`IsRegularData.nonneg`).
* `CoreLean.WilsonLoop.DomainSeq.continuous_dataPlaqField_torus`: on the layers `j ≤ p` of the
  torus sequence of the order `p` the data on the plaquettes are continuous in the data.
* `CoreLean.WilsonLoop.StepPoint.hasBasis_smallSteps`,
  `CoreLean.WilsonLoop.StepPoint.hasBasis_smallRegularSteps`,
  `CoreLean.WilsonLoop.StepPoint.hasBasis_blockSmallSteps`: the bases of the three filters.
* `CoreLean.WilsonLoop.StepPoint.eventually_smallSteps_iff`,
  `CoreLean.WilsonLoop.StepPoint.eventually_smallRegularSteps_iff`,
  `CoreLean.WilsonLoop.StepPoint.eventually_blockSmallSteps_iff`: what `∀ᶠ p in F, P p` says,
  with the numbers.
* `CoreLean.WilsonLoop.StepPoint.blockSize_mul_le_of_le_div`: `M max(B₃, 0) ε₁ ≤ a` where
  `M ε₁ ≤ a / max(B₃, 1)`: the constant of the background on the scale of the blocks;
  `CoreLean.WilsonLoop.StepPoint.max_mul_le_of_blockSize_mul_le`: `max(B₃, 0) ε₁ ≤ a` where
  `M max(B₃, 0) ε₁ ≤ a`.
* `CoreLean.WilsonLoop.StepPoint.eventually_blockSmallSteps_of_forall`: a statement with explicit
  numbers `M_c`, `a₉` (on `M max(B₃, 0) ε₁`), uniform in `B₃`, gives the statement at the steps
  with data small on the scale of the blocks for every `B₃`.
* `CoreLean.WilsonLoop.StepPoint.smallSteps_le_smallRegularSteps`: a property which holds at the
  steps with small regular data holds at the steps with small data.
* `CoreLean.WilsonLoop.StepPoint.exists_eventually_blockSmallSteps_of_smallSteps`: a property
  which holds at the steps with small data holds at the steps with data small on the scale of the
  blocks, under `1 ≤ B₃` and `2 B₃ a^v_1 ≤ α` for some `α > 0`.

## Implementation notes

* **The background** is the minimiser of the torus in the axial gauge (`stepBackground`), as in
  `def:step-setting`(iii); the statements hold for every transport rule `𝔱` of the axial gauge, of
  which the Core uses the mean transports.
* **The statements at the steps with small data** are `∀ᶠ p in F, P p` for one of the three
  filters `F`: the numbers `α`, resp. `a₉` and `M_c`, are hidden in the filter, and the
  combination of several statements, which takes the smaller of the numbers `α` (or `a₉`) and the
  larger of the bounds `M_c`, is `Filter.Eventually.and`.  A filter may be `⊥` (when there is no
  step with the scale factor `L`): the statements then hold trivially, as they would for the
  quantifier `∃ α > 0, ∀ p, …`, which is what `∀ᶠ` says (`eventually_smallSteps_iff`, …).
  The statements write the binder with its type, `∀ᶠ p : StepPoint G in F, …`: the body of
  `Filter.Eventually` is elaborated before the filter, and a body with binder predicates
  (`∀ T ⊆ …`, `∀ b ∉ …`) does not elaborate without the type of `p`.
* **The block size `M_c`** of `def:minimal-sequence` (`eq:layer-condition`), with the condition
  `M_* ≥ L² M_c` of `def:block-size` under which the step is taken, is not formalised: it is a
  parameter of the setting, quantified with the numbers of the statements.
* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`,
  directly or through the setting of a step (`IsStepSetting`), which `exists_isMinimalOrbit`
  provides for a connected group.

## References

* Core, `def:step-setting`, `def:minimal-sequence`, `def:block-size`, `thm:minimiser`,
  `prop:unit-linearising`(iv), `thm:unit-lattice`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open _root_.CoreLean.GaugeGroup Scales

/-- `2L ≤ R M` for a separation `R ≥ 2` and a block size `M = L^e ≥ L`: the condition `2L ≤ RM`
under which the averages of the Core are defined (`lem:average-domain`, `hRM`), as it follows
from `R ≥ 27` and `M ≥ M_c ≥ L` in the setting of a step. -/
theorem Scales.two_mul_L_le_mul_pow (S : Scales) {R e : ℕ} (hR : 2 ≤ R) (hLe : S.L ≤ S.L ^ e) :
    2 * S.L ≤ R * S.L ^ e :=
  Nat.mul_le_mul hR hLe

/-! ### The setting of `thm:unit-lattice` -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R) [NeZero R]
  (hG : G.LieInput) (a₀v a₁v B₃ : ℝ) (Mc n : ℕ) (V : Data G S) (ε₁ : ℝ)

/-- **The setting of a step** (Core, `def:step-setting`) of the order `n` for the sequence `D` and
the data `V`, regular on the torus with the constant `ε₁`: the separation `R ≥ 27`, the block size
`M = L^e ≥ M_c`, the domains `Ω_j = ∅` for `j > n + 1`, and `4 B_3 ε₁ ≤ a^v_1`, with the minimal
orbit of the torus of `thm:minimiser` with the numbers `a^v_0, a^v_1, B_3` (`MinimalOrbit`, a
named hypothesis standing for that theorem). -/
structure IsStepSetting : Prop where
  /-- The separation `R` of the sequence is at least `27` (`def:step-setting`). -/
  twentySeven_le_R : 27 ≤ R
  /-- The block size `M = L^e` is at least `M_c` (`def:minimal-sequence`, `eq:layer-condition`). -/
  blockSize_le : Mc ≤ S.L ^ e
  /-- The step is of the order `n`: `Ω_j = ∅` for `j > n + 1` (`def:step-setting`), stated at
  `j = n + 2`, the others following by monotonicity. -/
  Ω_eq_empty : D.Ω (n + 2) = ∅
  /-- The minimal orbit of the torus of `thm:minimiser`, with the numbers `a^v_0, a^v_1, B_3`. -/
  minimalOrbit : MinimalOrbit hr D univ hG a₀v a₁v B₃
  /-- `4 B_3 ε₁ ≤ a^v_1` (`def:step-setting`(iii)). -/
  four_mul_le : 4 * B₃ * ε₁ ≤ a₁v
  /-- The data are regular on the torus with the constant `ε₁` (`def:regular-data`,
  `def:step-setting`(iii)). -/
  isRegularData : IsRegularData hr D univ V ε₁

variable {hr D hG a₀v a₁v B₃ Mc n V ε₁}

/-- In the setting of a step the constant `ε₁` of the regularity of the data is nonnegative
(`IsRegularData.nonneg`). -/
theorem IsStepSetting.nonneg (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) : 0 ≤ ε₁ :=
  hset.isRegularData.nonneg

/-- In the setting of a step the constant `max(B₃, 0) ε₁` of the background
(`IsStepSetting.mem_regularFields_max_stepBackgroundField`) is nonnegative. -/
theorem IsStepSetting.max_mul_nonneg (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) :
    0 ≤ max B₃ 0 * ε₁ :=
  mul_nonneg (le_max_right _ _) hset.nonneg

omit [NeZero R] in
/-- **On the layers `j ≤ p` of the torus sequence of the order `p` the data on the plaquettes are
continuous in the data**: `Ω_j = 𝕋` there (`continuous_dataPlaqField_of_Ω_eq_univ`), so that the
regularity of the data on the torus setting of a step is an open condition
(`IsRegularData.eventually_nhds`). -/
theorem continuous_dataPlaqField_torus {p : ℕ} (hp : p ≤ S.k) {j : ℕ} (hj : j ≤ S.k)
    (hjp : j ≤ p) :
    Continuous fun V : Data G S ↦ dataPlaqField hr (torus S e he R p hp) V j hj :=
  continuous_dataPlaqField_of_Ω_eq_univ hr _ hj (torus_Ω_of_le hjp)

/-- The setting of a step for a bound `M_c` is one for every smaller bound `M_c' ≤ M_c`. -/
theorem IsStepSetting.mono_blockSize (h : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) {Mc' : ℕ}
    (hMc : Mc' ≤ Mc) : D.IsStepSetting hr hG a₀v a₁v B₃ Mc' n V ε₁ :=
  { h with blockSize_le := hMc.trans h.blockSize_le }

/-- In the setting of a step with `1 ≤ B_3`, `ε₁ ≤ a^v_1` (from `4 B_3 ε₁ ≤ a^v_1`). -/
theorem IsStepSetting.le_a₁v_of_one_le (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁)
    (hB₃ : 1 ≤ B₃) : ε₁ ≤ a₁v := by
  nlinarith [hset.four_mul_le, hset.nonneg]

/-- In the setting of a step with `L ≤ M_c`, `2L ≤ RM` (`R ≥ 27` and `M = L^e ≥ M_c`). -/
theorem IsStepSetting.two_mul_L_le (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁)
    (hLMc : S.L ≤ Mc) : 2 * S.L ≤ R * S.L ^ e :=
  S.two_mul_L_le_mul_pow (by linarith [hset.twentySeven_le_R]) (hLMc.trans hset.blockSize_le)

/-- **The background of a step lies in `𝔘(B₃ ε₁)`** (Core, `thm:minimiser`(i)): in the setting of a
step with `L ≤ M_c` and `ε₁ ≤ a^v_1`, for every transport rule, the background `U_{n+1}`, as a field
on the torus, lies in `𝔘(B₃ ε₁)` (`axialMinimiser_mem_regularFields`). -/
theorem IsStepSetting.mem_regularFields_stepBackgroundField
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (𝔱 : TransportRule G S) :
    SupportField.restrict univ (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V) ∈
      regularFields D univ hG (B₃ * ε₁) := by
  rw [stepBackgroundField, SupportField.restrict_extend]
  exact axialMinimiser_mem_regularFields (hset.two_mul_L_le hLMc)
    D.containsLayerBlocks_univ D.containsΩOneBonds_univ hset.minimalOrbit hset.nonneg hε₁
    hset.isRegularData

/-- **The background of a step lies in `𝔘(max(B₃, 0) ε₁)`, for all numbers** (Core,
`thm:minimiser`(i)): in the setting of a step with `L ≤ M_c`, for every
transport rule, the background `U_{n+1}` lies in `𝔘(max(B₃, 0) ε₁)`, with no condition on the
numbers `a^v_0, a^v_1, B_3` of `thm:minimiser`.  For data regular with the constant `a^v_1` the
minimiser lies in `𝔘(B₃ min(ε₁, a^v_1))` (`axialMinimiser_mem_regularFields`, with
`a^v_1 ≥ 0` by `IsRegularData.nonneg`); for the other data it is the junk value `1`
(`one_mem_regularFields`).  For `ε₁ ≤ a^v_1` and `B₃ ≥ 0` this is
`IsStepSetting.mem_regularFields_stepBackgroundField`. -/
theorem IsStepSetting.mem_regularFields_max_stepBackgroundField [NeZero N]
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc)
    (𝔱 : TransportRule G S) :
    SupportField.restrict univ (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V) ∈
      regularFields D univ hG (max B₃ 0 * ε₁) := by
  rw [stepBackgroundField, SupportField.restrict_extend]
  by_cases hV : IsRegularData hr D univ V a₁v
  · have hε : IsRegularData hr D univ V (min ε₁ a₁v) := by
      rcases min_choice ε₁ a₁v with h | h <;> rw [h]
      exacts [hset.isRegularData, hV]
    refine regularFields_mono ?_ (axialMinimiser_mem_regularFields
      (hset.two_mul_L_le hLMc) D.containsLayerBlocks_univ D.containsΩOneBonds_univ
      hset.minimalOrbit hε.nonneg (min_le_right _ _) hε)
    calc B₃ * min ε₁ a₁v ≤ max B₃ 0 * min ε₁ a₁v :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hε.nonneg
      _ ≤ max B₃ 0 * ε₁ := mul_le_mul_of_nonneg_left (min_le_left _ _) (le_max_right _ _)
  · rw [axialMinimiser_of_not_isRegularData hV]
    exact one_mem_regularFields (mul_nonneg (le_max_right _ _) hset.nonneg)

/-- **The background of a step is minimal** (Core, `def:step-setting`(iii), `thm:minimiser`(i)):
in the setting of a step with `L ≤ M_c` and `ε₁ ≤ a^v_1`, for every transport
rule, the background `U_{n+1}`, as a field on the torus, is minimal in `𝔘(a^v_0) ∩ 𝔙(V)`
(`isMinimal_axialMinimiser`). -/
theorem IsStepSetting.isMinimal_stepBackgroundField
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (𝔱 : TransportRule G S) :
    IsMinimal hr D univ hG a₀v V
      (SupportField.restrict univ (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V)) := by
  rw [stepBackgroundField, SupportField.restrict_extend]
  exact isMinimal_axialMinimiser (hset.two_mul_L_le hLMc)
    D.containsLayerBlocks_univ D.containsΩOneBonds_univ hset.minimalOrbit
    (hset.nonneg.trans hε₁) (hset.isRegularData.mono hε₁)

/-- **The background of a step is in the axial gauge of its rule** (Core,
`def:step-setting`(iii), `def:axial-gauge`): in the setting of a step with
`L ≤ M_c` and `ε₁ ≤ a^v_1`, for every transport rule `𝔱`, the background `U_{n+1}` is in the
axial gauge of `𝔱` on the whole torus (`isAxialGaugeOn_axialMinimiser`). -/
theorem IsStepSetting.isAxialGauge_stepBackgroundField
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (𝔱 : TransportRule G S) :
    D.IsAxialGauge 𝔱 hr (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V) :=
  isAxialGaugeOn_axialMinimiser (hset.two_mul_L_le hLMc)
    D.containsLayerBlocks_univ D.containsΩOneBonds_univ hset.minimalOrbit
    (hset.nonneg.trans hε₁) (hset.isRegularData.mono hε₁)

/-- **The plaquettes of the background of a step** (Core, `thm:minimiser`(i):
`U_{n+1} ∈ 𝔘(B_3 ε₁)`, with `def:regular-fields`(i)): in the setting of a step
with `L ≤ M_c`, `0 ≤ B_3` and `ε₁ ≤ a^v_1`, for every transport rule, the plaquettes of the
background `U_{n+1}` with corners in `Ω_i`, `i ≤ k`, are at most `B_3 ε₁ (a₀/a_i)²`
(`IsStepSetting.mem_regularFields_stepBackgroundField`). -/
theorem IsStepSetting.hasSmallPlaquettes_stepBackgroundField
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (𝔱 : TransportRule G S) {i : ℕ} (hi : i ≤ S.k) :
    D.HasSmallPlaquettes i (stepBackgroundField hr D Finset.univ hG 𝔱 a₀v a₁v V) (B₃ * ε₁) :=
  .of_restrict_mem_regularFields_univ hG (mul_nonneg hB₃ hset.nonneg)
    (hset.mem_regularFields_stepBackgroundField hLMc hε₁ 𝔱) hi

end DomainSeq

/-! ### The points of a step -/

/-- **A point of a step** (Core, `def:step-setting`): the objects over which the statements about
the steps of the Core are quantified.  It bundles the scales `S` (with the scale factor `L`), the
block size `M = L^e` with `e ≤ m_𝕋`, the separation `R ≠ 0`, the sequence of domains `D`, the
transport rule `𝔱` of the axial gauge, the order `n` of the step with `n + 1 ≤ k`, the data `V`,
the numbers `a^v_0, a^v_1, B_3` of `thm:minimiser` and the constant `ε₁` of the regularity of the
data.  It records no hypothesis: the hypotheses of the setting of a step are
`DomainSeq.IsStepSetting` (`StepPoint.IsStepSetting`), and the filters `StepPoint.smallSteps`,
`StepPoint.smallRegularSteps` and `StepPoint.blockSmallSteps` are generated by the sets of the
points at which they hold.

Implementation note: statements about the steps are properties `P : StepPoint G → Prop`, written
with the projections and the abbreviations of the namespace (`p.backgroundData hr hG`, …).  A
consumer is best kept abstract in `p`, through `Filter.Eventually.mono` and
`Filter.Eventually.and`.  At an explicit point `⟨S, e, he, R, D, 𝔱, n, hn, V, a₀v, a₁v, B₃, ε₁⟩`
the projections reduce by `dsimp only`; under the bilinear form `unitForm`, compare the two forms
with `convert … using k` or after `simp only [StepPoint.backgroundData]`, not with `exact`: the
unifier unfolds the coercion of `unitForm` to a function before the abbreviation, which is very
slow. -/
structure StepPoint (G : GaugeGroup N) where
  /-- The scales of the lattice; `S.L` is the scale factor `L`. -/
  S : Scales
  /-- The exponent of the block size `M = L^e`. -/
  e : ℕ
  /-- The block size is at most the size of the torus: `e ≤ m_𝕋`. -/
  e_le_mT : e ≤ S.mT
  /-- The separation `R` of the sequence of domains. -/
  R : ℕ
  /-- The sequence of domains `Ω_j` (`def:sequence`). -/
  D : DomainSeq S e e_le_mT R
  [neZero : NeZero R]
  /-- The transport rule of the axial gauge (`def:transports`). -/
  𝔱 : TransportRule G S
  /-- The order `n` of the step. -/
  n : ℕ
  /-- The step is one of the sequence: `n + 1 ≤ k`. -/
  succ_le_k : n + 1 ≤ S.k
  /-- The data `V` of the step (`def:regular-data`). -/
  V : Data G S
  /-- The number `a^v_0` of `thm:minimiser`. -/
  a₀v : ℝ
  /-- The number `a^v_1` of `thm:minimiser`. -/
  a₁v : ℝ
  /-- The number `B_3` of `thm:minimiser`. -/
  B₃ : ℝ
  /-- The constant `ε₁` of the regularity of the data (`def:regular-data`). -/
  ε₁ : ℝ

attribute [instance] StepPoint.neZero

namespace StepPoint

variable {G : GaugeGroup N} (p : StepPoint G)

/-- The block size `M = L^e` of the sequence of the point `p` (Core, `def:sequence`). -/
abbrev blockSize : ℕ := p.S.L ^ p.e

/-- **The background on the scale of the blocks**: the background of a step lies in `𝔘(α)` with
`α = max(B₃, 0) ε₁` (`DomainSeq.IsStepSetting.mem_regularFields_max_stepBackgroundField`), and
`M α ≤ a` as soon as `M ε₁ ≤ a / max(B₃, 1)`, `0 ≤ ε₁`: the bound of the steps with data small on
the scale of the blocks (`blockSmallSteps`) for every `B₃`. -/
theorem blockSize_mul_le_of_le_div (hε : 0 ≤ p.ε₁) {a : ℝ}
    (h : (p.blockSize : ℝ) * p.ε₁ ≤ a / max p.B₃ 1) :
    (p.blockSize : ℝ) * (max p.B₃ 0 * p.ε₁) ≤ a := by
  have hb : (0 : ℝ) < max p.B₃ 1 := lt_max_of_lt_right one_pos
  calc (p.blockSize : ℝ) * (max p.B₃ 0 * p.ε₁) ≤ max p.B₃ 1 * ((p.blockSize : ℝ) * p.ε₁) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_right (max_le_max le_rfl zero_le_one)
          (mul_nonneg (by positivity) hε)
    _ ≤ max p.B₃ 1 * (a / max p.B₃ 1) := mul_le_mul_of_nonneg_left h hb.le
    _ = a := mul_div_cancel₀ _ hb.ne'

/-- **The constant of the background is at most its multiple by the block size**: `α ≤ a` where
`M α ≤ a`, `α = max(B₃, 0) ε₁`, `0 ≤ ε₁`, since `M = L^e ≥ 1`. -/
theorem max_mul_le_of_blockSize_mul_le (hε : 0 ≤ p.ε₁) {a : ℝ}
    (h : (p.blockSize : ℝ) * (max p.B₃ 0 * p.ε₁) ≤ a) : max p.B₃ 0 * p.ε₁ ≤ a :=
  (le_mul_of_one_le_left (mul_nonneg (le_max_right _ _) hε)
    (by exact_mod_cast Nat.one_le_pow _ _ p.S.L_pos)).trans h

/-- The sequence of domains of the point `p` in upstream's coordinates (`DomainSeq.toSeqDom`). -/
abbrev seqDom : Lattices.SeqDom := p.D.toSeqDom

/-- The order of the step is less than the depth `k` of the sequence. -/
theorem n_lt_k : p.n < p.S.k := p.succ_le_k

/-- The order of the step is at most the depth `k` of the sequence. -/
theorem n_le_k : p.n ≤ p.S.k := p.n_lt_k.le

/-- The order `e + n + 1` of the grid of the cubes of `π_{n+1}` is that of a grid of the
torus. -/
theorem e_add_succ_le : p.e + (p.n + 1) ≤ p.S.mT + p.S.k := Nat.add_le_add p.e_le_mT p.succ_le_k

variable [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)

/-- The setting of a step at the point `p` for the bound `M_c` of the block size
(`DomainSeq.IsStepSetting`, Core `def:step-setting`). -/
abbrev IsStepSetting (Mc : ℕ) : Prop :=
  p.D.IsStepSetting hr hG p.a₀v p.a₁v p.B₃ Mc p.n p.V p.ε₁

/-- The background `U_{n+1}` of the step at the point `p` (`DomainSeq.stepBackground`,
Core `def:step-setting`(iii)). -/
abbrev background : Config N p.S.size :=
  p.D.stepBackground hr hG p.𝔱 p.a₀v p.a₁v p.V

/-- The current `J(U_{n+1})` of the background of the step at the point `p`
(`DomainSeq.stepCurrent`, Core `def:unit-form`, `eq:current`). -/
abbrev current : Form1 N p.S.size :=
  p.D.stepCurrent hr hG p.𝔱 p.a₀v p.a₁v p.V

/-- The data of the form of the unit lattice of the step at the point `p` at the background
`(U_{n+1}, J(U_{n+1}))` (`DomainSeq.stepBackgroundData`, Core `def:unit-form`). -/
abbrev backgroundData : UnitFormData N p.S.L (p.S.cellNum (p.n + 1)) :=
  p.D.stepBackgroundData hr hG p.𝔱 p.a₀v p.a₁v p.n p.succ_le_k p.V

/-- The data of the form at the point `p` are the data of the step at the pair
`(U_{n+1}, J(U_{n+1}))`, the background field read as a configuration. -/
theorem backgroundData_eq : p.backgroundData hr hG =
    p.D.stepData r p.n p.succ_le_k (stepBackgroundField hr p.D univ hG p.𝔱 p.a₀v p.a₁v p.V).toConfig
      (CoreLean.current (p.S.spacing 0 : ℂ) hG
        (stepBackgroundField hr p.D univ hG p.𝔱 p.a₀v p.a₁v p.V).toConfig) :=
  rfl

end StepPoint

/-! ### The filters of the steps with small data -/

namespace StepPoint

open Filter

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (L : ℕ)

/-- **The steps with small data** (Core, `def:step-setting`, in the form of
`prop:unit-linearising`(iv) and the statements after it): the filter on the points of a step
(`StepPoint`) generated by the sets of the points `p` with the scale factor `L` which are in the
setting of a step for some `M_c` (`DomainSeq.IsStepSetting`) with `L ≤ M_c`, `1 ≤ B₃` and
`2 B₃ a^v_1 ≤ α`, for the numbers `α > 0` (`hasBasis_smallSteps`).

A property `P` holds at the steps with small data, `∀ᶠ p in smallSteps hr hG L, P p`, if it holds
at all those points for some `α > 0` (`eventually_smallSteps_iff`); the number `α` depends on what
`L`, `G`, `r` and `P` depend on only.  The Core's `M_c` satisfies `M_c ≥ L` and its `B₃` satisfies
`B₃ ≥ 1`; it reduces `a^v_1` so that `2 B₃ a^v_1 ≤ α`. -/
def smallSteps : Filter (StepPoint G) :=
  ⨅ (α : ℝ) (_ : 0 < α), 𝓟 {p | p.S.L = L ∧ ∃ Mc : ℕ, p.IsStepSetting hr hG Mc ∧ p.S.L ≤ Mc ∧
    1 ≤ p.B₃ ∧ 2 * p.B₃ * p.a₁v ≤ α}

/-- **The steps with small regular data**: the form of `smallSteps` with the conditions
`0 ≤ B₃`, `ε₁ ≤ a^v_1` and `2 B₃ ε₁ ≤ α` on the constant `ε₁` of the regularity of the data in
place of `1 ≤ B₃` and `2 B₃ a^v_1 ≤ α` (`hasBasis_smallRegularSteps`,
`eventually_smallRegularSteps_iff`).  It is coarser than `smallSteps`
(`smallSteps_le_smallRegularSteps`): a property which holds at the steps with small regular data
holds at the steps with small data. -/
def smallRegularSteps : Filter (StepPoint G) :=
  ⨅ (α : ℝ) (_ : 0 < α), 𝓟 {p | p.S.L = L ∧ ∃ Mc : ℕ, p.IsStepSetting hr hG Mc ∧ p.S.L ≤ Mc ∧
    0 ≤ p.B₃ ∧ p.ε₁ ≤ p.a₁v ∧ 2 * p.B₃ * p.ε₁ ≤ α}

/-- **The steps with data small on the scale of the blocks** (Core, `def:step-setting`, in the
form of `thm:unit-lattice`): the filter on the points of a step (`StepPoint`) generated by the
sets of the points `p` with the scale factor `L` which are in the setting of a step for `M_c`
(`StepPoint.IsStepSetting`), with data regular with a constant `ε₁` such that `M ε₁ ≤ a₉`,
`M = L^e` the block size (`StepPoint.blockSize`), for the pairs `(a₉, M_c)` with `a₉ > 0` and
`M_c ≥ L` (`hasBasis_blockSmallSteps`).  The sets are directed: a smaller `a₉` and a larger `M_c`
give a smaller set (`DomainSeq.IsStepSetting.mono_blockSize`).

A property `P` holds there, `∀ᶠ p in blockSmallSteps hr hG L, P p`, if it holds at all those
points for some `a₉ > 0` and `M_c ≥ L` (`eventually_blockSmallSteps_iff`); the numbers depend on
what `L`, `G`, `r` and `P` depend on only.  A statement for given numbers `a^v_0, a^v_1, B₃` of
`thm:minimiser` takes `P` with the premises `p.a₀v = a₀v`, `p.a₁v = a₁v`, `p.B₃ = B₃`. -/
def blockSmallSteps : Filter (StepPoint G) :=
  ⨅ (i : ℝ × ℕ) (_ : 0 < i.1 ∧ L ≤ i.2),
    𝓟 {p | p.S.L = L ∧ p.IsStepSetting hr hG i.2 ∧ (p.blockSize : ℝ) * p.ε₁ ≤ i.1}

/-- The basis of `smallSteps`: the sets of the points in the setting of a step with `L ≤ M_c`,
`1 ≤ B₃` and `2 B₃ a^v_1 ≤ α`, for `α > 0`; they decrease with `α`. -/
theorem hasBasis_smallSteps :
    (smallSteps hr hG L).HasBasis (fun α : ℝ ↦ 0 < α) fun α ↦
      {p | p.S.L = L ∧ ∃ Mc : ℕ, p.IsStepSetting hr hG Mc ∧ p.S.L ≤ Mc ∧ 1 ≤ p.B₃ ∧
        2 * p.B₃ * p.a₁v ≤ α} := by
  refine hasBasis_biInf_principal' (fun α hα β hβ ↦ ⟨min α β, lt_min hα hβ, ?_, ?_⟩) ⟨1, one_pos⟩
  <;> rintro p ⟨hS, Mc, hset, hLMc, hB₃, h⟩
  exacts [⟨hS, Mc, hset, hLMc, hB₃, h.trans (min_le_left _ _)⟩,
    ⟨hS, Mc, hset, hLMc, hB₃, h.trans (min_le_right _ _)⟩]

/-- The basis of `smallRegularSteps`: the sets of the points in the setting of a step with
`L ≤ M_c`, `0 ≤ B₃`, `ε₁ ≤ a^v_1` and `2 B₃ ε₁ ≤ α`, for `α > 0`; they decrease with `α`. -/
theorem hasBasis_smallRegularSteps :
    (smallRegularSteps hr hG L).HasBasis (fun α : ℝ ↦ 0 < α) fun α ↦
      {p | p.S.L = L ∧ ∃ Mc : ℕ, p.IsStepSetting hr hG Mc ∧ p.S.L ≤ Mc ∧ 0 ≤ p.B₃ ∧
        p.ε₁ ≤ p.a₁v ∧ 2 * p.B₃ * p.ε₁ ≤ α} := by
  refine hasBasis_biInf_principal' (fun α hα β hβ ↦ ⟨min α β, lt_min hα hβ, ?_, ?_⟩) ⟨1, one_pos⟩
  <;> rintro p ⟨hS, Mc, hset, hLMc, hB₃, hε₁, h⟩
  exacts [⟨hS, Mc, hset, hLMc, hB₃, hε₁, h.trans (min_le_left _ _)⟩,
    ⟨hS, Mc, hset, hLMc, hB₃, hε₁, h.trans (min_le_right _ _)⟩]

/-- The basis of `blockSmallSteps`: the sets of the points in the setting of a step for `M_c`
with `M ε₁ ≤ a₉`, for the pairs `(a₉, M_c)` with `a₉ > 0` and `M_c ≥ L`; they are directed by
`(min, max)` (`DomainSeq.IsStepSetting.mono_blockSize`). -/
theorem hasBasis_blockSmallSteps :
    (blockSmallSteps hr hG L).HasBasis (fun i : ℝ × ℕ ↦ 0 < i.1 ∧ L ≤ i.2) fun i ↦
      {p | p.S.L = L ∧ p.IsStepSetting hr hG i.2 ∧ (p.blockSize : ℝ) * p.ε₁ ≤ i.1} := by
  refine hasBasis_biInf_principal' (fun i hi j hj ↦ ⟨(min i.1 j.1, max i.2 j.2),
    ⟨lt_min hi.1 hj.1, hi.2.trans (le_max_left _ _)⟩, ?_, ?_⟩) ⟨(1, L), one_pos, le_rfl⟩
  <;> rintro p ⟨hS, hset, h⟩
  exacts [⟨hS, hset.mono_blockSize (le_max_left _ _), h.trans (min_le_left _ _)⟩,
    ⟨hS, hset.mono_blockSize (le_max_right _ _), h.trans (min_le_right _ _)⟩]

variable {hr hG L} {P : StepPoint G → Prop}

/-- A property holds at the steps with small data iff for some `α > 0` it holds at every point of
a step with the scale factor `L` in the setting of a step for some `M_c` with `L ≤ M_c`,
`1 ≤ B₃` and `2 B₃ a^v_1 ≤ α`. -/
theorem eventually_smallSteps_iff :
    (∀ᶠ p in smallSteps hr hG L, P p) ↔ ∃ α > (0 : ℝ), ∀ p : StepPoint G, p.S.L = L →
      ∀ Mc : ℕ, p.IsStepSetting hr hG Mc → p.S.L ≤ Mc → 1 ≤ p.B₃ → 2 * p.B₃ * p.a₁v ≤ α → P p :=
  (hasBasis_smallSteps hr hG L).eventually_iff.trans <| exists_congr fun _ ↦ and_congr_right
    fun _ ↦ ⟨fun h _ hS Mc hset hLMc hB₃ hα ↦ h ⟨hS, Mc, hset, hLMc, hB₃, hα⟩,
      fun h _ ⟨hS, Mc, hset, hLMc, hB₃, hα⟩ ↦ h _ hS Mc hset hLMc hB₃ hα⟩

/-- A property holds at the steps with small regular data iff for some `α > 0` it holds at every
point of a step with the scale factor `L` in the setting of a step for some `M_c` with
`L ≤ M_c`, `0 ≤ B₃`, `ε₁ ≤ a^v_1` and `2 B₃ ε₁ ≤ α`. -/
theorem eventually_smallRegularSteps_iff :
    (∀ᶠ p in smallRegularSteps hr hG L, P p) ↔ ∃ α > (0 : ℝ), ∀ p : StepPoint G, p.S.L = L →
      ∀ Mc : ℕ, p.IsStepSetting hr hG Mc → p.S.L ≤ Mc → 0 ≤ p.B₃ → p.ε₁ ≤ p.a₁v →
        2 * p.B₃ * p.ε₁ ≤ α → P p :=
  (hasBasis_smallRegularSteps hr hG L).eventually_iff.trans <| exists_congr fun _ ↦
    and_congr_right fun _ ↦ ⟨fun h _ hS Mc hset hLMc hB₃ hε₁ hα ↦
      h ⟨hS, Mc, hset, hLMc, hB₃, hε₁, hα⟩,
      fun h _ ⟨hS, Mc, hset, hLMc, hB₃, hε₁, hα⟩ ↦ h _ hS Mc hset hLMc hB₃ hε₁ hα⟩

/-- A property holds at the steps with data small on the scale of the blocks iff for some
`a₉ > 0` and `M_c ≥ L` it holds at every point of a step with the scale factor `L` in the setting
of a step for `M_c` with `M ε₁ ≤ a₉`. -/
theorem eventually_blockSmallSteps_iff :
    (∀ᶠ p in blockSmallSteps hr hG L, P p) ↔ ∃ a₉ > (0 : ℝ), ∃ Mc ≥ L, ∀ p : StepPoint G,
      p.S.L = L → p.IsStepSetting hr hG Mc → (p.blockSize : ℝ) * p.ε₁ ≤ a₉ → P p :=
  (hasBasis_blockSmallSteps hr hG L).eventually_iff.trans
    ⟨fun ⟨i, ⟨ha₉, hMc⟩, h⟩ ↦ ⟨i.1, ha₉, i.2, hMc, fun _ hS hset hε ↦ h ⟨hS, hset, hε⟩⟩,
      fun ⟨a₉, ha₉, Mc, hMc, h⟩ ↦ ⟨(a₉, Mc), ⟨ha₉, hMc⟩, fun p ⟨hS, hset, hε⟩ ↦ h p hS hset hε⟩⟩

/-- **A property of the steps whose background is small on the scale of the blocks holds at the
steps with data small on the scale of the blocks, for each `B₃`**: if it holds at every point of a
step with the scale factor `L` in the setting of a step for `M_c ≥ L` with
`M max(B₃, 0) ε₁ ≤ a₉` (the background lies in `𝔘(max(B₃, 0) ε₁)`,
`IsStepSetting.mem_regularFields_max_stepBackgroundField`), then for every `B₃` it holds eventually
at the points with that `B₃` (with the number `a₉ / max(B₃, 1)`, `blockSize_mul_le_of_le_div`).
The explicit statements, whose numbers do not depend on `B₃` (nor on `a^v_0`, `a^v_1`), are the
stronger ones; this is the form of the statements about the steps. -/
theorem eventually_blockSmallSteps_of_forall {Mc : ℕ} (hMc : L ≤ Mc) {a₉ : ℝ} (ha₉ : 0 < a₉)
    (h : ∀ p : StepPoint G, p.S.L = L → p.IsStepSetting hr hG Mc →
      (p.blockSize : ℝ) * (max p.B₃ 0 * p.ε₁) ≤ a₉ → P p) (B₃ : ℝ) :
    ∀ᶠ p in blockSmallSteps hr hG L, p.B₃ = B₃ → P p :=
  eventually_blockSmallSteps_iff.2 ⟨a₉ / max B₃ 1, by positivity, Mc, hMc,
    fun p hS hset hε h₃ ↦ h p hS hset (p.blockSize_mul_le_of_le_div hset.nonneg (h₃ ▸ hε))⟩

/-- **The steps with small data are steps with small regular data**: a property which holds at
the steps with small regular data holds at the steps with small data, with the same number `α`.
In the setting of a step with `1 ≤ B₃`, `ε₁ ≤ a^v_1` follows from `4 B₃ ε₁ ≤ a^v_1`
(`IsStepSetting.le_a₁v_of_one_le`), and then `2 B₃ ε₁ ≤ 2 B₃ a^v_1`. -/
theorem smallSteps_le_smallRegularSteps : smallSteps hr hG L ≤ smallRegularSteps hr hG L :=
  (hasBasis_smallSteps hr hG L).le_basis_iff (hasBasis_smallRegularSteps hr hG L) |>.2
    fun α hα ↦ ⟨α, hα, fun _ ⟨hS, Mc, hset, hLMc, hB₃, h⟩ ↦
      have hε₁ := hset.le_a₁v_of_one_le hB₃
      ⟨hS, Mc, hset, hLMc, by linarith, hε₁, by nlinarith [hset.nonneg]⟩⟩

/-- **At the steps with small regular data the background lies in `𝔘(B₃ ε₁)`, `B₃ ε₁ ≤ c₂`**
(Core, `thm:minimiser`(i), `def:step-setting`): eventually at the steps with
small regular data (and so at the steps with small data, `smallSteps_le_smallRegularSteps`), the
background `U_{n+1}`, as a field on the torus, lies in `𝔘(B₃ ε₁)`
(`IsStepSetting.mem_regularFields_stepBackgroundField`) with `0 ≤ B₃ ε₁ ≤ c₂`
(`regAvgSmallConst`), and `2L ≤ RM` (`IsStepSetting.two_mul_L_le`): the hypotheses of the
statements about the fields of `𝔘(α)`, which so apply to the background. -/
theorem eventually_mem_regularFields_stepBackgroundField [NeZero N] :
    ∀ᶠ p in smallRegularSteps hr hG L, 2 * p.S.L ≤ p.R * p.S.L ^ p.e ∧ 0 ≤ p.B₃ * p.ε₁ ∧
      p.B₃ * p.ε₁ ≤ regAvgSmallConst G r p.S.L ∧
      SupportField.restrict univ (stepBackgroundField hr p.D univ hG p.𝔱 p.a₀v p.a₁v p.V) ∈
        regularFields p.D univ hG (p.B₃ * p.ε₁) := by
  rw [eventually_smallRegularSteps_iff]
  by_cases hL : 0 < L
  swap
  · exact ⟨1, one_pos, fun p hSL ↦ absurd (hSL ▸ p.S.L_pos) hL⟩
  refine ⟨2 * regAvgSmallConst G r L, two_mul_regAvgSmallConst_pos G hr.pos hL,
    fun p hSL Mc hset hLMc hB₃ hε₁ hα ↦ ?_⟩
  subst hSL
  exact ⟨hset.two_mul_L_le hLMc, mul_nonneg hB₃ hset.nonneg, by linarith,
    hset.mem_regularFields_stepBackgroundField hLMc hε₁ p.𝔱⟩

/-- **At the steps with small regular data the plaquettes of the background are small** (Core,
`thm:minimiser`(i), `def:regular-fields`(i), `def:step-setting`): for every `a > 0`, eventually at
the steps with small regular data, `2L ≤ RM` (`IsStepSetting.two_mul_L_le`) and the plaquettes of
the background `U_{n+1}` with corners in `Ω_i` are at most `a (a₀/a_i)²` at every order `i ≤ k`
(`IsStepSetting.hasSmallPlaquettes_stepBackgroundField`, with `B₃ ε₁ ≤ a` from
`2 B₃ ε₁ ≤ 2a`): the hypotheses of the statements about the fields with small plaquettes, which so
apply to the background at every step of the order at most `n` (`Ω_i` for `i ≤ n`). -/
theorem eventually_hasSmallPlaquettes_stepBackgroundField [NeZero N] {a : ℝ} (ha : 0 < a) :
    ∀ᶠ p in smallRegularSteps hr hG L, 2 * p.S.L ≤ p.R * p.S.L ^ p.e ∧ ∀ i ≤ p.S.k,
      p.D.HasSmallPlaquettes i (stepBackgroundField hr p.D univ hG p.𝔱 p.a₀v p.a₁v p.V) a :=
  eventually_smallRegularSteps_iff.2 ⟨2 * a, by positivity, fun p _ _ hset hLMc hB₃ hε₁ hα ↦
    ⟨hset.two_mul_L_le hLMc, fun _ hi ↦
      (hset.hasSmallPlaquettes_stepBackgroundField hLMc hB₃ hε₁ p.𝔱 hi).mono (by linarith)⟩⟩

/-- **A property at the steps with small data holds at the steps with data small on the scale of
the blocks with `1 ≤ B₃` and `2 B₃ a^v_1 ≤ α`**, for a number `α > 0`: the bound `M_c ≥ L` of
`blockSmallSteps` gives the condition `L ≤ M_c` of `smallSteps`.  This combines the statements of
the form of `prop:unit-linearising`(iv) with those of the form of `thm:unit-lattice`. -/
theorem exists_eventually_blockSmallSteps_of_smallSteps (h : ∀ᶠ p in smallSteps hr hG L, P p) :
    ∃ α > (0 : ℝ), ∀ᶠ p in blockSmallSteps hr hG L, 1 ≤ p.B₃ → 2 * p.B₃ * p.a₁v ≤ α → P p := by
  obtain ⟨α, hα, h⟩ := eventually_smallSteps_iff.1 h
  exact ⟨α, hα, eventually_blockSmallSteps_iff.2
    ⟨1, one_pos, L, le_rfl, fun p hS hset _ ↦ h p hS L hset hS.le⟩⟩

end StepPoint

end WilsonLoop

end CoreLean
