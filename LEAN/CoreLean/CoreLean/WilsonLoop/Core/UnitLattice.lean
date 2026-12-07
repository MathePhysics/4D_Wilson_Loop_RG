import CoreLean.WilsonLoop.Core.StepUnitData
import CoreLean.WilsonLoop.Core.UnitCovariance

/-!
# The covariance of the unit lattice of a step: `thm:unit-lattice`(i), (ii), (iv)

In the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`), the form of the unit lattice `Δ^{(n)}` and its covariance `C^{(n)}(Λ)`
(`def:unit-form`) are the objects of `Core/UnitForm.lean` and `Core/UnitCovariance.lean` at the
data of the step (`DomainSeq.stepData`, `Core/StepUnitData.lean`).  This file states the
hypotheses of the setting (`DomainSeq.IsStepSetting`) and `thm:unit-lattice`(i) (positivity), (ii)
(decay) and (iv) (gauge covariance), and proves from (i) that the covariance is defined.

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
* `CoreLean.WilsonLoop.HoldsAtSteps`, `CoreLean.WilsonLoop.HoldsAtStepsOfLe`: a property of the
  points of a step holds at the steps whose data are small enough (`L ≤ M_c`, `1 ≤ B_3`,
  `2 B_3 a^v_1 ≤ α`, resp. `0 ≤ B_3`, `ε₁ ≤ a^v_1`, `2 B_3 ε₁ ≤ α`), with their API
  (`HoldsAtStepsOfLe.holdsAtSteps`, `HoldsAtSteps.mono`, `HoldsAtSteps.and`).
* `CoreLean.WilsonLoop.HoldsAtStepsOfBlockLe`: a property of the points of a step holds at the
  steps for a block size `M_c ≥ L` with data small on the scale of the blocks (`M ε₁ ≤ a₉`), the
  form of `thm:unit-lattice`, with its API
  (`HoldsAtStepsOfBlockLe.mono`, `HoldsAtStepsOfBlockLe.and`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.mem_regularFields_stepBackgroundField`,
  `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isMinimal_stepBackgroundField`: the background
  `U_{n+1}` lies in `𝔘(B_3 ε₁)` and is minimal in `𝔘(a^v_0) ∩ 𝔙(V)` (`thm:minimiser`(i)).
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.plaqDev_stepBackgroundField_le`: the plaquettes of
  the background `U_{n+1}` in `Ω_i` are at most `B_3 ε₁ (a₀/a_i)²` (`thm:minimiser`(i)).
* `CoreLean.WilsonLoop.DomainSeq.unitLattice_positivity`: `thm:unit-lattice`(i).
* `CoreLean.WilsonLoop.DomainSeq.unitLattice_posDef`: the form of `def:unit-form`(iii) is positive
  definite on the functions on every `T ⊆ 𝖻^*(𝒪)`, in particular on `𝖻^*(Λ)`, so that `C^{(n)}(Λ)`
  and `μ_{C^{(n)}(Λ)}` are defined; proved from (i).
* `CoreLean.WilsonLoop.DomainSeq.unitLattice_decay`: `thm:unit-lattice`(ii).
* `CoreLean.WilsonLoop.DomainSeq.unitLattice_covariance`: `thm:unit-lattice`(iv), the gauge
  transformations, at every pair at which the transports read by the form are means
  (`UnitFormData.HasMeanTransports`).

## Implementation notes

* **The background** is the minimiser of the torus in the axial gauge (`stepBackground`), as in
  `def:step-setting`(iii); the statements hold for every transport rule `𝔱` of the axial gauge, of
  which the Core uses the mean transports.
* **The numbers.**  The numbers `γ₀, δ₃, a₉, B₇` depend on `L` and `G` only, and on the numbers
  `a^v_0, a^v_1, B_3` of `thm:minimiser`, which depend on `L` and `G` only.  The block size `M_c`
  of `def:minimal-sequence` (`eq:layer-condition`), with the condition `M_* ≥ L² M_c` of
  `def:block-size` under which the step is taken, is not formalised and is quantified with them.
  The parts of the theorem are stated separately, each with its own numbers: a smaller `a₉` and a
  larger `M_c` serve all of them.
* **The domains `Λ`** are the subsets of `𝒪` which are unions of cubes of `π_{n+1}`, the cubes of
  the grid of the order `e + n + 1` (`M = L^e`), as in `DomainSeq.isUnion`.
* **The distance** of the kernels is the supremum distance of the torus `T^{(n)}`, in the unit
  `a_n`; the Core's `|b_- - b'_-| / a_n` is equivalent to it up to a factor `2`, absorbed into
  `δ₃`.
* **Covariance.**  (iv) is stated at every pair of the fine lattice at which the transports read
  by the form are the means of `lem:group-mean` (`UnitFormData.HasMeanTransports`): those of the
  averages `M^j(𝐔)`, `j < n`, read by the operators `Q`, `Q'` and `𝖢^{(2)}` of the old sequence
  on the cones below its layers, and those of `V^{(n)}` at the blocks of `Γ_{n+1}`.  The
  transports are the only objects of the form whose total definitions are not covariant
  otherwise; this is the Core's "pair at which the operators [...] exist" of `def:unit-form`.  The
  covariance under the isometries of the torus is not stated: there is no API of the isometries of
  the torus.

## References

* Core, `def:step-setting`, `def:minimal-sequence`, `def:block-size`, `def:unit-form`,
  `def:unit-walks`(iii), `thm:unit-lattice`, `thm:minimiser`, `lem:group-mean`.
-/

open Finset MeasureTheory ProbabilityTheory

open scoped ComplexOrder

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open _root_.CoreLean.GaugeGroup Scales

/-! ### The setting of `thm:unit-lattice` -/

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R) [NeZero R]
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
  /-- The constant of the regularity of the data is nonnegative. -/
  nonneg : 0 ≤ ε₁
  /-- `4 B_3 ε₁ ≤ a^v_1` (`def:step-setting`(iii)). -/
  four_mul_le : 4 * B₃ * ε₁ ≤ a₁v
  /-- The data are regular on the torus with the constant `ε₁` (`def:regular-data`,
  `def:step-setting`(iii)). -/
  isRegularData : IsRegularData hr D univ V ε₁

variable {hr D hG a₀v a₁v B₃ Mc n V ε₁}

omit [NeZero N] in
/-- The setting of a step for a bound `M_c` is one for every smaller bound `M_c' ≤ M_c`. -/
theorem IsStepSetting.mono_blockSize (h : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) {Mc' : ℕ}
    (hMc : Mc' ≤ Mc) : D.IsStepSetting hr hG a₀v a₁v B₃ Mc' n V ε₁ :=
  { h with blockSize_le := hMc.trans h.blockSize_le }

omit [NeZero N] in
/-- In the setting of a step with `1 ≤ B_3`, `ε₁ ≤ a^v_1` (from `4 B_3 ε₁ ≤ a^v_1`). -/
theorem IsStepSetting.le_a₁v_of_one_le (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁)
    (hB₃ : 1 ≤ B₃) : ε₁ ≤ a₁v := by
  nlinarith [hset.four_mul_le, hset.nonneg]

omit [NeZero N] in
/-- In the setting of a step with `L ≤ M_c`, `2L ≤ RM` (`R ≥ 27` and `M = L^e ≥ M_c`). -/
theorem IsStepSetting.two_mul_L_le (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁)
    (hLMc : S.L ≤ Mc) : 2 * S.L ≤ R * S.L ^ e := by
  have := hLMc.trans hset.blockSize_le
  nlinarith [hset.twentySeven_le_R]

/-- **The background of a step lies in `𝔘(B₃ ε₁)`** (Core, `thm:minimiser`(i)): for a connected
`G`, in the setting of a step with `L ≤ M_c` and `ε₁ ≤ a^v_1`, for every transport rule, the
background `U_{n+1}`, as a field on the torus, lies in `𝔘(B₃ ε₁)`
(`axialMinimiser_mem_regularFields`). -/
theorem IsStepSetting.mem_regularFields_stepBackgroundField
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (𝔱 : TransportRule G S) :
    SupportField.restrict univ (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V) ∈
      regularFields D univ hG (B₃ * ε₁) := by
  rw [stepBackgroundField, SupportField.restrict_extend]
  exact axialMinimiser_mem_regularFields G.isClosed_mats hconn (hset.two_mul_L_le hLMc)
    D.containsLayerBlocks_univ D.containsΩOneBonds_univ hset.minimalOrbit hset.nonneg hε₁
    hset.isRegularData

/-- **The background of a step is minimal** (Core, `def:step-setting`(iii), `thm:minimiser`(i)):
for a connected `G`, in the setting of a step with `L ≤ M_c` and `ε₁ ≤ a^v_1`, for every transport
rule, the background `U_{n+1}`, as a field on the torus, is minimal in `𝔘(a^v_0) ∩ 𝔙(V)`
(`isMinimal_axialMinimiser`). -/
theorem IsStepSetting.isMinimal_stepBackgroundField
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (𝔱 : TransportRule G S) :
    IsMinimal hr D univ hG a₀v V
      (SupportField.restrict univ (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V)) := by
  rw [stepBackgroundField, SupportField.restrict_extend]
  exact isMinimal_axialMinimiser G.isClosed_mats hconn (hset.two_mul_L_le hLMc)
    D.containsLayerBlocks_univ D.containsΩOneBonds_univ hset.minimalOrbit
    (hset.nonneg.trans hε₁) (hset.isRegularData.mono hε₁)

/-- **The plaquettes of the background of a step** (Core, `thm:minimiser`(i):
`U_{n+1} ∈ 𝔘(B_3 ε₁)`, with `def:regular-fields`(i)): for a connected `G`, in the setting of a step
with `L ≤ M_c`, `0 ≤ B_3` and `ε₁ ≤ a^v_1`, for every transport rule, the plaquettes of the
background `U_{n+1}` with corners in `Ω_i` are at most `B_3 ε₁ (a₀/a_i)²`
(`IsStepSetting.mem_regularFields_stepBackgroundField`). -/
theorem IsStepSetting.plaqDev_stepBackgroundField_le
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (𝔱 : TransportRule G S) {i : ℕ} (hi : i ≤ S.k) {x : Site S.size}
    {ν ρ : Fin 4} (hx : plaqCorners x ν ρ ⊆ D.Ω i) :
    (plaqDev (stepBackgroundField hr D Finset.univ hG 𝔱 a₀v a₁v V) (x, ν, ρ) : ℝ) ≤
      B₃ * ε₁ * (S.spacing 0 / S.spacing i) ^ 2 := by
  have hU := hset.mem_regularFields_stepBackgroundField hconn hLMc hε₁ 𝔱
  rw [stepBackgroundField, SupportField.restrict_extend] at hU
  exact plaqDev_extend_le_of_mem_regularFields S D hG (mul_nonneg hB₃ hset.nonneg) hU
    V.background hi (Finset.subset_inter (Finset.subset_univ _) hx)

end DomainSeq

/-! ### The points of a step -/

/-- **A point of a step** (Core, `def:step-setting`): the objects over which the statements about
the steps of the Core are quantified.  It bundles the scales `S` (with the scale factor `L`), the
block size `M = L^e` with `e ≤ m_𝕋`, the separation `R ≠ 0`, the sequence of domains `D`, the
transport rule `𝔱` of the axial gauge, the order `n` of the step with `n + 1 ≤ k`, the data `V`,
the numbers `a^v_0, a^v_1, B_3` of `thm:minimiser` and the constant `ε₁` of the regularity of the
data.  It records no hypothesis: the hypotheses of the setting of a step are
`DomainSeq.IsStepSetting` (`StepPoint.IsStepSetting`), and `HoldsAtSteps`, `HoldsAtStepsOfLe` and
`HoldsAtStepsOfBlockLe` quantify over the points at which they hold.

Implementation note: statements about the steps are properties `P : StepPoint G → Prop`, written
with the projections and the abbreviations of the namespace (`p.backgroundData hr hG`, …).  A
consumer is best kept abstract in `p`, through `HoldsAtSteps.mono` and `HoldsAtSteps.and`.  At an
explicit point `⟨S, e, he, R, D, 𝔱, n, hn, V, a₀v, a₁v, B₃, ε₁⟩` the projections reduce by
`dsimp only`; under the bilinear form `unitForm`, compare the two forms with `convert … using k`
or after `simp only [StepPoint.backgroundData]`, not with `exact`: the unifier unfolds the
coercion of `unitForm` to a function before the abbreviation, which is very slow. -/
structure StepPoint (G : GaugeGroup N) where
  /-- The scales of the lattice; `S.L` is the scale factor `L`. -/
  S : Scales
  /-- The exponent of the block size `M = L^e`. -/
  e : ℕ
  /-- The block size is at most the size of the torus: `e ≤ m_𝕋`. -/
  he : e ≤ S.mT
  /-- The separation `R` of the sequence of domains. -/
  R : ℕ
  /-- The sequence of domains `Ω_j` (`def:sequence`). -/
  D : DomainSeq S e he R
  [neZero : NeZero R]
  /-- The transport rule of the axial gauge (`def:transports`). -/
  𝔱 : TransportRule G S
  /-- The order `n` of the step. -/
  n : ℕ
  /-- The step is one of the sequence: `n + 1 ≤ k`. -/
  hn : n + 1 ≤ S.k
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

/-- The sequence of domains of the point `p` in upstream's coordinates (`DomainSeq.toSeqDom`). -/
abbrev seqDom : Lattices.SeqDom := p.D.toSeqDom

/-- The order of the step is less than the depth `k` of the sequence. -/
theorem n_lt_k : p.n < p.S.k := p.hn

/-- The order of the step is at most the depth `k` of the sequence. -/
theorem n_le_k : p.n ≤ p.S.k := p.n_lt_k.le

/-- The order `e + n + 1` of the grid of the cubes of `π_{n+1}` is that of a grid of the
torus. -/
theorem e_add_succ_le : p.e + (p.n + 1) ≤ p.S.mT + p.S.k := Nat.add_le_add p.he p.hn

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
  p.D.stepBackgroundData hr hG p.𝔱 p.a₀v p.a₁v p.n p.hn p.V

end StepPoint

/-! ### Statements at the steps with small data -/

section HoldsAtSteps

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **A property holds at the steps with small data** (Core, `def:step-setting`, in the form of
`prop:unit-linearising`(iv) and the statements after it): there is a number `α > 0` such that
`P` holds at every point `p` of a step (`StepPoint`) with the scale factor `L` which is in the
setting of a step for some `M_c` (`DomainSeq.IsStepSetting`), with `L ≤ M_c`, `1 ≤ B₃` and
`2 B₃ a^v_1 ≤ α`.  The number `α` depends on what `L`, `G`, `r` and `P` depend on only.  The Core's
`M_c` satisfies `M_c ≥ L` and its `B₃` satisfies `B₃ ≥ 1`; it reduces `a^v_1` so that
`2 B₃ a^v_1 ≤ α`. -/
def HoldsAtSteps (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (P : StepPoint G → Prop) :
    Prop :=
  ∃ α > (0 : ℝ), ∀ p : StepPoint G, p.S.L = L → ∀ Mc : ℕ, p.IsStepSetting hr hG Mc →
    p.S.L ≤ Mc → 1 ≤ p.B₃ → 2 * p.B₃ * p.a₁v ≤ α → P p

/-- **A property holds at the steps with small regular data**: the form of `HoldsAtSteps` with
the hypotheses `0 ≤ B₃`, `ε₁ ≤ a^v_1` and `2 B₃ ε₁ ≤ α` on the constant `ε₁` of the regularity of
the data in place of `1 ≤ B₃` and `2 B₃ a^v_1 ≤ α`.  It gives `HoldsAtSteps`
(`HoldsAtStepsOfLe.holdsAtSteps`). -/
def HoldsAtStepsOfLe (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (P : StepPoint G → Prop) :
    Prop :=
  ∃ α > (0 : ℝ), ∀ p : StepPoint G, p.S.L = L → ∀ Mc : ℕ, p.IsStepSetting hr hG Mc →
    p.S.L ≤ Mc → 0 ≤ p.B₃ → p.ε₁ ≤ p.a₁v → 2 * p.B₃ * p.ε₁ ≤ α → P p

variable {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {P Q : StepPoint G → Prop}

/-- The form with `ε₁` gives the Core's form: `ε₁ ≤ a^v_1` follows from `4 B₃ ε₁ ≤ a^v_1` and
`1 ≤ B₃` (`IsStepSetting.le_a₁v_of_one_le`), and then `2 B₃ ε₁ ≤ 2 B₃ a^v_1`. -/
theorem HoldsAtStepsOfLe.holdsAtSteps (h : HoldsAtStepsOfLe hr hG L P) :
    HoldsAtSteps hr hG L P := by
  obtain ⟨α, hα, H⟩ := h
  refine ⟨α, hα, fun p hS Mc hset hLMc hB₃ hαB ↦ ?_⟩
  have hε₁ := hset.le_a₁v_of_one_le hB₃
  exact H p hS Mc hset hLMc (by linarith) hε₁ (by nlinarith [hset.nonneg])

/-- `HoldsAtSteps` is monotone in the property. -/
theorem HoldsAtSteps.mono (h : HoldsAtSteps hr hG L P) (hPQ : ∀ p, P p → Q p) :
    HoldsAtSteps hr hG L Q := by
  obtain ⟨α, hα, H⟩ := h
  exact ⟨α, hα, fun p hS Mc hset hLMc hB₃ hαB ↦ hPQ p (H p hS Mc hset hLMc hB₃ hαB)⟩

/-- Two properties which hold at the steps with small data hold together, with the smaller of
the two numbers. -/
theorem HoldsAtSteps.and (hP : HoldsAtSteps hr hG L P) (hQ : HoldsAtSteps hr hG L Q) :
    HoldsAtSteps hr hG L fun p ↦ P p ∧ Q p := by
  obtain ⟨α, hα, HP⟩ := hP
  obtain ⟨β, hβ, HQ⟩ := hQ
  exact ⟨min α β, lt_min hα hβ, fun p hS Mc hset hLMc hB₃ hαB ↦
    ⟨HP p hS Mc hset hLMc hB₃ (hαB.trans (min_le_left _ _)),
      HQ p hS Mc hset hLMc hB₃ (hαB.trans (min_le_right _ _))⟩⟩

/-- **A property holds at the steps with data small on the scale of the blocks** (Core,
`def:step-setting`, in the form of `thm:unit-lattice`): there are a number `a₉ > 0` and a bound
`M_c ≥ L` of the block size such that `P` holds at every point `p` of a step (`StepPoint`) with the
scale factor `L` which is in the setting of a step for `M_c` (`StepPoint.IsStepSetting`), with
data regular with a constant `ε₁` such that `M ε₁ ≤ a₉`, `M = L^e` the block size
(`StepPoint.blockSize`).  The numbers `a₉` and `M_c` depend on what `L`, `G`, `r` and `P` depend
on only; a statement for given numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` takes `P` with the
premises `p.a₀v = a₀v`, `p.a₁v = a₁v`, `p.B₃ = B₃`. -/
def HoldsAtStepsOfBlockLe (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ)
    (P : StepPoint G → Prop) : Prop :=
  ∃ a₉ > (0 : ℝ), ∃ Mc ≥ L, ∀ p : StepPoint G, p.S.L = L → p.IsStepSetting hr hG Mc →
    (p.blockSize : ℝ) * p.ε₁ ≤ a₉ → P p

/-- `HoldsAtStepsOfBlockLe` is monotone in the property. -/
theorem HoldsAtStepsOfBlockLe.mono (h : HoldsAtStepsOfBlockLe hr hG L P) (hPQ : ∀ p, P p → Q p) :
    HoldsAtStepsOfBlockLe hr hG L Q := by
  obtain ⟨a₉, ha₉, Mc, hMc, H⟩ := h
  exact ⟨a₉, ha₉, Mc, hMc, fun p hS hset hε ↦ hPQ p (H p hS hset hε)⟩

/-- Two properties which hold at the steps with data small on the scale of the blocks hold
together, with the smaller of the two numbers `a₉` and the larger of the two bounds `M_c`
(`IsStepSetting.mono_blockSize`). -/
theorem HoldsAtStepsOfBlockLe.and (hP : HoldsAtStepsOfBlockLe hr hG L P)
    (hQ : HoldsAtStepsOfBlockLe hr hG L Q) :
    HoldsAtStepsOfBlockLe hr hG L fun p ↦ P p ∧ Q p := by
  obtain ⟨a₉, ha₉, Mc, hMc, HP⟩ := hP
  obtain ⟨b₉, hb₉, Mc', hMc', HQ⟩ := hQ
  exact ⟨min a₉ b₉, lt_min ha₉ hb₉, max Mc Mc', hMc.trans (le_max_left _ _),
    fun p hS hset hε ↦
      ⟨HP p hS (hset.mono_blockSize (le_max_left _ _)) (hε.trans (min_le_left _ _)),
        HQ p hS (hset.mono_blockSize (le_max_right _ _)) (hε.trans (min_le_right _ _))⟩⟩

end HoldsAtSteps

/-! ### `thm:unit-lattice` -/

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **`thm:unit-lattice`(i), positivity**: there are numbers `γ₀ > 0` and `a₉ > 0` (and the block
size `M_c ≥ L`), depending on `L` and `G` only, such that in the setting of a step with data
regular with a constant `ε₁`, `M ε₁ ≤ a₉` (`HoldsAtStepsOfBlockLe`), at the background,
`⟨C B̃, Δ^{(n)} C B̃⟩ ≥ γ₀ Σ_b tr B̃(b)²` for the functions `B̃` with values in `𝔤` on every set `T`
of bonds of `𝖻^*(𝒪)` (the functions on `𝖻^*(𝒪)` which vanish off `T`), in particular on
`𝖻^*(Λ)`.  The inequality is in the order of `ℂ`: the form is real there. -/
theorem unitLattice_positivity (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (a₀v a₁v B₃ : ℝ) :
    ∃ γ₀ > (0 : ℝ), HoldsAtStepsOfBlockLe hr hG L fun p ↦ p.a₀v = a₀v → p.a₁v = a₁v → p.B₃ = B₃ →
      ∀ T ⊆ p.S.unitStarBonds p.n p.hn (p.D.Ω (p.n + 1)), ∀ B : T → LieSpace hG,
        ((γ₀ * fluctPairing T (LieSpace hG) B B : ℝ) : ℂ) ≤
          unitForm hG (p.backgroundData hr hG) ((p.backgroundData hr hG).proj (lieForm hG T B))
            ((p.backgroundData hr hG).proj (lieForm hG T B)) := by
  sorry

/-- **The covariance of the unit lattice is defined** (Core, `def:unit-form`(iii), from
`thm:unit-lattice`(i)): in the setting of `unitLattice_positivity`, the form
`B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` at the background is positive definite on the functions on every set
`T ⊆ 𝖻^*(𝒪)`, in particular on `𝖻^*(Λ)`; so `C^{(n)}(Λ)` is its inverse and `μ_{C^{(n)}(Λ)}` is a
probability measure (`unitGamma_mul_unitCovariance`, `isProbabilityMeasure_unitGaussian`). -/
theorem unitLattice_posDef (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (a₀v a₁v B₃ : ℝ) :
    HoldsAtStepsOfBlockLe hr hG L fun p ↦ p.a₀v = a₀v → p.a₁v = a₁v → p.B₃ = B₃ →
      ∀ T ⊆ p.S.unitStarBonds p.n p.hn (p.D.Ω (p.n + 1)),
        (unitRealForm hG (p.backgroundData hr hG) T).PosDef := by
  obtain ⟨γ₀, hγ₀, h⟩ := unitLattice_positivity hGc hconn hr hG L a₀v a₁v B₃
  refine h.mono fun p hp h₀ h₁ h₃ T hT B hB ↦ ?_
  have hle := (Complex.le_def.1 (hp h₀ h₁ h₃ T hT B)).1
  rw [Complex.ofReal_re] at hle
  rw [unitRealForm_apply]
  exact (mul_pos hγ₀ (fluctPairing_self_pos hB)).trans_le hle

/-- **`Γ = C^* Δ^{(n)} C` is positive definite on the functions on `𝖻^*(𝒪)`** at the background of
a step (Core, `thm:unit-lattice`(i), the case `T = 𝖻^*(𝒪)` of `unitLattice_posDef`): the form on
the bonds `𝖻'^*` of the data of the step (`starBonds_stepCoordinateSets`).  On the torus setting
of `thm:small-field-step` this is the form `Γ` of `eq:step-torus-identity`. -/
theorem unitLattice_posDef_starBonds (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (a₀v a₁v B₃ : ℝ) :
    HoldsAtStepsOfBlockLe hr hG L fun p ↦ p.a₀v = a₀v → p.a₁v = a₁v → p.B₃ = B₃ →
      (unitRealForm hG (p.backgroundData hr hG) (p.backgroundData hr hG).sets.starBonds).PosDef :=
  (unitLattice_posDef hGc hconn hr hG L a₀v a₁v B₃).mono fun p h h₀ h₁ h₃ ↦
    h h₀ h₁ h₃ _ (p.D.starBonds_stepCoordinateSets p.n p.hn).subset

/-- **`thm:unit-lattice`(ii), decay**: there are numbers `δ₃ > 0`, `B₇` and `a₉ > 0` (and the
block size `M_c ≥ L`), depending on `L` and `G` only, such that in the setting of a step with data
regular with a constant `ε₁`, `M ε₁ ≤ a₉` (`HoldsAtStepsOfBlockLe`), at the background, the
kernels of `C^* Δ^{(n)} C` on `𝖻^*(𝒪)` and of the covariance `C^{(n)}(Λ)` on `𝖻^*(Λ)`, for every
`Λ ⊆ 𝒪` which is a union of cubes of `π_{n+1}`, satisfy
`‖𝒦(b, b')‖ ≤ B₇ e^{-δ₃ |b_- - b'_-| / a_n}`, the distance taken in the supremum norm of
`T^{(n)}`. -/
theorem unitLattice_decay (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (a₀v a₁v B₃ : ℝ) :
    ∃ δ₃ > (0 : ℝ), ∃ B₇ : ℝ, HoldsAtStepsOfBlockLe hr hG L fun p ↦
      p.a₀v = a₀v → p.a₁v = a₁v → p.B₃ = B₃ →
      (∀ b b' : p.S.unitStarBonds p.n p.hn (p.D.Ω (p.n + 1)),
        ‖(blockKernel (unitGamma hG (p.backgroundData hr hG)
            (p.S.unitStarBonds p.n p.hn (p.D.Ω (p.n + 1)))) b b').toContinuousLinearMap‖ ≤
          B₇ * Real.exp (-δ₃ * Blocks.dinf b.1.2 b'.1.2)) ∧
      ∀ Λ : Finset (Site p.S.size), Λ ⊆ p.D.Ω (p.n + 1) →
        (p.S.grid (p.e + (p.n + 1)) p.e_add_succ_le).IsUnion Λ →
        ∀ b b' : p.S.unitStarBondsIn p.n p.hn (p.D.Ω (p.n + 1)) Λ,
          ‖(blockKernel (unitCovariance hG (p.backgroundData hr hG)
              (p.S.unitStarBondsIn p.n p.hn (p.D.Ω (p.n + 1)) Λ)) b b').toContinuousLinearMap‖ ≤
            B₇ * Real.exp (-δ₃ * Blocks.dinf b.1.2 b'.1.2) := by
  sorry

/-- **`thm:unit-lattice`(iv), gauge covariance**: at every pair `(U, J)` of the fine lattice at
which the transports read by the form are the means of `lem:group-mean`
(`UnitFormData.HasMeanTransports`: those of the averages `M^j(U)` read by the operators of the old
sequence, and those of `V^{(n)} = M^n(U)` at the blocks of `Γ_{n+1}`), under a gauge
transformation `u` of `T^{(0)}` with values
in `G` applied to the pair, `(U, J) ↦ (U^u, Ad_u J)`, the form `Δ^{(n)}` at the transformed pair is
that at the pair conjugated by the values `v` of `u` at the sites of `T^{(n)}`,
`Δ^{(n)}_{(U^u, Ad_u J)}(Ad_v B, Ad_v B') = Δ^{(n)}_{(U, J)}(B, B')`, and the operator `Γ_T` and
the covariance `C^{(n)}` on the functions on every set `T` of bonds (`C^{(n)}(Λ)` for
`T = 𝖻^*(Λ)`) at the transformed pair are those at the pair conjugated by `v`:
`Γ'_T Ad_v = Ad_v Γ_T`, `C'^{(n)} Ad_v = Ad_v C^{(n)}`, which is the conjugation of their
kernels. -/
theorem unitLattice_covariance (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) [NeZero R] (r : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)
    (U : Config N S.size) (J : Form1 N S.size)
    (hU : (D.stepData r n hn U J).HasMeanTransports)
    (u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.carrier) :
    (∀ B B' : Form1 N (S.L * S.cellNum (n + 1)),
      unitForm hG (D.stepData r n hn (U.gauge u) (AdF1 u J))
          (AdF1 (S.unitGauge n hn u) B) (AdF1 (S.unitGauge n hn u) B') =
        unitForm hG (D.stepData r n hn U J) B B') ∧
    ∀ (T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))) (B B' : T → LieSpace hG),
      lieForm hG T B' = AdF1 (S.unitGauge n hn u) (lieForm hG T B) →
        lieForm hG T (unitGamma hG (D.stepData r n hn (U.gauge u) (AdF1 u J)) T B') =
            AdF1 (S.unitGauge n hn u) (lieForm hG T (unitGamma hG (D.stepData r n hn U J) T B)) ∧
          lieForm hG T (unitCovariance hG (D.stepData r n hn (U.gauge u) (AdF1 u J)) T B') =
            AdF1 (S.unitGauge n hn u)
              (lieForm hG T (unitCovariance hG (D.stepData r n hn U J) T B)) := by
  sorry

end DomainSeq

end WilsonLoop

end CoreLean
