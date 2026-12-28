module

public import CoreLean.RetainedDivergenceFixedFieldNorm
public import CoreLean.RetainedStepBackground
public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.LandauMoveFamily
public import CoreLean.WilsonLoop.Core.TrivialBackgroundField

/-!
# The background field at a regular base — `thm:background-field`(i)–(iv)

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`, `eq:moved-minimiser`)
moves the minimiser `U₀` of regular data `V₀` to the minimiser of the moved data
`V_B = e^{iB}V₀`: with the constraint field `𝔟_B = 𝖻(V_B, V₀)` (part (i)), the fluctuation
`𝓗(𝔟_B)` (part (ii)) is holomorphic in `B`, vanishes at `B = 0`, is in the Landau gauge of `U₀`
and bounded by `B₆‖B‖_∞`; and (part (iii)) `U(B) = (e^{ia₀𝓗(𝔟_B)}U₀)^{w_B}`, with a complex gauge
transformation `w_B` holomorphic in `B` and `w_0 = id`, is in the axial gauge of `U₀`, has the data
`V_B`, and for real `B` it is the configuration of `thm:minimiser` for `V_B` in the axial gauge;
(part (iv)) the derivatives of `𝓗(𝔟_B)` in the directions supported on one bond decay away from it.

Upstream proves the theorem on its sequences `SeqDom`
(`RetainedVariational.retained_step_background`: `retained_background_field`, with the conclusion
`RetainedBackgroundFieldAt`, and the existence of the minimiser for the same numbers).  This file
reads it at every base, without its construction, and makes the field a definite object.

## Main definitions

* `CoreLean.RetainedVariational.LandauCriticalField S hG V₀ U₀ B A`: the form `A` takes its values
  in `𝔤`, is in the Landau gauge of `U₀`, `e^{ia₀A}U₀` is critical, and the relative average of `A`
  at `U₀` is the constraint `𝔟_B` of the moved data `e^{iB}V₀`: the defining properties of
  `𝓗(𝔟_B)` at real `B`.
* `CoreLean.RetainedVariational.IsBackgroundBase S hG a^v_0 B₃ ε V₀ U₀`: the base of the theorem,
  data `V₀` regular with `ε` and a minimal configuration `U₀` for them with the properties of
  `thm:minimiser`(i).
* `CoreLean.RetainedVariational.IsBoundedLandauFamilyOn S hG V₀ U₀ r B₆ φ`: on the polydisc
  `‖B‖_∞ ≤ r`, `φ` is holomorphic, in the Landau gauge of `U₀` and bounded by `B₆‖B‖` in the norm
  of `eq:background-bounds`, `φ(0) = 0`, and `φ(B)` is a Landau critical field of the moved data
  at real `B`: the properties of `𝓗(𝔟_B)` in (ii).
* `CoreLean.RetainedVariational.IsBackgroundFieldOn S hG a^v_0 V₀ U₀ r ε' B₃ B₆ B'₆ δ₂ β_b φ w`: the
  pair `(φ, w)` has the properties (ii)–(iv) of `thm:background-field` on the polydisc
  `‖B‖_∞ ≤ r` (`rowPolydiscC`, `Core/LandauMoveFamily.lean`); it extends `IsBoundedLandauFamilyOn`
  and `IsLandauMoveFamilyOn`.
* `CoreLean.RetainedVariational.RetainedStepExistenceAt hG S a^v_0 a^v_1 B₃`: the existence of the
  minimiser with its orbit on one sequence (`thm:minimiser`(i), (ii)), upstream's
  `RetainedStepExistence` on one sequence.
* `CoreLean.RetainedVariational.IsLandauFamily S hG V₀ U₀ φ`, `backgroundField S hG V₀ U₀`:
  a germ at `0` of Landau critical fields of the moved data, and one such germ, chosen: the
  fluctuation `B ↦ 𝓗(𝔟_B)`; `backgroundConfig S hG V₀ U₀ B = e^{ia₀𝓗(𝔟_B)}U₀`.

## Main statements

* `landauCriticalField_retainedBackgroundSolution` and
  `eq_retainedBackgroundSolution_of_landauCriticalField` give criticality and uniqueness in a
  ball for upstream's solution (Core `thm:critical`(i), (ii)).
* `CoreLean.RetainedVariational.exists_backgroundField`: **the background field at a regular
  base**, Core `thm:background-field`(i)–(iv), with the existence of the base (`thm:minimiser`(i))
  and the uniqueness of the Landau critical field in a ball of radius `a₅` (`thm:critical`(ii)).
* `CoreLean.RetainedVariational.RetainedStepExistenceAt.regularField_of_criticalField`: the
  regular critical configurations of regular data lie in `𝔘(B₃ε)` (Core `thm:minimiser`(i), (ii)).
* `isLandauFamily_backgroundField_or_eq_zero` gives `analyticAt_backgroundField`,
  `backgroundField_zero` and `eventually_mem_lie_backgroundField` at every base.
* `CoreLean.RetainedVariational.exists_backgroundField_spec`: the chosen field `backgroundField` is
  a Landau family, every Landau family agrees with it on the real rows near `0`, it is
  bounded by `B₆‖B‖`, it reads `B` through `𝔟_B` only, and `e^{ia₀𝓗(𝔟_B)}U₀` is a `G`-valued gauge
  transform of the minimiser of the moved data in the axial gauge of `U₀`.

## Implementation notes

* **The base.**  The Core takes `U₀` "a minimal configuration for `V₀` as in `thm:minimiser`", and
  its proof uses that `U₀` is critical and lies in `𝔘(B₃ε₁)` (`thm:minimiser`(i)).
  `IsBackgroundBase` asks these properties of `U₀`, with the numbers `a^v_0`, `B₃` of upstream's
  existence of the minimiser, and `exists_backgroundField` gives a base for every regular datum.
  Identifying these numbers and `U₀` with those of `MinimiserConstants` and
  `MinimiserConstants.IsMinimalOrbit` (`Core/Minimiser.lean`) needs a bridge not made here.
* **The moved minimiser.**  The Core's (iii) says that for real `B` the configuration `U(B)` is the
  minimiser of `V_B`, in `𝔘(B₃C'_dε₁)`.  Upstream's conclusion gives its minimality in `𝔘(a^v_0)`,
  its criticality and its uniqueness in the axial gauge; the regularity `𝔘(B₃C'_dε₁)` comes from
  the orbit clause of upstream's existence of the minimiser applied to `V_B`: `U(B)` is a
  `G`-valued gauge transform of the minimiser of `V_B` (`RegularField.gauge`).
* **The constants.**  The numbers depend on `L` and `G` only.  The threshold `a^v_1` is upstream's,
  made smaller, as the Core allows, for its critical configurations and data chart on the polydisc.
* **The sequences.**  Upstream's theorem asks `10 M < L^{m_𝕋}`, which the Core's `def:sequence`
  does not state; it is applied to the sequence reblocked with a fixed block size, as in
  `exists_trivialBackgroundField`.  The objects of a reblocked sequence are those of the sequence
  (`IsBackgroundFieldOn.of_retainedBaseReblock`, `admissible_retainedBaseReblock_iff`).
* **The choice.** `backgroundField` is chosen among the Landau families (`IsLandauFamily`) and is
  `0` at the bases that have none. Uniqueness in a ball makes all Landau families agree on real rows
  near `0`. The bounds on `‖B‖_∞ ≤ C_dε₁` concern the field of `exists_backgroundField`.
* **TODO.**  Move the Landau critical fields and the lemmas on reblocked sequences to a new file.
* **Not re-exported.**  Upstream's `𝓗 = 𝓗₁`, an identity between its internal solutions.

## References

* Core, `thm:background-field`, `eq:moved-minimiser`, `eq:background-bounds`, `def:axial-gauge`,
  `eq:background-derivative`, `thm:critical`, `thm:minimiser`(i), (ii), `lem:axial-representative`.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SequenceIndex RetainedGauge WalkLocal PairConcrete

variable {N : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Reblocked sequences

Upstream's theorems are applied to a sequence reblocked with a fixed block size
(`retainedBaseReblock`); the objects read here do not depend on it, and these lemmas carry them
back to the sequence (`IsBackgroundFieldOn.of_retainedBaseReblock`, `exists_backgroundField`).  For
the admissible transformations see `admissible_retainedBaseReblock_iff`
(`Core/LandauMoveFamily.lean`). -/

/-- **The constraint chart of a reblocked sequence is that of the sequence**: the constraint, its
domain and its locality read the block size and the separation of the sequence not at all. -/
theorem RetainedBackgroundConstraintAt.of_retainedBaseReblock {S : SeqDom} {m : ℕ}
    {hm : m ≤ S.mM} {hC : RetainedBaseCells S m} {V₀ : LBond S → GLN} {r Ccf : ℝ}
    (h : RetainedBackgroundConstraintAt (S := retainedBaseReblock S m hm hC) V₀ r Ccf) :
    RetainedBackgroundConstraintAt V₀ r Ccf :=
  ⟨h.1, h.2.1, h.2.2⟩

/-- **The regular critical configurations in the axial gauge of a reblocked sequence are those of
the sequence**: the data fibre, the regularity, the criticality and the axial gauge read the block
size and the separation of the sequence not at all. -/
theorem axialCriticalField_retainedBaseReblock_iff {S : SeqDom} {m : ℕ} (hm : m ≤ S.mM)
    (hC : RetainedBaseCells S m) {hG : G.LieInput} {α : ℝ} {V : LBond S → GLN}
    {U₀ W : Config N (SequenceAverages.N0 S)} :
    AxialCriticalField (retainedBaseReblock S m hm hC) hG α V U₀ W ↔
      AxialCriticalField S hG α V U₀ W :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4⟩⟩

/-! ### The moved data and the base -/

/-- **The moved data of `G`-valued data by real rows are `G`-valued**: `e^{iB(c)} ∈ G` for
`B(c) ∈ 𝔤`. -/
theorem retainedBackgroundMovedData_mem_carrier {S : SeqDom} {V₀ : LBond S → GLN}
    (hV₀ : ∀ c, V₀ c ∈ G.carrier) {B : LBond S → Mat} (hB : ∀ c, B c ∈ G.lie) (c : LBond S) :
    retainedBackgroundMovedData V₀ B c ∈ G.carrier :=
  G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (hB c)) (hV₀ c)

/-- **The layer norm of the constraint `𝔟_B` is at most `C‖B‖`** (Core `thm:background-field`(i),
the bound of the constraint of the moved data `e^{iB}V₀`): the unweighted layer norm
`retainedLinearisingLayerNorm` of the principal constraint, which the radius of
`RetainedCriticalConfigurationsConclusion` bounds, from the constraint chart
`RetainedBackgroundConstraintAt`.  It parallels upstream's `retained_background_nearby_layer_norm`,
which bounds the layer norm of the layer data instead. -/
theorem retainedLinearisingLayerNorm_retainedBackgroundConstraint_le {S : SeqDom}
    {V₀ : LBond S → GLN} {r Ccf : ℝ} (hCcf : 0 ≤ Ccf)
    (hChart : RetainedBackgroundConstraintAt V₀ r Ccf) {Y : LBond S → Mat} (hY : ‖Y‖ ≤ r) :
    retainedLinearisingLayerNorm Set.univ (fun _ ↦ 1)
        (fun c ↦ retainedBackgroundConstraint V₀ Y c.val) ≤ Ccf * ‖Y‖ := by
  refine Real.sSup_le ?_ (mul_nonneg hCcf (norm_nonneg Y))
  rintro z ⟨c, rfl⟩
  simpa [retainedAverageLayerWeight] using (hChart.2.1 Y hY).2.2 c.val

/-- **The base of the background field** (Core, `thm:background-field`, the hypotheses on `V₀` and
`U₀`): the data `V₀` take their values in `G` and are regular with the constant `ε ≥ 0`, and `U₀`
is a minimal configuration for them in the class `𝔘(a^v_0)` (`MinimalField`) which, as
`thm:minimiser`(i) gives, is critical and lies in `𝔘(B₃ε)`.  At the numbers of
`exists_backgroundField` every regular datum has such a configuration (upstream's
`RetainedStepExistence`). -/
structure IsBackgroundBase (S : SeqDom) (hG : G.LieInput) (aV0 B₃ ε : ℝ) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S)) : Prop where
  /-- The constant of the data is nonnegative. -/
  nonneg : 0 ≤ ε
  /-- The data are regular with the constant `ε`. -/
  regularData : RegularData S V₀ ε
  /-- The data take their values in `G`. -/
  mem_carrier : ∀ c, V₀ c ∈ G.carrier
  /-- `U₀ ∈ 𝔘(B₃ε)` (`thm:minimiser`(i)). -/
  regularField : RegularField S hG U₀ (B₃ * ε)
  /-- `U₀` is minimal for `V₀` in the class `𝔘(a^v_0)`. -/
  minimalField : MinimalField S hG aV0 V₀ U₀
  /-- `U₀` is critical (`thm:minimiser`(i)). -/
  criticalField : CriticalField S hG U₀

/-- Regular data are regular with every larger constant. -/
theorem RegularData.mono {S : SeqDom} {V : LBond S → GLN} {ε ε' : ℝ} (h : RegularData S V ε)
    (hε : ε ≤ ε') : RegularData S V ε' :=
  fun j μ ν x hx ↦ (h j μ ν x hx).trans hε

/-- A base with the constant `ε` is a base with every larger constant, for `B₃ ≥ 0`. -/
theorem IsBackgroundBase.mono {S : SeqDom} {hG : G.LieInput} {aV0 B₃ ε ε' : ℝ}
    {V₀ : LBond S → GLN} {U₀ : Config N (SequenceAverages.N0 S)}
    (h : IsBackgroundBase S hG aV0 B₃ ε V₀ U₀) (hB₃ : 0 ≤ B₃) (hε : ε ≤ ε') :
    IsBackgroundBase S hG aV0 B₃ ε' V₀ U₀ :=
  ⟨h.nonneg.trans hε, h.regularData.mono hε, h.mem_carrier,
    retained_regularField_mono hG S U₀ (mul_le_mul_of_nonneg_left hε hB₃) h.regularField,
    h.minimalField, h.criticalField⟩

/-- **The existence of the minimiser, with its orbit, on one sequence** (Core `thm:minimiser`(i),
(ii)): for all data with values in `G`, regular with a constant `ε ∈ [0, a^v_1]`, there is a
configuration `U` in `𝔘(B₃ε)`, minimal for them in the class `𝔘(a^v_0)` and critical, and every
regular critical configuration of them in `𝔘(a^v_0)` is a `G`-valued gauge transform of `U` which
fixes the determining sites.  This is the clause of upstream's `RetainedStepExistence` on one
sequence. -/
def RetainedStepExistenceAt (hG : G.LieInput) (S : SeqDom) (aV0 aV1 B₃ : ℝ) : Prop :=
  ∀ (V : LBond S → GLN) (ε : ℝ), (∀ c, V c ∈ G.carrier) → 0 ≤ ε → ε ≤ aV1 → RegularData S V ε →
    ∃ U : Config N (SequenceAverages.N0 S), RegularField S hG U (B₃ * ε) ∧
      MinimalField S hG aV0 V U ∧ CriticalField S hG U ∧
      ∀ W ∈ DataFibre S G V, RegularField S hG W aV0 → CriticalField S hG W →
        ∃ u : Site (SequenceAverages.N0 S) → GLN, (∀ x, u x ∈ G.carrier) ∧
          RetainedAxialRepresentative.FixesDetermining S u ∧ W = U.gauge u

/-- **Regular data have a base** (Core `thm:minimiser`(i)): data with values in `G`, regular with
a constant `ε ∈ [0, a^v_1]`, have a minimal configuration which makes them a base
(`IsBackgroundBase`). -/
theorem RetainedStepExistenceAt.exists_isBackgroundBase {hG : G.LieInput} {S : SeqDom}
    {aV0 aV1 B₃ : ℝ} (h : RetainedStepExistenceAt hG S aV0 aV1 B₃) {V : LBond S → GLN} {ε : ℝ}
    (hV : ∀ c, V c ∈ G.carrier) (hε : 0 ≤ ε) (hεa : ε ≤ aV1) (hreg : RegularData S V ε) :
    ∃ U₀, IsBackgroundBase S hG aV0 B₃ ε V U₀ := by
  obtain ⟨U₀, hUreg, hUmin, hUcrit, -⟩ := h V ε hV hε hεa hreg
  exact ⟨U₀, hε, hreg, hV, hUreg, hUmin, hUcrit⟩

variable [NeZero N]

/-! ### The field norm of the Landau theorems -/

/-- The field norm of upstream's Landau theorems vanishes at `0`. -/
@[simp]
theorem landauFieldNorm_zero {S : SeqDom} (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ)
    (hw : ∀ p, 0 ≤ w p) : landauFieldNorm V w 0 = 0 := by
  refine le_antisymm ?_ (landauFieldNorm_nonneg V w hw 0)
  simpa using landauFieldNorm_smul_le V w 0 0

/-- **The sublevel sets of the unweighted field norm are neighbourhoods of `0`**: the norm is
continuous (`landauFieldNorm_one_continuous`) and vanishes at `0`. -/
theorem setOf_landauFieldNorm_lt_mem_nhds {S : SeqDom} (V : Config N (SequenceAverages.N0 S))
    {a : ℝ} (ha : 0 < a) :
    {A : Form1 N (SequenceAverages.N0 S) | landauFieldNorm V (fun _ ↦ 1) A < a} ∈ 𝓝 0 :=
  (landauFieldNorm_one_continuous V).continuousAt.preimage_mem_nhds
    (by rw [landauFieldNorm_zero V _ fun _ ↦ zero_le_one]; exact Iio_mem_nhds ha)

/-! ### Landau critical fields -/

/-- **A Landau critical field of the moved data `e^{iB}V₀` at the base `U₀`** (Core,
`thm:background-field`(ii) with `thm:critical`(i): the defining properties of the fluctuation
`𝓗(𝔟_B)` at real `B`): the form `A` takes its values in `𝔤`, it is in the Landau gauge of `U₀`
(`InLandauGauge`, `R D^* A = 0`), the configuration `e^{ia₀A}U₀` is critical, and the relative
average `X(A) = QA + 𝖢(A)` of `A` at `U₀` (`relativeAverage`) is the constraint `𝔟_B` of the moved
data (`retainedBackgroundConstraint`). -/
structure LandauCriticalField (S : SeqDom) (hG : G.LieInput) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S)) (B : LBond S → Mat)
    (A : Form1 N (SequenceAverages.N0 S)) : Prop where
  /-- `A` takes its values in `𝔤`. -/
  mem_lie : ∀ μ x, A μ x ∈ G.lie
  /-- `A` is in the Landau gauge of `U₀`. -/
  inLandauGauge : InLandauGauge S hG Set.univ U₀ A
  /-- `e^{ia₀A}U₀` is critical. -/
  criticalField : CriticalField S hG (AverageHolo.moveC U₀ (aC S • A))
  /-- The relative average of `A` is the constraint `𝔟_B`. -/
  relativeAverage_eq : relativeAverage S U₀ A = retainedBackgroundConstraint V₀ B

/-- **A Landau critical field depends on the moved data through their constraint only.** -/
theorem LandauCriticalField.of_constraint_eq {S : SeqDom} {hG : G.LieInput} {V₀ : LBond S → GLN}
    {U₀ : Config N (SequenceAverages.N0 S)} {B B' : LBond S → Mat}
    {A : Form1 N (SequenceAverages.N0 S)} (h : LandauCriticalField S hG V₀ U₀ B A)
    (hB : retainedBackgroundConstraint V₀ B = retainedBackgroundConstraint V₀ B') :
    LandauCriticalField S hG V₀ U₀ B' A :=
  ⟨h.mem_lie, h.inLandauGauge, h.criticalField, h.relativeAverage_eq.trans hB⟩

/-- **The Landau critical fields of a reblocked sequence are those of the sequence**: the Landau
gauge, the criticality, the relative average and the constraint read the block size and the
separation of the sequence not at all. -/
theorem landauCriticalField_retainedBaseReblock_iff {S : SeqDom} {m : ℕ} (hm : m ≤ S.mM)
    (hC : RetainedBaseCells S m) {hG : G.LieInput} {V₀ : LBond S → GLN}
    {U₀ : Config N (SequenceAverages.N0 S)} {B : LBond S → Mat}
    {A : Form1 N (SequenceAverages.N0 S)} :
    LandauCriticalField (retainedBaseReblock S m hm hC) hG V₀ U₀ B A ↔
      LandauCriticalField S hG V₀ U₀ B A :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun h ↦ ⟨h.1, h.2, h.3, h.4⟩⟩

/-- **Upstream's background solution is a Landau critical field of the moved data** (Core,
`thm:background-field`(ii) from `thm:critical`(i)): if the constraint `𝔟_B` of the moved data
`e^{iB}V₀` lies in `𝔤` and its layer norm is at most the radius `a₅` of the critical
configurations at `U₀`, the first clause of `RetainedCriticalConfigurationsConclusion` at `𝔟_B` says
that `𝓗(𝔟_B)` takes its values in `𝔤`, is in the Landau gauge of `U₀`, is critical, and has the
relative average `𝔟_B`. -/
theorem landauCriticalField_retainedBackgroundSolution {T : SeqDom} {hG : G.LieInput}
    {U₀ : Config N (SequenceAverages.N0 T)} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    {d : RetainedCriticalSolutionData hG U₀ α₀ a₄ B_H C₆}
    (hd : RetainedCriticalConfigurationsConclusion d a₅ B₅) {V₀ : LBond T → GLN}
    {B : LBond T → Mat} (hb : ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie)
    (hnb : retainedLinearisingLayerNorm Set.univ (fun _ ↦ 1)
      (fun c ↦ retainedBackgroundConstraint V₀ B c.val) ≤ a₅) :
    LandauCriticalField T hG V₀ U₀ B (retainedBackgroundSolution d V₀ B) := by
  obtain ⟨-, hLie, hR, hX, hcrit, -⟩ := hd.1 _ (fun c ↦ hb c.val) hnb
  exact ⟨hLie, hR, hcrit, funext fun c ↦ congrFun hX ⟨c, Set.mem_univ _, Set.mem_univ _⟩⟩

/-- **The Landau critical field of the moved data is unique in a ball** (Core, `thm:critical`(ii)):
a Landau critical field of the moved data `e^{iB}V₀` at `U₀` whose field norm is at most the radius
`a₅` of the critical configurations is upstream's background solution `𝓗(𝔟_B)`, by the second
clause of `RetainedCriticalConfigurationsConclusion`. -/
theorem eq_retainedBackgroundSolution_of_landauCriticalField {T : SeqDom} {hG : G.LieInput}
    {U₀ : Config N (SequenceAverages.N0 T)} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    {d : RetainedCriticalSolutionData hG U₀ α₀ a₄ B_H C₆}
    (hd : RetainedCriticalConfigurationsConclusion d a₅ B₅) {V₀ : LBond T → GLN}
    {B : LBond T → Mat} {A : Form1 N (SequenceAverages.N0 T)}
    (hA : LandauCriticalField T hG V₀ U₀ B A) (hAn : landauFieldNorm U₀ (fun _ ↦ 1) A ≤ a₅) :
    A = retainedBackgroundSolution d V₀ B := by
  have h := hd.2.1 A hA.mem_lie hA.inLandauGauge hAn hA.criticalField
  rwa [show retainedLinearisingConstraint Set.univ U₀ A =
    fun c ↦ retainedBackgroundConstraint V₀ B c.val from
      funext fun c ↦ congrFun hA.relativeAverage_eq c.val] at h

/-! ### The base and the field -/

/-- **The trivial base**: the trivial data and configuration are a base with every constant
(`regularData_one`, `regular_oneC`, `minimalField_one`, `criticalField_one`). -/
theorem isBackgroundBase_one (S : SeqDom) (hG : G.LieInput) {aV0 B₃ ε : ℝ} (haV0 : 0 ≤ aV0)
    (hB₃ : 0 ≤ B₃) (hε : 0 ≤ ε) :
    IsBackgroundBase S hG aV0 B₃ ε 1 RelativeAverage.oneC :=
  ⟨hε, regularData_one S hε, fun _ ↦ G.carrier.one_mem,
    regular_oneC S hG _ (mul_nonneg hB₃ hε), minimalField_one S hG haV0, criticalField_one S hG⟩

/-- **A bounded Landau family at the base `(V₀, U₀)` on the polydisc `‖B‖_∞ ≤ r`** (Core,
`thm:background-field`(ii), `eq:background-bounds`): a family `φ(B)` of forms of the rows `B` on
the bonds of the layers which on the complex polydisc (`rowPolydiscC`) is holomorphic, in the
Landau gauge of `U₀` and bounded by `B₆‖B‖` in the norm of `eq:background-bounds`
(`backgroundFieldNorm`), with `φ(0) = 0`, and which on the real polydisc (`rowPolydisc`) is a
Landau critical field of the moved data `e^{iB}V₀`.  These are the properties of `𝓗(𝔟_B)` in
(ii), which do not involve the gauge transformation `w_B`; a background field
(`IsBackgroundFieldOn`) is one.  Its forms take their values in `𝔤^c` on the complex polydisc
(`IsBoundedLandauFamilyOn.mem_lieForms`, for a closed group). -/
structure IsBoundedLandauFamilyOn (S : SeqDom) (hG : G.LieInput) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S)) (r B₆ : ℝ)
    (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)) : Prop where
  /-- `𝓗(𝔟_B)` is holomorphic on the polydisc (ii). -/
  analyticOnNhd : AnalyticOnNhd ℂ φ (rowPolydiscC G (LBond S) r)
  /-- `𝓗(𝔟_0) = 0` (ii). -/
  map_zero : φ 0 = 0
  /-- `RD^*𝓗(𝔟_B) = 0` (ii, `eq:background-bounds`). -/
  inLandauGauge : ∀ B ∈ rowPolydiscC G (LBond S) r, InLandauGauge S hG Set.univ U₀ (φ B)
  /-- The bound of `eq:background-bounds`. -/
  norm_le : ∀ B ∈ rowPolydiscC G (LBond S) r, backgroundFieldNorm U₀ (φ B) ≤ B₆ * ‖B‖
  /-- At real `B`, `𝓗(𝔟_B)` is a Landau critical field of the moved data (ii). -/
  landauCriticalField : ∀ B ∈ rowPolydisc G (LBond S) r, LandauCriticalField S hG V₀ U₀ B (φ B)

/-- A bounded Landau family on a polydisc is one on every smaller polydisc, with every larger
constant. -/
theorem IsBoundedLandauFamilyOn.mono {S : SeqDom} {hG : G.LieInput} {V₀ : LBond S → GLN}
    {U₀ : Config N (SequenceAverages.N0 S)} {r r' B₆ B₆' : ℝ}
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)}
    (h : IsBoundedLandauFamilyOn S hG V₀ U₀ r B₆ φ) (hr : r' ≤ r) (hB : B₆ ≤ B₆') :
    IsBoundedLandauFamilyOn S hG V₀ U₀ r' B₆' φ where
  analyticOnNhd := h.analyticOnNhd.mono (rowPolydiscC_mono hr)
  map_zero := h.map_zero
  inLandauGauge B hB := h.inLandauGauge B (rowPolydiscC_mono hr hB)
  norm_le B hB' := (h.norm_le B (rowPolydiscC_mono hr hB')).trans
    (mul_le_mul_of_nonneg_right hB (norm_nonneg B))
  landauCriticalField B hB := h.landauCriticalField B (rowPolydisc_mono hr hB)

/-- **A bounded Landau family of a reblocked sequence is one of the sequence**: the holomorphy,
the Landau gauge, the norms and `φ(0) = 0` read the block size not at all, and the Landau critical
fields are those of the sequence (`landauCriticalField_retainedBaseReblock_iff`). -/
theorem IsBoundedLandauFamilyOn.of_retainedBaseReblock {S : SeqDom} {m : ℕ} {hm : m ≤ S.mM}
    {hC : RetainedBaseCells S m} {hG : G.LieInput} {V₀ : LBond S → GLN}
    {U₀ : Config N (SequenceAverages.N0 S)} {r B₆ : ℝ}
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)}
    (h : IsBoundedLandauFamilyOn (retainedBaseReblock S m hm hC) hG V₀ U₀ r B₆ φ) :
    IsBoundedLandauFamilyOn S hG V₀ U₀ r B₆ φ where
  analyticOnNhd := h.analyticOnNhd
  map_zero := h.map_zero
  inLandauGauge := h.inLandauGauge
  norm_le := h.norm_le
  landauCriticalField B hB :=
    (landauCriticalField_retainedBaseReblock_iff hm hC).1 (h.landauCriticalField B hB)

/-- **A background field at the base `(V₀, U₀)` on the polydisc `‖B‖_∞ ≤ r`** (Core,
`thm:background-field`(ii)–(iv), `eq:background-bounds`, `eq:moved-minimiser`,
`eq:background-derivative`): a family `φ(B)` of forms (the fluctuation `𝓗(𝔟_B)`) and a family
`w(B)` of complex gauge transformations of the rows `B` on the bonds of the layers, such that, with
`U(B) = (e^{ia₀φ(B)}U₀)^{w(B)}`,

* on the complex polydisc (`rowPolydiscC`): `φ` and `w` are holomorphic, `φ(B)` is in the Landau
  gauge of `U₀` and bounded by `B₆‖B‖` in the norms of `eq:background-bounds`, its derivatives in
  the directions supported on one bond satisfy the bounds of (iv) with the constants `B₆`, `B'₆`,
  the rate `δ₂` and the exponent `β_b`, `w(B)` takes its values in `G^c`, and `U(B)` is in the
  axial gauge of `U₀` and has the data `e^{iB}V₀`;
* `φ(0) = 0` and `w(0) = id`;
* on the real polydisc (`rowPolydisc`): `φ(B)` is a Landau critical field of the moved data, `w(B)`
  takes its values in `G` and is admissible, the moved data are regular with the constant `ε'` (in
  the Core `C'_dε₁`), and `U(B)` is a minimal configuration for them in the class `𝔘(a^v_0)`, lies
  in `𝔘(B₃ε')` as the configuration of `thm:minimiser`(i) for them does, and is a regular critical
  configuration of them in the axial gauge of `U₀`, and the only one.

The structure has two parents: the properties of `φ` alone are those of a bounded Landau family
(`IsBoundedLandauFamilyOn`), and those of the move `(φ, w)` which do not read the data are those of
a family of moves in the Landau gauge of the whole torus (`IsLandauMoveFamilyOn`), which the
comparison of `prop:comparison` shares (`IsSupportedComparisonOn`). -/
structure IsBackgroundFieldOn (S : SeqDom) (hG : G.LieInput) (aV0 : ℝ) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S)) (r ε' B₃ B₆ B₆' δ₂ βb : ℝ)
    (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S))
    (w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → GLN) : Prop
    extends IsBoundedLandauFamilyOn S hG V₀ U₀ r B₆ φ, IsLandauMoveFamilyOn S hG Set.univ U₀ r φ w
    where
  /-- The bounds `eq:background-derivative` of the derivative in a direction supported on one
  bond (iv). -/
  derivativeBounds : ∀ B ∈ rowPolydiscC G (LBond S) r, ∀ (c' : LBond S) (ΔB : LBond S → Mat),
    (∀ c, ΔB c ∈ G.lieC) → (∀ c, c ≠ c' → ΔB c = 0) →
      RetainedBackgroundDerivativeBounds U₀ c' δ₂ βb B₆ B₆' ‖ΔB‖ (fderiv ℂ φ B ΔB)
  /-- `M^j(U(B))(c) = V_B(c)` on the bonds of the layers (iii). -/
  layerData_eq : ∀ B ∈ rowPolydiscC G (LBond S) r,
    layerData S ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B)) =
      retainedBackgroundMovedData V₀ B
  /-- At real `B`, the moved data are regular with the constant `ε'` (iii). -/
  regularData : ∀ B ∈ rowPolydisc G (LBond S) r,
    RegularData S (retainedBackgroundMovedData V₀ B) ε'
  /-- At real `B`, `U(B)` is a minimal configuration for the moved data (iii). -/
  minimalField : ∀ B ∈ rowPolydisc G (LBond S) r,
    MinimalField S hG aV0 (retainedBackgroundMovedData V₀ B)
      ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B))
  /-- At real `B`, `U(B) ∈ 𝔘(B₃ε')` (iii, `thm:minimiser`(i) for the moved data). -/
  regularField : ∀ B ∈ rowPolydisc G (LBond S) r,
    RegularField S hG ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B)) (B₃ * ε')
  /-- At real `B`, `U(B)` is a regular critical configuration of the moved data in the axial
  gauge of `U₀` (iii). -/
  axialCriticalField : ∀ B ∈ rowPolydisc G (LBond S) r,
    AxialCriticalField S hG aV0 (retainedBackgroundMovedData V₀ B) U₀
      ((AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B))
  /-- At real `B`, `U(B)` is the only regular critical configuration of the moved data in the
  axial gauge of `U₀` (iii, with `thm:minimiser`(ii) and `lem:axial-representative`). -/
  eq_of_axialCriticalField : ∀ B ∈ rowPolydisc G (LBond S) r,
    ∀ W, AxialCriticalField S hG aV0 (retainedBackgroundMovedData V₀ B) U₀ W →
      W = (AverageHolo.moveC U₀ (aC S • φ B)).gauge (w B)

/-- **A background field of a reblocked sequence is one of the sequence**: the Landau gauge, the
norms, the derivative bounds, the averages, the axial gauge and the variational problem read the
block size and the separation of the sequence not at all, and the Landau critical fields and the
admissible transformations and the axial critical configurations are those of the sequence
(`landauCriticalField_retainedBaseReblock_iff`, `admissible_retainedBaseReblock_iff`,
`axialCriticalField_retainedBaseReblock_iff`). -/
theorem IsBackgroundFieldOn.of_retainedBaseReblock {S : SeqDom} {m : ℕ} {hm : m ≤ S.mM}
    {hC : RetainedBaseCells S m} {hG : G.LieInput} {aV0 r ε' B₃ B₆ B₆' δ₂ βb : ℝ}
    {V₀ : LBond S → GLN} {U₀ : Config N (SequenceAverages.N0 S)}
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)}
    {w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → GLN}
    (h : IsBackgroundFieldOn (retainedBaseReblock S m hm hC) hG aV0 V₀ U₀ r ε' B₃ B₆ B₆' δ₂ βb φ
      w) :
    IsBackgroundFieldOn S hG aV0 V₀ U₀ r ε' B₃ B₆ B₆' δ₂ βb φ w :=
  { h.toIsBoundedLandauFamilyOn.of_retainedBaseReblock,
    h.toIsLandauMoveFamilyOn.of_retainedBaseReblock with
    derivativeBounds := h.derivativeBounds
    layerData_eq := h.layerData_eq
    regularData := h.regularData
    minimalField := h.minimalField
    regularField := h.regularField
    axialCriticalField B hB :=
      (axialCriticalField_retainedBaseReblock_iff hm hC).1 (h.axialCriticalField B hB)
    eq_of_axialCriticalField B hB W hW :=
      h.eq_of_axialCriticalField B hB W ((axialCriticalField_retainedBaseReblock_iff hm hC).2 hW) }

/-- **The regular critical configurations of the moved data lie in `𝔘(B₃ε')`** (Core
`thm:background-field`(iii)): at real `B` in the polydisc, the moved data are regular with the
constant `ε'`, and every regular critical configuration of them in the axial gauge of `U₀` is the
moved minimiser `U(B)` (`eq_of_axialCriticalField`), hence lies in `𝔘(B₃ε')` (`regularField`).
This reads no choice of the field. -/
theorem IsBackgroundFieldOn.regularField_of_axialCriticalField {S : SeqDom} {hG : G.LieInput}
    {aV0 r ε' B₃ B₆ B₆' δ₂ βb : ℝ} {V₀ : LBond S → GLN} {U₀ : Config N (SequenceAverages.N0 S)}
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)}
    {w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → GLN}
    (h : IsBackgroundFieldOn S hG aV0 V₀ U₀ r ε' B₃ B₆ B₆' δ₂ βb φ w) :
    ∀ B ∈ rowPolydisc G (LBond S) r, RegularData S (retainedBackgroundMovedData V₀ B) ε' ∧
      ∀ W, AxialCriticalField S hG aV0 (retainedBackgroundMovedData V₀ B) U₀ W →
        RegularField S hG W (B₃ * ε') :=
  fun B hB ↦ ⟨h.regularData B hB, fun W hW ↦ h.eq_of_axialCriticalField B hB W hW ▸
    h.regularField B hB⟩

/-- **The regular critical configurations of regular data lie in `𝔘(B₃ε)`** (Core
`thm:minimiser`(i), (ii)): for a connected group (`G ⊆ G^c`), every critical configuration in
`𝔘(a^v_0)` with the data of a regular datum with the constant `ε ∈ [0, a^v_1]` is a `G`-valued
gauge transform of the minimiser, so it lies in `𝔘(B₃ε)` (`RegularField.gauge`).  Upstream's
supported analogue is `RetainedSupportedMinimalOrbitAt.regular_of_critical`. -/
theorem RetainedStepExistenceAt.regularField_of_criticalField {hG : G.LieInput} {S : SeqDom}
    {aV0 aV1 B₃ : ℝ} (h : RetainedStepExistenceAt hG S aV0 aV1 B₃)
    (hComplex : G.carrier ≤ G.complexified) {V : LBond S → GLN} {ε : ℝ}
    (hV : ∀ c, V c ∈ G.carrier) (hε : 0 ≤ ε) (hεa : ε ≤ aV1) (hreg : RegularData S V ε)
    {W : Config N (SequenceAverages.N0 S)} (hW : W ∈ DataFibre S G V)
    (hWreg : RegularField S hG W aV0) (hWcrit : CriticalField S hG W) :
    RegularField S hG W (B₃ * ε) := by
  obtain ⟨U, hUreg, -, -, horb⟩ := h V ε hV hε hεa hreg
  obtain ⟨u, hu, -, rfl⟩ := horb W hW hWreg hWcrit
  exact hUreg.gauge hComplex u hu

/-- **Upstream's conclusion gives a background field** (Core `thm:background-field`(ii)–(iv)): if
upstream's background-field conclusion `RetainedBackgroundFieldAt` holds at `(V₀, U₀)` with the
radius `C_dε ≥ 0`, the critical configurations at `U₀` have the radius `a₅ ≥ C_cfC_dε`, the
constraints `𝔟_B` of the real rows `B` of the polydisc lie in `𝔤`, and the regular critical
configurations of moved data regular with the constant `C'_dε` lie in `𝔘(B₃C'_dε)` (as they do by
`thm:minimiser`(i), (ii): they are gauge transforms of the minimiser), then upstream's background
solution and its principal admissible transformation are a background field on the polydisc
(`IsBackgroundFieldOn`).  The Landau critical fields are
`landauCriticalField_retainedBackgroundSolution`; the rest is upstream's conclusion. -/
theorem isBackgroundFieldOn_retainedBackgroundSolution {T : SeqDom} {hG : G.LieInput}
    {U₀ : Config N (SequenceAverages.N0 T)} {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}
    {d : RetainedCriticalSolutionData hG U₀ α₀ a₄ B_H C₆}
    (hd : RetainedCriticalConfigurationsConclusion d a₅ B₅) {V₀ : LBond T → GLN}
    {ε aV0 B₃ C_d C_d' Ccf B₆ B₆' δ₂ βb : ℝ}
    (h : RetainedBackgroundFieldAt d V₀ ε aV0 C_d C_d' Ccf B₆ B₆' δ₂ βb) (hr : 0 ≤ C_d * ε)
    (hCcf : 0 ≤ Ccf) (ha₅ : Ccf * (C_d * ε) ≤ a₅)
    (hb : ∀ B ∈ rowPolydisc G (LBond T) (C_d * ε),
      ∀ c, retainedBackgroundConstraint V₀ B c ∈ G.lie)
    (hreg : ∀ B ∈ rowPolydisc G (LBond T) (C_d * ε),
      RegularData T (retainedBackgroundMovedData V₀ B) (C_d' * ε) →
      ∀ W ∈ DataFibre T G (retainedBackgroundMovedData V₀ B), RegularField T hG W aV0 →
        CriticalField T hG W → RegularField T hG W (B₃ * (C_d' * ε))) :
    IsBackgroundFieldOn T hG aV0 V₀ U₀ (C_d * ε) (C_d' * ε) B₃ B₆ B₆' δ₂ βb
      (retainedBackgroundSolution d V₀)
      (fun D ↦ principalAdmissibleTransformation T .mean U₀
        (AverageHolo.moveC U₀ (aC T • retainedBackgroundSolution d V₀ D))) := by
  obtain ⟨hChart, hφ0, hAt⟩ := h
  have h0 := zero_mem_rowPolydiscC (G := G) (ι := LBond T) hr
  -- the bounded Landau family: upstream's conclusion, and the Landau critical fields at real `B`
  have hfam : IsBoundedLandauFamilyOn T hG V₀ U₀ (C_d * ε) B₆ (retainedBackgroundSolution d V₀) :=
    { analyticOnNhd := fun B hB ↦ (hAt B hB.1 hB.2).1
      map_zero := hφ0
      inLandauGauge := fun B hB ↦ (hAt B hB.1 hB.2).2.2.1
      norm_le := fun B hB ↦ (hAt B hB.1 hB.2).2.2.2.1
      landauCriticalField := fun B hB ↦ landauCriticalField_retainedBackgroundSolution hd (hb B hB)
        ((retainedLinearisingLayerNorm_retainedBackgroundConstraint_le hCcf hChart hB.2).trans
          ((mul_le_mul_of_nonneg_left hB.2 hCcf).trans ha₅)) }
  refine { hfam with
    gauge_zero := (hAt 0 h0.1 h0.2).2.2.2.2.2.1 rfl
    derivativeBounds := fun B hB ↦ ?der
    analyticOnNhd_gauge := fun x B hB ↦ ?wan
    gauge_mem_complexified := fun B hB ↦ ?wC
    inAxialGauge := fun B hB ↦ ?ax
    layerData_eq := fun B hB ↦ ?lay
    gauge_mem_carrier := fun B hB ↦ ?w
    admissible := fun B hB ↦ ?adm
    regularData := fun B hB ↦ ?regB
    minimalField := fun B hB ↦ ?min
    regularField := fun B hB ↦ ?reg
    axialCriticalField := fun B hB ↦ ?crit
    eq_of_axialCriticalField := fun B hB ↦ ?uniq }
  all_goals
    have hBC : B ∈ rowPolydiscC G (LBond T) (C_d * ε) := by
      first | exact hB | exact rowPolydisc_subset_rowPolydiscC hB
    obtain ⟨-, -, -, -, hwan, -, hwC, hax, hlay, hreal, hder⟩ := hAt B hBC.1 hBC.2
  case der => exact hder
  case wan => exact hwan x
  case wC => exact hwC
  case ax => exact hax
  case lay => exact hlay
  all_goals obtain ⟨hw, hadm, hregB, hmin, hcrit, huniq⟩ := hreal hB.1
  case w => exact hw
  case adm => exact hadm
  case regB => exact hregB
  case min => exact hmin
  case reg => exact hreg B hB hregB _ hmin.1 hmin.2.1 hcrit
  case crit => exact ⟨hmin.1, hmin.2.1, hcrit, hax⟩
  case uniq =>
    exact fun W hW ↦ huniq W hW.mem_dataFibre hW.regularField hW.criticalField hW.inAxialGauge

/-- **The background field at a regular base** (Core, `thm:background-field`(i)–(iv), with
`thm:critical`(ii) for the uniqueness of the fluctuation and `thm:minimiser`(i) for the existence
of the base): for a closed connected group, every `L`, every exponent `β_d ∈ (0, 1)` and every
`δ_max > 0` there are numbers `M_c`, `a^v_0 > 0`, `a^v_1 > 0`, `B₃ ≥ 1`, `C_d ≥ 1`,
`C'_d ≥ 1 + 4C_d`, `C_cf > 0`, `B₆, B'₆ ≥ 0`, `δ₂ ∈ (0, δ_max]` and `a₅ > 0` such that on every
sequence with `L`, block size `M = L^{m_M} ≥ M_c` and `R ≥ 27`,

* every datum with values in `G`, regular with a constant `ε ∈ [0, a^v_1]`, has a minimal
  configuration `U₀` which makes it a base (`IsBackgroundBase`, `thm:minimiser`(i));
* at every base `(V₀, U₀)` with a constant `ε` with `C'_dε ≤ a^v_1`:
  * (i) the constraint `𝔟_B` of the moved data is defined and holomorphic on `‖B‖ ≤ C_dε`,
    vanishes at `B = 0`, satisfies `a_j‖𝔟_B(c)‖ ≤ C_cf‖B‖`, and is local
    (`RetainedBackgroundConstraintAt`);
  * (ii)–(iv) there is a background field `(φ, w)` on the polydisc `‖B‖ ≤ C_dε`, with the moved
    data regular with the constant `C'_dε` and the moved minimiser in `𝔘(B₃C'_dε)` at real `B`,
    and the exponent `β_b = (1 + β_d)/2` (`IsBackgroundFieldOn`);
  * `φ(B)` is the only Landau critical field of the moved data with field norm at most `a₅`, for
    every real `B` with `‖B‖ ≤ C_dε` (`thm:critical`(ii)).

This is upstream's `retained_step_background` (its `retained_background_field` with the existence of
the minimiser for the same numbers) on the sequence reblocked with a fixed block size, with
`φ = 𝓗(𝔟_B)` upstream's `retainedBackgroundSolution` and `w` its principal admissible
transformation.  The threshold `a^v_1` is upstream's, made smaller so that at real `B` the
constraint `𝔟_B` lies in `𝔤` (`retained_nearby_critical_data_chart`) and in the ball of the
critical configurations, which gives `LandauCriticalField`
(`landauCriticalField_retainedBackgroundSolution`).  The moved minimiser `U(B)` is a regular
critical configuration of the moved data, hence a `G`-valued gauge transform of their minimiser
(the orbit clause of upstream's existence of the minimiser), which lies in `𝔘(B₃C'_dε)`.

The numbers `a^v_0`, `B₃` are those of upstream's existence of the minimiser.  Identifying them,
and the minimal configuration `U₀`, with the numbers `K.a₀v`, `K.B₃` and the minimiser of our
`MinimiserConstants` (`MinimiserConstants.IsMinimalOrbit`, `Core/Minimiser.lean`) needs a bridge
which is not made here. -/
theorem exists_backgroundField (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) {βd δMax : ℝ} (hβd : 0 < βd)
    (hβd' : βd < 1) (hδMax : 0 < δMax) :
    ∃ (Mc : ℕ) (aV0 aV1 B₃ C_d C_d' Ccf B₆ B₆' δ₂ a₅ : ℝ), 0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧
      1 ≤ C_d ∧ 1 + 4 * C_d ≤ C_d' ∧ 0 < Ccf ∧ 0 ≤ B₆ ∧ 0 ≤ B₆' ∧ 0 < δ₂ ∧ δ₂ ≤ δMax ∧ 0 < a₅ ∧
      ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → 27 ≤ S.R →
      (∀ (V₀ : LBond S → GLN) (ε : ℝ), (∀ c, V₀ c ∈ G.carrier) → 0 ≤ ε → ε ≤ aV1 →
        RegularData S V₀ ε → ∃ U₀, IsBackgroundBase S hG aV0 B₃ ε V₀ U₀) ∧
      ∀ ⦃V₀ : LBond S → GLN⦄ ⦃U₀ : Config N (SequenceAverages.N0 S)⦄ ⦃ε : ℝ⦄,
        C_d' * ε ≤ aV1 → IsBackgroundBase S hG aV0 B₃ ε V₀ U₀ →
        RetainedBackgroundConstraintAt V₀ (C_d * ε) Ccf ∧
        ∃ (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S))
          (w : (LBond S → Mat) → Site (SequenceAverages.N0 S) → GLN),
          IsBackgroundFieldOn S hG aV0 V₀ U₀ (C_d * ε) (C_d' * ε) B₃ B₆ B₆' δ₂ ((1 + βd) / 2) φ
            w ∧
          ∀ B ∈ rowPolydisc G (LBond S) (C_d * ε), ∀ A, LandauCriticalField S hG V₀ U₀ B A →
            landauFieldNorm U₀ (fun _ ↦ 1) A ≤ a₅ → A = φ B := by
  -- the constants of upstream's theorem depend on `L` only, through a sequence with `L`
  by_cases hT : ∃ T : SeqDom, T.L = L
  swap
  · exact ⟨0, 1, 1, 1, 1, 5, 1, 0, 0, δMax, 1, one_pos, one_pos, le_rfl, le_rfl, by norm_num,
      one_pos, le_rfl, le_rfl, hδMax, le_rfl, one_pos, fun S hL ↦ absurd ⟨S, hL⟩ hT⟩
  obtain ⟨T, rfl⟩ := hT
  obtain ⟨m₁, R₂, aV0, aV1, B₃, Cpf, a₄, B_H, C₆, a₅, B₅, haV0, -, hB₃, ha₅, hthm, mOld,
      RMin, hEx⟩ := retained_step_background T hG hGc hconn hβd hβd' hδMax
  obtain ⟨C_d, C_d', Ccf, B₆, B₆', aV1', δ₂, hCd, hCd', hCcf, hB₆, hB₆', haV1', haV1'le, hδ₂,
      hδ₂le, hR₂, hthm⟩ := hthm
  have hL3 := T.three_le_L
  obtain ⟨cRef, rData, hcRef, hrData, hData⟩ :=
    retained_nearby_critical_data_chart hG hGc (SequenceAverages.hS T) (by
      change 1 ≤ (T.L - 1) / 2; omega)
  have hCd0 : 0 < C_d := by linarith
  have hCd'0 : 0 < C_d' := by linarith
  -- the threshold: upstream's, with the conditions of the critical configurations and the chart
  set t := min (aV1' / C_d') (min (a₅ / (Ccf * C_d)) (min (rData / (Ccf * C_d)) (cRef / B₃)))
  have ht : 0 < t := lt_min (div_pos haV1' hCd'0) (lt_min (div_pos ha₅ (by positivity))
    (lt_min (div_pos hrData (by positivity)) (div_pos hcRef (by linarith))))
  -- a fixed block size `L^{m''}` above upstream's thresholds `L R₂ L^{m₁}` and `L^{mOld}`
  have hL1 : 1 < T.L := by omega
  set m'' := max m₁ mOld + 1 + R₂
  have hthr : T.L * R₂ * T.L ^ m₁ ≤ T.L ^ m'' := by
    have h := (Nat.lt_pow_self hL1 : R₂ < T.L ^ R₂).le
    calc T.L * R₂ * T.L ^ m₁ = T.L ^ (m₁ + 1) * R₂ := by ring
      _ ≤ T.L ^ (m₁ + 1) * T.L ^ R₂ := Nat.mul_le_mul_left _ h
      _ ≤ T.L ^ (max m₁ mOld + 1) * T.L ^ R₂ :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_right T.Lpos (by omega))
      _ = T.L ^ m'' := by rw [← pow_add]
  refine ⟨T.L ^ (m'' + RMin + 3), aV0, C_d' * t, B₃, C_d, C_d', Ccf, B₆, B₆', δ₂, a₅, haV0,
    mul_pos hCd'0 ht, hB₃, hCd, hCd', hCcf, hB₆, hB₆', hδ₂, hδ₂le, ha₅, fun S hL hMc hR ↦ ?_⟩
  have hm'' : m'' + RMin + 3 ≤ S.mM := by
    rw [hL] at hMc
    exact (Nat.pow_le_pow_iff_right hL1).1 hMc
  -- upstream's theorems on the sequence reblocked with the block size `L^{m''}`
  set S'' := WalkLocal.retainedBaseReblock S m'' (by omega)
    (WalkLocal.retained_base_cells (show m'' ≤ S.mM by omega))
  have hpow : S.L ^ RMin ≤ S''.R := by
    change S.L ^ RMin ≤ S.R * S.L ^ (S.mM - m'')
    calc S.L ^ RMin ≤ S.L ^ (S.mM - m'') := Nat.pow_le_pow_right S.Lpos (by omega)
      _ ≤ _ := Nat.le_mul_of_pos_left _ S.one_le_R
  have hR'' : 27 ≤ S''.R :=
    hR.trans (Nat.le_mul_of_pos_right _ (pow_pos (by rw [hL]; omega) _))
  have hRMin : RMin ≤ S''.R := (Nat.lt_pow_self (by rw [hL]; omega)).le.trans hpow
  have hWalk : 10 * S''.L ^ S''.mM < S''.L ^ S''.mT :=
    S.ten_mul_pow_lt_pow_mT (m := m'') (Nat.pow_le_pow_right S.Lpos (by omega))
  have hm₁ : m₁ ≤ m'' := by omega
  have hthr' : S''.L * R₂ * S''.L ^ m₁ ≤ S''.L ^ S''.mM := by
    change S.L * R₂ * S.L ^ m₁ ≤ S.L ^ m''; rwa [hL]
  have hEx'' : RetainedStepExistenceAt hG S'' aV0 aV1 B₃ :=
    (hEx S'' hL (by change mOld ≤ m''; omega) hRMin hWalk).2
  have hCt : C_d' * t ≤ aV1' := by
    have : t ≤ aV1' / C_d' := min_le_left _ _
    rwa [le_div_iff₀ hCd'0, mul_comm] at this
  refine ⟨fun V₀ ε hV hε₀ hε hreg ↦ ?_, fun V₀ U₀ ε hε hbase ↦ ?_⟩
  · -- the existence of the minimiser
    obtain ⟨U₀, h⟩ := hEx''.exists_isBackgroundBase hV hε₀ ((hε.trans hCt).trans haV1'le) hreg
    exact ⟨U₀, h.nonneg, h.regularData, h.mem_carrier, h.regularField, h.minimalField,
      h.criticalField⟩
  -- the conditions on `ε`
  have hεt : ε ≤ t := le_of_mul_le_mul_left hε hCd'0
  have hε₀ := hbase.nonneg
  have hεV : C_d' * ε ≤ aV1' := by
    have := (hεt.trans (min_le_left _ _))
    rwa [le_div_iff₀ hCd'0, mul_comm] at this
  have hεcf : ∀ {a : ℝ}, ε ≤ a / (Ccf * C_d) → Ccf * (C_d * ε) ≤ a := fun h ↦ by
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hεa₅ : Ccf * (C_d * ε) ≤ a₅ := hεcf ((hεt.trans (min_le_right _ _)).trans (min_le_left _ _))
  have hεr : Ccf * (C_d * ε) ≤ rData :=
    hεcf (((hεt.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _))
  have hεc : B₃ * ε ≤ cRef := by
    have := ((hεt.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith), mul_comm] at this
  obtain ⟨d, hConcl, hAt⟩ := hthm S'' hL hm₁ hthr' hR'' hWalk V₀ U₀ ε hε₀ hεV hbase.regularData
    hbase.mem_carrier hbase.regularField hbase.minimalField hbase.criticalField
  have hChart := hAt.1
  -- the constraint `𝔟_B` of real rows lies in `𝔤`, by the data chart on the sequence `S''`
  have hRM'' : 2 * S''.L ≤ S''.R * S''.L ^ S''.mM := by
    have : S.L ≤ S.L ^ m'' := Nat.le_self_pow (by omega) _
    change 2 * S.L ≤ S''.R * S.L ^ m''
    nlinarith
  have hSize := nearby_level_size S'' (by change 2 ≤ m''; omega) hWalk
  have hVU : layerData S'' U₀ = V₀ := hbase.minimalField.1.2
  have hb : ∀ B ∈ rowPolydisc G (LBond S'') (C_d * ε),
      ∀ c, retainedBackgroundConstraint (S := S'') V₀ B c ∈ G.lie := by
    rintro B ⟨hB, hBr⟩
    have hV := retainedBackgroundMovedData_mem_carrier (S := S'') hbase.mem_carrier hB
    have hN := (retained_background_nearby_layer_norm (S := S'') V₀ hCcf.le hChart B hBr).trans
      ((mul_le_mul_of_nonneg_left hBr hCcf.le).trans hεr)
    obtain ⟨hEq, -, hLie⟩ := hData S'' (by change (S.L - 1) / 2 = (T.L - 1) / 2; rw [hL]) hSize
      hRM'' U₀ (B₃ * ε) (by positivity) hεc hbase.regularField _ hV
      (by rw [hVU]; exact (hChart.2.1 B hBr).1.1) (by rw [hVU]; exact hN)
    rw [hVU] at hEq hLie
    intro c
    change principalConstraintField S'' _ V₀ c ∈ G.lie
    rw [congrFun hEq c]
    exact hLie c
  -- the regular critical configurations of the moved data are `G`-valued gauge transforms of their
  -- minimiser, which lies in `𝔘(B₃C'_dε)`
  have hreg : ∀ B ∈ rowPolydisc G (LBond S'') (C_d * ε),
      RegularData S'' (retainedBackgroundMovedData V₀ B) (C_d' * ε) →
      ∀ W ∈ DataFibre S'' G (retainedBackgroundMovedData V₀ B), RegularField S'' hG W aV0 →
        CriticalField S'' hG W → RegularField S'' hG W (B₃ * (C_d' * ε)) :=
    fun B hB hregB _ ↦ hEx''.regularField_of_criticalField
      (AverageHolo.carrier_le_complexified G hGc hconn)
      (retainedBackgroundMovedData_mem_carrier hbase.mem_carrier hB.1) (by positivity)
      (hεV.trans haV1'le) hregB
  have hField := isBackgroundFieldOn_retainedBackgroundSolution hConcl hAt
    (by positivity) hCcf.le hεa₅ hb hreg
  have hField' := (hField.of_retainedBaseReblock (S := S'')).of_retainedBaseReblock (S := S)
  refine ⟨?_, _, _, hField', fun B hB A hA hAn ↦ ?_⟩
  · exact (hChart.of_retainedBaseReblock (S := S'')).of_retainedBaseReblock (S := S)
  exact eq_retainedBackgroundSolution_of_landauCriticalField hConcl
    ((landauCriticalField_retainedBaseReblock_iff _ _).2
      ((landauCriticalField_retainedBaseReblock_iff _ _).2 hA)) hAn

/-! ### The chosen field -/

/-- **A Landau family at the base `(V₀, U₀)`** (Core, `thm:background-field`(ii)): a family `φ`
of forms of the rows on the bonds of the layers, holomorphic at `0`, with `φ(0) = 0`, such that for
the real rows `B` near `0` the form `φ(B)` is a `LandauCriticalField` of the moved data `e^{iB}V₀`.
At a base of the theorem the field of `exists_backgroundField` is one, and any two agree on the
real rows near `0` (`exists_backgroundField_spec`). -/
def IsLandauFamily (S : SeqDom) (hG : G.LieInput) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S))
    (φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)) : Prop :=
  AnalyticAt ℂ φ 0 ∧ φ 0 = 0 ∧
    ∀ᶠ B in 𝓝 0, (∀ c, B c ∈ G.lie) → LandauCriticalField S hG V₀ U₀ B (φ B)

/-- **A bounded Landau family on a polydisc of positive radius is a Landau family.** -/
theorem IsBoundedLandauFamilyOn.isLandauFamily {S : SeqDom} {hG : G.LieInput}
    {V₀ : LBond S → GLN} {U₀ : Config N (SequenceAverages.N0 S)} {r B₆ : ℝ}
    {φ : (LBond S → Mat) → Form1 N (SequenceAverages.N0 S)}
    (h : IsBoundedLandauFamilyOn S hG V₀ U₀ r B₆ φ) (hr : 0 < r) :
    IsLandauFamily S hG V₀ U₀ φ :=
  ⟨h.analyticOnNhd 0 (rowPolydisc_subset_rowPolydiscC (zero_mem_rowPolydisc hr.le)), h.map_zero,
    by filter_upwards [eventually_mem_rowPolydisc hr] with B hB hBl
       using h.landauCriticalField B (hB hBl)⟩

open scoped Classical in
/-- **The background field** of Core `thm:background-field`(ii), `eq:moved-minimiser`: chosen among
the Landau families (`IsLandauFamily`), and `0` at the bases that have none. At the bases of the
theorem the choice is unique on real rows near `0` (`exists_backgroundField_spec`). -/
def backgroundField (S : SeqDom) (hG : G.LieInput) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S)) :
    (LBond S → Mat) → Form1 N (SequenceAverages.N0 S) :=
  if h : ∃ φ, IsLandauFamily S hG V₀ U₀ φ then h.choose else 0

section
variable (S : SeqDom) (hG : G.LieInput) (V₀ : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ)
  (U₀ : Config N (SequenceAverages.N0 S))

/-- At every base: a Landau family (Core `thm:background-field`(ii)), or the zero default. -/
theorem isLandauFamily_backgroundField_or_eq_zero :
    IsLandauFamily S hG V₀ U₀ (backgroundField S hG V₀ U₀) ∨ backgroundField S hG V₀ U₀ = 0 := by
  unfold backgroundField; split
  next h => exact .inl h.choose_spec
  next => exact .inr rfl

/-- The chosen field is holomorphic at zero at every base: by Core `thm:background-field`(ii) for a
Landau family, by the zero default otherwise. -/
theorem analyticAt_backgroundField : AnalyticAt ℂ (backgroundField S hG V₀ U₀) 0 :=
  (isLandauFamily_backgroundField_or_eq_zero S hG V₀ U₀).elim (·.1) fun h ↦ h ▸ analyticAt_const

/-- The chosen field vanishes at zero at every base: by Core `thm:background-field`(ii) for a
Landau family, by the zero default otherwise. -/
theorem backgroundField_zero : backgroundField S hG V₀ U₀ 0 = 0 :=
  (isLandauFamily_backgroundField_or_eq_zero S hG V₀ U₀).elim (·.2.1) fun h ↦ congrFun h 0

/-- Real rows near zero give Lie algebra values at every base: by Core `thm:background-field`(ii)
for a Landau family, by the zero default otherwise. -/
theorem eventually_mem_lie_backgroundField :
    ∀ᶠ B in 𝓝 0, (∀ c, B c ∈ G.lie) → ∀ μ x, backgroundField S hG V₀ U₀ B μ x ∈ G.lie := by
  rcases isLandauFamily_backgroundField_or_eq_zero S hG V₀ U₀ with h | h
  · exact h.2.2.mono fun _ hB hr ↦ (hB hr).mem_lie
  · rw [h]; exact .of_forall fun _ _ _ _ ↦ G.zero_mem_lie

end

/-- **The moved configuration in the Landau gauge** `e^{ia₀𝓗(𝔟_B)}U₀` at the base `(V₀, U₀)`
(Core, `eq:moved-minimiser`): its transform by `w_B` is the minimiser of the moved data in the
axial gauge of `U₀` (`exists_backgroundField_spec`). -/
def backgroundConfig (S : SeqDom) (hG : G.LieInput) (V₀ : LBond S → GLN)
    (U₀ : Config N (SequenceAverages.N0 S)) (B : LBond S → Mat) :
    Config N (SequenceAverages.N0 S) :=
  AverageHolo.moveC U₀ (aC S • backgroundField S hG V₀ U₀ B)

/-- **The chosen background field** (Core, `thm:background-field`(ii), (iii), with
`thm:critical`(ii) and `thm:minimiser`(i)): for a closed connected group and every `L` there are
numbers `M_c`, `a^v_0 > 0`, `a^v_1 > 0`, `B₃ ≥ 1`, `C_d ≥ 1`, `C'_d ≥ 1 + 4C_d`, `B₆ ≥ 0` and
`a₅ > 0` such that on every sequence with `L`, block size `M ≥ M_c` and `R ≥ 27`,

* every datum with values in `G`, regular with a constant `ε ∈ [0, a^v_1]`, has a minimal
  configuration `U₀` which makes it a base (`IsBackgroundBase`, `thm:minimiser`(i));

and at every base `(V₀, U₀)` with a constant `ε` with `C'_dε ≤ a^v_1`,

* `backgroundField` is a Landau family (`IsLandauFamily`);
* every Landau family agrees with it on the real rows near `0`, so that it does not depend on
  the choice there;
* for the real rows `B` near `0`, `𝓗(𝔟_B)` is the only Landau critical field of the moved data
  with field norm at most `a₅` (`thm:critical`(ii));
* near `0` it reads the real rows `B` through the constraint `𝔟_B` only (Core
  `thm:background-field`(ii): `𝓗(𝔟_B)` is a function of `𝔟_B`);
* for the real rows `B` with `‖B‖ ≤ C_dε`, the moved data are regular with the constant `C'_dε`,
  and every regular critical configuration of them in the axial gauge of `U₀` (the moved minimiser)
  lies in `𝔘(B₃C'_dε)` (`thm:background-field`(iii); this clause reads no choice);
* for the real rows `B` near `0` it satisfies the bounds `eq:background-bounds` with the constant
  `B₆`, and `e^{ia₀𝓗(𝔟_B)}U₀` (`backgroundConfig`) has a transform by an admissible gauge
  transformation with values in `G` which is a minimal configuration for the moved data `e^{iB}V₀`
  in the class `𝔘(a^v_0)`, lies in `𝔘(B₃a^v_1)`, and is a regular critical configuration of them
  in the axial gauge of `U₀`, and the only one (`eq:moved-minimiser`).

All of this is `exists_backgroundField` at the constant `a^v_1/C'_d ≥ ε` (`IsBackgroundBase.mono`):
a Landau family is continuous at `0`, so its values near `0` lie in the ball of radius `a₅` of the
uniqueness. -/
theorem exists_backgroundField_spec (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) :
    ∃ (Mc : ℕ) (aV0 aV1 B₃ C_d C_d' B₆ a₅ : ℝ), 0 < aV0 ∧ 0 < aV1 ∧ 1 ≤ B₃ ∧ 1 ≤ C_d ∧
      1 + 4 * C_d ≤ C_d' ∧ 0 ≤ B₆ ∧ 0 < a₅ ∧ ∀ S : SeqDom, S.L = L → Mc ≤ S.L ^ S.mM → 27 ≤ S.R →
      (∀ (V₀ : LBond S → GLN) (ε : ℝ), (∀ c, V₀ c ∈ G.carrier) → 0 ≤ ε → ε ≤ aV1 →
        RegularData S V₀ ε → ∃ U₀, IsBackgroundBase S hG aV0 B₃ ε V₀ U₀) ∧
      ∀ ⦃V₀ : LBond S → GLN⦄ ⦃U₀ : Config N (SequenceAverages.N0 S)⦄ ⦃ε : ℝ⦄,
        C_d' * ε ≤ aV1 → IsBackgroundBase S hG aV0 B₃ ε V₀ U₀ →
        IsLandauFamily S hG V₀ U₀ (backgroundField S hG V₀ U₀) ∧
        (∀ φ, IsLandauFamily S hG V₀ U₀ φ →
          ∀ᶠ B in 𝓝 0, (∀ c, B c ∈ G.lie) → φ B = backgroundField S hG V₀ U₀ B) ∧
        (∀ᶠ B in 𝓝 0, (∀ c, B c ∈ G.lie) → ∀ A, LandauCriticalField S hG V₀ U₀ B A →
          landauFieldNorm U₀ (fun _ ↦ 1) A ≤ a₅ → A = backgroundField S hG V₀ U₀ B) ∧
        (∃ 𝒱 ∈ 𝓝 (0 : LBond S → Mat), ∀ B ∈ 𝒱, ∀ B' ∈ 𝒱, (∀ c, B c ∈ G.lie) →
          (∀ c, B' c ∈ G.lie) →
          retainedBackgroundConstraint V₀ B = retainedBackgroundConstraint V₀ B' →
            backgroundField S hG V₀ U₀ B = backgroundField S hG V₀ U₀ B') ∧
        (∀ B ∈ rowPolydisc G (LBond S) (C_d * ε),
          RegularData S (retainedBackgroundMovedData V₀ B) (C_d' * ε) ∧
          ∀ W, AxialCriticalField S hG aV0 (retainedBackgroundMovedData V₀ B) U₀ W →
            RegularField S hG W (B₃ * (C_d' * ε))) ∧
        ∀ᶠ B in 𝓝 0, (∀ c, B c ∈ G.lie) →
          backgroundFieldNorm U₀ (backgroundField S hG V₀ U₀ B) ≤ B₆ * ‖B‖ ∧
          ∃ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) ∧
            RetainedGauge.Admissible S .mean U₀ w ∧
            MinimalField S hG aV0 (retainedBackgroundMovedData V₀ B)
              ((backgroundConfig S hG V₀ U₀ B).gauge w) ∧
            RegularField S hG ((backgroundConfig S hG V₀ U₀ B).gauge w) (B₃ * aV1) ∧
            AxialCriticalField S hG aV0 (retainedBackgroundMovedData V₀ B) U₀
              ((backgroundConfig S hG V₀ U₀ B).gauge w) ∧
            ∀ W, AxialCriticalField S hG aV0 (retainedBackgroundMovedData V₀ B) U₀ W →
              W = (backgroundConfig S hG V₀ U₀ B).gauge w := by
  obtain ⟨Mc, aV0, aV1, B₃, C_d, C_d', Ccf, B₆, B₆', δ₂, a₅, haV0, haV1, hB₃, hCd, hCd', -, hB₆,
      -, -, -, ha₅, h⟩ :=
    exists_backgroundField hG hGc hconn L (βd := 1 / 2) (δMax := 1) (by norm_num) (by norm_num)
      one_pos
  have hCd'0 : 0 < C_d' := by linarith
  refine ⟨Mc, aV0, aV1, B₃, C_d, C_d', B₆, a₅, haV0, haV1, hB₃, hCd, hCd', hB₆, ha₅,
    fun S hL hMc hR ↦ ⟨(h S hL hMc hR).1, fun V₀ U₀ ε hε hbase ↦ ?_⟩⟩
  -- the regularity of the moved minimiser, from the theorem at `ε` itself
  obtain ⟨-, φ₁, w₁, hFε, -⟩ := (h S hL hMc hR).2 hε hbase
  -- the theorem at the constant `ε₀ = a^v_1/C'_d ≥ ε`, with the radius `r = C_dε₀ > 0`
  set ε₀ := aV1 / C_d'
  have hεε₀ : ε ≤ ε₀ := by rw [le_div_iff₀ hCd'0, mul_comm]; exact hε
  obtain ⟨-, φ₀, w, hF, huniq⟩ := (h S hL hMc hR).2 (le_of_eq (mul_div_cancel₀ aV1 hCd'0.ne'))
    (hbase.mono (by linarith) hεε₀)
  have hr : 0 < C_d * ε₀ := mul_pos (by linarith) (div_pos haV1 hCd'0)
  have hball : ∀ᶠ B in 𝓝 (0 : LBond S → Mat), (∀ c, B c ∈ G.lie) →
      B ∈ rowPolydisc G (LBond S) (C_d * ε₀) :=
    eventually_mem_rowPolydisc hr
  have hfam₀ : IsLandauFamily S hG V₀ U₀ φ₀ := hF.isLandauFamily hr
  -- a Landau family takes its values near `0` in the ball of the uniqueness
  have hsmall : ∀ φ, IsLandauFamily S hG V₀ U₀ φ →
      ∀ᶠ B in 𝓝 0, landauFieldNorm U₀ (fun _ ↦ 1) (φ B) ≤ a₅ := by
    rintro φ ⟨hφa, hφ0, -⟩
    have ht : Tendsto φ (𝓝 0) (𝓝 0) := by
      simpa only [hφ0] using hφa.continuousAt.tendsto
    filter_upwards [ht.eventually (setOf_landauFieldNorm_lt_mem_nhds U₀ ha₅)] with B hB
      using hB.le
  -- every Landau family is `φ₀` on the real rows near `0`
  have hagree : ∀ φ, IsLandauFamily S hG V₀ U₀ φ →
      ∀ᶠ B in 𝓝 0, (∀ c, B c ∈ G.lie) → φ B = φ₀ B := by
    intro φ hφ
    filter_upwards [hball, hφ.2.2, hsmall φ hφ] with B hB hBL hBU hBl
      using huniq B (hB hBl) _ (hBL hBl) hBU
  have hspec : IsLandauFamily S hG V₀ U₀ (backgroundField S hG V₀ U₀) := by
    have hex : ∃ φ, IsLandauFamily S hG V₀ U₀ φ := ⟨φ₀, hfam₀⟩
    unfold backgroundField
    split_ifs
    exact Exists.choose_spec _
  have hsame := hagree _ hspec
  refine ⟨hspec, fun φ hφ ↦ ?_, ?_, ?_, hFε.regularField_of_axialCriticalField, ?_⟩
  · filter_upwards [hagree φ hφ, hsame] with B h1 h2 hB using (h1 hB).trans (h2 hB).symm
  · filter_upwards [hball, hsame] with B hB h1 hBl A hA hAn
    rw [h1 hBl]
    exact huniq B (hB hBl) A hA hAn
  · refine ⟨_, hball.and ((hsmall _ hfam₀).and hsame), fun B hB B' hB' hBl hB'l hb ↦ ?_⟩
    rw [hB.2.2 hBl, hB'.2.2 hB'l]
    exact huniq B' (hB'.1 hB'l) _
      ((hF.landauCriticalField B (hB.1 hBl)).of_constraint_eq hb) hB.2.1
  · filter_upwards [hsame, hball] with B h1 hB hBl
    have hB' := hB hBl
    rw [backgroundConfig, h1 hBl]
    have hreg := hF.regularField B hB'
    rw [mul_div_cancel₀ aV1 hCd'0.ne'] at hreg
    exact ⟨hF.norm_le B (rowPolydisc_subset_rowPolydiscC hB'), w B,
      hF.gauge_mem_carrier B hB', hF.admissible B hB', hF.minimalField B hB', hreg,
      hF.axialCriticalField B hB', hF.eq_of_axialCriticalField B hB'⟩

end CoreLean.RetainedVariational
