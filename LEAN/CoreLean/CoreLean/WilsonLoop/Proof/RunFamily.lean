module

public import CoreLean.WilsonLoop.Core.RunWidths
public import CoreLean.WilsonLoop.Core.WLRegime
public import CoreLean.WilsonLoop.Proof.ConditionalWord
public import CoreLean.WilsonLoop.Proof.OperationNumbers
public import CoreLean.WilsonLoop.Proof.TermConstants
public import CoreLean.WilsonLoop.Proof.TestedOperationNumbers

/-!
# The run data of the construction of [WL] on its tube settings

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `def:construction`) forms the
densities and the coefficients of every tube with one choice of the numbers of the run.  This file
gathers that choice, run data of every tube setting of the constants `PC` of the construction, and
the conditions under which they are the run data of the construction of [WL]
(`RGConstruction.IsWLConstruction` of `Proof/WLConstruction.lean`).

## Main definitions

* `ParameterConstants.RunFamily`, `ParameterConstants.RunFamily.chainRun`: run data of the tubes,
  and the run of a tube with given coefficients and history.
* `ParameterConstants.RunFamily.IsSettingRun`, `ParameterConstants.RunFamily.IsWLRun`: the run
  data have the numbers of `thm:minimiser` and the transport rule of the setting `P`, satisfy the
  Core's hypotheses of the steps, have the Core's widths of the operations
  (`CubeSystem.freshWidth`), and (`IsWLRun`) have the Core's numbers of the operation
  `s = c₉ M^{-10}` (for an admissible `c₉`), `M₀`, `β = 3/80` (`RunData.HasCoreNumbers`) and the
  hypotheses of `prop:history-regular`(i) including `a_⋆ ≤ a_∘` (`TubeSetting.HasRegularHistories`),
  and those of `thm:r-operation` on the numbers, on the tori which admit the step `k`
  (`TubeSetting.IsOperationNumbers`).
* `ParameterConstants.RunFamily.withCoreNumbers`: the run data with the Core's numbers of the
  operation.
* `DensityConstants.withTermBounds`, `ParameterConstants.RunFamily.HasTermBounds`: the families of
  the run data have the bound `E₀`, the radii `ᾱ₀`, `ᾱ₁`, the bound `B₀` of the boundary terms, and
  the bounds `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}` and `ϱ_j = ĝ_j^{κ₀}`, of the constants of the terms
  (`TermConstants`).

## Main statements

* `ParameterConstants.RunFamily.IsWLRun.layerCondition`: run data of the construction force the
  layer condition `L³ (R₂ + 1) M₁ ≤ M` on the setting.
* `ParameterConstants.RunFamily.IsSettingRun.isWLRun_withCoreNumbers_iff`: after inserting the
  numbers of the box, it remains to check the hypotheses of `prop:history-regular`(i), those of
  `thm:r-operation` on the numbers, and the conditions with which the stages have room.
* `ParameterConstants.RunFamily.HasTermBounds.Ec_le_E₀`: `E^c_j ≤ E₀` on every tube setting if
  `E^c_0 γ^{κ₀ - 4} ≤ E₀` (Core `eq:collected-constant`).
* `ZeroCouplingSetting.eventually_exists_fitsStepConstants`: all the prescriptions of [WL]
  `app:constants` on the constants chosen before `γ` can be met together, in the order of the
  stages, by constants which fit the numbers of the Core, with the rate of `lem:old-tests` below a
  given rate.
* `PreCouplingConstants.eventually_exists_isWLRun`: for all constants chosen before `γ` which fit
  the numbers of the Core, and all prescribed values of the numbers which enter the densities, with
  `a_⋆` at most a bound `a_∘` chosen before them (Core `eq:a-star`), run data of the construction
  with these numbers, the bounds of the families of terms and the hypotheses of
  `prop:history-regular`(i), `thm:r-operation` and `lem:operation-tests` exist for all small `γ`,
  for `𝔤 ≠ 0`.

## References

* [WL] `def:construction`, `app:constants`, `prop:construction-admissible`, `thm:densities`.
* Core `thm:minimiser`, `thm:inductive`, `prop:free-data`, `prop:box-general`, `def:cascade`,
  `thm:collected-step`, `def:other-terms`.
-/

@[expose] public section

open Filter

open scoped ENNReal Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **The constants of densities with the bounds and the radii of the families of terms of `T`** at
the reference couplings `ĝ_j` ([WL] `app:constants`, stage 4; Core `thm:collected-step`,
`def:other-terms`): `E₀`, `ᾱ₀`, `ᾱ₁`, `B₀`, `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}` and `ϱ_j = ĝ_j^{κ₀}`. -/
@[simps E₀ ᾱ₀ ᾱ₁ B₀ Ec ϱ r minimiser eMc κs ε ϑ 𝔱 κ α₀ α₁ fR rotationRadius
    boundaryFieldRadius collection op
  boxSmallness]
def DensityConstants.withTermBounds {C : CubeSystem} {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] (c : DensityConstants C G) (T : TermConstants) (ĝ : ℕ → ℝ) :
    DensityConstants C G :=
  { c with
    E₀ := T.E₀
    ᾱ₀ := T.ᾱ₀
    ᾱ₁ := T.ᾱ₁
    B₀ := T.B₀
    Ec := fun j ↦ T.Ec (ĝ j)
    ϱ := fun j ↦ ĝ j ^ T.κ₀ }

namespace ParameterConstants

variable {L : ℕ} (PC : ParameterConstants L) (G : GaugeGroup N) [NeZero N] [CompactSpace G.carrier]
/-! ### Run data of the tubes -/

/-- **Run data of the tubes on every tube setting** (`TubeSetting.IsRunData`): one choice, for the
whole construction, of the numbers of the run which [WL] fixes and the run data do not yet pin
(see the module docstring of `Proof/HistoryDensity.lean`). -/
structure RunFamily where
  /-- The run data on the torus of a tube setting. -/
  runData : (S : PC.TubeSetting) → RunData S.cubeSystem G
  /-- They are run data of the tube ([WL] `def:tube-parameters`, `def:depth`). -/
  isRunData : ∀ S : PC.TubeSetting, S.IsRunData (runData S)

variable {PC G}

/-- **Run data of the tubes exist** if every tube setting has run data of its tube
(`TubeSetting.exists_isRunData`). -/
theorem RunFamily.nonempty (h : ∀ S : PC.TubeSetting, ∃ 𝔇, S.IsRunData (G := G) 𝔇) :
    Nonempty (PC.RunFamily G) :=
  ⟨⟨fun S ↦ (h S).choose, fun S ↦ (h S).choose_spec⟩⟩

/-- **The run of a tube at the cutoff `K`** with the coefficients `β` and the history `x`, on the
run data `𝔇` (`ChainRun`). -/
def RunFamily.chainRun (𝔇 : PC.RunFamily G) (tube : Tube PC.toTubeClass) (K : ℕ)
    (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : PC.ChainRun G tube K where
  β := β
  x := x
  runData S := 𝔇.runData S.1
  isRunData S := 𝔇.isRunData S.1

variable (𝔇 : PC.RunFamily G) (tube : Tube PC.toTubeClass) (K : ℕ) (β : ℕ → (ℕ → ℝ) → ℝ)
  (x : ℕ → ℝ)

@[simp] theorem RunFamily.chainRun_β : (𝔇.chainRun tube K β x).β = β := rfl

@[simp] theorem RunFamily.chainRun_x : (𝔇.chainRun tube K β x).x = x := rfl

@[simp]
theorem RunFamily.chainRun_runData (S : {S : PC.TubeSetting // S.tube = tube ∧ S.K = K}) :
    (𝔇.chainRun tube K β x).runData S = 𝔇.runData S.1 :=
  rfl

variable {𝔇}

/-- **Run data with the numbers of the setting `P` whose steps satisfy the Core's hypotheses**
([WL] `def:construction`: one construction, whose densities and coefficients are formed with the
same numbers; Core `thm:minimiser`, `thm:inductive`): on every tube setting,

* the log radius `r_G` and the numbers `M₁`, `R₂`, `a^v_0`, `a^v_1`, `B₃` of `thm:minimiser` of the
  constants of the densities are those of `P`, with which `β_{k+1}` is formed;
* the deviation tests use the mean transports, the transport rule of `P` (Core
  `eq:deviation-test`, ledger #117);
* at every history of the tube and every order `n < k`, the numbers of the run satisfy the Core's
  hypotheses of the step (`RunData.IsStepNumbers`), which [WL] asserts for the constants of the
  construction and `γ` small (`prop:construction-admissible`, `thm:densities`);
* the operation of every order `n` has the width `c_n` of the fresh density of this order, which
  the Core derives from the scale (`CubeSystem.freshWidth`, `def:treated-components`(v), the
  remark before `prop:step-locality`).

These are the conditions of `RunFamily.IsWLRun` which do not read the numbers of the operation that
`RunFamily.withCoreNumbers` sets. -/
structure RunFamily.IsSettingRun (𝔇 : PC.RunFamily G) (P : ZeroCouplingSetting G L) : Prop where
  /-- The log radius and the numbers of `thm:minimiser` are those of `P`. -/
  minimiser_eq : ∀ S : PC.TubeSetting,
    (⟨(𝔇.runData S).c.r, (𝔇.runData S).c.minimiser⟩ : Σ r, MinimiserConstants G r L) =
      ⟨P.r, P.K⟩
  /-- The deviation tests use the mean transports.  This is also a field of `RunData.IsStepNumbers`,
  but that is asserted only at the orders `n < k` of the histories of the tube; on a tube setting
  with `k = 0` or without a history it would leave the transport rule free. -/
  usesMeanTransports : ∀ S : PC.TubeSetting, (𝔇.runData S).c.historyTests.UsesMeanTransports
  /-- The numbers of every step of the run of every history satisfy the Core's hypotheses. -/
  isStepNumbers : ∀ (S : PC.TubeSetting) (x : ℕ → ℝ), S.tube.IsHistory S.K S.k x →
    ∀ n < S.k, (𝔇.runData S).IsStepNumbers (S.parameterSystem x).coupling n
  /-- The operation of every order has the width of the fresh density of this order. -/
  width_eq : ∀ (S : PC.TubeSetting) (j : ℕ), ((𝔇.runData S).op j).width = S.cubeSystem.freshWidth j

/-- The constants of run data with the setting `P` have the numbers of `thm:minimiser` of `P`, with
their own block size `M_c`. -/
theorem RunFamily.IsSettingRun.hasPreCouplingNumbers {P : ZeroCouplingSetting G L}
    (h : 𝔇.IsSettingRun P) (S : PC.TubeSetting) :
    (𝔇.runData S).c.HasPreCouplingNumbers P.K (𝔇.runData S).c.eMc :=
  ⟨h.minimiser_eq S, rfl, h.usesMeanTransports S⟩

/-- **Run data of the construction of [WL] with the setting `P`** ([WL] `def:construction`,
`app:constants`; Core `thm:minimiser`, `thm:inductive`, `prop:free-data`, `prop:box-general`,
`def:cascade`): the run data have the numbers of `P` and satisfy the Core's hypotheses of the steps
(`RunFamily.IsSettingRun`), and on every tube setting they have the Core's numbers of the operation
(`RunData.HasCoreNumbers`): the smallness `s = c₉ M^{-10}` of the box measures,
`M₀ = max {4 C₁₄ M⁷, 4.4 · 10⁸ √𝗇 B₈ M⁹}` and the constant `β = 3/80` of the cascade, for numbers
`c₉`, `B₈`, `c₁₀`, `C₁₄` of the box at the numbers of `thm:minimiser` of `P`. They satisfy the
hypotheses of Core `prop:history-regular`(i) on every tube setting, including `eq:relic-data-room`
with this `M₀` and `0 < a_⋆ ≤ a_∘` at every order of the run (the remark after `eq:a-star`), and
those of Core `thm:r-operation` on the numbers on the tori which admit the step `k`
(`TubeSetting.Admits`, `TubeSetting.IsOperationNumbers`).  On a torus which only holds the grids the
sizes `ℓ_𝕋 ≥ 516 M R_i a_i` of that theorem may fail, and [WL] forms no density there.  On every
tube setting the numbers satisfy the conditions with which the stages of the operation have room
(`TubeSetting.IsStageRoomNumbers`), among them those of `lem:operation-tests` and
`prop:box-background` (`TubeSetting.IsTestedOperationNumbers`).  The Core has them from its choice
of the constants before `γ` (`sec:constants`, `eq:a-star`), and `𝔤 ≠ 0` since [WL] takes `G`
simple.

Weaker than the Core, each a debt: `c₉` is any admissible number of `prop:free-data`, whose
admissible values are closed downwards, so `s` is pinned only to `0 < s ≤ c_max M^{-10}` (the Core's
explicit `c₉` is that of `lem:central-bond`); and the numbers of the box are chosen on each tube
setting, whereas the Core's `c₉`, `B₈`, `C₁₄` depend on `L` and `G` only.  One choice for all tube
settings needs the block sizes `M_c` of their constants to agree, since the numbers of the box are
stated at `M_c` (`MinimiserConstants.BoxConstants`); the run data of
`PreCouplingConstants.eventually_exists_isWLRun` have one choice, and with it one `s` and one `M₀`
(the last clauses of that theorem). -/
structure RunFamily.IsWLRun (𝔇 : PC.RunFamily G) (P : ZeroCouplingSetting G L) : Prop
    extends 𝔇.IsSettingRun P where
  /-- The Core's numbers of the operation. -/
  hasCoreNumbers : ∀ S : PC.TubeSetting, (𝔇.runData S).HasCoreNumbers
  /-- On every tube setting, Core `prop:history-regular`(i) holds at the numbers of the run data of
  this family, and the run data satisfy its hypotheses. -/
  hasRegularHistories : ∀ S : PC.TubeSetting, S.HasRegularHistories (𝔇.runData S)
  /-- The hypotheses of Core `thm:r-operation` on the numbers, on the tori which admit the step
  `k` ([WL] `sec:flow-coefficients`). -/
  isOperationNumbers : ∀ S : PC.TubeSetting, S.Admits → S.IsOperationNumbers (𝔇.runData S)
  /-- The conditions on the numbers with which the stages of the operation have room along the run
  (Core `sec:constants`, `eq:a-star`), among them those of `lem:operation-tests` and
  `prop:box-background`(i) and `𝔤 ≠ 0`. -/
  isStageRoomNumbers : ∀ S : PC.TubeSetting, S.IsStageRoomNumbers (𝔇.runData S)

namespace RunFamily.IsWLRun

variable {P : ZeroCouplingSetting G L} (h : 𝔇.IsWLRun P) (S : PC.TubeSetting)
include h

/-- The conditions on the numbers with which `lem:operation-tests` and `prop:box-background`(i)
hold along the run (Core `sec:constants`). -/
theorem isTestedOperationNumbers : S.IsTestedOperationNumbers (𝔇.runData S) :=
  (h.isStageRoomNumbers S).toIsTestedOperationNumbers

/-- The log radius of the run data is that of the setting. -/
theorem r_eq : (𝔇.runData S).c.r = P.r :=
  (h.hasPreCouplingNumbers S).r_eq

/-- The exponent of `M₁` of the run data is that of the setting. -/
theorem minimiser_eM₁_eq : (𝔇.runData S).c.minimiser.eM₁ = P.K.eM₁ :=
  (h.hasPreCouplingNumbers S).eM₁_eq

/-- `M₁` of the run data is that of the setting. -/
theorem minimiser_M₁_eq : (𝔇.runData S).c.minimiser.M₁ = P.K.M₁ :=
  (h.hasPreCouplingNumbers S).M₁_eq

/-- `R₂` of the run data is that of the setting. -/
theorem minimiser_R₂_eq : (𝔇.runData S).c.minimiser.R₂ = P.K.R₂ :=
  (h.hasPreCouplingNumbers S).R₂_eq

/-- `a^v_0` of the run data is that of the setting. -/
theorem minimiser_a₀v_eq : (𝔇.runData S).c.minimiser.a₀v = P.K.a₀v :=
  (h.hasPreCouplingNumbers S).a₀v_eq

/-- `a^v_1` of the run data is that of the setting. -/
theorem minimiser_a₁v_eq : (𝔇.runData S).c.minimiser.a₁v = P.K.a₁v :=
  (h.hasPreCouplingNumbers S).a₁v_eq

/-- `B₃` of the run data is that of the setting. -/
theorem minimiser_B₃_eq : (𝔇.runData S).c.minimiser.B₃ = P.K.B₃ :=
  (h.hasPreCouplingNumbers S).B₃_eq

include S in
/-- **The setting has the layer condition** if the block size of the constants is that of the
setting: the constants of the densities of the run data have a block size `M_c` with
`M_c ≥ L (R₂ + 1) M₁` and `L² M_c ≤ M` (`DensityConstants.L_mul_R₂_add_one_mul_M₁_le`,
`DensityConstants.eMc_add_two_le`), and their numbers of `thm:minimiser` are those of the
setting. -/
theorem layerCondition (he : P.e = PC.m) : P.LayerCondition := by
  have h1 := (𝔇.runData S).c.L_mul_R₂_add_one_mul_M₁_le
  have h2 := (𝔇.runData S).c.eMc_add_two_le
  simp only [TubeSetting.cubeSystem_L, TubeSetting.cubeSystem_eM] at h1 h2
  rw [h.minimiser_R₂_eq S] at h1
  have h1' : L * (P.K.R₂ + 1) * P.K.M₁ ≤ L ^ (𝔇.runData S).c.eMc := by
    rw [MinimiserConstants.M₁_def, ← h.minimiser_eM₁_eq S]
    exact h1
  unfold ZeroCouplingSetting.LayerCondition
  rw [he]
  calc L ^ 3 * (P.K.R₂ + 1) * P.K.M₁ = L ^ 2 * (L * (P.K.R₂ + 1) * P.K.M₁) := by ring
    _ ≤ L ^ 2 * L ^ (𝔇.runData S).c.eMc := Nat.mul_le_mul_left _ h1'
    _ = L ^ ((𝔇.runData S).c.eMc + 2) := by rw [pow_add, mul_comm]
    _ ≤ L ^ PC.m := Nat.pow_le_pow_right (by have := PC.three_le_L; omega) h2

end RunFamily.IsWLRun

/-- **The run data of a family with the Core's numbers of the operation** (`RunData.withCoreNumbers`
on every tube setting), for numbers `b S` of the box of every tube setting. -/
def RunFamily.withCoreNumbers (𝔇 : PC.RunFamily G) (b : ∀ S, (𝔇.runData S).BoxConstants) :
    PC.RunFamily G where
  runData S := (𝔇.runData S).withCoreNumbers (b S)
  isRunData S := (𝔇.isRunData S).withCoreNumbers (b S)

@[simp]
theorem RunFamily.withCoreNumbers_runData (b : ∀ S, (𝔇.runData S).BoxConstants)
    (S : PC.TubeSetting) :
    (𝔇.withCoreNumbers b).runData S = (𝔇.runData S).withCoreNumbers (b S) :=
  rfl

namespace RunFamily.IsSettingRun

variable {P : ZeroCouplingSetting G L} (h : 𝔇.IsSettingRun P)
include h

/-- The numbers of `thm:minimiser` of the run data have its conclusion, as those of the setting
do (`ZeroCouplingSetting.isMinimalOrbit`). -/
theorem isMinimalOrbit (S : PC.TubeSetting) :
    (𝔇.runData S).c.minimiser.IsMinimalOrbit (𝔇.runData S).c.hr (𝔇.runData S).c.hG :=
  MinimiserConstants.of_sigma_eq (p := fun _ hr K ↦ K.IsMinimalOrbit hr (𝔇.runData S).c.hG)
    (h.minimiser_eq S) P.isMinimalOrbit _

/-- **The remaining condition after inserting the numbers of the box** ([WL]
`prop:construction-admissible`, Core `prop:history-regular`(i)). The step hypotheses are unchanged,
whereas `eq:relic-data-room` must hold for the new `M₀`, and so must the hypotheses of Core
`thm:r-operation` on the tori which admit the step `k` and the conditions with which the stages have
room. -/
theorem isWLRun_withCoreNumbers_iff (b : ∀ S, (𝔇.runData S).BoxConstants) :
    (𝔇.withCoreNumbers b).IsWLRun P ↔
      ∀ S : PC.TubeSetting, S.HasRegularHistories ((𝔇.withCoreNumbers b).runData S) ∧
        (S.Admits → S.IsOperationNumbers ((𝔇.withCoreNumbers b).runData S)) ∧
          S.IsStageRoomNumbers ((𝔇.withCoreNumbers b).runData S) := by
  refine ⟨fun h' S ↦ ⟨h'.hasRegularHistories S, h'.isOperationNumbers S,
    h'.isStageRoomNumbers S⟩, fun hop ↦ ?_⟩
  exact
    { minimiser_eq := h.minimiser_eq
      usesMeanTransports := h.usesMeanTransports
      isStepNumbers S x hx n hn :=
        ((𝔇.runData S).isStepNumbers_withCoreNumbers_iff (b S)).2 (h.isStepNumbers S x hx n hn)
      width_eq := h.width_eq
      hasCoreNumbers S := (𝔇.runData S).hasCoreNumbers_withCoreNumbers (b S)
      hasRegularHistories S := (hop S).1
      isOperationNumbers S := (hop S).2.1
      isStageRoomNumbers S := (hop S).2.2 }

end RunFamily.IsSettingRun

/-- **The bounds of the families of the run data** for the constants `T` of the terms ([WL]
`app:constants`, stage 4, `eq:regular-part`, `eq:r-bound`; Core `thm:collected-step`,
`def:other-terms`): on every tube setting, the regular terms have the bound `E₀` and the radii
`ᾱ₀`, `ᾱ₁` of `T`, and the boundary terms the bound `B₀` of `T` (one number each for all the
tubes, steps and tori: [WL] `app:constants`, the derived constants (a)), the
terms of the second family of the scale `j` have the bound `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}`, and the
`𝐑`-terms the bound `ϱ_j = ĝ_j^{κ₀}`, at the reference coupling `ĝ_j` of the scale. -/
structure RunFamily.HasTermBounds (𝔇 : PC.RunFamily G) (T : TermConstants) : Prop where
  /-- The bound `E₀` of the regular terms is that of `T`. -/
  E₀_eq : ∀ S : PC.TubeSetting, (𝔇.runData S).c.E₀ = T.E₀
  /-- The radius `ᾱ₀` of the regular terms is that of `T`. -/
  ᾱ₀_eq : ∀ S : PC.TubeSetting, (𝔇.runData S).c.ᾱ₀ = T.ᾱ₀
  /-- The radius `ᾱ₁` of the regular terms is that of `T`. -/
  ᾱ₁_eq : ∀ S : PC.TubeSetting, (𝔇.runData S).c.ᾱ₁ = T.ᾱ₁
  /-- The bound `B₀` of the boundary terms is that of `T`. -/
  B₀_eq : ∀ S : PC.TubeSetting, (𝔇.runData S).c.B₀ = T.B₀
  /-- `E^c_j = E^c_0 ĝ_j^{κ₀ - 4}`. -/
  Ec_eq : ∀ (S : PC.TubeSetting) (j : ℕ), (𝔇.runData S).c.Ec j = T.Ec (S.ref j)
  /-- `ϱ_j = ĝ_j^{κ₀}`. -/
  ϱ_eq : ∀ (S : PC.TubeSetting) (j : ℕ), (𝔇.runData S).c.ϱ j = S.ref j ^ T.κ₀

/-- **Run data formed from constants with the bounds of `T` have the bounds of `T`**
(`DensityConstants.withTermBounds`, `TubeSetting.runData`). -/
theorem RunFamily.HasTermBounds.of_runData {𝔇 : PC.RunFamily G} {T : TermConstants}
    {c₀ : ∀ S : PC.TubeSetting, DensityConstants S.cubeSystem G} {O : OldTestsConstants}
    {Km : PC.TubeSetting → ℝ≥0∞} {hL : 28 ≤ L}
    (h : ∀ S, 𝔇.runData S = S.runData ((c₀ S).withTermBounds T S.ref) O (Km S) hL) :
    𝔇.HasTermBounds T := by
  constructor <;> intros <;> rw [h] <;> rfl

/-- The numbers of the operation are not read by the bounds of the families. -/
theorem RunFamily.HasTermBounds.withCoreNumbers {𝔇 : PC.RunFamily G} {T : TermConstants}
    (h : 𝔇.HasTermBounds T) (b : ∀ S, (𝔇.runData S).BoxConstants) :
    (𝔇.withCoreNumbers b).HasTermBounds T :=
  ⟨h.E₀_eq, h.ᾱ₀_eq, h.ᾱ₁_eq, h.B₀_eq, h.Ec_eq, h.ϱ_eq⟩

/-- **The bounds of the second family are at most `E₀`** (the hypothesis `E^c_j ≤ E₀` of Core
`thm:collected-step`, from `eq:collected-constant`): if `E^c_0 γ^{κ₀ - 4} ≤ E₀`, then on every
tube setting `E^c_j ≤ E₀` at every scale, the reference couplings being at most `γ`. -/
theorem RunFamily.HasTermBounds.Ec_le_E₀ {𝔇 : PC.RunFamily G} {T : TermConstants}
    (h : 𝔇.HasTermBounds T) (hγ : T.Ec PC.γ ≤ T.E₀) (S : PC.TubeSetting) (j : ℕ) :
    (𝔇.runData S).c.Ec j ≤ (𝔇.runData S).c.E₀ := by
  rw [h.Ec_eq, h.E₀_eq]
  exact T.Ec_le_E₀ hγ (S.ref_pos j).le (S.tube.ref_le_gamma _)

end ParameterConstants

/-! ### The constants of the construction, stage by stage -/

/-- **The prescriptions of [WL] `app:constants` on the constants chosen before `γ` can be met
together**, in the order of the stages, for a simple compact connected group (so that
`A = 2 c ln L > 0`).  At every setting `P` of the construction (`ZeroCouplingSetting.wlRegime`: the
numbers of `thm:minimiser` beyond thresholds, and the block size `M = L^e` large after them and the
log radius) and for every rate `δ > 0`, a function of the log radius and the numbers of
`thm:minimiser`, there are, in this order,

* a block size `M_c` beyond a bound `f`, numbers `Q` of the results of the Core on a step for the
  numbers of `P` and `M_c`, whose numbers `Q.O` of `lem:old-tests` have a rate at most `δ`, and a
  block size `M₂` beyond a bound `f₂`, such that `M` is beyond a bound `f₃` (stages 2 and 3); each
  bound is any function of what is chosen before;
* then for every `C_W ≥ 0`, every bound `ρ₀ > 0` of the ratio `A₁ / A₀`, all lower bounds `a₀`,
  `a₁`, `a_α` of `A₀`, `A₁`, `C^α_0` (stage 6), and every ratio `λ = C^α_1 / C^α_0 ≥ 1` (which
  [WL] fixes at stage 3), constants `C` with these values and the exponents
  `ConstructionExponents.wl` satisfying the inequalities of stage 0
  (`ConstructionExponents.IsStageZero`), the decrease `A = 2 c ln L`, `δ' = A / 5` and
  `κ_s = β / 30`, which fit `Q` (`PreCouplingConstants.FitsStepConstants`).

The rate `δ` is that of `thm:background-field`, chosen after the numbers of `thm:minimiser` and
before `M_c` (`PreCouplingConstants.eventually_hasPlaquetteHistories`): the Core has one rate `δ₂`,
and the numbers of a step can be taken below it
(`ZeroCouplingSetting.exists_eventually_isStepConstants_δ₂_le`).

The coupling comes last (`PreCouplingConstants.eventually_exists_isWLRun`).  For `L` even or
`L < 49` there is no setting `P`. -/
theorem ZeroCouplingSetting.eventually_exists_fitsStepConstants (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) (L : ℕ)
    (f : haveI := hsimple.neZero; (Σ r, MinimiserConstants G r L) → ℕ)
    (δ : haveI := hsimple.neZero; (Σ r, MinimiserConstants G r L) → ℝ) (hδ : ∀ σ, 0 < δ σ)
    (f₂ : haveI := hsimple.neZero; (Σ r, MinimiserConstants G r L) → ℕ → StepConstants → ℕ)
    (f₃ : haveI := hsimple.neZero; (Σ r, MinimiserConstants G r L) → ℕ → StepConstants → ℕ → ℕ) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∃ (eMc eM₂ : ℕ) (Q : StepConstants),
      f ⟨P.r, P.K⟩ ≤ eMc ∧ f₂ ⟨P.r, P.K⟩ eMc Q ≤ eM₂ ∧ f₃ ⟨P.r, P.K⟩ eMc Q eM₂ ≤ P.e ∧
      P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace eMc Q ∧
      Q.O.δ₂ ≤ δ ⟨P.r, P.K⟩ ∧ ∀ CW : ℝ, 0 ≤ CW → ∀ ρ₀ : ℝ, 0 < ρ₀ → ∀ a₀ a₁ aα lam : ℝ, 1 ≤ lam →
      ∃ C : PreCouplingConstants L, C.toConstructionExponents = .wl ∧
        C.toConstructionExponents.IsStageZero ∧
        C.A = 2 * G.oneLoopCoefficient * Real.log L ∧ C.δ = C.A / 5 ∧ C.m = P.e ∧ C.eM₂ = eM₂ ∧
        C.κs = wlCascadeBeta / 30 ∧ C.CW = CW ∧ a₀ ≤ C.A₀ ∧ a₁ ≤ C.A₁ ∧ C.A₁ ≤ ρ₀ * C.A₀ ∧
        aα ≤ C.Cα₀ ∧ C.Cα₁ = lam * C.Cα₀ ∧ C.FitsStepConstants eMc Q := by
  have := hsimple.neZero
  obtain ⟨e, Q, hf, hQδ, h⟩ :=
    ZeroCouplingSetting.exists_eventually_isStepConstants_δ₂_le G L f δ hδ
  let e₂ (σ : Σ r, MinimiserConstants G r L) := max (e σ) (f₂ σ (e σ) (Q σ))
  filter_upwards [h, ZeroCouplingSetting.eventually_le_blockExp fun σ ↦
    max (e₂ σ + 2) (f₃ σ (e σ) (Q σ) (e₂ σ))] with P ⟨_, hQ⟩ hP
  refine ⟨_, e₂ ⟨P.r, P.K⟩, _, hf _, le_max_right _ _, (max_le_iff.1 hP).2, hQ, hQδ _, ?_⟩
  intro CW hCW ρ₀ hρ₀ a₀ a₁ aα lam hlam
  obtain ⟨ρ, hρ, hρ₀', hfit⟩ := PreCouplingConstants.exists_ratio_fitsStepConstants L
    (e ⟨P.r, P.K⟩) (Q ⟨P.r, P.K⟩) hρ₀
  have hL : (1 : ℝ) < L := by exact_mod_cast (show 1 < L by have := P.three_le_L; omega)
  have hA : 0 < 2 * G.oneLoopCoefficient * Real.log L :=
    mul_pos (mul_pos two_pos hsimple.oneLoopCoefficient_pos) (Real.log_pos hL)
  have hβ := wlCascadeBeta_pos
  have hβ' := wlCascadeBeta_le
  have hA₀ : 0 < max 1 (max a₀ (a₁ / ρ)) := lt_max_of_lt_left one_pos
  have hC₀ : 0 < max 1 aα := lt_max_of_lt_left one_pos
  let C₀ : PreCouplingConstants L :=
    { toConstructionExponents := .wl
      odd_L := P.odd_L
      three_le_L := P.three_le_L
      A := 2 * G.oneLoopCoefficient * Real.log L
      δ := 2 * G.oneLoopCoefficient * Real.log L / 5
      m := P.e
      eM₂ := e₂ ⟨P.r, P.K⟩
      CW := CW
      A₀ := max 1 (max a₀ (a₁ / ρ))
      A₁ := 1
      Cα₀ := max 1 aα
      Cα₁ := lam * max 1 aα
      κs := wlCascadeBeta / 30
      A_pos := hA
      δ_nonneg := by positivity
      δ_le := le_rfl
      eM₂_add_two_le := (max_le_iff.1 hP).1
      CW_nonneg := hCW
      A₀_pos := hA₀
      A₁_pos := one_pos
      Cα₀_pos := hC₀
      Cα₁_pos := by positivity
      κs_pos := by positivity
      κs_le_one := by linarith }
  refine ⟨C₀.withRatio hρ, rfl, ConstructionExponents.wl_conditions, rfl, rfl, rfl, rfl, rfl, rfl,
    (le_max_left _ _).trans (le_max_right _ _), ?_, ?_, le_max_right _ _, rfl,
    hfit C₀ (le_max_left _ _) (show wlCascadeBeta / 30 ≤ 1 / 4 by linarith)⟩
  · have h : a₁ / ρ ≤ C₀.A₀ := (le_max_right _ _).trans (le_max_right _ _)
    exact (div_le_iff₀' hρ).1 h
  · exact mul_le_mul_of_nonneg_right hρ₀' hA₀.le

/-! ### Run data of the construction exist -/

/-- **Run data of the construction with the setting `P` exist for all small `γ`** ([WL]
`def:construction`, `prop:construction-admissible`, `thm:densities`, `app:constants`; Core
`thm:inductive` with `thm:minimiser`, `lem:old-tests`, `thm:step-identity`, `prop:boundary-change`,
`prop:history-regular`, `prop:box-general`, `eq:a-star`, `lem:operation-tests`,
`thm:collected-step`). For a block size `M_c` and the numbers of `thm:minimiser` of `P` for which
there are numbers of `prop:history-regular`, thresholds of the densities of the boxes and thresholds
of `lem:operation-tests` and of the room of the stages
(`ZeroCouplingSetting.exists_eventually_hasHistoryRegularConstants`,
`ZeroCouplingSetting.exists_eventually_hasBoxDensityThresholds`,
`MinimiserConstants.eventually_exists_isOperationTestsConstants`,
`MinimiserConstants.eventually_hasStageRoomThresholds`, with `M_c` beyond their functions), and for
`𝔤 ≠ 0`, choose `a_∘ > 0` before the numbers of `lem:old-tests`. This one threshold works for
`lem:localised-background` and `lem:stage-coordinates` and bounds the constant `a_⋆` of the
operation (`MinimiserConstants.IsHistoryThreshold`). Choose the following after it and before `γ`:

* numbers `Q` of the results of the Core on a step for `P` and `M_c`, including `Q.O` of
  `lem:old-tests`;
* constants `C` which fit `Q` (`ZeroCouplingSetting.eventually_exists_fitsStepConstants`), with
  `p₀ > 0` (Core `prop:box-denominator`; the exponents of [WL] have it) and `κ_s ≤ ¼ β` (Core
  `prop:preparatory-tests`; [WL] has `κ_s = β/30`);
* numbers `b` of the box for the same numbers
  (`ZeroCouplingSetting.exists_eventually_nonempty_boxConstants`, with `M_c` beyond its function),
  which do not depend on `C`, with `M ≥ Mmin b` (`prop:box-denominator`, `lem:operation-tests` and
  the room of the stages ask a large block size `M`), and `a_⋆` with `0 < a_⋆ ≤ a_∘` and
  `a_⋆ ≤ a₁(b)` (the bounds "by the conditions of the operation" of the remark after `eq:a-star`).

Then for all small `γ`, all constants `T` of the terms and all other numbers `R` of the run, which
may depend on the tube setting (`RunNumbers`), there are run data of the tubes such that

* they are run data of the construction (`RunFamily.IsWLRun`: the numbers and the transport rule of
  `P`, the Core's hypotheses of the steps at every order of every history, the widths of the
  operations which the Core derives from the scale, and the Core's numbers of the operation, with
  the hypotheses of `prop:history-regular`(i) and `thm:r-operation` and the conditions with which
  the stages have room, `TubeSetting.IsStageRoomNumbers`);
* their families of terms have the bounds of `T` (`RunFamily.HasTermBounds`);
* on every tube setting they have the numbers which are given: `M_c` and the numbers `Q.O` of
  `lem:old-tests` (`RunData.HasPreCouplingNumbers`), those of `R` (`RunData.HasRunNumbers`), and
  `a_⋆`, `M₀ = max {4 C₁₄ M⁷, 4.4 · 10⁸ √𝗇 B₈ M⁹}` and `s = c₉ M^{-10}` for `b`.

The data with a history are therefore regular in the layers on every tube setting
(`RunFamily.IsWLRun.hasRegularHistories`, `TubeSetting.HasRegularHistories.historyRegular`).

The proof that the construction exists (`ZeroCouplingSetting.ExistsWLConstruction`) has to supply
the hypotheses `0 < p₀`, `κ_s ≤ ¼ β` and `Mmin b ≤ L ^ m`: [WL] `app:constants` has `p₀ > 37/2` and
`κ_s = β/30`, and `b` does not depend on `m`, which can be chosen after it.

Every number which enters the densities is thus an argument or a parameter of the tube
(`TubeSetting.IsRunData`), and a user gives it the value of the sources.

**The threshold for `γ` does not depend on `R`**, nor on `T` or the tube setting: how small `γ` is
to be depends on `P`, `C`, `Q`, `b` and `a_⋆` only.  A result whose threshold depends on a number of
`R` has to bound this number before `γ` in its own statement (see `RunNumbers`).

The construction of [WL] is asked for all small `γ`, with the constants of the terms fixed before it
(`ZeroCouplingSetting.ExistsWLConstruction`).  The conditions `IsSmallCoupling` hold for all small
`γ` (`PreCouplingConstants.eventually_exists_toParameterConstants`), and every choice of constants
has a tube setting with a history (`ParameterConstants.exists_tubeSetting_isHistory`), so the
conditions of the steps are not empty. -/
theorem PreCouplingConstants.eventually_exists_isWLRun {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    [Nontrivial (GaugeGroup.LieSpace G.lieInput_of_compactSpace)] {L : ℕ}
    (P : ZeroCouplingSetting G L) {eMc : ℕ}
    (hH : P.K.HasHistoryRegularConstants P.isLogRadius G.lieInput_of_compactSpace eMc)
    (hbox : P.K.HasBoxDensityThresholds P.isLogRadius G.lieInput_of_compactSpace eMc)
    (htest : ∀ b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc,
      P.K.HasOperationTestsThresholds P.isLogRadius G.lieInput_of_compactSpace eMc b.c₉)
    (hroom : P.K.HasStageRoomThresholds P.isLogRadius G.lieInput_of_compactSpace eMc) :
    ∃ aCirc > 0, ∃ (a₁ : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc → ℝ)
      (Mmin : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc → ℕ), (∀ b, 0 < a₁ b) ∧
      ∀ Q, P.K.IsStepConstants P.isLogRadius G.lieInput_of_compactSpace eMc Q →
      P.K.IsHistoryThreshold P.isLogRadius G.lieInput_of_compactSpace eMc aCirc ∧
        ∀ C : PreCouplingConstants L, C.FitsStepConstants eMc Q → 0 < C.p₀ →
          C.κs ≤ wlCascadeBeta / 4 →
          ∀ (b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc) (aStar : ℝ),
            Mmin b ≤ L ^ C.m → 0 < aStar → aStar ≤ aCirc → aStar ≤ a₁ b →
              ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (T : TermConstants)
                (R : (C.toParameterConstants γ hγ).TubeSetting → RunNumbers),
                ∃ 𝔇 : (C.toParameterConstants γ hγ).RunFamily G, 𝔇.IsWLRun P ∧ 𝔇.HasTermBounds T ∧
                  ∀ S, (𝔇.runData S).HasPreCouplingNumbers P.K eMc Q.O ∧
                    (𝔇.runData S).HasRunNumbers (R S) ∧
                    (𝔇.runData S).c.HasOperationNumbers
                      (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) aStar ∧
                    (𝔇.runData S).s = b.smallness ((L ^ C.m : ℕ) : ℝ) := by
  have hL := P.twentyEight_le_L
  obtain ⟨a₁, ha₁, h⟩ := eventually_hasRegularHistories hH
  obtain ⟨c, hc₀, hc⟩ := P.K.exists_isStageConstant P.isLogRadius G.lieInput_of_compactSpace
  choose Mmin hop using fun b : P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc ↦
    exists_eventually_isOperationNumbers P.fortyNine_le_L P.isMinimalOrbit hbox b
  choose a₂ ha₂ Mroom hroom using fun b ↦ exists_eventually_isStageRoomNumbers b (htest b) hroom
  refine ⟨min a₁ (min (c / 2) (P.K.a₁v / 2)), lt_min ha₁ (lt_min (half_pos hc₀)
    (half_pos P.K.a₁v_pos)), a₂, fun b ↦ max (Mmin b) (Mroom b), ha₂, fun Q hQ ↦ ?_⟩
  obtain ⟨ht, hreg⟩ := h Q hQ
  refine ⟨ht.of_le (lt_min ha₁ (lt_min (half_pos hc₀) (half_pos P.K.a₁v_pos))) (min_le_left _ _),
    fun C hC hp hκ b aStar hM ha ha' ha₂' ↦ ?_⟩
  refine ((((eventually_isStepNumbers_runData hL hQ hC).and
    (hreg C hC (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) aStar ha (ha'.trans (min_le_left _ _)))).and
      (hop b Q C hQ hC ((le_max_left _ _).trans hM) hp hc₀ hc
        ((le_div_iff₀' two_pos).1 (ha'.trans ((min_le_right _ _).trans (min_le_left _ _))))
        ((le_div_iff₀' two_pos).1 (ha'.trans ((min_le_right _ _).trans (min_le_right _ _)))))).and
          (hroom b C ((le_max_right _ _).trans hM) hp hκ Q.O ha ha₂')).eventually_forall ?_
  intro γ hγ h T R
  -- the constants of the densities, with the bounds of the families of terms
  let c₀ (S : (C.toParameterConstants γ hγ).TubeSetting) : DensityConstants S.cubeSystem G :=
    (DensityConstants.ofMinimiser (C := S.cubeSystem) P.isLogRadius G.lieInput_of_compactSpace
      P.K eMc
      ((Nat.add_le_add_right hC.eMc_le 2).trans C.eM₂_add_two_le)
      hQ.L_mul_R₂_add_one_mul_M₁_le (R S).κ (R S).collection (R S).fR
      (R S).rotationRadius (R S).boundaryFieldRadius
      (fun j ↦ .witness (S.cubeSystem.freshWidth j) (S.cubeSystem.three_le_freshWidth j) ha)
      1).withTermBounds T S.ref
  have hc₀ S : (c₀ S).HasPreCouplingNumbers P.K eMc := ⟨rfl, rfl, rfl⟩
  have hrun S := (h S).1.1.1 (c₀ S) (hc₀ S) (R S).one_le_Km
  -- the run data with the setting, and then with the Core's numbers of the operation
  let 𝔇₀ : (C.toParameterConstants γ hγ).RunFamily G :=
    ⟨fun S ↦ S.runData (c₀ S) Q.O (R S).Km hL, fun S ↦ (hrun S).1⟩
  have h𝔇₀ : 𝔇₀.IsSettingRun P :=
    ⟨fun S ↦ (hc₀ S).minimiser_eq, fun S ↦ (hc₀ S).usesMeanTransports, fun S ↦ (hrun S).2,
      fun _ _ ↦ rfl⟩
  let 𝔇 := 𝔇₀.withCoreNumbers fun _ ↦ b
  have hnum S : (𝔇.runData S).HasPreCouplingNumbers P.K eMc Q.O := ⟨⟨rfl, rfl, rfl⟩, rfl⟩
  have hnumop S : (𝔇.runData S).c.HasOperationNumbers (b.cutoffScale N ((L ^ C.m : ℕ) : ℝ)) aStar :=
    fun _ ↦ ⟨rfl, rfl⟩
  have hwl : 𝔇.IsWLRun P :=
    (h𝔇₀.isWLRun_withCoreNumbers_iff fun _ ↦ b).2 fun S ↦
      ⟨(h S).1.1.2 _ (𝔇.isRunData S) (hnum S) (hnumop S),
        (h S).1.2 _ (𝔇.isRunData S) (hnum S) (hnumop S)
          ((𝔇₀.runData S).hasCoreNumbers_withCoreNumbers b) rfl,
        (h S).2 _ (𝔇.isRunData S) (hnum S) (hnumop S) rfl⟩
  exact ⟨𝔇, hwl,
    (ParameterConstants.RunFamily.HasTermBounds.of_runData fun _ ↦ rfl).withCoreNumbers _,
    fun S ↦ ⟨hnum S, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, hnumop S, rfl⟩⟩

end WilsonLoop

end CoreLean
