module

public import CoreLean.RetainedDerivedMinimiser
public import CoreLean.RetainedLandauBoxAverages
public import CoreLean.RetainedSupportCovariance
public import CoreLean.RetainedSupportRestriction
public import CoreLean.RetainedVariationalSupportedGeometry
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import CoreLean.WilsonLoop.Lattice.TrivialPlaquettes

/-!
# The trivial configuration in the supported variational problem

The trivial configuration `U = 1` has trivial averages at every level, hence the trivial data
`V₀ = 1` (`layerData_one`), which is regular with every `ε ≥ 0` (`supportedRegularData_one`).
On a support `W` the action of a gauge field is nonnegative (`supportAction_nonneg`, from
`lem:action`(i)) and vanishes at `1`; so `1` is regular with every `ε ≥ 0` and minimal in the
fibre of the trivial data (`supportedMinimalField_one`), and every minimal field of the trivial
data has trivial plaquettes on `W` (`SupportedMinimalField.plaq_eq_one`).  It is in the axial
gauge (`isAxialGauge_one`).  This is the
configuration `U = 1` of the Core's `lem:critical-membership` read in the retained variational
problem of upstream (`CoreLean/RetainedSupportRestriction.lean`).

## Main statements

* `CoreLean.RetainedGauge.layerData_one`, `CoreLean.RetainedVariational.dataAtLevel_one`: the data
  of `1` and its levels are trivial.
* `CoreLean.RetainedSmallField.isAxialGauge_one`: `1` is in the axial gauge.
* `CoreLean.RetainedVariational.supportedConfigValue_restrictSupport_one`: the restriction of `1`
  to a support, continued by `1`, is `1`.
* `CoreLean.RetainedVariational.supportAction_nonneg`,
  `CoreLean.RetainedVariational.plaq_eq_one_of_supportAction_nonpos`: the action on a support is
  nonnegative, and vanishes only if the plaquettes of the support are trivial.
* `CoreLean.RetainedVariational.supportedMinimalField_one`,
  `CoreLean.RetainedVariational.SupportedMinimalField.plaq_eq_one`: `1` is a minimal field of its
  data, and every minimal field of this data has trivial plaquettes on the support.

## References

* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:action`, `thm:minimiser`,
  `lem:critical-membership`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

namespace RetainedGauge

open Lattices SequenceAverages SequenceIndex

variable {N : ℕ}

/-- The averages of the trivial configuration are trivial at every level: upstream's
`averaged_oneC` in `simp` normal form. -/
@[simp]
theorem averaged_one (S : SeqDom) (j : ℕ) :
    averaged S (1 : Config N (SequenceAverages.N0 S)) j = 1 :=
  averaged_oneC S j

/-- The trivial layer data, read as a configuration of level `j`, is trivial. -/
@[simp]
theorem layerConfig_one (S : SeqDom) (j : ℕ) :
    layerConfig S (1 : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) j = 1 := by
  funext μ x
  simp only [layerConfig]
  split_ifs <;> rfl

/-- **The data of the trivial configuration is trivial.** -/
@[simp]
theorem layerData_one (S : SeqDom) : layerData S (1 : Config N (SequenceAverages.N0 S)) = 1 := by
  funext c
  simp [layerData]

end RetainedGauge

namespace RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths RetainedGauge
  WalkLocal BlockHolonomies
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {G : GaugeGroup N} {S : SeqDom}

local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

/-! ### The trivial data -/

/-- The levels of the trivial data are trivial. -/
@[simp]
theorem dataAtLevel_one (S : SeqDom) :
    ∀ j, dataAtLevel S (1 : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) j = 1
  | 0 => layerConfig_one S 0
  | j + 1 => by
    funext μ x
    simp only [dataAtLevel]
    split_ifs
    · rfl
    · rw [layerConfig_one, MultiscaleAverages.Mcfg_LogM]
      exact RelativeAverage.avgM_oneC _ _ _

/-- **The trivial data is regular with every `ε ≥ 0`.** -/
theorem supportedRegularData_one (W : Set Fine[S]) {ε : ℝ} (hε : 0 ≤ ε) :
    SupportedRegularData S W (1 : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ) ε := by
  intro j μ ν x _ _
  simpa [WilsonLoop.plaq_one, SupportCont.hs_zero] using hε

/-! ### The trivial configuration on a support -/

/-- The restriction of the trivial configuration to a support, continued by `1`, is `1`. -/
@[simp]
theorem supportedConfigValue_restrictSupport_one (W : Set Fine[S]) :
    supportedConfigValue S W (restrictSupport S W (1 : Cfg[S])) = 1 := by
  funext μ x
  unfold supportedConfigValue
  split_ifs <;> rfl

/-- The restriction of the trivial configuration to a support takes values in `G`. -/
theorem restrictSupport_one_mem (W : Set Fine[S]) (b : supportBondSet S W) :
    restrictSupport S W (1 : Cfg[S]) b ∈ G.carrier :=
  G.carrier.one_mem

/-- The plaquettes of a field on a support with values in `G`, continued by `1`, are unitary. -/
theorem plaq_supportedConfigValue_mem_unitary {W : Set Fine[S]} {U : SupportedConfig S W N}
    (hU : ∀ b, U b ∈ G.carrier) (μ ν : Fin 4) (x : Fine[S]) :
    ((plaq (supportedConfigValue S W U) μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      Matrix (Fin N) (Fin N) ℂ) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
  plaq_mem_unitary (supportedConfigValue_isGField S G W U hU).gauge μ ν x

/-- **The trivial configuration is regular with every `ε ≥ 0`**: its plaquettes are trivial and
its current vanishes. -/
theorem supportedRegularField_one (hG : G.LieInput) (W : Set Fine[S]) {ε : ℝ} (hε : 0 ≤ ε) :
    SupportedRegularField S hG W (restrictSupport S W (1 : Cfg[S])) ε := by
  refine ⟨restrictSupport_one_mem W, fun j _ ↦ ⟨fun μ ν x _ ↦ ?_, fun μ x _ _ _ ↦ ?_⟩⟩
  · simp only [supportedConfigValue_restrictSupport_one, WilsonLoop.plaq_one, Units.val_one,
      sub_self, SupportCont.hs_zero]
    positivity
  · simp only [supportedConfigValue_restrictSupport_one, WilsonLoop.current_one, Pi.zero_apply,
      norm_zero]
    have := Lattices.sp_pos (k := S.k) S.Lpos j
    positivity

variable [NeZero N]

open scoped Classical in
/-- The summands of the action on a support of a field with values in `G` are nonnegative
(`lem:action`(i)). -/
theorem supportAction_summand_nonneg {W : Set Fine[S]} {U : SupportedConfig S W N}
    (hU : ∀ b, U b ∈ G.carrier) (x : Fine[S]) (μ ν : Fin 4) :
    0 ≤ if μ < ν ∧ PlaqIn W μ ν x then (actionTerm (supportedConfigValue S W U) μ ν x).re
      else 0 := by
  split_ifs
  · exact WilsonLoop.re_actionTerm_nonneg (plaq_supportedConfigValue_mem_unitary hU μ ν x)
  · exact le_rfl

/-- **The action on a support of a field with values in `G` is nonnegative** (`lem:action`(i)). -/
theorem supportAction_nonneg {W : Set Fine[S]} {U : SupportedConfig S W N}
    (hU : ∀ b, U b ∈ G.carrier) : 0 ≤ supportAction S W U :=
  Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦
    supportAction_summand_nonneg hU x μ ν

/-- The action of the trivial configuration on a support vanishes. -/
@[simp]
theorem supportAction_restrictSupport_one (W : Set Fine[S]) :
    supportAction S W (restrictSupport S W (1 : Cfg[S])) = 0 := by
  simp [supportAction]

/-- **A field with values in `G` whose action on a support is not positive has trivial plaquettes
on the support**: the action terms are nonnegative, and vanish only at trivial plaquettes. -/
theorem plaq_eq_one_of_supportAction_nonpos {W : Set Fine[S]} {U : SupportedConfig S W N}
    (hU : ∀ b, U b ∈ G.carrier) (h : supportAction S W U ≤ 0) {μ ν : Fin 4} {x : Fine[S]}
    (hp : PlaqIn W μ ν x) : plaq (supportedConfigValue S W U) μ ν x = 1 := by
  have h0 : supportAction S W U = 0 := le_antisymm h (supportAction_nonneg hU)
  have hx := (Finset.sum_eq_zero_iff_of_nonneg fun y _ ↦ Finset.sum_nonneg fun κ _ ↦
    Finset.sum_nonneg fun ι _ ↦ supportAction_summand_nonneg hU y κ ι).1 h0 x (Finset.mem_univ _)
  have key {κ ι : Fin 4} (hlt : κ < ι) (hp : PlaqIn W κ ι x) :
      plaq (supportedConfigValue S W U) κ ι x = 1 := by
    have hκ := (Finset.sum_eq_zero_iff_of_nonneg fun κ' _ ↦ Finset.sum_nonneg fun ι' _ ↦
      supportAction_summand_nonneg hU x κ' ι').1 hx κ (Finset.mem_univ _)
    have hι := (Finset.sum_eq_zero_iff_of_nonneg fun ι' _ ↦
      supportAction_summand_nonneg hU x κ ι').1 hκ ι (Finset.mem_univ _)
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hlt, hp⟩)] at hι
    exact (WilsonLoop.re_actionTerm_eq_zero_iff
      (plaq_supportedConfigValue_mem_unitary hU κ ι x)).1 hι
  rcases lt_trichotomy μ ν with hlt | rfl | hgt
  · exact key hlt hp
  · exact LatticePaths.plaq_self ..
  · rw [plaq_swap, key hgt hp.swap, inv_one]

/-- **The trivial configuration is a minimal field of the trivial data** for every `ε ≥ 0`: it is
regular, and its action `0` is at most the action of every field with values in `G`. -/
theorem supportedMinimalField_one (hG : G.LieInput) (W : Set Fine[S]) {ε : ℝ} (hε : 0 ≤ ε) :
    SupportedMinimalField S hG W ε 1 (restrictSupport S W (1 : Cfg[S])) := by
  refine ⟨fun c _ ↦ ?_, supportedRegularField_one hG W hε, fun U' _ hU' ↦ ?_⟩
  · rw [supportedConfigValue_restrictSupport_one, layerData_one]
  · rw [supportAction_restrictSupport_one]
    exact supportAction_nonneg hU'.1

/-- **A minimal field of the trivial data has trivial plaquettes on the support**, for `ε ≥ 0`:
the trivial configuration competes, so its action is not positive. -/
theorem SupportedMinimalField.plaq_eq_one {hG : G.LieInput} {W : Set Fine[S]} {ε : ℝ}
    {U : SupportedConfig S W N} (h : SupportedMinimalField S hG W ε 1 U) (hε : 0 ≤ ε)
    {μ ν : Fin 4} {x : Fine[S]} (hp : PlaqIn W μ ν x) :
    plaq (supportedConfigValue S W U) μ ν x = 1 := by
  refine plaq_eq_one_of_supportAction_nonpos h.2.1.1 ?_ hp
  rw [← supportAction_restrictSupport_one (N := N) W]
  exact h.2.2 _ (supportedMinimalField_one hG W hε).1 (supportedRegularField_one hG W hε)

end RetainedVariational

namespace RetainedSmallField

open Lattices

/-- The trivial configuration is in the axial gauge: its averages and their mean transports are
trivial. -/
theorem isAxialGauge_one {N : ℕ} [NeZero N] (T : SeqDom) :
    IsAxialGauge T (1 : Config N (SequenceAverages.N0 T)) := by
  intro y j _ z _ x
  rw [RetainedGauge.averaged_one]
  exact RelativeAverage.trans_oneC _ _ _

end RetainedSmallField

end CoreLean
