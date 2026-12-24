module

public import CoreLean.RetainedVariationalProblem
public import CoreLean.RetainedBaseFieldBounds
public import CoreLean.RetainedCriticalCurrentSupportLocality
public import CoreLean.SupportRestriction

@[expose] public section

/-! The variational problem restricted to the physical bonds of a support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths
  BlockFormDirichlet LayerBump RetainedGauge WalkLocal PairConcrete ConcretePairing
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "logUnit" => (fun W : GLN => LogM (W : Mat))

/-- The collar used for restriction of the physical constraint problem. -/
def SupportCollar (S : SeqDom) (W : Set Fine[S]) : Prop :=
  ∀ x : Fine[S], ∀ y ∈ S.Ω 1, dist (S.ef x) y ≤ 2 * sp S.L S.k 1 → x ∈ W

/-- The positive fine bonds of the support. -/
def supportBondSet (S : SeqDom) (W : Set Fine[S]) : Set (Fin 4 × Fine[S]) :=
  {b | b.2 ∈ bondsOf W b.1}

abbrev SupportedConfig (S : SeqDom) (W : Set Fine[S]) (N : ℕ) :=
  supportBondSet S W → (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Restriction to the physical positive bonds of a support. -/
def restrictSupport (S : SeqDom) (W : Set Fine[S]) (U : Cfg[S]) : SupportedConfig S W N :=
  fun b => U b.val.1 b.val.2

omit [NeZero N] in
/-- The restriction to a support reads the configuration on the bonds of the support only. -/
theorem restrictSupport_congr {S : SeqDom} {W : Set Fine[S]} {U U' : Cfg[S]}
    (h : ∀ μ x, x ∈ bondsOf W μ → U μ x = U' μ x) : restrictSupport S W U = restrictSupport S W U' :=
  funext fun b => h b.val.1 b.val.2 b.2

omit [NeZero N] in
/-- Configurations which agree on the bonds of a set have the same restriction to every support inside it. -/
theorem restrictSupport_congr_of_subset {S : SeqDom} {W W' : Set Fine[S]} (hW : W ⊆ W') {U U' : Cfg[S]}
    (h : ∀ μ x, x ∈ bondsOf W' μ → U μ x = U' μ x) : restrictSupport S W U = restrictSupport S W U' :=
  restrictSupport_congr fun μ x hx => h μ x ⟨hW hx.1, hW hx.2⟩

/-- Extend the field by the identity outside the support to read local operators. -/
def supportedConfigValue (S : SeqDom) (W : Set Fine[S]) (U : SupportedConfig S W N) : Cfg[S] :=
  fun i x => if h : (i, x) ∈ supportBondSet S W then U ⟨(i, x), h⟩ else 1

/-- Gauge action on a supported configuration, read on the support's positive bonds: the
restriction to the support of the gauge transform of the continuation by the identity. -/
def gaugeSupportedConfig (S : SeqDom) (W : Set Fine[S]) (u : Fine[S] → GLN)
    (U : SupportedConfig S W N) : SupportedConfig S W N :=
  restrictSupport S W ((supportedConfigValue S W U).gauge u)

omit [NeZero N] in
/-- The gauge action on a supported configuration is `U^u(b) = u(b_-) U(b) u(b_+)⁻¹` on each
positive bond `b` of the support (`eq:gauge-transformation`).  Not a simp lemma: the action reads
two sites of each bond, so unfolding it would stop `simp` from using the inverse laws
`gaugeSupportedConfig_inv_gaugeSupportedConfig`, `gaugeSupportedConfig_gaugeSupportedConfig_inv`. -/
theorem gaugeSupportedConfig_apply {S : SeqDom} {W : Set Fine[S]} (u : Fine[S] → GLN)
    (U : SupportedConfig S W N) (b : supportBondSet S W) :
    gaugeSupportedConfig S W u U b = u b.val.2 * U b * (u (b.val.2 + unit _ b.val.1))⁻¹ := by
  change u _ * supportedConfigValue S W U b.val.1 b.val.2 * _ = _
  exact congrArg (u _ * · * _) (dite_eq_left b.property)

omit [NeZero N] in
/-- The trivial gauge transformation acts trivially on supported configurations. -/
@[simp]
theorem gaugeSupportedConfig_one {S : SeqDom} {W : Set Fine[S]} (U : SupportedConfig S W N) :
    gaugeSupportedConfig S W 1 U = U := by
  funext b
  simp [gaugeSupportedConfig_apply]

omit [NeZero N] in
/-- The gauge action on supported configurations is a left action:
`(U^u)^v = U^{vu}`. -/
theorem gaugeSupportedConfig_gaugeSupportedConfig {S : SeqDom} {W : Set Fine[S]}
    (u v : Fine[S] → GLN) (U : SupportedConfig S W N) :
    gaugeSupportedConfig S W v (gaugeSupportedConfig S W u U) =
      gaugeSupportedConfig S W (v * u) U := by
  funext b
  simp only [gaugeSupportedConfig_apply, Pi.mul_apply, mul_inv_rev]
  group

omit [NeZero N] in
/-- Gauging by `u` and then by `u⁻¹` is the identity on supported configurations. -/
@[simp]
theorem gaugeSupportedConfig_inv_gaugeSupportedConfig {S : SeqDom} {W : Set Fine[S]}
    (u : Fine[S] → GLN) (U : SupportedConfig S W N) :
    gaugeSupportedConfig S W u⁻¹ (gaugeSupportedConfig S W u U) = U := by
  rw [gaugeSupportedConfig_gaugeSupportedConfig, inv_mul_cancel, gaugeSupportedConfig_one]

omit [NeZero N] in
/-- Gauging by `u⁻¹` and then by `u` is the identity on supported configurations. -/
@[simp]
theorem gaugeSupportedConfig_gaugeSupportedConfig_inv {S : SeqDom} {W : Set Fine[S]}
    (u : Fine[S] → GLN) (U : SupportedConfig S W N) :
    gaugeSupportedConfig S W u (gaugeSupportedConfig S W u⁻¹ U) = U := by
  rw [gaugeSupportedConfig_gaugeSupportedConfig, mul_inv_cancel, gaugeSupportedConfig_one]

omit [NeZero N] in
/-- Each gauge transformation acts injectively on supported configurations. -/
theorem gaugeSupportedConfig_injective {S : SeqDom} {W : Set Fine[S]} (u : Fine[S] → GLN) :
    Function.Injective (gaugeSupportedConfig (N := N) S W u) :=
  Function.LeftInverse.injective (gaugeSupportedConfig_inv_gaugeSupportedConfig u)

/-- The scaled plaquette bounds and the current bounds at full interior stars. -/
def SupportedRegularField (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (W : Set Fine[S]) (U : SupportedConfig S W N) (ε : ℝ) : Prop :=
  (∀ b, U b ∈ G.carrier) ∧
    RetainedBaseFieldBounds (S := S) hG W (supportedConfigValue S W U) ε

/-- The supported data fibre uses precisely the layer bonds with both ends in the support. -/
def SupportedDataFibre (S : SeqDom) (W : Set Fine[S]) (V : LBond S → GLN) :
    Set (SupportedConfig S W N) :=
  {U | ∀ c ∈ retainedLayerBonds S (S.ef '' W), layerData S (supportedConfigValue S W U) c = V c}

/-- The real Yang–Mills action summed over the plaquettes of the support. -/
def supportAction (S : SeqDom) (W : Set Fine[S]) (U : SupportedConfig S W N) : ℝ :=
  ∑ x : Fine[S], ∑ μ : Fin 4, ∑ ν : Fin 4, if μ < ν ∧ PlaqIn W μ ν x then
    (actionTerm (supportedConfigValue S W U) μ ν x).re else 0

/-- Supported stationarity tests the masked current against supported real
forms whose retained averages vanish. -/
def SupportedCriticalField (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (W : Set Fine[S]) (U : SupportedConfig S W N) : Prop :=
  let U₀ := supportedConfigValue S W U
  ∀ A : Forms[S], (∀ μ x, A μ x ∈ G.lie) →
    (∀ μ x, x ∉ bondsOf W μ → A μ x = 0) →
    (∀ c ∈ retainedLayerBonds S (S.ef '' W), Qseq S (fun _ => True) logUnit U₀ A c = 0) →
    pairForm1 (aC S) A (supportCurrent S hG W U₀) = 0

/-- Minimality in the supported regular data fibre. -/
def SupportedMinimalField (S : SeqDom) {G : GaugeGroup N} (hG : G.LieInput)
    (W : Set Fine[S]) (ε : ℝ) (V : LBond S → GLN) (U : SupportedConfig S W N) : Prop :=
  U ∈ SupportedDataFibre S W V ∧ SupportedRegularField S hG W U ε ∧
    ∀ U' ∈ SupportedDataFibre S W V, SupportedRegularField S hG W U' ε →
      supportAction S W U ≤ supportAction S W U'

/-- The exact physical restriction theorem. The support only needs the
collar used in the supported constraint chart. -/
def RetainedSupportRestrictionTheorem {G : GaugeGroup N} (hG : G.LieInput) : Prop :=
  ∀ (S : SeqDom) (W : Set Fine[S]), SupportCollar S W → 2 * S.L ≤ S.R * S.L ^ S.mM →
  ∀ (V : LBond S → GLN) (ε : ℝ) (U : Cfg[S]),
    let D := DataFibre S G V ∩ {U' | RegularField S hG U' ε}
    let DW := SupportedDataFibre S W V ∩ {U' | SupportedRegularField S hG W U' ε}
    0 < ε → U ∈ D →
      restrictSupport S W U ∈ DW ∧
      Set.BijOn (restrictSupport S W) D DW ∧
      (∀ U' ∈ D, (action U').re - supportAction S W (restrictSupport S W U') =
        (action U).re - supportAction S W (restrictSupport S W U)) ∧
      (CriticalField S hG U ↔ SupportedCriticalField S hG W (restrictSupport S W U)) ∧
      (MinimalField S hG ε V U ↔ SupportedMinimalField S hG W ε V (restrictSupport S W U))

end

end CoreLean.RetainedVariational
