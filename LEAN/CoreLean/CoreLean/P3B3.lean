module

public import CoreLean.P3B2
public import CoreLean.RetainedAdmissiblePairComplete
public import CoreLean.RetainedSupportAxialLocality

@[expose] public section

/-! # `lem:layer-pair`(i), P3B3: the minimal configuration in the axial gauge on a support

The base of a chart of the configurations of `def:derived-minimiser`. Let `W` be a support with the collar, `V` data
with a minimal orbit on `W` (`RetainedSupportedMinimalOrbitAt`, the orbit clause of `thm:minimiser` on the support), and
let the minimal configuration `X` of the orbit have the plaquette charts on the determining blocks of the positive
layers with a small number `α` (`DeterminingBlockPlaquetteChart`). Then the mean transports of the averages of `X` have
the data of `lem:axial-representative` (`AdmissiblePairAt.mean_transports` at `A = H = 0`), its representative `u`
relative to `id` has values in `G` and fixes the determining points, and `U₀ = X^u` (on the support) is minimal, has the
plaquette and current bounds of `X`, and is in the axial gauge (`retained_support_axial_congr`).
* `moveC_zero`, `axialData_of_blockCharts`, `supported_axial_minimal`. -/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths LatticeKappa RelativeAverage
  RegularAverages BlockPaths RetainedGauge RetainedAxialRepresentative AverageHolo RetainedAdmissiblePair
  RetainedVariational WalkLocal

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)

omit [NeZero N] in
lemma moveC_zero {n : ℕ} (U : Config N n) : moveC U (0 : Fin 4 → Site n → Mat) = U := by
  funext μ x; simp [moveC]

/-- **The data of `lem:axial-representative`** from the plaquette charts of the determining blocks. -/
theorem axialData_of_blockCharts (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cSmall : ℝ, 0 < cSmall ∧ ∀ (S : SeqDom), hS S = h → ∀ (F : Cfg[S]) (α : ℝ), 0 ≤ α →
      (S.L : ℝ) ^ 2 * α ≤ cSmall → IsGField G F →
      (∀ p : BPt S, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart S p F α) →
      AxialTransportData G S .mean F := by
  obtain ⟨c₄, c₄', cSmall, C₁, C₂, -, -, hc, -, -, -, -, -, hF⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh (r₀ := 1) one_pos
  refine ⟨cSmall, hc, fun S hSh F α hα hαc hFG hch => ?_⟩
  obtain ⟨hP, -⟩ := hF S hSh F 0 0 α hα hαc hFG hch (fun μ x => by
    simp only [Pi.zero_apply, norm_zero, mul_zero]
    constructor <;> positivity)
  have h0 := (hP.mean_transports (fun _ _ => G.zero_mem_lie) (fun _ _ => G.zero_mem_lie)).1
  simpa only [smul_zero, moveC_zero] using h0

/-- **The minimal configuration of a supported orbit in the axial gauge.** -/
theorem supported_axial_minimal (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) {S : SeqDom} {W : Set Fine[S]} (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) {V : SequenceIndex.LBond S → GLN} {aV0 α : ℝ}
    (hOrbit : RetainedSupportedMinimalOrbitAt hG S W V aV0 α)
    (hData : ∀ X : SupportedConfig S W N, SupportedRegularField S hG W X α →
      AxialTransportData G S .mean (supportedConfigValue S W X)) :
    ∃ U₀ : SupportedConfig S W N, SupportedMinimalField S hG W aV0 V U₀ ∧ SupportedRegularField S hG W U₀ α ∧
      RetainedSmallField.IsAxialGauge S (supportedConfigValue S W U₀) := by
  have hOrbit' := hOrbit
  obtain ⟨X, hReg, -, hRep, -⟩ := hOrbit'
  set F := supportedConfigValue S W X with hFdef
  obtain ⟨u, ⟨hu, hfix, hax⟩, -⟩ :=
    retained_axial_representative_unique S .mean (oneC : Cfg[S]) F (axialTransportData_oneC G S) (hData X hReg)
  set U₀ := gaugeSupportedConfig S W u X with hU₀def
  obtain ⟨hFib, hReg0, hCrit⟩ := (hRep U₀).mpr ⟨u, hu, hfix, rfl⟩
  refine ⟨U₀, hOrbit.minimum_of_critical U₀ hFib hReg0 hCrit,
    gauge_supported_regular (S := S) hG W (carrier_le_complexified G hGc hconn) u hu X hReg, ?_⟩
  refine isAxialGauge_of_inAxialGauge_oneC S ?_
  refine retained_support_axial_congr W hW hRM oneC oneC (F.gauge u) (supportedConfigValue S W U₀) rfl ?_ hax
  rw [support_config_restrict]
  rfl

end CoreLean.WalkFamilies

end
