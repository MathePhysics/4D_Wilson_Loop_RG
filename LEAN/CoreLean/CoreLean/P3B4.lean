module

public import CoreLean.P3B3

@[expose] public section

/-! # `lem:layer-pair`(i), P3B4: the plaquette charts of the determining blocks on a support

For a configuration `X` on a support `W` with the collar (`SupportCollar`) and the plaquette bounds of
`SupportedRegularField` with the number `α`, the determining block of every point of a positive layer `j` has the
plaquette chart of `X` with `α` (`determiningBlock_chart_plaquettes_local`): the sites of `Ω_{j-1}` within the distance
`2a_j` of the point lie in `W` (for `j = 1` by the collar, for `j ≥ 2` because `Ω_{j-1} ⊂ Ω_1`), and the plaquettes of
`W ∩ Ω_{j-1}` are bounded by `α(a₀/a_{j-1})²`. Hence the data of `lem:axial-representative` for `X`, and the minimal
configuration of a supported orbit in the axial gauge (`supported_axial_minimal`) with only the orbit as hypothesis.
* `blockCharts_of_supported`, `supported_axial_minimal'`. -/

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

/-- **The plaquette charts of the determining blocks** of a regular configuration on a support with the collar. -/
theorem blockCharts_of_supported {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {W : Set Fine[S]}
    (hW : SupportCollar S W) (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {X : SupportedConfig S W N}
    {α : ℝ} (hα : 0 ≤ α) (hX : SupportedRegularField S hG W X α) (p : BPt S) (hp : 1 ≤ p.val.1) :
    DeterminingBlockPlaquetteChart S p (supportedConfigValue S W X) α := by
  refine determiningBlock_chart_plaquettes_local S p hp hRM _ hα W (fun x hx hd => ?_) (fun μ ν x _ hx => ?_)
  · rcases Nat.lt_or_ge p.val.1 2 with h1 | h2
    · have hp1 : p.val.1 = 1 := by omega
      have hy : p.val.2 ∈ S.Ω 1 := hp1 ▸ p.property.2.1.1
      exact hW x p.val.2 hy (by rw [hp1] at hd; exact hd)
    · have hx1 : S.ef x ∈ S.Ω 1 := S.Ω_anti (by omega) hx
      exact hW x (S.ef x) hx1 (by rw [dist_self]; exact mul_nonneg (by norm_num) (Lattices.sp_pos S.Lpos _).le)
  · exact (hX.2 (p.val.1 - 1) (by have := p.property.1; omega)).1 μ ν x hx

/-- **The minimal configuration of a supported orbit in the axial gauge**, for `L²α` small. -/
theorem supported_axial_minimal' (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (h : ℕ) (hh : 1 ≤ h) :
    ∃ cSmall : ℝ, 0 < cSmall ∧ ∀ {S : SeqDom}, hS S = h → ∀ {W : Set Fine[S]}, SupportCollar S W →
      2 * S.L ≤ S.R * S.L ^ S.mM → ∀ {V : SequenceIndex.LBond S → GLN} {aV0 α : ℝ}, 0 ≤ α →
      (S.L : ℝ) ^ 2 * α ≤ cSmall → RetainedSupportedMinimalOrbitAt hG S W V aV0 α →
      ∃ U₀ : SupportedConfig S W N, SupportedMinimalField S hG W aV0 V U₀ ∧ SupportedRegularField S hG W U₀ α ∧
        RetainedSmallField.IsAxialGauge S (supportedConfigValue S W U₀) := by
  obtain ⟨cSmall, hc, hAx⟩ := axialData_of_blockCharts G hGc h hh
  refine ⟨cSmall, hc, fun {S} hSh {W} hW hRM {V aV0 α} hα hαc hOrbit => ?_⟩
  have hRM' : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by exact_mod_cast hRM
  refine supported_axial_minimal G hG hGc hconn hW hRM hOrbit fun X hX => ?_
  refine hAx S hSh _ α hα hαc (fun μ x => ?_) (fun p hp => blockCharts_of_supported hG hW hRM' hα hX p hp)
  unfold supportedConfigValue
  split_ifs
  · exact hX.1 _
  · exact G.carrier.one_mem

end CoreLean.WalkFamilies

end
