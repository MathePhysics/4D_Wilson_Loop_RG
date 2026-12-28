module

public import CoreLean.P3B10
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:layer-pair`(ii), LIIm: the transport data of a real move on a support

For a gauge field `U` on a support whose plaquettes in the domains are small, and a real form `A'` on the bonds of the
support with `a(x)‖A'‖ ≤ c` (`a(x)` the unit of the layer of `x`), the configuration `e^{ia₀A'}U` (continued by `id`) has
the transport data of `lem:axial-representative` (`AxialTransportData`): it is `e^{ia₀A}U₀` with `U₀` the continued
gauge field, which has the determining-block plaquette charts (`support_determining_plaquettes`), and `A` the form
continued by `0` (`supportMove_value`); `AdmissiblePairAt.mean_transports`
(`retained_admissible_pair_small_fields_of_block_charts`) gives the data.
* `extForm`, `supportMoveForm_eq`, `supportMove_axialData`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative RetainedAdmissiblePair

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" T "]" => Site (SequenceAverages.N0 T)

open Classical in
/-- A form on the bonds of a support, continued by `0`. -/
def extForm (T : SeqDom) (W : Set Fine[T]) (A' : supportBondSet T W → Mat) : Form1 N (SequenceAverages.N0 T) :=
  fun ρ x => if hb : (ρ, x) ∈ supportBondSet T W then A' ⟨(ρ, x), hb⟩ else 0

theorem supportMoveForm_eq (T : SeqDom) (W : Set Fine[T]) (A' : supportBondSet T W → Mat) :
    supportMoveForm T W A' = aC T • extForm T W A' := by
  classical
  funext ρ x
  unfold supportMoveForm extForm
  by_cases hb : (ρ, x) ∈ supportBondSet T W
  · simp only [dif_pos hb, Pi.smul_apply]
  · simp only [dif_neg hb, Pi.smul_apply, smul_zero]

/-- **The transport data of a real move on a support.** -/
theorem supportMove_axialData (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (T : SeqDom), hS T = h → 2 * T.L ≤ T.R * T.L ^ T.mM →
      ∀ (W : Set Fine[T]), SupportCollar T W → ∀ (U : SupportedConfig T W N), (∀ b, U b ∈ G.carrier) →
      ∀ (A' : supportBondSet T W → Mat), (∀ b, A' b ∈ G.lie) → ∀ α₀ : ℝ, 0 ≤ α₀ → (T.L : ℝ) ^ 2 * α₀ ≤ c →
      SupportedChartPlaquettes T W U α₀ →
      (∀ μ x, vectorBlockSpacing T x * ‖extForm T W A' μ x‖ ≤ c) →
      AxialTransportData G T .mean (supportedConfigValue T W (supportMove U A')) := by
  obtain ⟨c₄, -, cSmall, C₁, C₂, -, -, hcSmall, -, -, -, -, -, hPair⟩ :=
    retained_admissible_pair_small_fields_of_block_charts G hGc h hh (r₀ := 1) zero_lt_one
  refine ⟨cSmall / 2, by positivity, ?_⟩
  intro T hTh hRM W hW U hUG A' hA'l α₀ hα₀ hα₀c hPl hA
  let U₀ := supportedConfigValue T W U
  have hLinks : LatticeKappa.IsGField G U₀ := supportedConfigValue_isGField T G W U hUG
  have hChart : ∀ p : BPt T, 1 ≤ p.val.1 → DeterminingBlockPlaquetteChart T p U₀ α₀ :=
    fun p hp => support_determining_plaquettes T hW hRM U hα₀ hPl p hp
  have hAt := (hPair T hTh U₀ (extForm T W A') 0 α₀ hα₀ (hα₀c.trans (by linarith)) hLinks hChart
    (fun μ x => ⟨hA μ x, by simp only [Pi.zero_apply, norm_zero, mul_zero]; positivity⟩)).1
  have hlie : ∀ μ x, extForm T W A' μ x ∈ G.lie := by
    intro μ x
    unfold extForm
    split_ifs
    · exact hA'l _
    · exact G.zero_mem_lie
  have hT := (hAt.mean_transports hlie (fun _ _ => G.zero_mem_lie)).1
  rw [supportMove_value, supportMoveForm_eq]
  exact hT

end RetainedSmallField
end CoreLean

end
