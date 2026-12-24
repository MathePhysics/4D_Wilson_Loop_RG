module

public import CoreLean.ActionCompare
public import CoreLean.ZoneFull
public import CoreLean.ZoneSelf
public import CoreLean.LocalUnitsFrame

@[expose] public section

/-! # The minimality of the chart against the comparison configuration

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(i), the upper bound: "the configuration `U(B̂_t)`
is minimal in this set … Hence `g(B̂_t) ⩽ A(e^{ia₀tX})`".

For `X` with values in `𝔤` and small real `t` the data `B_t ≔ B^{(j)}(tX)` of the comparison configuration
`U(t) = (e^{ia₀tX})^u` are real and lie in the domain of the chart, `U(t)` lies in the data fibre of `e^{iB_t}` and in
the regular set, and the configuration `C(B_t)` of the chart, minimal there, has an action at most that of
`e^{ia₀tX}` (`comp_minimal`).
* `compData`, `comp_minimal`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths RetainedVariational WalkLocal ActionAxial

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- The data `B_t = B^{(j)}(tX)` of the comparison configuration. -/
def compData (X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))) (t : ℝ) : LBond (zoneT S Q univ j hj) → Mat :=
  fun cb => remMap (zoneT S Q univ j hj) (fun _ => True) (fun W => LogM (W : Mat)) oneC cb ((t : ℂ) • X)

lemma compData_eq (X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))) (t : ℝ) (cb : LBond (zoneT S Q univ j hj)) :
    compData S Q hj X t cb = Bseq (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT (zoneT S Q univ j hj).k
      (fun _ => True) (fun W => LogM (W : Mat)) oneC (compB0 S Q hj X t) cb.val.1 cb.val.2.2
      (crd (zoneT S Q univ j hj) cb.val.1 cb.val.2.1) := rfl

/-- **`A(C(B_t)) ⩽ A(e^{ia₀tX})`** for small real `t` (see the module documentation). -/
theorem comp_minimal (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ)) (haV : 0 < Q.P.aV0)
    (hr : 0 < Q.P.C_d * cubeEps S Q) (c : ZoneChart S Q univ j hj)
    (X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))) (hX : ∀ μ x, X μ x ∈ G.lie) :
    ∀ᶠ t : ℝ in 𝓝 0, (∀ cb, compData S Q hj X t cb ∈ G.lie) ∧ ‖compData S Q hj X t‖ < Q.P.C_d * cubeEps S Q ∧
      (action (zoneC S Q hj c (compData S Q hj X t))).re ≤
        (action (AverageHolo.moveC oneC (compB0 S Q hj X t))).re := by
  obtain ⟨c0, hc0, H⟩ := compU_real S Q hj hGc
  have h1 := comp_bseq_small S Q hj X (lt_min hc0 hr)
  have h2 := comp_bounds (hG := hG) S Q hj X haV
  have hR : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) :=
    Complex.continuous_ofReal.tendsto' 0 0 (by simp)
  filter_upwards [hR.eventually h1, hR.eventually h2] with t ht1 ht2
  obtain ⟨hw, -, hre, hsm⟩ := H X hX t fun l hl => (ht1 l hl).trans_le (min_le_left _ _)
  have hdat := compU_data S Q hj X t hsm
  -- the data are real and small
  have hBl : ∀ cb, compData S Q hj X t cb ∈ G.lie := fun cb => by
    rw [compData_eq]; exact hre cb.val.1 (zone_bond_scale S Q hj cb).le cb.val.2.2 _
  have hBr : ‖compData S Q hj X t‖ < Q.P.C_d * cubeEps S Q := by
    refine (pi_norm_lt_iff hr).2 fun cb => ?_
    have hb := ht1 cb.val.1 (zone_bond_scale S Q hj cb).le
    have hle : ‖compData S Q hj X t cb‖ ≤ ‖Bseq (hS (zoneT S Q univ j hj)) (zoneT S Q univ j hj).mT
        (zoneT S Q univ j hj).k (fun _ => True) (fun W => LogM (W : Mat)) oneC (compB0 S Q hj X t) cb.val.1‖ := by
      rw [compData_eq]
      exact RetainedUnit.norm_comp_le_form _ _ _
    exact hle.trans_lt (hb.trans_le (min_le_right _ _))
  refine ⟨hBl, hBr, ?_⟩
  -- the minimality of the chart
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll (compData S Q hj X t) hBr (fun cb => G.lie_subset_lieC (hBl cb))
  obtain ⟨-, -, -, hm⟩ := hreal hBl
  have hm' : SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) Q.P.aV0
      (retainedBackgroundMovedData (zoneV0 S Q univ j hj) (compData S Q hj X t))
      (restrictSupport (zoneT S Q univ j hj) _ (zoneC S Q hj c (compData S Q hj X t))) := hm
  -- the comparison configuration lies in the fibre
  have hfib : restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (compU S Q hj X t) ∈
      SupportedDataFibre (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
        (retainedBackgroundMovedData (zoneV0 S Q univ j hj) (compData S Q hj X t)) := fun c' _ => by
    rw [supportedConfigValue_univ, hdat c']
    simp only [retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one]
    rfl
  -- and in the regular set
  have hB0 : ∀ μ x, compB0 S Q hj X t μ x ∈ G.lie := fun μ x => by
    show aC (zoneT S Q univ j hj) • ((t : ℂ) • X μ x) ∈ G.lie
    exact G.smul_mem_lie (G.smul_mem_lie (hX μ x) t) _
  have hreg0 : SupportedRegularField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ)
      (restrictSupport (zoneT S Q univ j hj) _ (AverageHolo.moveC oneC (compB0 S Q hj X t))) Q.P.aV0 := by
    refine ⟨fun b => ?_, ?_⟩
    · show AverageHolo.moveC oneC (compB0 S Q hj X t) b.val.1 b.val.2 ∈ G.carrier
      simp only [AverageHolo.moveC, oneC, mul_one]
      exact RelativeAverage.exp_mem_of_lie G (hB0 _ _)
    · rw [supportedConfigValue_univ]; exact ht2
  have hreg := gauge_supported_regular (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ)
    (AverageHolo.carrier_le_complexified G hGc hconn) _ hw _ hreg0
  rw [← restrictSupport_gauge] at hreg
  have hle := hm'.2.2 _ hfib hreg
  rw [supportAction_univ, supportAction_univ] at hle
  have hA : action (compU S Q hj X t) = action (AverageHolo.moveC oneC (compB0 S Q hj X t)) := action_gauge _ _
  rw [← hA]
  exact hle

end RetainedSmallField
end CoreLean

end
