module

public import CoreLean.ZoneOrbit
public import CoreLean.RelativeAverageAnalytic
public import CoreLean.RelativeAverageReduce
public import CoreLean.ChartLog
public import CoreLean.RelativeAverageG

@[expose] public section

/-! # The configuration of the polarisation is minimal for its own data

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(ii): Definition `def:regular-terms`(iv) is applied at
a minimal configuration of the data `e^{iB̂}` with `B̂` real and small. We apply it at `E(B) = e^{ia₀𝓗(B)}` itself.
The configuration `C(B) = E(B)^{u(B)}` of the chart is minimal for `e^{iB}` (`RetainedSupportMovedMinimiserAt`), so
`E(B) = C(B)^{u(B)^{−1}}` lies in the data fibre of `V'(B) = (e^{iB})^{u(B)^{−1}}` (`layerData_gauge`), and it is
minimal for them: a regular configuration `U'` in that fibre has the transform `U'^{u(B)}` in the fibre of `e^{iB}`,
regular with the same constant, and the action is gauge invariant (`zone_self_minimal`). The data `V'(B)` are near
`id` for small `B`: `u` is analytic in `B` with `u(0) = id`, so `B ↦ V'(B)(c)` is analytic at `0` with the value `id`
(`zoneData_analyticAt`, `zoneData_near`). Near `id` an element `W` of `G` is `e^{iB̂}` with `B̂ = −i Log W ∈ 𝔤` and
`‖B̂‖ ⩽ (π/2)‖W − id‖` (`log_mem_lie`, `exp_LogM`; `zoneData_log`).
* `zoneU`, `zoneData`, `zoneData_analyticAt`, `zoneData_near`, `zone_self_minimal`, `zoneData_log`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- The gauge transformation `u(B)` of the chart, `C(B) = e^{ia₀𝓗(B)}^{u(B)}`. -/
def zoneU (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → Mat) :
    Site (SequenceAverages.N0 (zoneT S Q univ j hj)) → Matˣ :=
  principalAdmissibleTransformation (zoneT S Q univ j hj) .mean
    (supportedConfigValue (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (zoneOne S Q univ j hj))
    (zoneEc c B)

/-- The data `V'(B) = (e^{iB})^{u(B)^{−1}}` of `e^{ia₀𝓗(B)}`. -/
def zoneData (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → Mat) :
    LBond (zoneT S Q univ j hj) → Matˣ :=
  gaugeLayerData (zoneT S Q univ j hj) (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B)
    (fun x => (zoneU S Q hj c B x)⁻¹)

lemma zoneData_val (c : ZoneChart S Q univ j hj) (B : LBond (zoneT S Q univ j hj) → Mat)
    (cb : LBond (zoneT S Q univ j hj)) :
    ((zoneData S Q hj c B cb : Matˣ) : Mat) =
      (((zoneU S Q hj c B (crd (zoneT S Q univ j hj) 0 cb.val.2.1))⁻¹ : Matˣ) : Mat) *
        NormedSpace.exp (Complex.I • B cb) *
        ((zoneU S Q hj c B (crd (zoneT S Q univ j hj) 0
          ((zoneT S Q univ j hj).bend cb.scale cb.val.2.1 cb.val.2.2)) : Matˣ) : Mat) := by
  simp only [zoneData, gaugeLayerData, retainedBackgroundMovedData, zoneV0_one, Pi.one_apply, mul_one, inv_inv,
    Units.val_mul, expU_val]

/-- **The data `V'(B)(c)` are analytic in `B` at `0`.** -/
theorem zoneData_analyticAt (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q)
    (cb : LBond (zoneT S Q univ j hj)) :
    AnalyticAt ℂ (fun B : LBond (zoneT S Q univ j hj) → Mat => ((zoneData S Q hj c B cb : Matˣ) : Mat)) 0 := by
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, hu, -⟩ := hAll 0 (by rw [norm_zero]; exact hr) (fun _ => (G.lieCSubmodule hG).zero_mem)
  have hval : (fun B : LBond (zoneT S Q univ j hj) → Mat => ((zoneData S Q hj c B cb : Matˣ) : Mat)) =
      fun B => (((zoneU S Q hj c B (crd (zoneT S Q univ j hj) 0 cb.val.2.1))⁻¹ : Matˣ) : Mat) *
        NormedSpace.exp (Complex.I • B cb) *
        ((zoneU S Q hj c B (crd (zoneT S Q univ j hj) 0
          ((zoneT S Q univ j hj).bend cb.scale cb.val.2.1 cb.val.2.2)) : Matˣ) : Mat) :=
    funext fun B => zoneData_val S Q hj c B cb
  rw [hval]
  have h1 : AnalyticAt ℂ (fun B : LBond (zoneT S Q univ j hj) → Mat => B cb) 0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LBond (zoneT S Q univ j hj) => Mat) cb).analyticAt 0
  have hexp : AnalyticAt ℂ (fun B : LBond (zoneT S Q univ j hj) → Mat => NormedSpace.exp (Complex.I • B cb)) 0 :=
    (NormedSpace.exp_analytic _).comp_of_eq (h1.fun_const_smul (c := Complex.I)) rfl
  exact ((RelativeAverage.inv_analyticAt (hu _).1).fun_mul hexp).fun_mul (hu _).1

/-- **The data `V'(B)` are near `id` for small `B`.** -/
theorem zoneData_near (c : ZoneChart S Q univ j hj) (hr : 0 < Q.P.C_d * cubeEps S Q) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ B : LBond (zoneT S Q univ j hj) → Mat, ‖B‖ < δ →
      ∀ cb, ‖((zoneData S Q hj c B cb : Matˣ) : Mat) - 1‖ < ρ := by
  have h0 : ∀ cb, ((zoneData S Q hj c 0 cb : Matˣ) : Mat) = 1 := fun cb => by
    have hu0 : zoneU S Q hj c 0 = fun _ => 1 := c.move.2.1
    rw [zoneData_val, hu0]
    simp
  have hev : ∀ᶠ B in 𝓝 (0 : LBond (zoneT S Q univ j hj) → Mat),
      ∀ cb, ((zoneData S Q hj c B cb : Matˣ) : Mat) ∈ ball (1 : Mat) ρ := by
    refine Filter.eventually_all.2 fun cb => ?_
    have hc := (zoneData_analyticAt S Q hj c hr cb).continuousAt
    rw [ContinuousAt, h0 cb] at hc
    exact hc (ball_mem_nhds _ hρ)
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ, hδ, fun B hB cb => ?_⟩
  have := h (show dist B 0 < δ by rw [dist_zero_right]; exact hB) cb
  rwa [mem_ball, dist_eq_norm] at this

/-- **`e^{ia₀𝓗(B)}` is minimal for its data `V'(B)`**, which lie in `G`, for real data `B` of the chart. -/
theorem zone_self_minimal (hComplex : G.carrier ≤ G.complexified) (c : ZoneChart S Q univ j hj)
    {B : LBond (zoneT S Q univ j hj) → Mat} (hBr : ‖B‖ < Q.P.C_d * cubeEps S Q) (hB : ∀ cb, B cb ∈ G.lie) :
    SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) Q.P.aV0
      (zoneData S Q hj c B) (restrictSupport (zoneT S Q univ j hj) _ (zoneEc c B)) ∧
    (∀ x, zoneU S Q hj c B x ∈ G.carrier) := by
  classical
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll B hBr (fun cb => G.lie_subset_lieC (hB cb))
  obtain ⟨-, hu, -, hm⟩ := hreal hB
  have hu' : ∀ x, zoneU S Q hj c B x ∈ G.carrier := hu
  have hm' : SupportedMinimalField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ) Q.P.aV0
      (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B)
      (restrictSupport (zoneT S Q univ j hj) _ ((zoneEc c B).gauge (zoneU S Q hj c B))) := hm
  have huinv : ∀ x, (zoneU S Q hj c B x)⁻¹ ∈ G.carrier := fun x => G.carrier.inv_mem (hu' x)
  have hE : zoneEc c B = ((zoneEc c B).gauge (zoneU S Q hj c B)).gauge (fun x => (zoneU S Q hj c B x)⁻¹) :=
    (RelativeAverage.gauge_gauge_inv _ _).symm
  have hCfib := (supportedFibre_univ_iff (zoneT S Q univ j hj) _ _).1 hm'.1
  have hEfib : ∀ cb, layerData (zoneT S Q univ j hj) (zoneEc c B) cb = zoneData S Q hj c B cb := fun cb => by
    rw [hE, layerData_gauge, zoneData]
    simp only [gaugeLayerData, hCfib]
  have hEreg : SupportedRegularField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ)
      (restrictSupport (zoneT S Q univ j hj) _ (zoneEc c B)) Q.P.aV0 := by
    rw [hE, restrictSupport_gauge]
    exact gauge_supported_regular _ hG _ hComplex _ huinv _ hm'.2.1
  refine ⟨⟨?_, hEreg, ?_⟩, hu'⟩
  · exact (supportedFibre_univ_iff (zoneT S Q univ j hj) (zoneData S Q hj c B) (zoneEc c B)).2 hEfib
  intro U' hU'f hU'r
  obtain ⟨Y, rfl⟩ : ∃ Y, U' = restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) Y :=
    ⟨_, (support_config_restrict _ _ U').symm⟩
  have hYfib := (supportedFibre_univ_iff (zoneT S Q univ j hj) _ _).1 hU'f
  have hYu : restrictSupport (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ) (Y.gauge (zoneU S Q hj c B)) ∈
      SupportedDataFibre (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
        (retainedBackgroundMovedData (zoneV0 S Q univ j hj) B) := by
    refine (supportedFibre_univ_iff (zoneT S Q univ j hj) _ _).2 fun cb => ?_
    rw [layerData_gauge]
    simp only [gaugeLayerData, hYfib, zoneData, inv_inv]
    group
  have hYr : SupportedRegularField (zoneT S Q univ j hj) hG ((zoneT S Q univ j hj).ef ⁻¹' univ)
      (restrictSupport (zoneT S Q univ j hj) _ (Y.gauge (zoneU S Q hj c B))) Q.P.aV0 := by
    rw [restrictSupport_gauge]
    exact gauge_supported_regular _ hG _ hComplex _ hu' _ hU'r
  have hle := hm'.2.2 _ hYu hYr
  calc supportAction (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
        (restrictSupport (zoneT S Q univ j hj) _ (zoneEc c B))
      = supportAction (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
          (restrictSupport (zoneT S Q univ j hj) _ ((zoneEc c B).gauge (zoneU S Q hj c B))) :=
        (supportAction_gauge (zoneT S Q univ j hj) _ (zoneEc c B) (zoneU S Q hj c B)).symm
    _ ≤ supportAction (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
          (restrictSupport (zoneT S Q univ j hj) _ (Y.gauge (zoneU S Q hj c B))) := hle
    _ = supportAction (zoneT S Q univ j hj) ((zoneT S Q univ j hj).ef ⁻¹' univ)
          (restrictSupport (zoneT S Q univ j hj) _ Y) :=
        supportAction_gauge (zoneT S Q univ j hj) _ Y (zoneU S Q hj c B)

omit [NeZero N] in
/-- **The data near `id` are `e^{iB̂}`** with `B̂ ∈ 𝔤` and `‖B̂‖ ⩽ (π/2)ρ`. -/
theorem zoneData_log (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧ ∀ W : Matˣ, W ∈ G.carrier → ∀ ρ : ℝ, ‖(W : Mat) - 1‖ ≤ ρ → ρ ≤ r →
      (1 / Complex.I) • LogM (W : Mat) ∈ G.lie ∧ ‖(1 / Complex.I) • LogM (W : Mat)‖ ≤ Real.pi / 2 * ρ ∧
      expU (Complex.I • ((1 / Complex.I) • LogM (W : Mat))) = W := by
  obtain ⟨r, hr, hr4, h⟩ := RelativeAverage.log_mem_lie G hGc
  refine ⟨r, hr, hr4, fun W hW ρ hρ hρr => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h W hW ρ hρ hρr
  refine ⟨h1, h2, Units.ext ?_⟩
  rw [expU_val, ← h3]
  exact exp_LogM (lt_of_le_of_lt (hρ.trans hρr) (by linarith only [hr4]))

end RetainedSmallField
end CoreLean

end
