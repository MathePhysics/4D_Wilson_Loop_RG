import CoreLean.LIIh

/-! # `lem:layer-pair`(ii), LIIi: minimality and the axial gauge under the transformation `k̄`

(K2) A gauge transformation with values in `G` maps the supported minimal fields of the data `V₀` (at any level of
regularity) to those of the transformed data: the fibres correspond (`layerData_gauge` and the locality of the data),
the regularity is preserved (`gauge_supported_regular`), and the action is invariant (`supportAction_gauge`).
(K3) The transformation `k̄`, constant on each block `Δ(y)`, preserves the axial gauge relative to `id`: the mean
transports of the averages along a chain of `Δ(y)` are conjugated by the constant `k(y)` (`block_gauge_child`).
* `fibre_gauge`, `minimal_gauge_any`, `blockConst_mem`, `blockConst_on_block`, `axial_oneC_blockConst`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)
local notation "liftSite[" S "]" => SFCov.ups (hS S) (SeqDom.mT S) (SeqDom.k S)

theorem fibre_gauge (S : SeqDom) (W : Set Fine[S]) (hW : SupportCollar S W)
    (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (u : Fine[S] → Matˣ) (V₀ : LBond S → Matˣ)
    (U : SupportedConfig S W N) (hU : U ∈ SupportedDataFibre S W V₀) :
    gaugeSupportedConfig S W u U ∈ SupportedDataFibre S W (gaugeLayerData S V₀ u) := by
  intro c hc
  let F := supportedConfigValue S W U
  change layerData S (supportedConfigValue S W (restrictSupport S W (F.gauge u))) c = gaugeLayerData S V₀ u c
  rw [support_layerData_local S hW hRM _ (F.gauge u) (support_config_value_on S W _) c hc, layerData_gauge]
  have hData : layerData S F c = V₀ c := hU c hc
  simp only [gaugeLayerData, hData]

/-- **(K2): minimality is covariant under a gauge transformation with values in `G`, at any level.** -/
theorem minimal_gauge_any {hG : G.LieInput} (hComplex : G.carrier ≤ G.complexified) (S : SeqDom)
    (W : Set Fine[S]) (hW : SupportCollar S W) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (u : Fine[S] → Matˣ)
    (hu : ∀ x, u x ∈ G.carrier) {a : ℝ} (V₀ : LBond S → Matˣ) (U : SupportedConfig S W N)
    (hU : SupportedMinimalField S hG W a V₀ U) :
    SupportedMinimalField S hG W a (gaugeLayerData S V₀ u) (gaugeSupportedConfig S W u U) := by
  let v : Fine[S] → Matˣ := fun x => (u x)⁻¹
  have hv : ∀ x, v x ∈ G.carrier := fun x => G.carrier.inv_mem (hu x)
  have hAction (X : SupportedConfig S W N) :
      supportAction S W (gaugeSupportedConfig S W u X) = supportAction S W X := by
    rw [show X = restrictSupport S W (supportedConfigValue S W X) from (support_config_restrict S W X).symm]
    simp only [gaugeSupportedConfig, support_config_restrict, supportAction_gauge]
  refine ⟨fibre_gauge S W hW hRM u V₀ U hU.1, gauge_supported_regular S hG W hComplex u hu U hU.2.1, ?_⟩
  intro Y hY hReg
  have hF := fibre_gauge S W hW hRM v _ Y hY
  rw [gaugeLayerData_inv S V₀ u] at hF
  have hR := gauge_supported_regular S hG W hComplex v hv Y hReg
  have h := hU.2.2 _ hF hR
  have hRight : gaugeSupportedConfig S W u (gaugeSupportedConfig S W v Y) = Y :=
    gaugeSupportedConfig_gaugeSupportedConfig_inv u Y
  rw [← hAction U, ← hAction (gaugeSupportedConfig S W v Y), hRight] at h
  exact h

theorem blockConst_mem (S : SeqDom) (k : Fine[S] → Matˣ) (hk : ∀ x, k x ∈ G.carrier) (x : Fine[S]) :
    blockConst S k x ∈ G.carrier := hk _

/-- `k̄` takes the value `k(y)` on the block `Δ(y)`. -/
theorem blockConst_on_block (S : SeqDom) (k : Fine[S] → Matˣ) (p : BPt S) (x : Fine[S])
    (hx : S.ef x ∈ S.Δy p.val) : blockConst S k x = k (crd S 0 p.val.2) := by
  unfold blockConst
  rw [determiningBlockOfFine_eq S x p hx]

/-- **(K3): `k̄` preserves the axial gauge relative to `id`.** -/
theorem axial_oneC_blockConst (S : SeqDom) (C : Cfg[S]) (hC : AxialTransportData G S .mean C)
    (hAx : InAxialGauge S .mean (RelativeAverage.oneC : Cfg[S]) C) (k : Fine[S] → Matˣ)
    (hk : ∀ x, k x ∈ G.carrier) :
    InAxialGauge S .mean (RelativeAverage.oneC : Cfg[S]) (C.gauge (blockConst S k)) := by
  intro p j hj z hz x
  rw [block_gauge_child S .mean C hC (blockConst S k) (blockConst_mem S k hk) p hj z hz x, hAx p j hj z hz x]
  have h1 : blockTransport .mean (averaged S (RelativeAverage.oneC : Cfg[S]) j) (embedSite[S] j z) (hS S) x = 1 := by
    rw [RetainedGauge.averaged_oneC]
    exact RelativeAverage.trans_oneC _ _ _
  rw [h1]
  have hjk : j + 1 ≤ S.k := (Nat.succ_le_of_lt hj).trans p.property.1
  have ha : S.ef (liftSite[S] (j + 1) z) ∈ S.Δy p.val := by
    have := levelPoint_ups S hjk z
    change levelPoint S 0 (liftSite[S] (j + 1) z) ∈ S.Δy p.val
    rw [this]; exact hz
  have hb : S.ef (liftSite[S] j (ofs (embedSite[S] j z) (offP (hS S) x))) ∈ S.Δy p.val := by
    have := levelPoint_ups S (Nat.le_of_succ_le hjk) (ofs (embedSite[S] j z) (offP (hS S) x))
    change levelPoint S 0 _ ∈ S.Δy p.val
    rw [this]; exact child_in_block S p hj z hz x
  rw [blockConst_on_block S k p _ ha, blockConst_on_block S k p _ hb, mul_one, mul_inv_cancel]

end RetainedSmallField
end CoreLean

end
