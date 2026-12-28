module

public import CoreLean.LayerPairMainStatement
public import CoreLean.LIIg
public import CoreLean.RetainedBondProjection
public import CoreLean.P3B8

@[expose] public section

/-! # `lem:layer-pair`(ii), LIIh: the covariance of the data, the deviation, and the moved data

For a gauge transformation `k` of the sites: the data of `U^k|_Y` are the transforms `k(y₋)M(c)k(y₊)⁻¹` of the data of
`U` (`layerData_gauge`, and the locality of the data on the support, `support_layerData_local`); the deviation of the
transformed pair is `β(B)(c) = Ad_{k(y₋)}B(c)` (`principalLog_Ad`); and the data moved by `β(z)` are the transforms of
the data moved by `z` (`expU_conj`).
* `devGauge`, `supportData_gauge`, `supportDeviation_gauge`, `movedData_gauge`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `β(z)(c) = Ad_{k(y₋)}z(c)`, `y₋` the first end of the layer bond `c`. -/
def devGauge (T : SeqDom) (k : Site (SequenceAverages.N0 T) → Matˣ) (z : LBond T → Mat) : LBond T → Mat :=
  fun c => Ad (k (crd T 0 c.val.2.1)) (z c)

theorem movedData_gauge (T : SeqDom) (k : Site (SequenceAverages.N0 T) → Matˣ) (V₀ : LBond T → Matˣ)
    (z : LBond T → Mat) :
    retainedBackgroundMovedData (gaugeLayerData T V₀ k) (devGauge T k z) =
      gaugeLayerData T (retainedBackgroundMovedData V₀ z) k := by
  funext c
  simp only [retainedBackgroundMovedData, gaugeLayerData, devGauge]
  have e : expU (Complex.I • Ad (k (crd T 0 c.val.2.1)) (z c)) =
      k (crd T 0 c.val.2.1) * expU (Complex.I • z c) * (k (crd T 0 c.val.2.1))⁻¹ := by
    rw [expU_conj, Ad_smul]
  rw [e]
  group

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

theorem supportData_gauge (hcol : SupportCollar T Yf) (hRM : 2 * (T).L ≤ (T).R * (T).L ^ (T).mM)
    (U : SupportedConfig T Yf N) (k : Site (SequenceAverages.N0 T) → Matˣ) (c : LBond T)
    (hc : c ∈ retainedLayerBonds T ((T).ef '' Yf)) :
    supportData hG Q P hm Y (supportGauge U k) c = gaugeLayerData T (supportData hG Q P hm Y U) k c := by
  have h1 : layerData T (supportedConfigValue T Yf (supportGauge U k)) c =
      layerData T ((supportedConfigValue T Yf U).gauge k) c :=
    support_layerData_local T hcol hRM _ _ (fun i x hx => support_config_value_on T Yf _ i x hx) c hc
  change layerData T (supportedConfigValue T Yf (supportGauge U k)) c = _
  rw [h1, layerData_gauge]
  rfl

/-- **The deviation of the transformed pair.** -/
theorem supportDeviation_gauge (hcol : SupportCollar T Yf) (hRM : 2 * (T).L ≤ (T).R * (T).L ^ (T).mM)
    (U V : SupportedConfig T Yf N) (k : Site (SequenceAverages.N0 T) → Matˣ) :
    supportDeviation hG Q P hm Y (supportGauge U k) (supportGauge V k) =
      devGauge T k (supportDeviation hG Q P hm Y U V) := by
  classical
  funext c
  unfold supportDeviation devGauge
  by_cases hc : c ∈ retainedLayerBonds T ((T).ef '' Yf)
  · simp only [if_pos hc]
    have hM : supportDeviationMatrix hG Q P hm Y (supportGauge U k) (supportGauge V k) c =
        (k (crd T 0 c.val.2.1) : Mat) * supportDeviationMatrix hG Q P hm Y U V c *
          (((k (crd T 0 c.val.2.1))⁻¹ : Matˣ) : Mat) := by
      unfold supportDeviationMatrix
      have hV : layerData T (supportedConfigValue T Yf (supportGauge V k)) c =
          gaugeLayerData T (layerData T (supportedConfigValue T Yf V)) k c :=
        supportData_gauge (hG := hG) (P := P) (Y := Y) hcol hRM V k c hc
      rw [hV, supportData_gauge hcol hRM U k c hc]
      simp only [gaugeLayerData, mul_inv_rev, inv_inv, Units.val_mul]
      simp only [mul_assoc]
      rw [← mul_assoc ((((k (crd T 0 ((T).bend c.scale c.val.2.1 c.val.2.2)))⁻¹ : Matˣ)) : Mat),
        Units.inv_mul, one_mul]
    rw [hM, principalLog_Ad]
    simp only [Ad, smul_mul_assoc, mul_smul_comm]
  · simp only [if_neg hc, Ad]
    simp

end RetainedSmallField
end CoreLean

end
