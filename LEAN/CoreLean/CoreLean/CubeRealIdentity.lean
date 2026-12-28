module

public import CoreLean.CubeReal
public import CoreLean.CubeRealData
public import CoreLean.LIIp

@[expose] public section

/-! # `prop:cube-gauge`, CG6c-3: the identity `(𝐔₀^u)^ĝ = W` at a real representative

Proof of `prop:cube-gauge`, "The transformation", at the real points: `(𝐔₀^u)^g = W` with `g` the element of
`lem:axial-representative` for `𝐔₀^u` and the axial gauge of `id`. On the bonds of `□₀` let `𝐕 = 𝐔₀^u`. Its deviation from
the trivial data is `B''` (`cube_data_eq`, `supportDeviation_congr`). If `𝐕` is minimal for its data, with an orbit and
the transport data, the cube's chart at `𝐕` has `U(B'') = 𝐕^{W_𝐕}` on the bonds of `□₀` (`cube_moved_real`), and
`U(B'') = W` (`toSupportChart_moved`). For `u` with values in `G` on `□₀`, `W_𝐕 = ūW_{𝐔₀}u^{−1}` (`W_supportGauge`) with
`W_{𝐔₀} = id` (`cubeDerived_W_one`), so `W_𝐕 = ĝ` and `W = (𝐔₀^u)^ĝ` on the bonds of `□₀` (`cube_identity_real`).
* `supportGauge_restrict`, `cube_identity_real`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- The transform of the restriction is the restriction of the transform. -/
theorem supportGauge_restrict (T : SeqDom) (W : Set (Site (SequenceAverages.N0 T)))
    (F : Config N (SequenceAverages.N0 T)) (u : Site (SequenceAverages.N0 T) → GLN) :
    supportGauge (restrictSupport T W F) u = restrictSupport T W (F.gauge u) := by
  funext b
  unfold supportGauge
  change u b.val.2 * supportedConfigValue T W (restrictSupport T W F) b.val.1 b.val.2 *
      (u (b.val.2 + unit _ b.val.1))⁻¹ = u b.val.2 * F b.val.1 b.val.2 * (u (b.val.2 + unit _ b.val.1))⁻¹
  rw [support_config_value_on T W F b.val.1 b.val.2 b.2]

variable {S : SeqDom} {hG : G.LieInput}

/-- **The identity `(𝐔₀^u)^ĝ = W` at a real representative** (see the module documentation). -/
theorem cube_identity_real {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
    (c : CubeChart Q n hn k) (q : PairOn (N := N) S (cube0 S n k))
    (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hmem : ∀ c, cubeV0 S Q n hn k c ∈ G.carrier)
    (hdata : SupportedRegularData (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (cubeV0 S Q n hn k) (cubeEps S Q))
    (hmin : SupportedMinimalField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Q.P.aV0
      (cubeV0 S Q n hn k) (cubeOne S Q n hn k))
    (hcol : SupportCollar (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k))
    (hRM : 2 * (cubeT S Q n hn k).L ≤ (cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM)
    (hD : Nonempty (DerivedChart S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))))
    (hBl : ∀ c, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q)) c ∈
        G.lieC)
    (hW : ∀ b : supportBondSet (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k),
      ‖(((pairConfig S q).gauge (cubeU S n k q) b.val.1 b.val.2 : GLN) : Mat) - 1‖ < 1)
    (hdef : SupportDeviationDefined hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k)
      (supportMove (cubeOne S Q n hn k) (CubeChart.X Q n hn k q)))
    (hsmall : ‖CubeChart.B Q n hn k q‖ < Q.P.C_d * cubeEps S Q)
    (hBr : ∀ c, CubeChart.B Q n hn k q c ∈ G.lie)
    (hu : ∀ x ∈ SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k, cubeU S n k q x ∈ G.carrier)
    (hF₀ : AxialTransportData G (cubeT S Q n hn k) .mean
      (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (cubeDerived (S := S) Q n hn k q U))))
    {α : ℝ}
    (hOrb : RetainedSupportedMinimalOrbitAt hG (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          ((cubeDerived (S := S) Q n hn k q U).gauge (cubeU S n k q))))) Q.P.aV0 α)
    (hVmin : SupportedMinimalField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Q.P.aV0
      (layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          ((cubeDerived (S := S) Q n hn k q U).gauge (cubeU S n k q)))))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        ((cubeDerived (S := S) Q n hn k q U).gauge (cubeU S n k q))))
    (hF : AxialTransportData G (cubeT S Q n hn k) .mean
      (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          ((cubeDerived (S := S) Q n hn k q U).gauge (cubeU S n k q)))))
    (hAx : IsAxialGauge (cubeT S Q n hn k) (cubeDerived (S := S) Q n hn k q U))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (fineSet S (cube0 S n k)) μ) :
    (((cubeDerived Q n hn k q U).gauge (cubeU S n k q)).gauge (CubeChart.ghat Q n hn k q U)) μ x = c.W q μ x := by
  set V := restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
    ((cubeDerived (S := S) Q n hn k q U).gauge (cubeU S n k q)) with hV
  -- the deviation of `𝐕` is `B''`
  have hdat := cube_data_eq Q n hn k q U hD hBl hcol hRM hW
  have hBeq : supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k) V =
      CubeChart.B Q n hn k q := supportDeviation_congr hdat
  have hdefV : SupportDeviationDefined hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k) V :=
    (supportDeviationDefined_congr hdat).2 hdef
  have hsmallV : ‖supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k) V‖ <
      Q.P.C_d * cubeEps S Q := by rw [hBeq]; exact hsmall
  have hBrV : ∀ c, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k) V c ∈
      G.lie := by rw [hBeq]; exact hBr
  -- `U(B'') = 𝐕^{W_𝐕}` and `U(B'') = W`
  have hreal := cube_moved_real c hmem hdata hmin hcol hRM V hdefV hsmallV hBrV hOrb hVmin hF
  have hmov : (c.toSupportChart hmem hdata hmin V hdefV hsmallV).moved
      (supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k) V) = c.W q := by
    rw [hBeq]; exact c.toSupportChart_moved q
  rw [hmov] at hreal
  -- `W_𝐕 = ĝ`
  have hWV : ∀ y, blockChainTransport (cubeT S Q n hn k)
      (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) V) y =
      CubeChart.ghat Q n hn k q U y := fun y => by
    have h := W_supportGauge (cubeT S Q n hn k) hRM _ hcol
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (cubeDerived (S := S) Q n hn k q U)) hF₀ (cubeU S n k q) hu y
    have e : V = supportGauge (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (cubeDerived (S := S) Q n hn k q U)) (cubeU S n k q) :=
      (supportGauge_restrict (cubeT S Q n hn k) _ (cubeDerived (S := S) Q n hn k q U) (cubeU S n k q)).symm
    have h1 := cubeDerived_W_one Q n hn k q U hAx y
    rw [e]
    refine h.trans ?_
    rw [h1, mul_one]
    rfl
  -- read the identity at the bond
  have hb := congrFun hreal ⟨(μ, x), hx⟩
  change c.W q μ x = (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) V).gauge
    (blockChainTransport (cubeT S Q n hn k)
      (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) V)) μ x at hb
  rw [hb]
  have hval : supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) V μ x =
      ((cubeDerived (S := S) Q n hn k q U).gauge (cubeU S n k q)) μ x :=
    support_config_value_on (cubeT S Q n hn k) _ _ μ x hx
  change CubeChart.ghat Q n hn k q U x * ((cubeDerived (S := S) Q n hn k q U).gauge (cubeU S n k q)) μ x *
      (CubeChart.ghat Q n hn k q U (x + unit (SequenceAverages.N0 S) μ))⁻¹ =
    blockChainTransport (cubeT S Q n hn k)
      (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) V) x *
      supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) V μ x *
      (blockChainTransport (cubeT S Q n hn k)
        (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) V)
          (x + unit (SequenceAverages.N0 S) μ))⁻¹
  rw [← hWV x, ← hWV (x + unit (SequenceAverages.N0 S) μ), ← hval]

end RetainedSmallField
end CoreLean

end
