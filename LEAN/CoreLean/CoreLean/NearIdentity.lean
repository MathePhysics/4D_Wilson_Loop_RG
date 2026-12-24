module

public import CoreLean.NearReal
public import CoreLean.CubeFactsExplicit
public import CoreLean.LIIk
public import CoreLean.RetainedSupportCriticalCovariance
public import CoreLean.LP4r
public import CoreLean.CubeAnalyticB
public import CoreLean.RealPointsConvex

@[expose] public section

/-! # `prop:near-pairs`, NP20: the field of the cube chart at real data is critical on `□₀`

Proof of `prop:near-pairs`, "The plaquettes and the current at `τ = 1`": "At a gauge field `𝐔` the configuration
`𝐔₀^{w_cg}` is critical for `𝖲_{n+1}`". The gauge of the cube is that of the cube's chart (FINDINGS F568), whose form is
`𝔥 = 𝓗(B'')` at the data `B''` of the chart (`CubeChart.hB`, `CubeChart.h_eq_hB`). The identity of step 6 is proved
along the data `B''`, and its real points are the real data: there the chart's configuration `𝐂(B'') = Z^{u_{B''}}`,
`Z = e^{ia₀𝓗(B'')}`, is minimal for `e^{iB''}V₀` (the real clause of the move), with an orbit of a small constant
(`cube_chart_explicit` at the trivial base); so it is regular and critical (`regular_of_orbit_min`, the last clause of
the orbit), and so is `Z = 𝐂(B'')^{u_{B''}^{−1}}` on the bonds of `□₀` (`gauge_supported_regular`,
`exists_supportedCriticalField_gaugeSupportedConfig`, `u_{B''}` with values in `G`): `cube_field_critical_real`.
With `near_restrict_minimal` (`Z` minimal on `□₀` for `𝖲_j`) and `chart_moved_real_of_min` at the near chart
(`NearChart.toSupportChart`): `W_j(B_j(Z)) = Z^{T_j(Z)}` on the bonds of `□₀` at real data (`near_identity_real`).
The deviation from the trivial data of `𝖲_j`, its holomorphy, and its real points (`near_dev_facts`, as
`cube_dev_facts`).
* `CubeChart.hB`, `CubeChart.h_eq_hB`, `cube_field_critical_real`, `near_identity_real`, `near_dev_facts`. -/

open Set
open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable {S : SeqDom} {hG : G.LieInput}

/-- **`𝓗(𝔟_{B''})`** of the cube chart at data `B''`. -/
def CubeChart.hB {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
    (c : CubeChart Q n hn k) (B : LBond (cubeT S Q n hn k) → Mat) : Form1 N (SequenceAverages.N0 S) :=
  retainedSupportMovedForm (S := cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
    (cubeΩ S Q n hn k) c.hΩ
    (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
    (cubeV0 S Q n hn k) c.D c.F₀ B

/-- The form of the cube's gauge is `𝓗` at the data `B''(q)`. -/
theorem CubeChart.h_eq_hB {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
    (c : CubeChart Q n hn k) (q : PairOn (N := N) S (cube0 S n k)) : c.h q = c.hB (CubeChart.B Q n hn k q) := rfl

/-- **At real data the field of the cube chart is critical and regular on `□₀`** (see the module documentation). -/
theorem cube_field_critical_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {a : ℝ} (ha : 0 < a) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (c : CubeChart Q n hn k)
      (B : LBond (cubeT S Q n hn k) → Mat), ‖B‖ ≤ r → (∀ cb, B cb ∈ G.lie) →
      ∃ α : ℝ, 0 ≤ α ∧ α ≤ a ∧
        SupportedCriticalField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (AverageHolo.moveC RelativeAverage.oneC (aC S • c.hB B))) ∧
        SupportedRegularField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (AverageHolo.moveC RelativeAverage.oneC (aC S • c.hB B))) α := by
  classical
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨δ, hδ, hCritG⟩ := exists_supportedCriticalField_gaugeSupportedConfig (N := N) hG hGc hconn
    R₀.three_le_L
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  have hL2 : 0 < L ^ 2 := by positivity
  set cax : ℝ := L ^ 2 * min a δ with hcaxdef
  have hcax : 0 < cax := mul_pos hL2 (lt_min ha hδ)
  obtain ⟨cC, hcC, hCh⟩ := cube_chart_explicit G hG hGc hconn R₀ P₀ hP₀ hcax (le_refl (0 : ℝ))
  have hCd := P₀.one_le_C_d
  have hε : 0 < P₀.C_d * (P₀.aV1' / P₀.C_d') :=
    mul_pos (zero_lt_one.trans_le hCd) (div_pos P₀.aV1'_pos P₀.C_d'_pos)
  refine ⟨min (2 * cC) (P₀.C_d * (P₀.aV1' / P₀.C_d') / 2), lt_min (by positivity) (by positivity), ?_⟩
  intro S Q hSL hSame hϱ hM n hn k c B hB hBr
  have e_Cd : Q.P.C_d = P₀.C_d := hSame.2.2.2.2.2.2.1
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  have hSLr : (S.L : ℝ) = L := by rw [hLdef]; exact_mod_cast hSL
  have hSL0 : (0 : ℝ) < S.L := by rw [hSLr]; linarith
  obtain ⟨hcol, hRM, -⟩ :=
    cube_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM (l := n + 1) (by omega) hn (isScaleCube_stepCube S n k)
  have hBl : ∀ cb, B cb ∈ G.lieC := fun cb => G.lie_subset_lieC (hBr cb)
  -- the chart's configuration at `B` is minimal for `e^{iB}V₀`
  have hBs : ‖B‖ < Q.P.C_d * cubeEps S Q := by
    have h1 := hB.trans (min_le_right _ _)
    rw [e_Cd]; unfold cubeEps; rw [e_aV1', e_Cd']
    linarith
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll B hBs hBl
  obtain ⟨-, huG, -, hmin⟩ := hreal hBr
  -- the orbit of `e^{iB}V₀`
  have hOneG : LatticeKappa.IsGField G (fun _ _ => (1 : GLN) : Config N (SequenceAverages.N0 S)) :=
    fun _ _ => G.carrier.one_mem
  have hPlOne : ∀ μ ν y, μ ≠ ν → PlaqIn (fineSet S (cube0 S n k)) μ ν y →
      hs ((plaq (fun _ _ => (1 : GLN) : Config N (SequenceAverages.N0 S)) μ ν y : Mat) - 1) ≤
        0 * (a0 S / sp S.L S.k (n + 1)) ^ 2 := fun μ ν y _ _ => by
    rw [plaq_one, Units.val_one, sub_self, zero_mul, CoreLean.SupportCont.hs_zero]
  obtain ⟨-, hOrbB⟩ := hCh S Q hSL hSame hϱ hM n hn k (fun _ _ => 1) hOneG 0 (cC / S.L) le_rfl
    (div_pos hcC hSL0) (by rw [mul_zero]; exact hcC.le) (by rw [mul_div_cancel₀ _ hSL0.ne']) hPlOne
  have hBε : ‖B‖ ≤ 2 * ((S.L : ℝ) ^ 2 * 0) + 2 * (0 + 1) * ((S.L : ℝ) * (cC / S.L)) := by
    rw [mul_div_cancel₀ _ hSL0.ne']
    have := hB.trans (min_le_left _ _)
    linarith
  obtain ⟨α, hα, hαc, hOrb⟩ := hOrbB B hBε hBr
  have hTL : (((cubeT S Q n hn k).L : ℕ) : ℝ) = L := hSLr
  have hαa : α ≤ min a δ := by
    rw [hTL, hcaxdef] at hαc
    exact le_of_mul_le_mul_left hαc hL2
  -- regular and critical
  have hregC := regular_of_orbit_min (Q := cubeDQ S Q n hn k) (P := Q.P) (hm := Q.m₁_le) hComplex hOrb _ hmin
  have hO := hOrb
  obtain ⟨-, -, -, -, hCrit⟩ := hO
  have hcritC := hCrit _ hmin
  -- `Z = 𝐂^{u^{−1}}`
  set u := principalAdmissibleTransformation (cubeT S Q n hn k) .mean
    (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
    (AverageHolo.moveC (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (cubeOne S Q n hn k)) (aC (cubeT S Q n hn k) • c.hB B)) with hudef
  have huinv : ∀ x, (u x)⁻¹ ∈ G.carrier := fun x => G.carrier.inv_mem (huG x)
  have hone : supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (cubeOne S Q n hn k) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
  have hZ : restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (AverageHolo.moveC RelativeAverage.oneC (aC S • c.hB B)) =
      gaugeSupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (fun x => (u x)⁻¹)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          ((AverageHolo.moveC (supportedConfigValue (cubeT S Q n hn k)
            (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
            (aC (cubeT S Q n hn k) • c.hB B)).gauge u)) := by
    rw [show gaugeSupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (fun x => (u x)⁻¹) _ = _ from supportGauge_restrict (cubeT S Q n hn k) _ _ (fun x => (u x)⁻¹),
      gauge_gauge, hone]
    congr 1
    funext μ x
    simp only [Config.gauge, inv_mul_cancel, inv_one, one_mul, mul_one]
    rfl
  refine ⟨α, hα, hαa.trans (min_le_left _ _), ?_, ?_⟩
  · rw [hZ]
    exact hCritG (S := cubeT S Q n hn k) hSL hRM hcol hα (hαa.trans (min_le_right _ _)) hregC hcritC _ huinv
  · rw [hZ]
    exact gauge_supported_regular (S := cubeT S Q n hn k) hG _ hComplex _ huinv _ hregC

/-- **The identity of step 6 at real data** (see the module documentation): for real data `B''` of the cube chart,
small, and `Z = e^{ia₀𝓗(B'')}`, if the deviation `B_j` of `Z` from the trivial data of `𝖲_j` is defined, real and in
the polydisc of the near chart, then `W_j(B_j) = Z^{T_j(Z)}` on the bonds of `□₀`. -/
theorem near_identity_real (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (c₀ : CubeChart Q n hn k) {j : ℕ} (hj : j ≤ S.k),
      j ≤ n + 1 → ∀ (c : NearChart S Q n k j hj) (B : LBond (cubeT S Q n hn k) → Mat), ‖B‖ ≤ r →
      (∀ cb, B cb ∈ G.lie) →
    ∀ (hdef : SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le
        (cube0 S n k) (nearOne S Q n k j hj)
        (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (AverageHolo.moveC RelativeAverage.oneC (aC S • c₀.hB B))))
      (hsmall : ‖supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le
        (cube0 S n k) (nearOne S Q n k j hj)
        (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (AverageHolo.moveC RelativeAverage.oneC (aC S • c₀.hB B)))‖ < Q.P.C_d * cubeEps S Q),
      (∀ cb, supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le
        (cube0 S n k) (nearOne S Q n k j hj)
        (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (AverageHolo.moveC RelativeAverage.oneC (aC S • c₀.hB B))) cb ∈ G.lie) →
      restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (nearW (S := S) c (supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le
            (cube0 S n k) (nearOne S Q n k j hj)
            (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
              (AverageHolo.moveC RelativeAverage.oneC (aC S • c₀.hB B))))) =
        gaugeSupportedConfig (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (blockChainTransport (nearT S Q n k j hj)
            (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
              (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
                (AverageHolo.moveC RelativeAverage.oneC (aC S • c₀.hB B)))))
          (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
            (AverageHolo.moveC RelativeAverage.oneC (aC S • c₀.hB B))) := by
  classical
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cax, hcax, hAxC⟩ := retained_support_axial_chart G hG hGc (hS R₀) hh
  obtain ⟨cK, hcK, hRestr⟩ := near_restrict_minimal G hG hGc hconn R₀ P₀ hP₀
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  have hP₀' := hP₀
  obtain ⟨-, -, -, haV0, -, hB₃, -⟩ := hP₀'
  have hB₃0 : 0 < P₀.B₃ := by linarith only [hB₃]
  set a : ℝ := min (min cK P₀.aV0) (cax / (L ^ 2 * (P₀.B₃ * (2 * L ^ 2)))) with hadef
  have ha : 0 < a := lt_min (lt_min hcK haV0) (by positivity)
  obtain ⟨r, hr, hCrit⟩ := cube_field_critical_real G hG hGc hconn R₀ P₀ hP₀ ha
  refine ⟨r, hr, ?_⟩
  intro S Q hSL hSame hϱ hM n hn k c₀ j hj hjn c B hB hBr hdef hsmall hBrj
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have hSLr : (S.L : ℝ) = L := by rw [hLdef]; exact_mod_cast hSL
  -- `Z` at `𝖲_{n+1}` and at `𝖲_j`
  obtain ⟨α, hα, hαa, hcrit, hreg⟩ := hCrit S Q hSL hSame hϱ hM n hn k c₀ B hB hBr
  obtain ⟨hmin, hOrb⟩ := hRestr S Q hSL hSame hϱ hM n hn k hj hjn
    (AverageHolo.moveC RelativeAverage.oneC (aC S • c₀.hB B)) α hα
    (hαa.trans ((min_le_left _ _).trans (min_le_left _ _)))
    (by rw [e_aV0]; exact hαa.trans ((min_le_left _ _).trans (min_le_right _ _))) hcrit hreg
  obtain ⟨hmem, hdata, hmin1⟩ := near_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM n hn k hj
  obtain ⟨hcolQ, hRMQ, hTh, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  set V := restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
    (AverageHolo.moveC RelativeAverage.oneC (aC S • c₀.hB B)) with hVdef
  have hagree : ∀ cb ∈ retainedLayerBonds (nearT S Q n k j hj)
      ((nearT S Q n k j hj).ef '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)),
      layerData (nearT S Q n k j hj) (AverageHolo.moveC RelativeAverage.oneC (aC S • c₀.hB B)) cb =
        layerData (nearT S Q n k j hj)
          (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) V) cb :=
    fun cb hc => support_layerData_local (nearT S Q n k j hj) hcolQ hRMQ _ _ (fun i x hx =>
      (support_config_value_on (nearT S Q n k j hj) _ _ i x hx).symm) cb hc
  have hVmin := (supportedMinimal_congr hagree V).1 hmin
  have hOrbV := orbit_congr hagree hOrb
  -- the constant of the orbit is small
  have hα' : 0 ≤ Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * α)) := by rw [e_B₃]; positivity
  have hα'c : (((nearT S Q n k j hj).L : ℕ) : ℝ) ^ 2 * (Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * α))) ≤ cax := by
    have hTL : (((nearT S Q n k j hj).L : ℕ) : ℝ) = L := hSLr
    rw [hTL, hSLr, e_B₃]
    have h1 : α ≤ cax / (L ^ 2 * (P₀.B₃ * (2 * L ^ 2))) := hαa.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  have hAxC' : ∀ (X : SupportedConfig (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) N)
      (β : ℝ), 0 ≤ β → (((nearT S Q n k j hj).L : ℕ) : ℝ) ^ 2 * β ≤ cax →
      SupportedRegularField (nearT S Q n k j hj) hG (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) X β →
      AxialTransportData G (nearT S Q n k j hj) .mean
        (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) X) :=
    fun X β hβ hβc hX => hAxC (nearT S Q n k j hj) hTh hRMQ _ hcolQ X β hβ hβc hX
  exact chart_moved_real_of_min hComplex (c.toSupportChart hmem (hdata _ (div_nonneg Q.P.aV1'_pos.le
    Q.P.C_d'_pos.le)) hmin1 V hdef hsmall) hcolQ hRMQ hAxC' hBrj hα' hα'c hOrbV hVmin

open Classical in
/-- **The deviation from the trivial data of `𝖲_j`, its holomorphy, and the real points** (as `cube_dev_facts`, at the
trivial base): for a form `A` on the bonds of `□₀` with `a_i‖A‖ ⩽ c₁` on the bonds of `Ω_i(𝖲_j)`, the deviation of
`e^{ia₀A}` from the trivial data is defined, at most `K·Lc₁`, in `𝔤^c`, the data and the chain transports of `e^{ia₀A''}`
are analytic in `A''` at `A`, and the deviation is real when `A` is. -/
theorem near_dev_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c K : ℝ, 0 < c ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k),
    ∀ A : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) → Mat,
      (∀ b, A b ∈ G.lieC) → ∀ c₁ : ℝ, 0 < c₁ → (S.L : ℝ) * c₁ ≤ c →
      (∀ i (b : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)),
        b.val ∈ supportBondSet (nearT S Q n k j hj)
          ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩ SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) →
        sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i * ‖A b‖ ≤ c₁) →
      SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
        (nearOne S Q n k j hj) (supportMove (nearOne S Q n k j hj) A) ∧
      ‖supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
        (nearOne S Q n k j hj) (supportMove (nearOne S Q n k j hj) A)‖ ≤ K * ((S.L : ℝ) * c₁) ∧
      (∀ cb, supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
        (nearOne S Q n k j hj) (supportMove (nearOne S Q n k j hj) A) cb ∈ G.lieC) ∧
      (∀ cb : LBond (nearT S Q n k j hj), AnalyticAt ℂ
        (fun A'' : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) → Mat =>
          ((layerData (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
            (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (supportMove (nearOne S Q n k j hj) A'')) cb :
              Matˣ) : Mat)) A) ∧
      (∀ x, AnalyticAt ℂ
        (fun A'' : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) → Mat =>
          ((blockChainTransport (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
            (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (supportMove (nearOne S Q n k j hj) A'')) x :
              Matˣ) : Mat)) A) ∧
      ((∀ b, A b ∈ G.lie) → ∀ cb, supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P
        Q.m₁_le (cube0 S n k) (nearOne S Q n k j hj) (supportMove (nearOne S Q n k j hj) A) cb ∈ G.lie) := by
  classical
  let h := hS R₀
  have hh : 1 ≤ h := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc h hh
  obtain ⟨cdev, K, hcdev, hK, hDev⟩ := supportDeviation_bound_lieC G hG hGc h hh
  obtain ⟨cDA, hcDA, hDA⟩ := supported_data_analyticAt G hG hGc h hh
  obtain ⟨cWA, hcWA, hWA⟩ := supported_W_analyticAt G hG hGc h hh
  obtain ⟨creal, hcreal, hDataReal⟩ := supported_data_real G hG hGc h hh
  obtain ⟨rdev, hrdev, hDevLie⟩ := supportDeviation_mem_lie G hGc
  have hK1 : (0 : ℝ) < K + 1 := by linarith only [hK]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c : ℝ := min (min (min cmem cdev) (min cDA cWA)) (min creal
      (min (Real.log 2 / (2 * (K + 1))) (rdev / (K + 1)))) with hcdef
  have hc : 0 < c :=
    lt_min (lt_min (lt_min hcmem hcdev) (lt_min hcDA hcWA)) (lt_min hcreal (lt_min (by positivity) (by positivity)))
  refine ⟨c, K, hc, hK, ?_⟩
  intro S Q hSL hSame hϱ hM n hn k j hj A hAl' c₁ hc₁ hc₁c hAT
  have k2 : c ≤ cmem := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have k3 : c ≤ cdev := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have k4 : c ≤ cDA := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k5 : c ≤ cWA := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have k6 : c ≤ creal := (min_le_right _ _).trans (min_le_left _ _)
  have k7 : c ≤ Real.log 2 / (2 * (K + 1)) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k8 : c ≤ rdev / (K + 1) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hcol, hRM, hTh, hThD, -, hmT, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  have hone : supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
  have hFG : LatticeKappa.IsGField G (supportedConfigValue (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj)) := by
    rw [hone]; intro _ _; exact G.carrier.one_mem
  have hUbG' : ∀ b, nearOne S Q n k j hj b ∈ G.carrier := fun _ => G.carrier.one_mem
  have hPl : ∀ i μ ν x, μ ≠ ν → PlaqIn ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) μ ν x →
      hs ((plaq (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (nearOne S Q n k j hj)) μ ν x : Mat) - 1) ≤ 0 * (a0 (nearT S Q n k j hj) /
          sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i) ^ 2 := fun i μ ν x _ _ => by
    rw [hone, LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero, zero_mul]
  have hTL : (((nearT S Q n k j hj).L : ℕ) : ℝ) = S.L := rfl
  have hmem := hMem (nearT S Q n k j hj) hTh _ hcol hRM _ hFG 0 le_rfl (by rw [mul_zero]; exact hcmem.le) hPl
  have hK1c : K * ((S.L : ℝ) * c₁) ≤ (K + 1) * c :=
    (mul_le_mul_of_nonneg_left hc₁c hK).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hc.le)
  have hKlog : K * ((((nearT S Q n k j hj).L : ℕ) : ℝ) * c₁) < Real.log 2 := by
    have h2 := mul_le_mul_of_nonneg_left k7 hK1.le
    have e : (K + 1) * (Real.log 2 / (2 * (K + 1))) = Real.log 2 / 2 := by
      field_simp [hK1.ne']
    rw [e] at h2
    rw [hTL]
    linarith only [hK1c, h2, hlog]
  have h0 : ((nearT S Q n k j hj).L : ℝ) ^ 2 * 0 ≤ c := by rw [mul_zero]; exact hc.le
  obtain ⟨hdef, hBn, hBl⟩ := hDev (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
    hThD hcol hRM hmT (nearOne S Q n k j hj) hUbG' A hAl' 0 c₁ le_rfl hc₁
    (h0.trans k3) (hc₁c.trans k3) hKlog hPl hAT
  have hBn' : ‖supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
      (nearOne S Q n k j hj) (supportMove (nearOne S Q n k j hj) A)‖ ≤ K * ((S.L : ℝ) * c₁) := hBn
  refine ⟨hdef, hBn', hBl,
    hDA (nearT S Q n k j hj) hTh hmT _ hcol hRM (nearOne S Q n k j hj) hUbG' A hAl' 0 c₁ le_rfl hc₁
      (h0.trans k4) (hc₁c.trans k4) hPl hAT,
    hWA (nearT S Q n k j hj) hTh hmT _ hcol hRM (nearOne S Q n k j hj) hUbG' A hAl' 0 c₁ le_rfl hc₁
      (h0.trans k5) (hc₁c.trans k5) hPl hAT,
    fun hreal => ?_⟩
  have hVG := hDataReal (nearT S Q n k j hj) hTh hmT _ hcol hRM (nearOne S Q n k j hj) hUbG' A hAl' 0 c₁ le_rfl hc₁
    (h0.trans k6) (hc₁c.trans k6) hPl hAT hreal
  have hBr : ‖supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
      (nearOne S Q n k j hj) (supportMove (nearOne S Q n k j hj) A)‖ ≤ rdev := by
    have h2 := mul_le_mul_of_nonneg_left k8 hK1.le
    rw [mul_div_cancel₀ _ hK1.ne'] at h2
    exact hBn'.trans (hK1c.trans h2)
  exact hDevLie hdef hVG hmem hBr

/-- The form `𝓗(B'')` of the cube chart on the bonds of `□₀`, in the units of `T_j`. -/
def nearHf {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
    (c₀ : CubeChart Q n hn k) (j : ℕ) (hj : j ≤ S.k) (B : LBond (cubeT S Q n hn k) → Mat) :
    supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) → Mat :=
  fun b => c₀.hB B b.val.1 b.val.2

/-- `Z = e^{ia₀𝓗(B'')}` on the bonds of `□₀`, in the units of `T_j`. -/
def nearZr {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
    (c₀ : CubeChart Q n hn k) (j : ℕ) (hj : j ≤ S.k) (B : LBond (cubeT S Q n hn k) → Mat) :
    SupportedConfig (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) N :=
  supportMove (nearOne S Q n k j hj) (nearHf c₀ j hj B)

/-- `B_j`: the deviation of `Z` from the trivial data of `𝖲_j`. -/
def nearBj {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
    (c₀ : CubeChart Q n hn k) (j : ℕ) (hj : j ≤ S.k) (B : LBond (cubeT S Q n hn k) → Mat) :
    LBond (nearT S Q n k j hj) → Mat :=
  supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
    (nearOne S Q n k j hj) (nearZr c₀ j hj B)

/-- The restriction of `e^{ia₀𝓗}` to the bonds of `□₀` is `nearZr`. -/
theorem restrict_move_eq_nearZr {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
    (c₀ : CubeChart Q n hn k) (j : ℕ) (hj : j ≤ S.k) (B : LBond (cubeT S Q n hn k) → Mat) :
    restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (AverageHolo.moveC RelativeAverage.oneC (aC S • c₀.hB B)) = nearZr c₀ j hj B := by
  funext b
  change expU (Complex.I • (aC S • c₀.hB B) b.val.1 b.val.2) * (1 : GLN) =
    expU ((Complex.I * aC S) • c₀.hB B b.val.1 b.val.2) * (1 : GLN)
  have e : Complex.I • (aC S • c₀.hB B) b.val.1 b.val.2 = (Complex.I * aC S) • c₀.hB B b.val.1 b.val.2 := by
    show Complex.I • (aC S • c₀.hB B b.val.1 b.val.2) = (Complex.I * aC S) • c₀.hB B b.val.1 b.val.2
    exact smul_smul (Complex.I) (aC S) (c₀.hB B b.val.1 b.val.2 : Mat)
  rw [e]

open Classical in
/-- **The bounds of `𝓗(B'')`**: holomorphic in `B''`, with values in `𝔤^c` (in `𝔤` at real `B''`), and
`a_i‖𝓗(B'')‖ ⩽ C_mm‖B''‖` on the bonds of `Ω_i(𝖲_j)`. -/
theorem cube_hB_facts {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
    (c₀ : CubeChart Q n hn k) {j : ℕ} (hj : j ≤ S.k) (hjn : j ≤ n + 1) (B : LBond (cubeT S Q n hn k) → Mat)
    (hB : ‖B‖ < Q.P.C_d * cubeEps S Q) (hBl : ∀ cb, B cb ∈ G.lieC) :
    AnalyticAt ℂ (fun B' => nearHf c₀ j hj B') B ∧ (∀ b, nearHf c₀ j hj B b ∈ G.lieC) ∧
      ((∀ cb, B cb ∈ G.lie) → ∀ b, nearHf c₀ j hj B b ∈ G.lie) ∧
      ∀ i (b : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)),
        b.val ∈ supportBondSet (nearT S Q n k j hj)
          ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩ SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) →
        sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i * ‖nearHf c₀ j hj B b‖ ≤ Q.P.Cmm * ‖B‖ := by
  obtain ⟨-, -, hAll⟩ := c₀.move
  obtain ⟨hA, hAl, -, -, -, hnorm, -, -, hreal, -⟩ := hAll B hB hBl
  refine ⟨?_, fun b => hAl _ _, fun hr b => (hreal hr).1 _ _, ?_⟩
  · rw [analyticAt_pi_iff]
    intro b
    have h1 := (analyticAt_pi_iff.1 hA) b.val.1
    exact (analyticAt_pi_iff.1 h1) b.val.2
  · have h1 := landauValueNorm_nonneg (S := cubeT S Q n hn k) (-3)
      (Ds2 (aC (cubeT S Q n hn k)) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
        (D1 (aC (cubeT S Q n hn k)) (supportedConfigValue (cubeT S Q n hn k)
          (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k)) (c₀.hB B)))
    have h2 := landauValueNorm_nonneg (S := cubeT S Q n hn k) (-3)
      (fun i => Lap (aC (cubeT S Q n hn k)) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k)) (c₀.hB B i))
    have hle : landauFieldNorm (S := cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
          (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k)) (fun _ => 1) (c₀.hB B) +
        landauValueNorm (S := cubeT S Q n hn k) (fun _ => 1) (-3)
          (Ds2 (aC (cubeT S Q n hn k)) (supportedConfigValue (cubeT S Q n hn k)
            (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k))
            (D1 (aC (cubeT S Q n hn k)) (supportedConfigValue (cubeT S Q n hn k)
              (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k)) (c₀.hB B))) +
        landauValueNorm (S := cubeT S Q n hn k) (fun _ => 1) (-3)
          (fun i => Lap (aC (cubeT S Q n hn k)) (supportedConfigValue (cubeT S Q n hn k)
            (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k)) (c₀.hB B i)) ≤
        Q.P.Cmm * ‖B‖ := hnorm
    have hfin : landauFieldNorm (S := cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k)) (fun _ => 1) (c₀.hB B) ≤
        Q.P.Cmm * ‖B‖ := by linarith only [h1, h2, hle]
    have hone : supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (cubeOne S Q n hn k) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
    rw [hone] at hfin
    intro i b hb
    exact near_h_layer S Q hn k hj hjn (c₀.hB B) hfin i b.val hb

open Classical in
/-- **The identity of step 6** (`prop:near-pairs`, "as in the proof of Proposition `prop:cube-gauge` this identity
extends … by holomorphy"): there are `r > 0` and `K` such that for data `B''` of the cube chart in the polydisc
`‖B''‖ < r` with values in `𝔤^c`, the deviation `B_j` of `Z = e^{ia₀𝓗(B'')}` from the trivial data of `𝖲_j` is
defined, in `𝔤^c`, at most `K·L(|C_mm| + 1)r < C_dε`, and `W_j(B_j) = Z^{T_j(Z)}` on the bonds of `□₀`. Both sides are
holomorphic in `B''` (`chart_moved_analyticAt` along `deviation_param_analyticAt`; the chain transports by
`near_dev_facts`), and they agree at the real points (`near_identity_real`), so they agree on the polydisc
(`extend_real_identity_convex`). -/
theorem near_identity (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r : ℝ, 0 < r ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) (c₀ : CubeChart Q n hn k) {j : ℕ} (hj : j ≤ S.k),
      j ≤ n + 1 → ∀ (c : NearChart S Q n k j hj) (B : LBond (cubeT S Q n hn k) → Mat), ‖B‖ < r →
      (∀ cb, B cb ∈ G.lieC) →
      SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
        (nearOne S Q n k j hj) (nearZr c₀ j hj B) ∧
      ‖nearBj c₀ j hj B‖ < Q.P.C_d * cubeEps S Q ∧ (∀ cb, nearBj c₀ j hj B cb ∈ G.lieC) ∧
      ∀ b : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k),
        ((nearW (S := S) c (nearBj c₀ j hj B) b.val.1 b.val.2 : GLN) : Mat) =
          ((blockChainTransport (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
            (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearZr c₀ j hj B)) b.val.2 : GLN) : Mat) *
          ((nearZr c₀ j hj B b : GLN) : Mat) *
          (((blockChainTransport (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
            (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearZr c₀ j hj B))
              (b.val.2 + unit (SequenceAverages.N0 (nearT S Q n k j hj)) b.val.1))⁻¹ : GLN) : Mat) := by
  obtain ⟨r₀, hr₀, hReal⟩ := near_identity_real G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cdev, K, hcdev, hK, hDev⟩ := near_dev_facts G hG hGc R₀ P₀ hP₀
  have hCd := P₀.one_le_C_d
  set ε₀ : ℝ := P₀.C_d * (P₀.aV1' / P₀.C_d') with hε₀def
  have hε₀ : 0 < ε₀ := mul_pos (zero_lt_one.trans_le hCd) (div_pos P₀.aV1'_pos P₀.C_d'_pos)
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  set Cm : ℝ := |P₀.Cmm| + 1 with hCmdef
  have hCm : 0 < Cm := by positivity
  have hK1 : (0 : ℝ) < K + 1 := by linarith only [hK]
  set r : ℝ := min (min r₀ (ε₀ / 2)) (min (cdev / (L * Cm)) (ε₀ / (2 * ((K + 1) * (L * Cm))))) with hrdef
  have hr : 0 < r := lt_min (lt_min hr₀ (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨r, hr, ?_⟩
  intro S Q hSL hSame hϱ hM n hn k c₀ j hj hjn c B hB hBl
  have e_Cd : Q.P.C_d = P₀.C_d := hSame.2.2.2.2.2.2.1
  have e_Cd' : Q.P.C_d' = P₀.C_d' := hSame.2.2.2.2.2.2.2.1
  have e_aV1' : Q.P.aV1' = P₀.aV1' := hSame.2.2.2.2.2.2.2.2.2.1
  have e_Cmm : Q.P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  have hSLr : (S.L : ℝ) = L := by rw [hLdef]; exact_mod_cast hSL
  have hεQ : Q.P.C_d * cubeEps S Q = ε₀ := by
    unfold cubeEps; rw [e_Cd, e_aV1', e_Cd']
  -- the constant `c₁ = (|C_mm| + 1)r` of the layers
  have hc₁ : 0 < Cm * r := mul_pos hCm hr
  have hLc₁ : (S.L : ℝ) * (Cm * r) ≤ cdev := by
    rw [hSLr]
    have h1 : r ≤ cdev / (L * Cm) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  have hKc₁ : K * ((S.L : ℝ) * (Cm * r)) < ε₀ := by
    rw [hSLr]
    have h1 : r ≤ ε₀ / (2 * ((K + 1) * (L * Cm))) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : K * (L * (Cm * r)) ≤ (K + 1) * (L * (Cm * r)) :=
      mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
    have h3 : (K + 1) * (L * (Cm * r)) * 2 ≤ ε₀ := by linarith only [h1]
    linarith only [h2, h3, hε₀]
  -- the facts at a point of the polydisc
  have hpt : ∀ X : LBond (cubeT S Q n hn k) → Mat, ‖X‖ < r → (∀ cb, X cb ∈ G.lieC) →
      AnalyticAt ℂ (fun B' => nearHf c₀ j hj B') X ∧
      ((∀ cb, X cb ∈ G.lie) → ∀ b, nearHf c₀ j hj X b ∈ G.lie) ∧
      SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
        (nearOne S Q n k j hj) (nearZr c₀ j hj X) ∧
      ‖nearBj c₀ j hj X‖ < Q.P.C_d * cubeEps S Q ∧ (∀ cb, nearBj c₀ j hj X cb ∈ G.lieC) ∧
      (∀ cb : LBond (nearT S Q n k j hj), AnalyticAt ℂ
        (fun A'' : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) → Mat =>
          ((layerData (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
            (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (supportMove (nearOne S Q n k j hj) A'')) cb :
              Matˣ) : Mat)) (nearHf c₀ j hj X)) ∧
      (∀ x, AnalyticAt ℂ
        (fun A'' : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) → Mat =>
          ((blockChainTransport (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
            (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (supportMove (nearOne S Q n k j hj) A'')) x :
              Matˣ) : Mat)) (nearHf c₀ j hj X)) ∧
      ((∀ cb, X cb ∈ G.lie) → ∀ cb, nearBj c₀ j hj X cb ∈ G.lie) := fun X hX hXl => by
    have hXr : ‖X‖ ≤ r := hX.le
    have hXs : ‖X‖ < Q.P.C_d * cubeEps S Q := by
      rw [hεQ]
      have := hXr.trans ((min_le_left _ _).trans (min_le_right _ _))
      linarith
    obtain ⟨hfA, hfl, hfr, hlay⟩ := cube_hB_facts c₀ hj hjn X hXs hXl
    have hlay' : ∀ i (b : supportBondSet (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)),
        b.val ∈ supportBondSet (nearT S Q n k j hj)
          ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩ SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) →
        sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i * ‖nearHf c₀ j hj X b‖ ≤ Cm * r :=
      fun i b hb => by
        refine (hlay i b hb).trans ?_
        rw [e_Cmm]
        have h1 : P₀.Cmm * ‖X‖ ≤ |P₀.Cmm| * ‖X‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
        have h2 : |P₀.Cmm| * ‖X‖ ≤ |P₀.Cmm| * r := mul_le_mul_of_nonneg_left hXr (abs_nonneg _)
        have h3 : |P₀.Cmm| * r ≤ Cm * r := mul_le_mul_of_nonneg_right (by linarith only) hr.le
        linarith only [h1, h2, h3]
    obtain ⟨hdef, hBn, hBl', hdat, hWA, hre⟩ :=
      hDev S Q hSL hSame hϱ hM n hn k hj (nearHf c₀ j hj X) hfl (Cm * r) hc₁ hLc₁ hlay'
    refine ⟨hfA, hfr, hdef, ?_, hBl', hdat, hWA, fun hr' => hre (hfr hr')⟩
    rw [hεQ]
    exact lt_of_le_of_lt hBn hKc₁
  obtain ⟨hmem, hdata, hmin⟩ := near_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM n hn k hj
  have hεc : 0 ≤ cubeEps S Q := div_nonneg Q.P.aV1'_pos.le Q.P.C_d'_pos.le
  obtain ⟨-, -, hdefB, hsmB, hBlB, -, -, -⟩ := hpt B hB hBl
  refine ⟨hdefB, hsmB, hBlB, fun b => ?_⟩
  -- the two sides as functions of the data
  let F : (LBond (cubeT S Q n hn k) → Mat) → Mat := fun X =>
    ((nearW (S := S) c (nearBj c₀ j hj X) b.val.1 b.val.2 : GLN) : Mat)
  let H : (LBond (cubeT S Q n hn k) → Mat) → Mat := fun X =>
    ((blockChainTransport (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearZr c₀ j hj X)) b.val.2 : GLN) : Mat) *
    ((nearZr c₀ j hj X b : GLN) : Mat) *
    (((blockChainTransport (nearT S Q n k j hj) (supportedConfigValue (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearZr c₀ j hj X))
        (b.val.2 + unit (SequenceAverages.N0 (nearT S Q n k j hj)) b.val.1))⁻¹ : GLN) : Mat)
  have hF : ∀ X ∈ Metric.ball (0 : LBond (cubeT S Q n hn k) → Mat) r, (∀ i, X i ∈ G.lieC) →
      AnalyticAt ℂ F X := by
    intro X hX hXl
    rw [mem_ball_zero_iff] at hX
    obtain ⟨hfA, -, hdef, hsm, hBjl, hdat, -, -⟩ := hpt X hX hXl
    have hBj := deviation_param_analyticAt (hG := hG) (Q := derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k))
      (P := Q.P) (hm := Q.m₁_le) (Y := cube0 S n k) (nearOne S Q n k j hj) (fun X' => nearHf c₀ j hj X') X hfA
      hdef hdat
    exact (chart_moved_analyticAt (c.toSupportChart hmem (hdata _ hεc) hmin (nearZr c₀ j hj X) hdef hsm)
      (nearBj c₀ j hj X) hsm hBjl b.val.1 b.val.2).comp_of_eq hBj rfl
  have hH : ∀ X ∈ Metric.ball (0 : LBond (cubeT S Q n hn k) → Mat) r, (∀ i, X i ∈ G.lieC) →
      AnalyticAt ℂ H X := by
    intro X hX hXl
    rw [mem_ball_zero_iff] at hX
    obtain ⟨hfA, -, -, -, -, -, hWA, -⟩ := hpt X hX hXl
    have hT1 := (hWA b.val.2).comp_of_eq hfA rfl
    have hT2 := (hWA (b.val.2 + unit (SequenceAverages.N0 (nearT S Q n k j hj)) b.val.1)).comp_of_eq hfA rfl
    have hc : AnalyticAt ℂ (fun X' => nearHf c₀ j hj X' b) X := (analyticAt_pi_iff.1 hfA) b
    have hZ : AnalyticAt ℂ (fun X' => ((nearZr c₀ j hj X' b : GLN) : Mat)) X := by
      have e : (fun X' => ((nearZr c₀ j hj X' b : GLN) : Mat)) =
          fun X' => NormedSpace.exp ((Complex.I * aC S) • nearHf c₀ j hj X' b) * ((1 : GLN) : Mat) := by
        funext X'
        simp only [nearZr, supportMove, Units.val_mul, expU_val]
        rfl
      rw [e]
      exact ((NormedSpace.exp_analytic _).comp_of_eq (hc.fun_const_smul (c := Complex.I * aC S)) rfl).fun_mul
        analyticAt_const
    exact (hT1.mul hZ).mul (CoreLean.RelativeAverage.inv_analyticAt hT2)
  have hR : ∀ X ∈ Metric.ball (0 : LBond (cubeT S Q n hn k) → Mat) r, (∀ i, X i ∈ G.lie) → F X = H X := by
    intro X hX hXr
    rw [mem_ball_zero_iff] at hX
    have hXl : ∀ i, X i ∈ G.lieC := fun i => G.lie_subset_lieC (hXr i)
    obtain ⟨-, -, hdef, hsm, -, -, -, hre⟩ := hpt X hX hXl
    have hid := hReal S Q hSL hSame hϱ hM n hn k c₀ hj hjn c X
      (hX.le.trans ((min_le_left _ _).trans (min_le_left _ _))) hXr
      (by rw [restrict_move_eq_nearZr]; exact hdef) (by rw [restrict_move_eq_nearZr]; exact hsm)
      (by rw [restrict_move_eq_nearZr]; exact hre hXr)
    rw [restrict_move_eq_nearZr] at hid
    have hb := congrFun hid b
    rw [gaugeSupportedConfig_apply] at hb
    have hv := congrArg (fun V : GLN => (V : Mat)) hb
    simp only [Units.val_mul] at hv
    exact hv
  exact extend_real_identity_convex hG hGc Metric.isOpen_ball (convex_ball 0 r) (Metric.mem_ball_self hr) F H hF hH
    hR B (mem_ball_zero_iff.2 hB) hBl

end RetainedSmallField
end CoreLean

end
