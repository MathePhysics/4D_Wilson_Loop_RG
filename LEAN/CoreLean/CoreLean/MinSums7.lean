module

public import CoreLean.PolarisationChart
public import CoreLean.ZoneFull
public import CoreLean.NearDerivatives
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! # `lem:minimal-sums`(ii), MS7: the configuration `e^{ia₀𝓗_m(B_m)}` is critical and regular

BALABAN_CORE.tex, proof of `lem:minimal-sums`(ii): "Let `𝐔' ≔ e^{ia₀𝓗_m(B_m)}`, a gauge field. […] The configuration `U`
is critical and lies in `𝔘(a^v_0)` for `𝖲_m`, by the first step, and so does `𝐔' = U^{w^{−1}}`, by Lemma
`lem:problem-covariance`."

For real `B` in the polydisc of the chart, `C(B) = (e^{ia₀𝓗(B)})^{u(B)}` is minimal for the data `e^{iB}`, which are
regular with the constant `C_{MD}‖B‖_∞` (`retained_background_moved_supported_regular`); by the orbit statement of the
minimal sequence (`zone_setting_facts`) `C(B)` is critical and regular with the constant `B₃C_{MD}‖B‖_∞`
(`gauge_supported_regular`). For `‖B‖_∞ ⩽ r` this constant is below the threshold of
`retained_support_problem_covariance`, whose transform by `u(B)^{−1}` is `e^{ia₀𝓗(B)}`: it is critical and regular with
the same constant, and lies in `G` (`zone_real_regular`). This is the proof of `zone_real_orbit` up to the transform.
* `zone_real_regular`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal MultiscaleAverages

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`e^{ia₀𝓗(B)}` is critical and regular** with the constant `B₃C_{MD}‖B‖_∞`, for real `B` (see the module
documentation). -/
theorem zone_real_regular (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ r CM : ℝ, 0 < r ∧ 0 < CM ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ S.k) (c : ZoneChart S Q univ m hm) (B : LBond (zoneT S Q univ m hm) → Mat),
      (∀ cb, B cb ∈ G.lie) → ‖B‖ ≤ r → ‖B‖ < Q.P.C_d * cubeEps S Q →
      SupportedCriticalField (zoneT S Q univ m hm) hG ((zoneT S Q univ m hm).ef ⁻¹' univ)
          (restrictSupport (zoneT S Q univ m hm) ((zoneT S Q univ m hm).ef ⁻¹' univ)
            (zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q univ m hm)))) ∧
        SupportedRegularField (zoneT S Q univ m hm) hG ((zoneT S Q univ m hm).ef ⁻¹' univ)
          (restrictSupport (zoneT S Q univ m hm) ((zoneT S Q univ m hm).ef ⁻¹' univ)
            (zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q univ m hm)))) (Q.P.B₃ * (CM * ‖B‖)) ∧
        Q.P.B₃ * (CM * ‖B‖) ≤ Q.P.aV0 := by
  classical
  obtain ⟨rM, CM, hrM, hCM5, hMD⟩ := retained_background_moved_supported_regular G hGc R₀.L
  obtain ⟨δc, hδc, hCov⟩ := retained_support_problem_covariance hG hGc hconn R₀.L R₀.three_le_L
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hP₀' := hP₀
  obtain ⟨-, -, -, haV0, haV1, hB₃, -⟩ := hP₀'
  have hCM : 0 < CM := by linarith only [hCM5]
  have hB₃0 : 0 < P₀.B₃ := lt_of_lt_of_le one_pos hB₃
  obtain ⟨r₃, hr₃d⟩ : ∃ r : ℝ, r = min rM (min (P₀.aV1 / CM) (min (δc / (P₀.B₃ * CM)) (P₀.aV0 / (P₀.B₃ * CM)))) :=
    ⟨_, rfl⟩
  have hr₃ : 0 < r₃ := by
    rw [hr₃d]
    exact lt_min hrM (lt_min (div_pos haV1 hCM) (lt_min (div_pos hδc (by positivity)) (div_pos haV0 (by positivity))))
  have hr₃M : r₃ ≤ rM := by rw [hr₃d]; exact min_le_left _ _
  have hr₃V1 : CM * r₃ ≤ P₀.aV1 := by
    have : r₃ ≤ P₀.aV1 / CM := by rw [hr₃d]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ hCM] at this; linarith only [this]
  have hr₃δ : P₀.B₃ * (CM * r₃) ≤ δc := by
    have : r₃ ≤ δc / (P₀.B₃ * CM) := by
      rw [hr₃d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
  have hr₃a : P₀.B₃ * (CM * r₃) ≤ P₀.aV0 := by
    have : r₃ ≤ P₀.aV0 / (P₀.B₃ * CM) := by
      rw [hr₃d]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this; linarith only [this]
  refine ⟨r₃, CM, hr₃, hCM, ?_⟩
  intro S Q hSL hSame hϱ hM m hm1 hm c B hB hBr hBc
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have hZ := isCubeUnion_univ S S.mM (m - 1)
  obtain ⟨hcol, hRM, -, -, hWide, -, -, -, -, -, -, -, hOrbC⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hm1 hm hZ
  obtain ⟨hV0G, hV0reg, -⟩ := zone_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM hm1 hm hZ
  have hTL : (zoneT S Q univ m hm).L = R₀.L := hSL
  -- the orbit at the data `e^{iB}`
  obtain ⟨hG', hreg⟩ := hMD (zoneT S Q univ m hm) hTL hRM univ hWide (zoneV0 S Q univ m hm) ‖B‖ (norm_nonneg _)
    (hBr.trans hr₃M) (hV0reg _ (norm_nonneg _)) hV0G B le_rfl hB
  have horb : RetainedSupportedMinimalOrbitAt hG (zoneT S Q univ m hm) ((zoneT S Q univ m hm).ef ⁻¹' univ)
      (retainedBackgroundMovedData (zoneV0 S Q univ m hm) B) Q.P.aV0 (Q.P.B₃ * (CM * ‖B‖)) :=
    hOrbC _ _ (by positivity) (by
      rw [e_aV1]; exact (mul_le_mul_of_nonneg_left hBr hCM.le).trans hr₃V1) hG' hreg
  obtain ⟨U₁, hU₁reg, -, hiff, hcrit⟩ := horb
  -- the minimiser of the chart
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, -, -, -, -, -, -, hreal, -⟩ := hAll B hBc (fun cb => G.lie_subset_lieC (hB cb))
  obtain ⟨-, hu, -, hm₁⟩ := hreal hB
  set u₁ := principalAdmissibleTransformation (zoneT S Q univ m hm) .mean
    (supportedConfigValue (zoneT S Q univ m hm) ((zoneT S Q univ m hm).ef ⁻¹' univ) (zoneOne S Q univ m hm))
    (zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q univ m hm))) with hu₁
  set M₁ := restrictSupport (zoneT S Q univ m hm) ((zoneT S Q univ m hm).ef ⁻¹' univ)
    ((zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q univ m hm))).gauge u₁) with hM₁
  have hm₁' : SupportedMinimalField (zoneT S Q univ m hm) hG ((zoneT S Q univ m hm).ef ⁻¹' univ) Q.P.aV0
      (retainedBackgroundMovedData (zoneV0 S Q univ m hm) B) M₁ := hm₁
  have hu₁G : ∀ x, u₁ x ∈ G.carrier := hu
  -- `M₁` is regular with the constant `B₃C_{MD}‖B‖`
  obtain ⟨v₁, hv₁G, -, hv₁⟩ := (hiff M₁).1 ⟨hm₁'.1, hm₁'.2.1, hcrit M₁ hm₁'⟩
  have hM₁reg : SupportedRegularField (zoneT S Q univ m hm) hG ((zoneT S Q univ m hm).ef ⁻¹' univ) M₁
      (Q.P.B₃ * (CM * ‖B‖)) := by
    rw [hv₁]; exact gauge_supported_regular (zoneT S Q univ m hm) hG ((zoneT S Q univ m hm).ef ⁻¹' univ) hComplex v₁
      hv₁G U₁ hU₁reg
  -- the transform by `u₁⁻¹`
  have hα : 0 ≤ Q.P.B₃ * (CM * ‖B‖) := by rw [e_B₃]; positivity
  have hαr : Q.P.B₃ * (CM * ‖B‖) ≤ P₀.B₃ * (CM * r₃) := by
    rw [e_B₃]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBr hCM.le) hB₃0.le
  obtain ⟨hbij, -, hcritmap, -, -⟩ := hCov (zoneT S Q univ m hm) hTL hRM ((zoneT S Q univ m hm).ef ⁻¹' univ) hcol _
    hα (hαr.trans hr₃δ) (retainedBackgroundMovedData (zoneV0 S Q univ m hm) B) (fun x => (u₁ x)⁻¹)
    (fun x => G.carrier.inv_mem (hu₁G x))
  have hXmem := hbij.mapsTo ⟨hm₁'.1, hM₁reg⟩
  have hXcrit := hcritmap M₁ ⟨hm₁'.1, hM₁reg⟩ (hcrit M₁ hm₁')
  have hback : gaugeSupportedConfig (zoneT S Q univ m hm) ((zoneT S Q univ m hm).ef ⁻¹' univ) (fun x => (u₁ x)⁻¹) M₁ =
      restrictSupport (zoneT S Q univ m hm) ((zoneT S Q univ m hm).ef ⁻¹' univ)
        (zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q univ m hm))) := by
    have h := restrictSupport_gauge (zoneT S Q univ m hm) ((zoneT S Q univ m hm).ef ⁻¹' univ)
      (zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q univ m hm))) u₁
    have h1 := gaugeSupportedConfig_gaugeSupportedConfig u₁ (fun x => (u₁ x)⁻¹)
      (restrictSupport (zoneT S Q univ m hm) ((zoneT S Q univ m hm).ef ⁻¹' univ)
        (zoneE (S := S) c B : Config N (SequenceAverages.N0 (zoneT S Q univ m hm))))
    have e : ((fun x => (u₁ x)⁻¹) * u₁ : Site (SequenceAverages.N0 (zoneT S Q univ m hm)) → Matˣ) = 1 := by
      funext x; exact inv_mul_cancel (u₁ x)
    rw [e, gaugeSupportedConfig_one] at h1
    exact (congrArg _ h).trans h1
  rw [hback] at hXmem hXcrit
  refine ⟨hXcrit, hXmem.2, ?_⟩
  rw [e_aV0]; exact hαr.trans hr₃a


/-- **The averages of `e^{ia₀𝓗_m(B)}` on the layer of `𝖲_i`**, `1 ≤ i ≤ m`: for real `B` near `0`, `M^i(e^{ia₀𝓗_m(B)}) =
e^{iB_i}` with a real `B_i`, `‖B_i‖_∞ ≤ K‖B‖_∞` (see the module documentation). -/
theorem zone_data_exp (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ ρ K : ℝ, 0 < ρ ∧ 0 ≤ K ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {i m : ℕ}, 1 ≤ i → i ≤ m → ∀ (hi : i ≤ S.k) (hm : m ≤ S.k) (c : ZoneChart S Q univ m hm)
      (B : LBond (zoneT S Q univ m hm) → G.lieCSubmodule hG), (∀ cb, (B cb : Mat) ∈ G.lie) → ‖B‖ < ρ →
      ‖B‖ < Q.P.C_d * cubeEps S Q →
    ∃ Bi : LBond (zoneT S Q univ i hi) → G.lieCSubmodule hG, (∀ cb, (Bi cb : Mat) ∈ G.lie) ∧ ‖Bi‖ ≤ K * ‖B‖ ∧
      ∀ cb, layerData (zoneT S Q univ i hi) (zoneE (S := S) c (dataL hG _ B)) cb =
        expU (Complex.I • (Bi cb : Mat)) := by
  classical
  have hh : 1 ≤ hS R₀ := by change 1 ≤ (R₀.L - 1) / 2; have := R₀.three_le_L; omega
  obtain ⟨cd, Kd, hcd, hKd, hDev⟩ := supportDeviation_bound_lieC G hG hGc (hS R₀) hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc (hS R₀) hh
  obtain ⟨rA, CM, hrA, hCM, hReg⟩ := zone_real_regular G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨-, ⟨rG, hrG0, -, hlog⟩, -, -⟩ := Logarithm.logarithm G hGc
  have hP₀' := hP₀
  obtain ⟨-, -, -, -, -, hB₃, -⟩ := hP₀'
  have hB₃0 : 0 < P₀.B₃ := lt_of_lt_of_le one_pos hB₃
  have hCmm0 : 0 ≤ P₀.Cmm := P₀.B₆_nonneg.trans P₀.B₆_le
  have hL0 : (0 : ℝ) < R₀.L := by have := R₀.Lpos; exact_mod_cast this
  have hl2 := Real.log_two_gt_d9
  -- the constants
  set C : ℝ := P₀.Cmm + 1 with hCd
  have hC : 0 < C := by rw [hCd]; linarith only [hCmm0]
  set D : ℝ := (Kd + 1) * (R₀.L * C) with hDd
  have hD : 0 < D := by rw [hDd]; positivity
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = min (min rA (cmem / ((R₀.L : ℝ) ^ 2 * (P₀.B₃ * CM))))
      (min (cd / (2 * (R₀.L * C))) (min rG (1 / 2) / (2 * D))) := ⟨_, rfl⟩
  have hρ : 0 < ρ := by
    rw [hρd]
    refine lt_min (lt_min hrA (by positivity)) (lt_min (by positivity) (div_pos (lt_min hrG0 (by norm_num)) (by positivity)))
  have hρA : ρ ≤ rA := by rw [hρd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hρm : (R₀.L : ℝ) ^ 2 * (P₀.B₃ * (CM * ρ)) ≤ cmem := by
    have h1 : ρ ≤ cmem / ((R₀.L : ℝ) ^ 2 * (P₀.B₃ * CM)) := by
      rw [hρd]; exact (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  have hρd1 : 2 * (R₀.L * C) * ρ ≤ cd := by
    have h1 : ρ ≤ cd / (2 * (R₀.L * C)) := by rw [hρd]; exact (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  have hρd2 : 2 * D * ρ ≤ min rG (1 / 2) := by
    have h1 : ρ ≤ min rG (1 / 2) / (2 * D) := by rw [hρd]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  refine ⟨ρ, Kd * (R₀.L * C), hρ, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM i m hi1 him hi hm c B hBl hB hBc
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have e_Cmm : Q.P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  have hm1 : 1 ≤ m := hi1.trans him
  have hTL : ((zoneT S Q univ i hi).L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hBd : ‖dataL hG _ B‖ < Q.P.C_d * cubeEps S Q := by rw [norm_dataL]; exact hBc
  have hBl' : ∀ cb, dataL hG _ B cb ∈ G.lie := hBl
  -- the configuration `E = e^{ia₀𝓗_m(B)}`: critical, regular, with values in `G`
  obtain ⟨-, hregE, -⟩ := hReg S Q hSL hSame hϱ hM hm1 hm c (dataL hG _ B) hBl'
    (by rw [norm_dataL]; exact hB.le.trans hρA) hBd
  rw [norm_dataL] at hregE
  set E : Config N (SequenceAverages.N0 S) := zoneE (S := S) c (dataL hG _ B) with hEd
  have hEG : LatticeKappa.IsGField G E := fun μ x => hregE.1 ⟨(μ, x), ⟨mem_univ _, mem_univ _⟩⟩
  have hEbd := hregE.2
  have e0 : supportedConfigValue (zoneT S Q univ m hm) ((zoneT S Q univ m hm).ef ⁻¹' univ)
      (restrictSupport (zoneT S Q univ m hm) ((zoneT S Q univ m hm).ef ⁻¹' univ) E) = E :=
    supportedConfigValue_univ _ _
  rw [e0] at hEbd
  -- the sites of the layers of `𝖲_i` lie in those of `𝖲_m`
  have hsite : ∀ i' (x : Site (SequenceAverages.N0 S)),
      x ∈ (zoneT S Q univ i hi).ef ⁻¹' (zoneT S Q univ i hi).Ω i' → i' ≤ i ∧
        x ∈ (zoneT S Q univ m hm).toDomSeq.Ω i' := by
    intro i' x hx
    have hx' : S.ef x ∈ (if i' ≤ i then minimalDomain S Q.P.m₁ Q.mc univ i' else ∅) := hx
    by_cases h : i' ≤ i
    · rw [if_pos h] at hx'
      refine ⟨h, ?_⟩
      show S.ef x ∈ (if i' ≤ m then minimalDomain S Q.P.m₁ Q.mc univ i' else ∅)
      rw [if_pos (h.trans him)]; exact hx'
    · rw [if_neg h] at hx'; exact hx'.elim
  -- the averages of `E` lie in `G`
  obtain ⟨hcol, hRM, hTh, hThD, -, hmT, -, -, -, -, -, -, -⟩ :=
    zone_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM hi1 hi (isCubeUnion_univ S S.mM (i - 1))
  have hαE : 0 ≤ Q.P.B₃ * (CM * ‖B‖) := by rw [e_B₃]; positivity
  have hdG : ∀ cb, layerData (zoneT S Q univ i hi) E cb ∈ G.carrier := by
    refine hMem (zoneT S Q univ i hi) hTh _ hcol hRM E hEG _ hαE ?_ ?_
    · rw [hTL, e_B₃]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB.le hCM.le)
        hB₃0.le) (by positivity)).trans hρm
    · intro i' μ ν x hne hP
      obtain ⟨hi'i, -⟩ := hsite i' x hP.1.1
      have hconv : ∀ y, y ∈ (zoneT S Q univ i hi).ef ⁻¹' (zoneT S Q univ i hi).Ω i' ∩
          (zoneT S Q univ i hi).ef ⁻¹' univ → y ∈ (zoneT S Q univ m hm).ef ⁻¹' univ ∩
            (zoneT S Q univ m hm).toDomSeq.Ω i' := fun y hy => ⟨mem_univ _, (hsite i' y hy.1).2⟩
      exact (hEbd i' (hi'i.trans hi)).1 μ ν x ⟨hconv _ hP.1, hconv _ hP.2.1, hconv _ hP.2.2.1, hconv _ hP.2.2.2⟩
  -- the field of the chart `c`: `a_{i'}‖𝓗_m(B)‖ ≤ C_mm‖B‖` at the sites of `Ω_{i'}`
  obtain ⟨-, -, hAll⟩ := c.move
  obtain ⟨-, -, -, -, -, hland, -⟩ := hAll (dataL hG _ B) hBd (fun cb => (B cb).2)
  have hn₃ : ∀ {ι : Type} [Fintype ι] [Nonempty ι]
      (f : ι → Site (SequenceAverages.N0 (zoneT S Q univ m hm)) → Mat),
      0 ≤ landauValueNorm (S := zoneT S Q univ m hm) (fun _ => 1) (-3) f := fun f => landauValueNorm_nonneg _ f
  have hland' : landauFieldNorm (S := zoneT S Q univ m hm)
      (supportedConfigValue (zoneT S Q univ m hm) (SeqDom.ef (zoneT S Q univ m hm) ⁻¹' univ) (zoneOne S Q univ m hm))
      (fun _ => 1) (zoneH c (dataL hG _ B)) ≤ Q.P.Cmm * ‖dataL hG _ B‖ := by
    have h1 := hn₃ (Ds2 (aC (zoneT S Q univ m hm))
      (supportedConfigValue (zoneT S Q univ m hm) (SeqDom.ef (zoneT S Q univ m hm) ⁻¹' univ) (zoneOne S Q univ m hm))
      (D1 (aC (zoneT S Q univ m hm))
        (supportedConfigValue (zoneT S Q univ m hm) (SeqDom.ef (zoneT S Q univ m hm) ⁻¹' univ)
          (zoneOne S Q univ m hm))
        (zoneH c (dataL hG _ B))))
    have h2 := hn₃ (fun i => Lap (aC (zoneT S Q univ m hm))
      (supportedConfigValue (zoneT S Q univ m hm) (SeqDom.ef (zoneT S Q univ m hm) ⁻¹' univ) (zoneOne S Q univ m hm))
      (zoneH c (dataL hG _ B) i))
    have hland2 : landauFieldNorm (S := zoneT S Q univ m hm)
        (supportedConfigValue (zoneT S Q univ m hm) (SeqDom.ef (zoneT S Q univ m hm) ⁻¹' univ) (zoneOne S Q univ m hm))
        (fun _ => 1) (zoneH c (dataL hG _ B)) +
        landauValueNorm (S := zoneT S Q univ m hm) (fun _ => 1) (-3) (Ds2 (aC (zoneT S Q univ m hm))
          (supportedConfigValue (zoneT S Q univ m hm) (SeqDom.ef (zoneT S Q univ m hm) ⁻¹' univ)
            (zoneOne S Q univ m hm))
          (D1 (aC (zoneT S Q univ m hm))
            (supportedConfigValue (zoneT S Q univ m hm) (SeqDom.ef (zoneT S Q univ m hm) ⁻¹' univ)
              (zoneOne S Q univ m hm))
            (zoneH c (dataL hG _ B)))) +
        landauValueNorm (S := zoneT S Q univ m hm) (fun _ => 1) (-3) (fun i => Lap (aC (zoneT S Q univ m hm))
          (supportedConfigValue (zoneT S Q univ m hm) (SeqDom.ef (zoneT S Q univ m hm) ⁻¹' univ)
            (zoneOne S Q univ m hm))
          (zoneH c (dataL hG _ B) i)) ≤ Q.P.Cmm * ‖dataL hG _ B‖ := hland
    linarith only [hland2, h1, h2]
  have hsz : ∀ μ y, vectorBlockSpacing (zoneT S Q univ m hm) y * ‖zoneH c (dataL hG _ B) μ y‖ ≤
      Q.P.Cmm * ‖B‖ := fun μ y => by
    have h1 := le_landauValueNorm (S := zoneT S Q univ m hm) (fun _ => 1) (-1) (zoneH c (dataL hG _ B)) μ y
    rw [neg_neg, Real.rpow_one] at h1
    simp only [landauSiteWeight, one_mul] at h1
    have h2 : landauValueNorm (S := zoneT S Q univ m hm) (fun _ => 1) (-1) (zoneH c (dataL hG _ B)) ≤
        Q.P.Cmm * ‖B‖ := by
      rw [← norm_dataL hG _ B]; exact (le_max_left _ _).trans hland'
    exact h1.trans h2
  -- the move of the trivial configuration by `𝓗_m(B)` on the support `𝕋` of `𝖲_i`
  set A' : supportBondSet (zoneT S Q univ i hi) ((zoneT S Q univ i hi).ef ⁻¹' (univ : Set (Tor (ellT S.L S.mT)))) → Mat :=
    fun b => zoneH c (dataL hG _ B) b.val.1 b.val.2 with hA'd
  have hA'l : ∀ b, A' b ∈ G.lieC := fun b => zoneH_mem c hBd (fun cb => (B cb).2) _ _
  have hlayer : ∀ α₁ : ℝ, Q.P.Cmm * ‖B‖ ≤ α₁ → ∀ i'
      (b : supportBondSet (zoneT S Q univ i hi) ((zoneT S Q univ i hi).ef ⁻¹' (univ : Set (Tor (ellT S.L S.mT))))),
      b.val ∈ supportBondSet (zoneT S Q univ i hi) ((zoneT S Q univ i hi).ef ⁻¹' (zoneT S Q univ i hi).Ω i' ∩
        (zoneT S Q univ i hi).ef ⁻¹' (univ : Set (Tor (ellT S.L S.mT)))) →
      sp (zoneT S Q univ i hi).L (zoneT S Q univ i hi).k i' * ‖A' b‖ ≤ α₁ := by
    intro α₁ hα₁ i' b hb
    obtain ⟨-, hy⟩ := hsite i' b.val.2 hb.1.1
    have hsc : i' ≤ (zoneT S Q univ m hm).toDomSeq.sc b.val.2 :=
      ((zoneT S Q univ m hm).toDomSeq.mem_iff _ _).1 hy
    have hsp : sp S.L S.k i' ≤ vectorBlockSpacing (zoneT S Q univ m hm) b.val.2 := by
      show (S.L : ℝ) ^ i' * eta S.L S.k ≤ eta S.L S.k * (S.L : ℝ) ^ (zoneT S Q univ m hm).toDomSeq.sc b.val.2
      rw [mul_comm]
      have hL1 : (1 : ℝ) ≤ S.L := by have := S.three_le_L; exact_mod_cast (by omega : 1 ≤ S.L)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hsc) (eta_pos S.Lpos).le
    exact (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans ((hsz _ _).trans hα₁)
  have hPl : ∀ i' μ ν x, μ ≠ ν → PlaqIn ((zoneT S Q univ i hi).ef ⁻¹' (zoneT S Q univ i hi).Ω i' ∩
      (zoneT S Q univ i hi).ef ⁻¹' (univ : Set (Tor (ellT S.L S.mT)))) μ ν x →
      hs ((plaq (supportedConfigValue (zoneT S Q univ i hi) ((zoneT S Q univ i hi).ef ⁻¹' (univ : Set (Tor (ellT S.L S.mT))))
        (zoneOne S Q univ i hi)) μ ν x : Mat) - 1) ≤
        0 * (a0 (zoneT S Q univ i hi) / sp (zoneT S Q univ i hi).L (zoneT S Q univ i hi).k i') ^ 2 := by
    intro i' μ ν x _ _
    rw [zoneOne_value S Q univ hi, zero_mul]
    exact le_of_eq (by rw [LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero])
  have hone : ∀ b, zoneOne S Q univ i hi b ∈ G.carrier := fun b => by
    rw [show zoneOne S Q univ i hi b = 1 from rfl]; exact G.carrier.one_mem
  have hKdLC : Kd * (R₀.L * C) ≤ D := by
    rw [hDd]; exact mul_le_mul_of_nonneg_right (by linarith only) (by positivity)
  have hdev : ∀ t : ℝ, 0 < t → t ≤ ρ →
      SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc i hi Q.mc_le univ) Q.P Q.m₁_le univ
        (zoneOne S Q univ i hi) (supportMove (zoneOne S Q univ i hi) A') ∧
      ‖supportDeviation hG (derivedSeq S hG Q.P Q.mc i hi Q.mc_le univ) Q.P Q.m₁_le univ
        (zoneOne S Q univ i hi) (supportMove (zoneOne S Q univ i hi) A')‖ ≤
        Kd * (((zoneT S Q univ i hi).L : ℝ) * (C * (‖B‖ + t))) ∧
      ∀ cb, supportDeviation hG (derivedSeq S hG Q.P Q.mc i hi Q.mc_le univ) Q.P Q.m₁_le univ
        (zoneOne S Q univ i hi) (supportMove (zoneOne S Q univ i hi) A') cb ∈ G.lieC := fun t ht htρ => by
    have hB0 := norm_nonneg B
    have hα₁ : Q.P.Cmm * ‖B‖ ≤ C * (‖B‖ + t) := by
      rw [e_Cmm, hCd]
      have e : (P₀.Cmm + 1) * (‖B‖ + t) = P₀.Cmm * ‖B‖ + (‖B‖ + (P₀.Cmm + 1) * t) := by ring
      have h0 : 0 ≤ (P₀.Cmm + 1) * t := mul_nonneg (by linarith only [hCmm0]) ht.le
      linarith only [e, h0, hB0]
    have hsum : ‖B‖ + t ≤ 2 * ρ := by linarith only [hB.le, htρ]
    have hLC : (0 : ℝ) ≤ R₀.L * C := by positivity
    have hc1 : ((zoneT S Q univ i hi).L : ℝ) * (C * (‖B‖ + t)) ≤ cd := by
      rw [hTL]
      have h1 : (R₀.L : ℝ) * (C * (‖B‖ + t)) = (R₀.L * C) * (‖B‖ + t) := by ring
      have h2 : (R₀.L * C) * (‖B‖ + t) ≤ (R₀.L * C) * (2 * ρ) := mul_le_mul_of_nonneg_left hsum hLC
      have h3 : (R₀.L : ℝ) * C * (2 * ρ) = 2 * (R₀.L * C) * ρ := by ring
      linarith only [h1, h2, h3, hρd1]
    have hc3 : Kd * (((zoneT S Q univ i hi).L : ℝ) * (C * (‖B‖ + t))) < Real.log 2 := by
      rw [hTL]
      have h1 : Kd * ((R₀.L : ℝ) * (C * (‖B‖ + t))) = Kd * (R₀.L * C) * (‖B‖ + t) := by ring
      have h2 : Kd * (R₀.L * C) * (‖B‖ + t) ≤ D * (2 * ρ) :=
        mul_le_mul hKdLC hsum (by positivity) hD.le
      have h3 : D * (2 * ρ) ≤ 1 / 2 := by
        have := hρd2.trans (min_le_right _ _); linarith only [this]
      linarith only [h1, h2, h3, hl2]
    exact hDev (derivedSeq S hG Q.P Q.mc i hi Q.mc_le univ) Q.P Q.m₁_le univ hThD hcol hRM hmT
      (zoneOne S Q univ i hi) hone A' hA'l 0 (C * (‖B‖ + t)) le_rfl (by positivity)
      (by rw [mul_zero]; exact hcd.le) hc1 hc3 hPl (hlayer _ hα₁)
  set Bdev := supportDeviation hG (derivedSeq S hG Q.P Q.mc i hi Q.mc_le univ) Q.P Q.m₁_le univ
    (zoneOne S Q univ i hi) (supportMove (zoneOne S Q univ i hi) A') with hBdev
  obtain ⟨hdef, -, hmemC⟩ := hdev ρ hρ le_rfl
  -- `‖B_i‖ ≤ K‖B‖`
  have hbound : ‖Bdev‖ ≤ Kd * (R₀.L * C) * ‖B‖ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨t, htd⟩ : ∃ t : ℝ, t = min ρ (ε / (D + 1)) := ⟨_, rfl⟩
    have ht : 0 < t := by rw [htd]; exact lt_min hρ (by positivity)
    have h1 := (hdev t ht (by rw [htd]; exact min_le_left _ _)).2.1
    rw [hTL] at h1
    have e : Kd * ((R₀.L : ℝ) * (C * (‖B‖ + t))) = Kd * (R₀.L * C) * ‖B‖ + Kd * (R₀.L * C) * t := by ring
    have h2 : Kd * (R₀.L * C) * t ≤ ε := by
      have h3 : Kd * (R₀.L * C) * t ≤ D * t := mul_le_mul_of_nonneg_right hKdLC ht.le
      have h4 : t ≤ ε / (D + 1) := by rw [htd]; exact min_le_right _ _
      have h5 : D * t ≤ D * (ε / (D + 1)) := mul_le_mul_of_nonneg_left h4 hD.le
      have h6 : D * (ε / (D + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        linarith only [hε]
      linarith only [h3, h5, h6]
    linarith only [h1, e, h2]
  -- `M^i(E) = e^{iB_i}`
  have hmove : supportMove (zoneOne S Q univ i hi) A' =
      restrictSupport (zoneT S Q univ i hi) ((zoneT S Q univ i hi).ef ⁻¹' (univ : Set (Tor (ellT S.L S.mT)))) E := by
    funext b
    show expU ((Complex.I * aC (zoneT S Q univ i hi)) • A' b) * 1 = E b.val.1 b.val.2
    rw [hEd, zoneE_eq c hBc]
    show _ = expU ((Complex.I * aC S) • liftForm hG (zoneHK c B) b.val.1 b.val.2) * 1
    rw [show liftForm hG (zoneHK c B) b.val.1 b.val.2 = zoneH c (dataL hG _ B) b.val.1 b.val.2 from
      congrFun (congrFun (zoneHK_lift c hBc) b.val.1) b.val.2]
    rfl
  have e0i : supportedConfigValue (zoneT S Q univ i hi) ((zoneT S Q univ i hi).ef ⁻¹' (univ : Set (Tor (ellT S.L S.mT))))
      (restrictSupport (zoneT S Q univ i hi) ((zoneT S Q univ i hi).ef ⁻¹' (univ : Set (Tor (ellT S.L S.mT)))) E) = E :=
    supportedConfigValue_univ _ _
  have hexp : ∀ cb, layerData (zoneT S Q univ i hi) E cb = expU (Complex.I • Bdev cb) := fun cb => by
    have h0 := exp_deviation hdef cb (retainedLayerBonds_univ _ cb)
    have h : NormedSpace.exp (Complex.I • Bdev cb) *
        ((supportData hG (derivedSeq S hG Q.P Q.mc i hi Q.mc_le univ) Q.P Q.m₁_le univ
          (zoneOne S Q univ i hi) cb : Matˣ) : Mat) =
        ((layerData (zoneT S Q univ i hi) (supportedConfigValue (zoneT S Q univ i hi)
          ((zoneT S Q univ i hi).ef ⁻¹' (univ : Set (Tor (ellT S.L S.mT))))
            (supportMove (zoneOne S Q univ i hi) A')) cb : Matˣ) : Mat) := h0
    have hsd : supportData hG (derivedSeq S hG Q.P Q.mc i hi Q.mc_le univ) Q.P Q.m₁_le univ
        (zoneOne S Q univ i hi) cb = 1 := congrFun (zoneV0_one S Q univ hi) cb
    rw [hsd, Units.val_one, mul_one, hmove, e0i] at h
    exact Units.ext (by rw [expU_val]; exact h.symm)
  -- `B_i` is real
  have hreal : ∀ cb, Bdev cb ∈ G.lie := fun cb => by
    have hn : ‖Bdev cb‖ ≤ min rG (1 / 2) / 2 := by
      have h1 : ‖Bdev cb‖ ≤ ‖Bdev‖ := norm_le_pi_norm Bdev cb
      have h2 : Kd * (R₀.L * C) * ‖B‖ ≤ D * ρ := mul_le_mul hKdLC hB.le (norm_nonneg _) hD.le
      linarith only [h1, hbound, h2, hρd2]
    have hmin1 : min rG (1 / 2) ≤ rG := min_le_left _ _
    have hmin2 : min rG (1 / 2) ≤ 1 / 2 := min_le_right _ _
    have hx : ‖Complex.I • Bdev cb‖ ≤ 1 := by rw [CoreLean.norm_I_smul]; linarith only [hn, hmin2]
    have hnear : ‖((layerData (zoneT S Q univ i hi) E cb : Matˣ) : Mat) - 1‖ ≤ rG := by
      rw [hexp cb, expU_val]
      have := norm_exp_sub_one_le_two hx
      rw [CoreLean.norm_I_smul] at this
      linarith only [this, hn, hmin1]
    obtain ⟨A, hA, -, -, hLog⟩ := hlog _ (hdG cb) hnear
    have h3 : LogM (NormedSpace.exp (Complex.I • Bdev cb)) = Complex.I • Bdev cb :=
      LogM_exp (by rw [CoreLean.norm_I_smul]; linarith only [hn, hmin2, hl2])
    rw [← expU_val, ← hexp cb, hLog] at h3
    have : Bdev cb = A := smul_right_injective Mat Complex.I_ne_zero h3.symm
    rw [this]; exact hA
  refine ⟨fun cb => ⟨Bdev cb, hmemC cb⟩, hreal, ?_, fun cb => hexp cb⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun cb => ?_
  exact (norm_le_pi_norm Bdev cb).trans hbound


end RetainedSmallField
end CoreLean

end
