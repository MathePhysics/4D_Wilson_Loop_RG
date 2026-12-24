module

public import CoreLean.NearOrbit
public import CoreLean.CubeRealHyps
public import CoreLean.CubeChartData
public import CoreLean.LP4s
public import CoreLean.CubeReal
public import CoreLean.LP4k

@[expose] public section

/-! # `prop:near-pairs`, NP18: the real points of the identity of step 6

Proof of `prop:near-pairs`, "The plaquettes and the current at `τ = 1`", at a real representative: `𝐔₀^w` is minimal
for its own data on the support `□₀` for the minimal sequence of the order `n + 1` when `w` has its values in `G`
(`cubeDerived_gauge_minimal`, as `cubeGauge_minimal`: the derived minimiser is minimal for its data,
`cubeDerived_minimal`, and minimality is covariant under `G`-valued transformations, `minimal_gauge_any`).
* `cubeDerived_gauge_minimal`. -/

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

/-- **`𝐔₀^u` is minimal for its own data** for every `u` with values in `G` (as `cubeGauge_minimal`). -/
theorem cubeDerived_gauge_minimal (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (q : PairOn (N := N) S (cube0 S n k)) (U : SupportedConfig S (fineSet S (cube0 S n k)) N)
    (hComplex : G.carrier ≤ G.complexified)
    (hD : Nonempty (DerivedChart S hG Q.P Q.mc (n + 1) hn Q.mc_le Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q))))
    (hBl : ∀ c, supportDeviation hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (supportedConfigValue S (fineSet S (cube0 S n k)) U))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (pairConfig S q)) c ∈
        G.lie)
    (hcol : SupportCollar (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k))
    (hRM : 2 * (cubeT S Q n hn k).L ≤ (cubeT S Q n hn k).R * (cubeT S Q n hn k).L ^ (cubeT S Q n hn k).mM)
    (u : Site (SequenceAverages.N0 S) → GLN) (hu : ∀ x, u x ∈ G.carrier) :
    SupportedMinimalField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Q.P.aV0
      (layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          ((cubeDerived (S := S) Q n hn k q U).gauge (u)))))
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        ((cubeDerived (S := S) Q n hn k q U).gauge (u))) := by
  have hmin0 := cubeDerived_minimal Q n hn k q U hD hBl
  have hg := minimal_gauge_any hComplex (cubeT S Q n hn k) _ hcol hRM (u) hu _ _ hmin0
  have e : gaugeSupportedConfig (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (u)
      (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (cubeDerived (S := S) Q n hn k q U)) =
      restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        ((cubeDerived (S := S) Q n hn k q U).gauge (u)) :=
    supportGauge_restrict (cubeT S Q n hn k) _ (cubeDerived (S := S) Q n hn k q U) (u)
  rw [e] at hg
  have hBl' := fun c => GaugeGroup.lie_subset_lieC (hBl c)
  refine (supportedMinimal_congr (fun c hc => ?_) _).1 hg
  have hloc : ∀ F : Config N (SequenceAverages.N0 S),
      layerData (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
        (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) F)) c =
      layerData (cubeT S Q n hn k) F c := fun F =>
    support_layerData_local (cubeT S Q n hn k) hcol hRM _ F
      (fun i x hx => support_config_value_on (cubeT S Q n hn k) _ _ i x hx) c hc
  have hd := cubeDerived_data Q n hn k q U hD hBl' hcol hRM c hc
  have h1 := congrFun (layerData_gauge (cubeT S Q n hn k) (cubeDerived (S := S) Q n hn k q U) (u)) c
  rw [hloc]
  refine Eq.trans ?_ h1.symm
  unfold gaugeLayerData
  rw [hloc]
  congr 2
  exact hd.symm

/-- **The trivial data of `□₀` for `T_j`** (as `cube_trivial_facts`): they lie in `G`, are regular with every constant `ε' ≥ 0`, and the trivial
configuration is minimal for them. -/
theorem near_trivial_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k) :
    (∀ c, nearV0 S Q n k j hj c ∈ G.carrier) ∧
      (∀ ε', 0 ≤ ε' → SupportedRegularData (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (nearV0 S Q n k j hj) ε') ∧
      SupportedMinimalField (nearT S Q n k j hj) hG (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) Q.P.aV0
        (nearV0 S Q n k j hj) (nearOne S Q n k j hj) := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c8, hc8, hReg⟩ := supported_regular_data_of_plaq G hGc (hS R₀) hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc (hS R₀) hh
  obtain ⟨hcol, hRM, hTh, -⟩ := near_setting_facts R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  have hOrbC := near_orbit R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj
  have hP₀' := hP₀
  obtain ⟨-, -, -, haV0, haV1, hB₃, -⟩ := hP₀'
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  -- the trivial configuration
  have hone : supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearOne S Q n k j hj) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
  have hFG : LatticeKappa.IsGField G (supportedConfigValue (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearOne S Q n k j hj)) := by
    rw [hone]; intro _ _; exact G.carrier.one_mem
  have hPl : ∀ i μ ν x, μ ≠ ν → PlaqIn ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)) μ ν x →
      hs ((plaq (supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (nearOne S Q n k j hj)) μ ν x : Mat) - 1) ≤ 0 * (a0 (nearT S Q n k j hj) /
          sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i) ^ 2 := fun i μ ν x _ _ => by
    rw [hone, LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero, zero_mul]
  have hmem := hMem (nearT S Q n k j hj) hTh _ hcol hRM _ hFG 0 le_rfl (by rw [mul_zero]; exact hcmem.le) hPl
  have hreg0 := hReg (nearT S Q n k j hj) hTh _ hcol hRM _ hFG 0 le_rfl (by rw [mul_zero]; exact hc8.le) hPl
  rw [mul_zero, mul_zero] at hreg0
  have hdata : ∀ ε', 0 ≤ ε' → SupportedRegularData (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearV0 S Q n k j hj) ε' :=
    fun ε' hε' j μ ν x hp hw => (hreg0 j μ ν x hp hw).trans hε'
  -- the orbit of the trivial data, and the minimality of the trivial configuration
  have hOrb := hOrbC (nearV0 S Q n k j hj) 0 le_rfl (by rw [e_aV1]; exact haV1.le) hmem (hdata 0 le_rfl)
  have hfib : nearOne S Q n k j hj ∈ SupportedDataFibre (nearT S Q n k j hj)
      (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) (nearV0 S Q n k j hj) := fun _ _ => rfl
  have hmin := hOrb.minimum_of_critical (nearOne S Q n k j hj) hfib
    (baseOne_regular _ hG _ (by rw [e_aV0]; exact haV0.le)) (baseOne_critical _ hG _)
  exact ⟨hmem, hdata, hmin⟩

/-- **The near chart at a configuration `𝐕`** (as `CubeChart.toSupportChart`). -/
def NearChart.toSupportChart {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ} {hj : j ≤ S.k}
    (c : NearChart S Q n k j hj)
    (hmem : ∀ c, nearV0 S Q n k j hj c ∈ G.carrier)
    (hdata : SupportedRegularData (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
      (nearV0 S Q n k j hj) (cubeEps S Q))
    (hmin : SupportedMinimalField (nearT S Q n k j hj) hG (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) Q.P.aV0
      (nearV0 S Q n k j hj) (nearOne S Q n k j hj))
    (V : SupportedConfig (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) N)
    (hdef : SupportDeviationDefined hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le
      (cube0 S n k) (nearOne S Q n k j hj) V)
    (hsmall : ‖supportDeviation hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le
      (cube0 S n k) (nearOne S Q n k j hj) V‖ < Q.P.C_d * cubeEps S Q) :
    SupportChart hG (derivedSeq S hG Q.P Q.mc j hj Q.mc_le (cube0 S n k)) Q.P Q.m₁_le (cube0 S n k)
      (nearOne S Q n k j hj) V :=
  ⟨cubeEps S Q, nearOne S Q n k j hj, c.hΩ, c.D, c.F₀, div_nonneg Q.P.aV1'_pos.le Q.P.C_d'_pos.le,
    by unfold cubeEps; rw [mul_div_cancel₀ _ Q.P.C_d'_pos.ne'], hmem, hdata, hdef, hsmall, hmin,
    by rw [show supportedConfigValue (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
        (nearOne S Q n k j hj) = RelativeAverage.oneC from supportedConfigValue_baseOne _ _]
       exact isAxialGauge_oneC _, c.move, c.cont⟩

/-- **The configuration `U(B)` of the near chart is `W_j(B)`.** -/
theorem NearChart.toSupportChart_moved {Q : PairSetting hG S} {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {j : ℕ}
    {hj : j ≤ S.k} (c : NearChart S Q n k j hj) {hmem hdata hmin V hdef hsmall}
    (B : LBond (nearT S Q n k j hj) → Mat) :
    (c.toSupportChart hmem hdata hmin V hdef hsmall).moved B = nearW c B := rfl

/-- **A critical configuration of `𝖲_{n+1}` on `□₀` is minimal for `𝖲_j`** (`prop:comparison`(i), as
`cube_restrict_minimal`). -/
theorem near_restrict_minimal (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ cK : ℝ, 0 < cK ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ} (hj : j ≤ S.k), j ≤ n + 1 →
    ∀ (U' : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ cK → α ≤ Q.P.aV0 →
      SupportedCriticalField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) U') →
      SupportedRegularField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) U') α →
      SupportedMinimalField (nearT S Q n k j hj) hG (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) Q.P.aV0
          (layerData (nearT S Q n k j hj) U')
          (restrictSupport (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) U') ∧
        RetainedSupportedMinimalOrbitAt hG (nearT S Q n k j hj) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)
          (layerData (nearT S Q n k j hj) U') Q.P.aV0 (Q.P.B₃ * (2 * ((S.L : ℝ) ^ 2 * α))) := by
  classical
  let h := hS R₀
  have hh : 1 ≤ h := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c8, hc8, hReg⟩ := supported_regular_data_of_plaq G hGc h hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc h hh
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hP₀' := hP₀
  obtain ⟨-, -, hR₂, -, haV1, -, -⟩ := hP₀'
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  refine ⟨min (min (c8 / L ^ 2) (cmem / L ^ 2)) (P₀.aV1 / (2 * L ^ 2)), lt_min (lt_min (by positivity)
    (by positivity)) (by positivity), ?_⟩
  intro S Q hSL hSame hϱ hM n hn k j hj hjn U' α hα hαK hαa hcrit hreg
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have hSLr : (S.L : ℝ) = L := by rw [hLdef]; exact_mod_cast hSL
  have hL2 : 0 < L ^ 2 := by positivity
  have hα8 : (S.L : ℝ) ^ 2 * α ≤ c8 := by
    rw [hSLr]
    have := hαK.trans ((min_le_left _ _).trans (min_le_left _ _))
    rwa [le_div_iff₀ hL2, mul_comm] at this
  have hαm : (S.L : ℝ) ^ 2 * α ≤ cmem := by
    rw [hSLr]
    have := hαK.trans ((min_le_left _ _).trans (min_le_right _ _))
    rwa [le_div_iff₀ hL2, mul_comm] at this
  have hαv : 2 * ((S.L : ℝ) ^ 2 * α) ≤ Q.P.aV1 := by
    rw [hSLr, e_aV1]
    have := hαK.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * L ^ 2)] at this
    linarith
  -- the facts of `𝖲_{n+1}` and `𝖲_j`
  obtain ⟨hcolY, hRMY, -⟩ :=
    cube_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM (l := n + 1) (by omega) hn (isScaleCube_stepCube S n k)
  have hR₂2 : 2 ≤ Q.P.R₂ := by rw [e_R₂]; exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) hR₂)
  obtain ⟨hcolQ, hRMQ, hempty⟩ := near_seq_facts S Q hR₂2 hM hϱ hn k hj
  have hThQ : hS (nearT S Q n k j hj) = h := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hnest : ∀ i (x : Site (SequenceAverages.N0 S)), SeqDom.ef (nearT S Q n k j hj) x ∈
      (nearT S Q n k j hj).Ω i → SeqDom.ef (cubeT S Q n hn k) x ∈ (cubeT S Q n hn k).Ω i :=
    fun i x hx => near_Ω_sub S Q hn k hj hjn i hx
  -- the configuration `F = 𝐔'|_{□₀}` and its data on `𝖲_j`
  set F := supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
    (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) U') with hFdef
  have hFG : LatticeKappa.IsGField G F := by
    intro μ x
    simp only [hFdef]
    unfold supportedConfigValue
    split_ifs with hb
    · exact hreg.1 _
    · exact G.carrier.one_mem
  have hPlF : ∀ i μ ν x, μ ≠ ν → PlaqIn ((nearT S Q n k j hj).ef ⁻¹' (nearT S Q n k j hj).Ω i ∩
      SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) μ ν x →
      hs ((plaq F μ ν x : Mat) - 1) ≤ α * (a0 (nearT S Q n k j hj) /
        sp (nearT S Q n k j hj).L (nearT S Q n k j hj).k i) ^ 2 := by
    intro i μ ν x hμν hP
    by_cases hi : i ≤ j
    · have hik : i ≤ (cubeT S Q n hn k).k := hi.trans hj
      have hPY : PlaqIn (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k ∩ (cubeT S Q n hn k).toDomSeq.Ω i) μ ν x :=
        ⟨⟨hP.1.2, hnest i _ hP.1.1⟩, ⟨hP.2.1.2, hnest i _ hP.2.1.1⟩,
          ⟨hP.2.2.1.2, hnest i _ hP.2.2.1.1⟩, ⟨hP.2.2.2.2, hnest i _ hP.2.2.2.1⟩⟩
      exact (hreg.2 i hik).1 μ ν x hPY
    · exfalso
      have h0 := hP.1.1
      rw [mem_preimage, show (nearT S Q n k j hj).Ω i = ∅ from hempty i (by omega)] at h0
      exact h0
  have hTQL : (((nearT S Q n k j hj).L : ℕ) : ℝ) = S.L := rfl
  have hdata := hReg (nearT S Q n k j hj) hThQ _ hcolQ hRMQ F hFG α hα (by rw [hTQL]; exact hα8) hPlF
  have hmem := hMem (nearT S Q n k j hj) hThQ _ hcolQ hRMQ F hFG α hα (by rw [hTQL]; exact hαm) hPlF
  -- the orbit on `𝖲_j`
  have hOrbF := near_orbit R₀ P₀ hP₀ S Q hSL hSame hϱ hM hn k hj (layerData (nearT S Q n k j hj) F)
    (2 * (((nearT S Q n k j hj).L : ℝ) ^ 2 * α)) (by positivity) (by rw [hTQL]; exact hαv) hmem hdata
  have hagree : ∀ c ∈ retainedLayerBonds (nearT S Q n k j hj)
      ((nearT S Q n k j hj).ef '' (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k)),
      layerData (nearT S Q n k j hj) F c = layerData (nearT S Q n k j hj) U' c :=
    fun c hc => support_layerData_local (nearT S Q n k j hj) hcolQ hRMQ F U' (fun i x hx =>
      support_config_value_on (cubeT S Q n hn k) _ U' i x ⟨hx.1, hx.2⟩) c hc
  have hOrbU := orbit_congr hagree hOrbF
  rw [hTQL] at hOrbU
  -- the comparison
  have hBounds := baseBounds_of_restrict (cubeT S Q n hn k) _ U' hαa hreg
  have hcmp := retained_comparison_base_in_orbit (cubeT S Q n hn k) (nearT S Q n k j hj) hG hComplex rfl rfl rfl
    (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (SeqDom.ef (nearT S Q n k j hj) ⁻¹' cube0 S n k) U'
    hcolY hcolQ hRMY hRMQ Q.P.aV0 _ hcrit hBounds (fun i x hx => hreg.1 ⟨(i, x), hx⟩)
    (fun i x hx => hnest i _ hx) (fun x hx => hx) hOrbU
  exact ⟨hcmp.1, hOrbU⟩

end RetainedSmallField
end CoreLean

end
