module

public import CoreLean.CubeChartField
public import CoreLean.LP4q
public import CoreLean.P3B8
public import CoreLean.P3B13a

@[expose] public section

/-! # `prop:cube-gauge`, CG4d: the background field at the trivial pair of `□₀`

Proof of `prop:cube-gauge`, "The data and the form": "The trivial configuration is the minimal configuration of `𝖲` for
the trivial data, which is regular with every constant, and `C'_dε ≤ a^v_1`. So Theorem `thm:background-field`, on the
support `□₀` with the Dirichlet domain `□₀°` (Theorem `thm:support`) and at the trivial pair, defines `𝔥 ≔ 𝓗(𝔟_{B''})`
and `w'' ≔ w_{B''}`". The data `V₀` of the trivial configuration on the minimal sequence `𝖲` of `□₀` (`cubeV0`) lie in
`G` and are regular with the constant `0` (`P3B8`/`P3B13a` at `α₀ = 0`); the trivial configuration is regular with every
constant and minimal for them (`minimum_of_critical` in the orbit of `DerivedConstants.Good`). The uniform clause of the
constants `P` (`DerivedConstants.uniform`, which is `thm:background-field` with `lem:support-moved-minimiser` on the
support) then gives the inner domain, the Dirichlet data `D`, `F₀`, and with them the moved minimiser of radius `C_dε`,
the inner background with the constants `δ`, `β_b`, `B₆`, `B₆'`, the continuation, and the covariance data of the inner
chart (the real phase, the constraint rows, the critical reconstruction), for `ε ≔ a^v_1'/C'_d` (`cube_chart_data`). These do not depend on the representative.
* `cubeDQ`, `cubeΩ`, `cubeV0`, `cubeEps`, `cube_trivial_facts`, `cube_chart_data`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) {hG : G.LieInput}

/-- The minimal sequence `𝖲` of `□₀` of the order `n + 1`. -/
abbrev cubeDQ (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) : SeqDom :=
  derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)

/-- The inner domain of the support `□₀`. -/
abbrev cubeΩ (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) :
    Set (Tor (ellT S.L S.mT)) :=
  retainedSupportInner (cubeDQ S Q n hn k) Q.P.m₁ Q.P.R₁ (cube0 S n k)

/-- The data of the trivial configuration. -/
abbrev cubeV0 (Q : PairSetting hG S) (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) :
    LBond (cubeT S Q n hn k) → Matˣ :=
  supportData hG (cubeDQ S Q n hn k) Q.P Q.m₁_le (cube0 S n k) (cubeOne S Q n hn k)

/-- The constant `ε = a^v_1'/C'_d` of the cube's chart. -/
abbrev cubeEps (Q : PairSetting hG S) : ℝ := Q.P.aV1' / Q.P.C_d'

variable {S}

/-- **The trivial data of `□₀`**: they lie in `G`, are regular with every constant `ε' ≥ 0`, and the trivial
configuration is minimal for them. -/
theorem cube_trivial_facts (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) :
    (∀ c, cubeV0 S Q n hn k c ∈ G.carrier) ∧
      (∀ ε', 0 ≤ ε' → SupportedRegularData (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (cubeV0 S Q n hn k) ε') ∧
      SupportedMinimalField (cubeT S Q n hn k) hG (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) Q.P.aV0
        (cubeV0 S Q n hn k) (cubeOne S Q n hn k) := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨c8, hc8, hReg⟩ := supported_regular_data_of_plaq G hGc (hS R₀) hh
  obtain ⟨cmem, hcmem, hMem⟩ := layerData_mem G hGc (hS R₀) hh
  obtain ⟨hcol, hRM, hTh, -, -, -, hMeshD, h27D, hϱD, hTorD, hWideD, -, hOrbC⟩ :=
    cube_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM (l := n + 1) (by omega) hn (isScaleCube_stepCube S n k)
  have hP₀' := hP₀
  obtain ⟨-, -, -, haV0, haV1, hB₃, -⟩ := hP₀'
  have e_aV0 : Q.P.aV0 = P₀.aV0 := hSame.2.2.2.1
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  -- the trivial configuration
  have hone : supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
      (cubeOne S Q n hn k) = RelativeAverage.oneC := supportedConfigValue_baseOne _ _
  have hFG : LatticeKappa.IsGField G (supportedConfigValue (cubeT S Q n hn k)
      (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeOne S Q n hn k)) := by
    rw [hone]; intro _ _; exact G.carrier.one_mem
  have hPl : ∀ i μ ν x, μ ≠ ν → PlaqIn ((cubeT S Q n hn k).ef ⁻¹' (cubeT S Q n hn k).Ω i ∩
      (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)) μ ν x →
      hs ((plaq (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
        (cubeOne S Q n hn k)) μ ν x : Mat) - 1) ≤ 0 * (a0 (cubeT S Q n hn k) /
          sp (cubeT S Q n hn k).L (cubeT S Q n hn k).k i) ^ 2 := fun i μ ν x _ _ => by
    rw [hone, LevelsBridge.plaq_oneC, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero, zero_mul]
  have hmem := hMem (cubeT S Q n hn k) hTh _ hcol hRM _ hFG 0 le_rfl (by rw [mul_zero]; exact hcmem.le) hPl
  have hreg0 := hReg (cubeT S Q n hn k) hTh _ hcol hRM _ hFG 0 le_rfl (by rw [mul_zero]; exact hc8.le) hPl
  rw [mul_zero, mul_zero] at hreg0
  have hdata : ∀ ε', 0 ≤ ε' → SupportedRegularData (cubeT S Q n hn k)
      (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeV0 S Q n hn k) ε' :=
    fun ε' hε' j μ ν x hp hw => (hreg0 j μ ν x hp hw).trans hε'
  -- the orbit of the trivial data, and the minimality of the trivial configuration
  have hOrb := hOrbC (cubeV0 S Q n hn k) 0 le_rfl (by rw [e_aV1]; exact haV1.le) hmem (hdata 0 le_rfl)
  have hfib : cubeOne S Q n hn k ∈ SupportedDataFibre (cubeT S Q n hn k)
      (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeV0 S Q n hn k) := fun _ _ => rfl
  have hmin := hOrb.minimum_of_critical (cubeOne S Q n hn k) hfib
    (baseOne_regular _ hG _ (by rw [e_aV0]; exact haV0.le)) (baseOne_critical _ hG _)
  exact ⟨hmem, hdata, hmin⟩

/-- **The background field at the trivial pair of `□₀`** (see the module documentation). -/
theorem cube_chart_data (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (S : SeqDom) (Q : PairSetting hG S) (hSL : S.L = R₀.L)
    (hSame : Q.P.SameNumbers P₀) (hϱ : Q.P.ϱ ≤ Q.layer.ϱb) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM)
    (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) :
    ∃ (hΩ : (cubeT S Q n hn k).IsWide (cubeΩ S Q n hn k))
      (D : Form1 N (SequenceAverages.N0 (cubeT S Q n hn k)) →
        retainedLayerBonds (cubeT S Q n hn k) (cubeΩ S Q n hn k) → Mat)
      (F₀ : lieForms (n := SequenceAverages.N0 (cubeT S Q n hn k)) hG →
        Form1 N (SequenceAverages.N0 (cubeT S Q n hn k))),
      RetainedSupportMovedMinimiserAt (S := cubeT S Q n hn k) hG
          (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeΩ S Q n hn k) hΩ
          (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (cubeOne S Q n hn k))
          (cubeV0 S Q n hn k) D F₀ (Q.P.C_d * cubeEps S Q) Q.P.aV0 Q.P.Cmm ∧
      RetainedSupportedInnerBackgroundAt (S := cubeT S Q n hn k) hG (cubeΩ S Q n hn k)
          (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (cubeOne S Q n hn k))
          (cubeV0 S Q n hn k) D F₀ (Q.P.C_d * cubeEps S Q) Q.P.δ Q.P.βb Q.P.B₆ Q.P.B₆' ∧
      RetainedSupportMovedBackgroundContinuationAt (S := cubeT S Q n hn k) hG
          (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k) (cubeΩ S Q n hn k) hΩ
          (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (cubeOne S Q n hn k))
          (cubeV0 S Q n hn k) D F₀ (cubeEps S Q) Q.P.aV0 Q.P.C_d Q.P.C_d' ∧
      RetainedSupportInnerCovariance hG (cubeT S Q n hn k) (cubeΩ S Q n hn k)
          (supportedConfigValue (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (cubeOne S Q n hn k))
          (cubeV0 S Q n hn k) D F₀ (Q.P.C_d * cubeEps S Q) := by
  obtain ⟨hmem, hdata, hmin⟩ := cube_trivial_facts G hG hGc R₀ P₀ hP₀ S Q hSL hSame hϱ hM n hn k
  obtain ⟨-, -, -, -, -, -, hMeshD, h27D, hϱD, hTorD, hWideD, -, -⟩ :=
    cube_setting_facts G hG R₀ P₀ hP₀ S Q hSL hSame hϱ hM (l := n + 1) (by omega) hn (isScaleCube_stepCube S n k)
  have hCd' := Q.P.C_d'_pos
  have haV1' := Q.P.aV1'_pos
  have hε : 0 ≤ cubeEps S Q := div_nonneg haV1'.le hCd'.le
  have hadm : Q.P.C_d' * cubeEps S Q ≤ Q.P.aV1' := by
    unfold cubeEps; rw [mul_div_cancel₀ _ hCd'.ne']
  exact Q.P.uniform (cubeDQ S Q n hn k) rfl Q.m₁_le hMeshD h27D hϱD hTorD (cube0 S n k) hWideD (cubeEps S Q) hε
    hadm (cubeV0 S Q n hn k) (cubeOne S Q n hn k) hmem (hdata _ hε) hmin

end RetainedSmallField
end CoreLean

end
