module

public import CoreLean.RetainedSupportPhysicalTheorems
public import CoreLean.RetainedSupportDataLocality

@[expose] public section

/-! The continued background field at the full physical support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  SupportCont BlockFormDirichlet LatticeKappa MultiscaleAverages PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)
local notation "Lie[" S "," hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- The actual Green, nonlinear response and row charts on the full
Dirichlet domain, with stencils evaluated in its supplied neighbourhood. -/
def RetainedSupportContinuedBackgroundCharts (hG : G.LieInput)
    (L m₁ R₁ R₂ : ℕ) (aV0 aV1 B₃ : ℝ) (βb : ℝ := 1/2) : Prop :=
  ∃ r₀ t δ B₆ B₆' ϱ : ℝ, 0 < r₀ ∧ 0 < t ∧ 0 < δ ∧ 0 ≤ B₆ ∧ 0 ≤ B₆' ∧
    ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
      S.L * R₂ * S.L^m₁ ≤ S.L^S.mM → 27 ≤ S.R → ϱ ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) → 10*S.L^S.mM < S.L^S.mT →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    ∀ (W : Set (Torus[S])) (Z : Set (Fine[S])), RetainedSupportWideCollar T m₁ R₂ W →
      RetainedSupportGrid T W → RetainedBaseNeighbourhood S m₁ R₁ W Z →
    ∀ U₀ : Cfg[S], (∀ i x, BondOf Z i x → U₀ i x ∈ G.carrier) → RetainedBaseFieldBounds hG Z U₀ aV0 →
    let F := retainedBaseGaugeExtension (S := S) Z U₀
    let D₀ := T.ef ⁻¹' W
    let U := restrictSupport T D₀ F
    ∀ (V₀ : LBond T → Matˣ) (ε : ℝ), 0 ≤ ε → ε ≤ aV1 →
      (∀ c, V₀ c ∈ G.carrier) → SupportedRegularData T D₀ V₀ ε →
      SupportedRegularField T hG D₀ U (B₃ * ε) → SupportedMinimalField T hG D₀ aV0 V₀ U →
      SupportedCriticalField T hG D₀ U →
      ∃ (D : Forms[T] → retainedLayerBonds T W → Mat) (F₀ F₁ : Lie[T,hG] → Forms[T]),
        RetainedSupportMovedInnerCharts (S := T) hG D₀ W F V₀ D F₀ r₀ t δ βb B₆ B₆' ∧
        let J := current (aC T) hG F
        let H₁ := retainedDivergenceFixedSolution (S := T) hG W F J D F₁
          (dirichletH1 (S := T) hG W F J ∘ₗ retainedLayerExtendL (S := T) W)
        ∀ B : LBond T → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r₀ →
          retainedSupportedComparisonSolution (S := T) hG W F V₀ D F₀ B =
            H₁ (retainedLayerRestrictL (S := T) W (retainedBackgroundConstraint V₀ B))

/-- The actual holomorphic background and its real minimum on the full
support when the reference continuation is supplied. -/
def RetainedSupportContinuedBackgroundAtScales (hG : G.LieInput)
    (L m₁ R₁ R₂ : ℕ) (aV0 aV1 C_d C_d' βb : ℝ) : Prop :=
  ∃ (aV1' r δ Ccf B₆ B₆' Cmm ϱ : ℝ),
    0 < aV1' ∧ aV1' ≤ aV1 ∧
    0 < r ∧ 0 < δ ∧ 0 < Ccf ∧ 0 ≤ B₆ ∧ 0 ≤ B₆' ∧ B₆ ≤ Cmm ∧
    ∀ S : SeqDom, S.L = L → ∀ hm : m₁ ≤ S.mM,
      S.L * R₂ * S.L^m₁ ≤ S.L^S.mM → 27 ≤ S.R → ϱ ≤ ((S.R * S.L^S.mM : ℕ) : ℝ) → 10*S.L^S.mM < S.L^S.mT →
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    ∀ (W : Set (Torus[S])) (Z : Set (Fine[S])), RetainedSupportWideCollar T m₁ R₂ W →
      RetainedSupportGrid T W → RetainedBaseNeighbourhood S m₁ R₁ W Z →
    ∀ U₀ : Cfg[S], (∀ i x, BondOf Z i x → U₀ i x ∈ G.carrier) → RetainedBaseFieldBounds hG Z U₀ aV0 →
    let F := retainedBaseGaugeExtension (S := S) Z U₀
    let D₀ := T.ef ⁻¹' W
    let U := restrictSupport T D₀ F
    ∀ (V₀ : LBond T → Matˣ) (ε : ℝ), 0 ≤ ε → C_d' * ε ≤ aV1' →
      (∀ c, V₀ c ∈ G.carrier) → SupportedRegularData T D₀ V₀ ε →
      SupportedMinimalField T hG D₀ aV0 V₀ U →
      C_d * ε ≤ r / 2 ∧
      RetainedBackgroundConstraintAt (S := T) V₀ r Ccf ∧
      (∀ B : LBond T → Mat, ‖B‖ ≤ r →
        retainedBackgroundConstraint V₀ B = constraintField T .mean (retainedBackgroundMovedData V₀ B) V₀) ∧
      (∀ B : LBond T → Mat, ‖B‖ ≤ C_d * ε → (∀ c, B c ∈ G.lie) →
        (∀ c, retainedBackgroundMovedData V₀ B c ∈ G.carrier) ∧
        SupportedRegularData T D₀ (retainedBackgroundMovedData V₀ B) (C_d' * ε)) ∧
      ∃ (hΩ : T.IsWide W) (D : Forms[T] → retainedLayerBonds T W → Mat) (F₀ F₁ : Lie[T,hG] → Forms[T]),
        RetainedSupportedInnerBackgroundAt (S := T) hG W F V₀ D F₀ r δ βb B₆ B₆' ∧
        RetainedSupportMovedMinimiserAt (S := T) hG D₀ W hΩ F V₀ D F₀ r aV0 Cmm ∧
        RetainedComparisonBackgroundAt (S := T) hG D₀ W F V₀ D F₀ aV0 (r/2) δ βb B₆ B₆' ∧
        let J := current (aC T) hG F
        let H₁ := retainedDivergenceFixedSolution (S := T) hG W F J D F₁
          (dirichletH1 (S := T) hG W F J ∘ₗ retainedLayerExtendL (S := T) W)
        ∀ B : LBond T → Mat, (∀ c, B c ∈ G.lieC) → ‖B‖ ≤ r →
          retainedSupportedComparisonSolution (S := T) hG W F V₀ D F₀ B =
            H₁ (retainedLayerRestrictL (S := T) W (retainedBackgroundConstraint V₀ B))

/-- The two data scales are chosen before the sequence. -/
def RetainedSupportContinuedBackgroundTheorem (hG : G.LieInput)
    (L m₁ R₁ R₂ : ℕ) (aV0 aV1 _B₃ : ℝ) (βb : ℝ := 1/2) : Prop :=
  ∃ C_d C_d' : ℝ, 1 ≤ C_d ∧ 1 + 4 * C_d ≤ C_d' ∧
    RetainedSupportMovedDataRegularAtScales G L C_d C_d' ∧
    RetainedSupportContinuedBackgroundAtScales hG L m₁ R₁ R₂ aV0 aV1 C_d C_d' βb

/-- Apply the exact continued charts to the real supported orbit of
each moved datum. The boundaries of the physical support stay fixed. -/
theorem retained_support_continued_background_of_charts (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L m₁ R₁ R₂ : ℕ) (hL : 3 ≤ L) (hm₁ : 2 ≤ m₁)
    (hR₂ : 5 * L ≤ R₂) (aV0 aV1 B₃ : ℝ) (haV0 : 0 < aV0) (haV1 : 0 < aV1) (hB₃ : 1 ≤ B₃)
    (hOrbit : RetainedSupportOrbitAtCutoffs hG L m₁ R₂ aV0 aV1 B₃)
    {βb : ℝ} (hCharts : RetainedSupportContinuedBackgroundCharts hG L m₁ R₁ R₂ aV0 aV1 B₃ βb) :
    RetainedSupportContinuedBackgroundTheorem hG L m₁ R₁ R₂ aV0 aV1 B₃ βb := by
  obtain ⟨r₀, t, δ, B₆, B₆', ϱ, hr₀, ht, hδ, hB₆, hB₆', hAt⟩ := hCharts
  obtain ⟨rData, C, hrData, hC, hMoved⟩ := retained_background_moved_supported_regular G hGc L
  have hCpos : 0 < C := (by norm_num : (0 : ℝ) < 5).trans_le hC
  obtain ⟨εCf, rCf, Ccf, hεCf, hrCf, hCcf, hConstraint⟩ := retained_background_constraint_on G L hL
  let r₀' := min r₀ (min rCf (min rData (aV1/C)))
  have hr₀' : 0 < r₀' := lt_min hr₀ (lt_min hrCf (lt_min hrData (div_pos haV1 hCpos)))
  obtain ⟨r, hr, hrr, hMove⟩ :=
    retained_support_moved_background_uniform_continued hG hGc hconn L hL hr₀' ht haV0 hB₆
  let aV1' := min aV1 (min εCf (r / (2 * (1 + B₃))))
  have hrden : 0 < 2 * (1 + B₃) := by linarith only [hB₃]
  have haV1' : 0 < aV1' := lt_min haV1 (lt_min hεCf (div_pos hr hrden))
  have hB₃₀ : 0 ≤ B₃ := zero_le_one.trans hB₃
  have hMovedAtScales : RetainedSupportMovedDataRegularAtScales G L 1 C := by
    refine ⟨rData,hrData,?_⟩
    intro S hSL hRM W hW V₀ ε hε hεr hReg hV₀ B hB hLie
    exact hMoved S hSL hRM W hW V₀ ε hε hεr hReg hV₀ B (by simpa only [one_mul] using hB) hLie
  refine ⟨1, C, le_rfl, by norm_num; exact hC, hMovedAtScales,
    aV1', r, δ, Ccf, B₆, B₆', B₆+50, ϱ, haV1', min_le_left _ _, hr, hδ, hCcf, hB₆, hB₆',
    le_add_of_nonneg_right (by norm_num), ?_⟩
  intro S hSL hm hM hR hϱ hWalk T W Z hW hGrid hRegion U₀ hU₀ hBase F D₀ U V₀ ε hε hεSmall
    hV hVReg hUMin
  have hTsep : R₂ ≤ T.R := retained_background_reblocked_separation S hm hM
  have hR₀ : 5 * T.L ≤ R₂ := by change 5 * S.L ≤ R₂; rwa [hSL]
  have hRM : 5 * T.L ≤ T.R * T.L ^ T.mM :=
    (hR₀.trans hTsep).trans (Nat.le_mul_of_pos_right _ (pow_pos T.Lpos _))
  have hRM₂ : 2 * T.L ≤ T.R * T.L ^ T.mM := by omega
  have hWalkT : 10 * T.L ^ T.mM < T.L ^ T.mT :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos hm)).trans_lt hWalk
  have hSize := nearby_level_size T hm₁ hWalkT
  have hW₅ : 5 ≤ R₂ := (by omega : 5 ≤ 5 * L).trans hR₂
  have hWide : T.IsWide W := by
    right
    rintro x ⟨y, hy, hxy⟩
    by_contra hx
    have hPow : 1 ≤ (T.L : ℝ)^m₁ := one_le_pow₀ (by exact_mod_cast T.Lpos)
    have hR' : (5 : ℝ) ≤ R₂ := by exact_mod_cast hW₅
    have hR'' := hR'.trans (le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) R₂) hPow)
    exact (hW x hx y hy).not_ge
      (hxy.trans (mul_le_mul_of_nonneg_right hR'' (Lattices.sp_pos T.Lpos _).le))
  have hCollar : SupportCollar T D₀ := retained_support_test_collar T m₁ R₂ hW (by omega)
  have hεa' : ε ≤ aV1' := (le_mul_of_one_le_left hε (by linarith only [hC])).trans hεSmall
  have hεa : ε ≤ aV1 := hεa'.trans (min_le_left _ _)
  have hBaseOrbit := (hOrbit T hSL rfl hTsep hWalkT W hW V₀ hV ε hε hεa hVReg).orbit hG T W
  have hUC : SupportedCriticalField T hG D₀ U := by
    obtain ⟨X, _, _, _, hCritical⟩ := hBaseOrbit
    exact hCritical U hUMin
  have hUReg : SupportedRegularField T hG D₀ U (B₃ * ε) :=
    hBaseOrbit.regular_of_critical (AverageHolo.carrier_le_complexified G hGc hconn)
      U hUMin.1 hUMin.2.1 hUC
  have hεr' := (le_div_iff₀ hrden).1 (hεa'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hεr : ε ≤ r/2 := by nlinarith only [hεr', mul_nonneg hε hB₃₀]
  have hRegCap : B₃ * ε ≤ r :=
    (mul_le_mul_of_nonneg_right (show B₃ ≤ 2 * (1 + B₃) by linarith only [hB₃]) hε).trans
      (by simpa only [mul_comm] using hεr')
  have hRegR : SupportedRegularField T hG D₀ U r :=
    retained_supported_regularField_mono hG T D₀ U hRegCap hUReg
  have hF : LatticeKappa.IsGField G F := retained_plaquette_extension_gauge T Z U₀ hU₀
  obtain ⟨D, F₀, F₁, hChartsAt, hFirstEq⟩ := hAt S hSL hm hM hR hϱ hWalk W Z hW hGrid hRegion U₀ hU₀ hBase
    V₀ ε hε hεa hV hVReg hUReg hUMin hUC
  have hChartR : RetainedSupportMovedInnerCharts (S := T) hG D₀ W F V₀ D F₀ r₀' t δ βb B₆ B₆' := by
    have hle : r₀' ≤ r₀ := min_le_left _ _
    exact ⟨hChartsAt.nested, hChartsAt.nearby,
      ⟨hChartsAt.inner.1, fun B hB hn => hChartsAt.inner.2 B hB (hn.trans hle)⟩,
      fun B hn hB => hChartsAt.phase B (hn.trans_le hle) hB,
      fun B hn hB => hChartsAt.rows B (hn.trans_le hle) hB⟩
  have hrCf' : r ≤ rCf := hrr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrData' : r ≤ rData :=
    hrr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hCdata : C * r ≤ aV1 := by
    have h := (le_div_iff₀ hCpos).1
      (hrr.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
    simpa only [mul_comm] using h
  have hεr₀ : ε ≤ r := hεr.trans (half_le_self hr.le)
  have hMovedOrbit (B : LBond T → Mat) (hB : ‖B‖ < r) (hLie : ∀ c, B c ∈ G.lie) :
      ∃ α : ℝ, RetainedSupportedMinimalOrbitAt hG T D₀ (retainedBackgroundMovedData V₀ B) aV0 α := by
    have hDataR : SupportedRegularData T D₀ V₀ r :=
      fun j i k x hp hc => (hVReg j i k x hp hc).trans hεr₀
    obtain ⟨hGData, hData⟩ := hMoved T hSL hRM₂ W hWide V₀ r hr.le hrData' hDataR hV B hB.le hLie
    exact ⟨B₃ * (C * r), (hOrbit T hSL rfl hTsep hWalkT W hW _ hGData _ (mul_nonneg hCpos.le hr.le) hCdata hData).orbit _ T W⟩
  obtain ⟨hInner, hBg⟩ := hMove T hSL hSize hRM D₀ W hWide hCollar Set.Subset.rfl
    F V₀ D F₀ δ βb B₆' hF hRegR hChartR hMovedOrbit
  have hFull : T.ef '' D₀ ⊆ W := Set.image_preimage_subset _ _
  have hComparison : RetainedComparisonBackgroundAt (S := T) hG D₀ W F V₀ D F₀ aV0 (r/2) δ βb B₆ B₆' :=
    retained_support_full_comparison_background (S := T) hG D₀ W hWide hFull F V₀ D F₀ hr hInner hBg
  have hεCf' : ε ≤ εCf := hεa'.trans ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hConstraintChart, hSeries⟩ := hConstraint T hSL hRM₂ W hWide V₀ ε hε hεCf'
    (retained_support_regular_data_on T W V₀ hVReg) hV
  refine ⟨by simpa only [one_mul] using hεr,
    ⟨hConstraintChart.1, fun B hB => hConstraintChart.2.1 B (hB.trans hrCf'), hConstraintChart.2.2⟩,
    fun B hB => hSeries B (hB.trans hrCf'), ?_, hWide, D, F₀, F₁, hInner, hBg, hComparison, ?_⟩
  · intro B hB hBL
    exact hMoved T hSL hRM₂ W hWide V₀ ε hε (hεr₀.trans hrData') hVReg hV B
      (by simpa only [one_mul] using hB) hBL
  · intro J H₁ B hBL hB
    exact hFirstEq B hBL (hB.trans (hrr.trans (min_le_left _ _)))

end

end CoreLean.RetainedVariational