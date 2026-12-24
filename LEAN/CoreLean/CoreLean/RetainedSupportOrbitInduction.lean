module

public import CoreLean.RetainedSupportInitial
public import CoreLean.RetainedSupportAscent
public import CoreLean.RetainedSupportNearbyData
public import CoreLean.RetainedSupportInner

@[expose] public section

/-! The ascending critical-field induction for prescribed data on a support. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RetainedGauge WalkLocal
  PairConcrete LatticeKappa RelativeAverage
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- A supported nearby critical solver at a reference field on the given
prefix, with the actual principal datum and its real series chart. -/
def RetainedSupportedOrbitStep (hG : G.LieInput) (S : SeqDom) (W : Set (Fine[S]))
    (α δ aV0 : ℝ) : Prop :=
  ∀ (U : Cfg[S]), IsGField G U → RetainedBaseFieldBounds hG W U α →
  ∀ (V : LBond S → Matˣ), (∀ c, V c ∈ G.carrier) →
  let V₀ := layerData S U
  (∀ c : LBond S, c.scale = 0 → V c = V₀ c) →
  (∀ c, ‖((V c * (V₀ c)⁻¹ : Matˣ) : Mat) - 1‖ ≤ δ) →
  RetainedNearbyConstraintDefined S V V₀ →
  nearbyCriticalLayerNorm S (principalConstraintField S V V₀) ≤ 480 * (S.L : ℝ) * δ →
  principalConstraintField S V V₀ = constraintField S .mean V V₀ →
  (∀ c, expU (LogM (constraintDataQuotient S V V₀ c : Mat)) = constraintDataQuotient S V V₀ c) →
  (∀ c, constraintField S .mean V V₀ c ∈ G.lie) →
  ∃ U' : SupportedConfig S W N,
    U' ∈ SupportedDataFibre S W V ∧ SupportedRegularField S hG W U' aV0 ∧ SupportedCriticalField S hG W U'

/-- The prescribed descending family and the supported nearby and
regularity theorems produce critical fields on all actual prefixes. -/
theorem retained_support_minimal_orbit_induction (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ cCov cRef cData : ℝ, 0 < cCov ∧ 0 < cRef ∧ 0 < cData ∧
    ∀ S : SeqDom, S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
    ∀ W₀ : Set (Torus[S]), S.IsWide W₀ → ∀ (V : LBond (S.truncate S.k) → Matˣ) (εOuter ε C₁ bLC aV0 : ℝ),
    0 ≤ εOuter → 0 ≤ C₁ * ε → 0 ≤ bLC → 6 * Real.sqrt N * εOuter ≤ aV0 → 0 ≤ aV0 → aV0 ≤ cCov →
    (S.L : ℝ)^3 * (bLC * εOuter) ≤ cRef → C₁ * ε ≤ cData →
    ∀ (F : SupportedMinimalOrbitDataFamily G S W₀ S.k V εOuter ε C₁),
    let W := S.ef ⁻¹' W₀
    let α := (S.L : ℝ)^3 * (bLC * εOuter)
    (∀ m ≤ S.k, RetainedSupportedOrbitStep hG (S.truncate m) W α (C₁ * ε) aV0) →
    (∀ m ≤ S.k, ∀ U : SupportedConfig (S.truncate m) W N,
      U ∈ SupportedDataFibre (S.truncate m) W (F.data m) →
      SupportedRegularField (S.truncate m) hG W U aV0 → SupportedCriticalField (S.truncate m) hG W U →
      RegularDataOn (S.truncate m) W₀ (F.data m) εOuter →
      SupportedRegularField (S.truncate m) hG W U (bLC * εOuter)) →
    ∀ m ≤ S.k, ∃ U : SupportedConfig (S.truncate m) W N,
      U ∈ SupportedDataFibre (S.truncate m) W (F.data m) ∧
      SupportedCriticalField (S.truncate m) hG W U ∧
      SupportedRegularField (S.truncate m) hG W U (bLC * εOuter) := by
  let h := (L - 1) / 2
  have hh : 1 ≤ h := by dsimp only [h]; omega
  obtain ⟨cCov, hcCov, hCov⟩ := retained_support_problem_covariance hG hGc hconn L hL
  obtain ⟨cRef, cData, hcRef, hcData, hChart⟩ := retained_nearby_critical_chart_of_row_plaquettes G hGc h hh
  refine ⟨cCov, cRef, cData, hcCov, hcRef, hcData, ?_⟩
  intro S hSL hRM hSize W₀ hWide V εOuter ε C₁ bLC aV0 hOuter hErr hLC hInitial haV0 haCov hα hδ F W α
    hStep hImprove m
  have hRM₂ : 2 * S.L ≤ S.R * S.L ^ S.mM := (by omega : 2 * S.L ≤ 4 * S.L).trans hRM
  have hCollar (m : ℕ) : SupportCollar (S.truncate m) W := by
    intro x y hy hx
    exact retained_nested_wide_margin (S := S.truncate m) W₀ (plaquette_wide_truncate S W₀ hWide m) y hy _ hx
  have hα₀ : 0 ≤ α := by dsimp only [α]; positivity
  induction m with
  | zero =>
    intro hm
    obtain ⟨hMin, hCrit, _⟩ := retained_support_minimal_orbit_initial hG S W₀ hRM₂ (F.data 0) (F.group 0 hm) hOuter (F.regular 0 hm)
    let U := restrictSupport (S.truncate 0) W (retainedInitialConfig S (F.data 0))
    have hReg : SupportedRegularField (S.truncate 0) hG W U aV0 := by
      refine ⟨hMin.2.1.1, ?_⟩
      intro j hj
      obtain ⟨hP, hJ⟩ := hMin.2.1.2 j hj
      exact ⟨fun i k x hx => (hP i k x hx).trans (mul_le_mul_of_nonneg_right hInitial (sq_nonneg _)),
        fun i x hx hx' hs => (hJ i x hx hx' hs).trans
          (div_le_div_of_nonneg_right hInitial (pow_nonneg (Lattices.sp_pos S.Lpos _).le _))⟩
    exact ⟨U, hMin.1, hCrit, hImprove 0 hm U hMin.1 hReg hCrit (F.regular 0 hm)⟩
  | succ j ih =>
    intro hj
    have hjk : j < S.k := Nat.lt_of_succ_le hj
    let T := S.truncate (j + 1)
    obtain ⟨U, hU, _, hReg⟩ := ih hjk.le
    let F₀ := retainedSupportFibreExtension (S := S.truncate j) W (hCollar j) (F.data j) U
    obtain ⟨hG₀, hReg₀, u, hu, hOld, hNear⟩ := retained_support_ascent_input hG S hjk hRM W (hCollar j) U
      (F.data (j + 1)) (F.data j) (F.group j hjk.le) (mul_nonneg hLC hOuter) hErr hU hReg (F.descent j hjk)
    let V' := gaugeLayerData T (F.data (j + 1)) u
    have hV' (c : LBond T) : V' c ∈ G.carrier :=
      G.carrier.mul_mem (G.carrier.mul_mem (hu _) (F.group (j + 1) hj c)) (G.carrier.inv_mem (hu _))
    have hT : hS T = h := by
      change (S.L - 1) / 2 = (L - 1) / 2
      rw [hSL]
    have hP := retained_support_nearby_chart_row_plaquettes hG T W (hCollar (j + 1)) hRM₂ F₀ α hReg₀
    obtain ⟨hRatios, hDefined, hBound, hSeries, hExp, hReal⟩ :=
      hChart T hT hSize hRM₂ F₀ V' α (C₁ * ε) hα₀ hα hErr hδ hG₀ hP hV' hNear
    have hZero (c : LBond T) (hc : c.scale = 0) : V' c = layerData T F₀ c :=
      (hOld c (by rw [hc]; exact Nat.zero_le _)).symm
    obtain ⟨U', hF', hR', hC'⟩ := hStep (j + 1) hj F₀ hG₀ hReg₀ V' hV' hZero hRatios hDefined hBound hSeries hExp hReal
    let v (x : Fine[T]) := (u x)⁻¹
    have hv (x : Fine[T]) : v x ∈ G.carrier := G.carrier.inv_mem (hu x)
    let Y := gaugeSupportedConfig T W v U'
    obtain ⟨hBij, _, hCritical, _, _⟩ := hCov T hSL hRM₂ W (hCollar (j + 1)) aV0 haV0 haCov V' v hv
    have hMem := hBij.1 (show U' ∈ SupportedDataFibre T W V' ∩ {X | SupportedRegularField T hG W X aV0} from ⟨hF', hR'⟩)
    have hVinv : gaugeLayerData T V' v = F.data (j + 1) := gaugeLayerData_inv T _ u
    have hFibre : Y ∈ SupportedDataFibre T W (F.data (j + 1)) := by
      have hf := hMem.1
      change Y ∈ SupportedDataFibre T W (gaugeLayerData T V' v) at hf
      rwa [hVinv] at hf
    have hC : SupportedCriticalField T hG W Y := hCritical U' ⟨hF', hR'⟩ hC'
    exact ⟨Y, hFibre, hC, hImprove (j + 1) hj Y hFibre hMem.2 hC (F.regular (j + 1) hj)⟩

end

end CoreLean.RetainedVariational
