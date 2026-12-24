module

public import CoreLean.RetainedBackgroundConstraint
public import CoreLean.RealPoints
public import CoreLean.RetainedNearbyCriticalDataChart

@[expose] public section

/-! Holomorphic identities and real data in the background chart. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal RelativeAverage
  Metric Set MultiscaleAverages SequenceOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Rows" => (LBond S → Mat)
local notation "Cfg[" T "]" => Config N (SequenceAverages.N0 T)

private theorem background_extend_real_identity_on_domain (hGc : IsClosed G.mats)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (D : Set Rows) (hD : IsOpen D) (hDc : Convex ℝ D) (hZero : (0 : Rows) ∈ D)
    (F H : Rows → E) (hF : ∀ B ∈ D, AnalyticAt ℂ F B) (hH : ∀ B ∈ D, AnalyticAt ℂ H B)
    (hReal : ∀ B ∈ D, (∀ c, B c ∈ G.lie) → F B = H B) :
    ∀ B ∈ D, (∀ c, B c ∈ G.lieC) → F B = H B := by
  let V : Set Rows := {B ∈ D | ∀ c, B c ∈ G.lie}
  have hV : V ⊆ D := fun _ h => h.1
  have hVr (B : Rows) (hB : B ∈ V) : ∀ c, B c ∈ G.lie := hB.2
  have hVo (B₀ : Rows) (hB₀ : B₀ ∈ V) :
      ∃ ε > 0, ∀ B : Rows, (∀ c, B c ∈ G.lie) → ‖B - B₀‖ < ε → B ∈ V := by
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hD.mem_nhds (hV hB₀))
    refine ⟨ε, hε, fun B hB hDist => ⟨hBall ?_, hB⟩⟩
    rwa [mem_ball, dist_eq_norm]
  have hVne : V.Nonempty := ⟨0, hZero, fun _ => G.zero_mem_lie⟩
  have hDiff : DifferentiableOn ℂ (fun B => F B - H B) D := by
    intro B hB
    exact ((hF B hB).sub (hH B hB)).differentiableAt.differentiableWithinAt
  intro B hB hLie
  have h := RealPoints.real_points_i G hGc (D := D) (V := V) hD hDc hV hVr hVo hVne hDiff
    (fun Z hZ => sub_eq_zero.mpr (hReal Z hZ.1 hZ.2)) B hB hLie
  exact sub_eq_zero.mp h

/-- A holomorphic identity on all real data in the open ball also
holds at every complex Lie datum in that same ball. -/
theorem retained_background_extend_real_identity (hGc : IsClosed G.mats)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {r : ℝ} (hr : 0 < r) (F H : Rows → E)
    (hF : ∀ B : Rows, ‖B‖ < r → AnalyticAt ℂ F B)
    (hH : ∀ B : Rows, ‖B‖ < r → AnalyticAt ℂ H B)
    (hReal : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) → F B = H B) :
    ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → F B = H B := by
  intro B hB hLie
  exact background_extend_real_identity_on_domain hGc (ball (0 : Rows) r) isOpen_ball (convex_ball _ _)
    (mem_ball_self hr) F H (fun Z hZ => hF Z (mem_ball_zero_iff.mp hZ))
    (fun Z hZ => hH Z (mem_ball_zero_iff.mp hZ)) (fun Z hZ => hReal Z (mem_ball_zero_iff.mp hZ))
    B (mem_ball_zero_iff.mpr hB) hLie

private theorem background_projected_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (P : Rows →L[ℂ] Rows) (hP : ∀ B : Rows, ∀ c, P B c ∈ G.lieC) (r : ℝ) (F : Rows → E)
    (hF : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ F B) :
    ∀ B ∈ P ⁻¹' ball (0 : Rows) r, AnalyticAt ℂ (fun B => F (P B)) B := by
  intro B hB
  have hb : ‖P B‖ < r := mem_ball_zero_iff.mp hB
  exact (hF (P B) hb (hP B)).comp_of_eq (P.analyticAt B) rfl

private theorem background_projected_ball_convex {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedSpace ℂ X] [IsScalarTower ℝ ℂ X] (P : X →L[ℂ] X) (r : ℝ) :
    Convex ℝ ((P : X → X) ⁻¹' ball (0 : X) r) := by
  let Pℝ : X →ₗ[ℝ] X := P.toLinearMap.restrictScalars ℝ
  exact (convex_ball (0 : X) r).linear_preimage Pℝ

private theorem background_extend_real_identity_projected (hGc : IsClosed G.mats)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {r : ℝ} (hr : 0 < r) (P : Rows →L[ℂ] Rows)
    (hP : ∀ B : Rows, ∀ c, P B c ∈ G.lieC)
    (hFix : ∀ B : Rows, (∀ c, B c ∈ G.lieC) → P B = B) (F H : Rows → E)
    (hF : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ F B)
    (hH : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ H B)
    (hReal : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) → F B = H B) :
    ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → F B = H B := by
  let D := P ⁻¹' ball (0 : Rows) r
  let FP : Rows → E := fun X => F (P X)
  let HP : Rows → E := fun X => H (P X)
  have hD : IsOpen D := isOpen_ball.preimage P.continuous
  have hDc : Convex ℝ D := background_projected_ball_convex P r
  have hMem (B : Rows) : B ∈ D ↔ ‖P B‖ < r := by
    change P B ∈ ball (0 : Rows) r ↔ ‖P B‖ < r
    exact mem_ball_zero_iff
  have hZero : (0 : Rows) ∈ D := (hMem _).mpr (by simpa only [map_zero, norm_zero] using hr)
  have hRealD (B : Rows) (hB : B ∈ D) (hLieB : ∀ c, B c ∈ G.lie) : FP B = HP B := by
    have he := hFix B fun c => G.lie_subset_lieC (hLieB c)
    have hb := (hMem _).mp hB
    change F (P B) = H (P B)
    rw [he] at hb ⊢
    exact hReal B hb hLieB
  intro B hB hLie
  have hIn : B ∈ D := by rw [hMem, hFix B hLie]; exact hB
  have hFA : ∀ X ∈ D, AnalyticAt ℂ FP X := background_projected_analytic P hP r F hF
  have hHA : ∀ X ∈ D, AnalyticAt ℂ HP X := background_projected_analytic P hP r H hH
  have hK : FP B = HP B := background_extend_real_identity_on_domain (S := S) (G := G) (E := E)
    hGc D hD hDc hZero FP HP hFA hHA hRealD B hIn hLie
  simpa only [FP, HP, hFix B hLie] using hK

/-- A holomorphic identity on Lie-valued data requires analyticity only at
complex Lie data. The preimage under the Lie projection is an open convex domain. -/
theorem retained_background_extend_real_lie_identity (hG : G.LieInput) (hGc : IsClosed G.mats)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {r : ℝ} (hr : 0 < r) (F H : Rows → E)
    (hF : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ F B)
    (hH : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → AnalyticAt ℂ H B)
    (hReal : ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lie) → F B = H B) :
    ∀ B : Rows, ‖B‖ < r → (∀ c, B c ∈ G.lieC) → F B = H B := by
  let P : Rows →L[ℂ] Rows := LinearMap.toContinuousLinearMap (piFun hG (LBond S))
  have hP (B : Rows) (c : LBond S) : P B c ∈ G.lieC := proj_mem hG _
  have hFix (B : Rows) (hB : ∀ c, B c ∈ G.lieC) : P B = B := by
    funext c
    exact piProj_self hG (hB c)
  exact background_extend_real_identity_projected hGc hr P hP hFix F H hF hH hReal

/-- Real moved data give a real principal constraint at the reference
field. The same real chart identifies it with the series constraint. -/
theorem retained_background_principal_constraint_real (hG : G.LieInput) (hGc : IsClosed G.mats)
    (h : ℕ) (hh : 1 ≤ h) :
    ∃ cRef rData : ℝ, 0 < cRef ∧ 0 < rData ∧
    ∀ (S : SeqDom), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      2 * S.L ≤ S.R * S.L ^ S.mM →
    ∀ (U : Cfg[S]) (α : ℝ), 0 ≤ α → α ≤ cRef → RegularField S hG U α →
      (∀ c, layerData S U c ∈ G.carrier) →
    ∀ B : LBond S → Mat, (∀ c, B c ∈ G.lie) →
      RetainedBackgroundConstraintDomain (layerData S U) (retainedBackgroundMovedData (layerData S U) B) →
      nearbyCriticalLayerNorm S (retainedBackgroundConstraint (layerData S U) B) ≤ rData →
      (∀ c, retainedBackgroundConstraint (layerData S U) B c ∈ G.lie) ∧
      retainedBackgroundConstraint (layerData S U) B =
        constraintField S .mean (retainedBackgroundMovedData (layerData S U) B) (layerData S U) := by
  obtain ⟨cRef, rData, hcRef, hrData, hReal⟩ := retained_nearby_critical_data_chart hG hGc h hh
  refine ⟨cRef, rData, hcRef, hrData, ?_⟩
  intro T hT hSize hRM U α hα hαc hReg hV₀ B hB hDomain hSmall
  let V := retainedBackgroundMovedData (layerData T U) B
  have hV (c : LBond T) : V c ∈ G.carrier :=
    G.carrier.mul_mem (exp_mem_of_lie G (hB c)) (hV₀ c)
  obtain ⟨hEq, _, hb⟩ := hReal T hT hSize hRM U α hα hαc hReg V hV hDomain.1 hSmall
  refine ⟨?_, hEq⟩
  intro c
  have he : retainedBackgroundConstraint (layerData T U) B c = constraintField T .mean V (layerData T U) c :=
    congrFun hEq c
  exact he.symm ▸ hb c

end

end CoreLean.RetainedVariational
