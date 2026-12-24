module

public import CoreLean.RetainedCriticalSliceContractionDerivative
public import CoreLean.RetainedDivergenceFixedGreen

@[expose] public section

/-! The derivative identity for the physical first fixed map on its ball. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators BlockFormDirichlet PairConcrete SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- The actual derivative of Φ₁ is minus the covariance applied to the
derivative of Nπ at the field shifted by the prescribed lift. -/
theorem retainedCritical_slice_fixed_map_derivative_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (D : Forms → retainedLayerBonds S ΩD → Mat) (B X : Lie[hG]) :
    let J := current (aC S) hG U
    let C := retainedFluctuationCovariance hG ΩD U J
    let Nπ := retainedPotentialGradient hG (fun A : Lie[hG] => retainedPotentialPi hG ΩD U J D A.val)
    let φ (A : Lie[hG]) := retainedLieProjection hG (retainedDivergenceFixedMapOne hG ΩD U J D B A)
    AnalyticAt ℂ Nπ (X + B) →
    AnalyticAt ℂ φ X ∧ ∀ h : Lie[hG],
      (fderiv ℂ φ X h).val = -C (fderiv ℂ Nπ (X+B) h) := by
  intro J C Nπ φ hN
  let CL : Forms →L[ℂ] Forms := LinearMap.toContinuousLinearMap (C : Forms →ₗ[ℂ] Forms)
  let CL' := (retainedLieProjection hG).comp CL
  let V (A : Lie[hG]) := -CL' J - CL' (Nπ (A+B))
  have hCL (A : Forms) : (CL' A).val = C A := by
    have h := (retainedDivergence_projected_green_support hG ΩD U J A).2.2.1
    have hMem : C A ∈ lieForms hG := by
      rw [← h]
      exact QLieC.piF1_mem hG _ _
    exact congrArg Subtype.val (retainedLieProjection_self hG ⟨C A,hMem⟩)
  have he : φ = V := by
    funext A
    change retainedLieProjection hG (-C J - C (Nπ (A+B))) = _
    rw [map_sub,map_neg]
    rfl
  have hS : AnalyticAt ℂ (fun A : Lie[hG] => A+B) X := analyticAt_id.add analyticAt_const
  have hA : AnalyticAt ℂ (fun A : Lie[hG] => Nπ (A+B)) X :=
    hN.fun_comp (f := fun A : Lie[hG] => A+B) hS
  have hCLn : AnalyticAt ℂ (fun A : Lie[hG] => CL' (Nπ (A+B))) X :=
    (CL'.analyticAt _).fun_comp hA
  have hDv : HasFDerivAt V (-(CL'.comp (fderiv ℂ Nπ (X+B)))) X := by
    have hShift : HasFDerivAt (fun A : Lie[hG] => A+B) (ContinuousLinearMap.id ℂ Lie[hG]) X :=
      (hasFDerivAt_id X).add_const B
    have hA' := hN.differentiableAt.hasFDerivAt.comp X hShift
    rw [ContinuousLinearMap.comp_id] at hA'
    have h := (hasFDerivAt_const (-CL' J) X).sub (CL'.hasFDerivAt.comp X hA')
    rw [zero_sub] at h
    exact h
  rw [he]
  refine ⟨analyticAt_const.sub hCLn,fun h => ?_⟩
  rw [hDv.fderiv]
  change -(CL' (fderiv ℂ Nπ (X+B) h)).val = _
  rw [hCL]

/-- On the physical first fixed-point ball the derivative in a Lie
direction obeys the same factor-one-half estimate, including its boundary. -/
theorem retainedCritical_slice_fixed_map_derivative_bound_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (D : Forms → retainedLayerBonds S ΩD → Mat) (B : Lie[hG]) {a : ℝ} (ha : 0 < a) :
    let J := current (aC S) hG U
    let C := retainedFluctuationCovariance hG ΩD U J
    let Nπ := retainedPotentialGradient hG (fun A : Lie[hG] => retainedPotentialPi hG ΩD U J D A.val)
    let n := landauFieldNorm U (fun _ => 1)
    let Φ := retainedDivergenceFixedMapOne hG ΩD U J D B
    (∀ X : Lie[hG], n X.val ≤ a → AnalyticAt ℂ Nπ (X+B)) →
    (∃ W, RetainedDivergenceFixedOnBall hG U a Φ W) →
    ∀ X : Lie[hG], n X.val ≤ a → ∀ h : Lie[hG],
      n (C (fderiv ℂ Nπ (X+B) h)) ≤ 1 / 2 * n h.val := by
  intro J C Nπ n Φ hN hFixed X hX h
  obtain ⟨W,hW⟩ := hFixed
  let φ (A : Lie[hG]) := retainedLieProjection hG (Φ A)
  have hφ (A : Lie[hG]) (hA : n A.val ≤ a) : (φ A).val = Φ A :=
    congrArg Subtype.val (retainedLieProjection_self hG ⟨Φ A,(hW.1 A hA).1⟩)
  have hLip (A B : Lie[hG]) (hA : n A.val ≤ a) (hB : n B.val ≤ a) :
      n ((φ A).val - (φ B).val) ≤ 1 / 2 * n (A.val-B.val) := by
    rw [hφ A hA,hφ B hB]
    exact hW.2.1 A B hA hB
  have hDer (A : Lie[hG]) (hA : n A.val ≤ a) :=
    retainedCritical_slice_fixed_map_derivative_on_domain hG ΩD U D B A (hN A hA)
  have hBound := retainedCritical_slice_fderiv_bound hG U φ ha (fun A hA => (hDer A hA).1) hLip X hX h
  change n ((fderiv ℂ φ X h).val) ≤ _ at hBound
  have hd : (fderiv ℂ φ X h).val = -C (fderiv ℂ Nπ (X+B) h) := (hDer X hX).2 h
  rw [hd] at hBound
  exact (landauFieldNorm_neg U _ _).symm.trans_le hBound

/-- The physical first fixed-map derivative on the torus. -/
theorem retainedCritical_slice_fixed_map_derivative (hG : G.LieInput) (U : Cfg)
    (D : Forms → Rows) (B X : Lie[hG]) :
    let J := current (aC S) hG U
    let C := retainedFluctuationCovariance hG Ω U J
    let Nπ := retainedPotentialGradient hG (fun A : Lie[hG] => retainedPotentialPi hG Ω U J D A.val)
    let φ (A : Lie[hG]) := retainedLieProjection hG (retainedDivergenceFixedMapOne hG Ω U J D B A)
    AnalyticAt ℂ Nπ (X + B) →
    AnalyticAt ℂ φ X ∧ ∀ h : Lie[hG],
      (fderiv ℂ φ X h).val = -C (fderiv ℂ Nπ (X+B) h) :=
  retainedCritical_slice_fixed_map_derivative_on_domain hG Ω U D B X

/-- The physical first fixed-map derivative bound on the torus. -/
theorem retainedCritical_slice_fixed_map_derivative_bound (hG : G.LieInput) (U : Cfg)
    (D : Forms → Rows) (B : Lie[hG]) {a : ℝ} (ha : 0 < a) :
    let J := current (aC S) hG U
    let C := retainedFluctuationCovariance hG Ω U J
    let Nπ := retainedPotentialGradient hG (fun A : Lie[hG] => retainedPotentialPi hG Ω U J D A.val)
    let n := landauFieldNorm U (fun _ => 1)
    let Φ := retainedDivergenceFixedMapOne hG Ω U J D B
    (∀ X : Lie[hG], n X.val ≤ a → AnalyticAt ℂ Nπ (X+B)) →
    (∃ W, RetainedDivergenceFixedOnBall hG U a Φ W) →
    ∀ X : Lie[hG], n X.val ≤ a → ∀ h : Lie[hG],
      n (C (fderiv ℂ Nπ (X+B) h)) ≤ 1 / 2 * n h.val :=
  retainedCritical_slice_fixed_map_derivative_bound_on_domain hG Ω U D B ha

end

end CoreLean.WalkLocal
