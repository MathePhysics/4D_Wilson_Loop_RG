module

public import CoreLean.RetainedCriticalSecondEquation
public import CoreLean.RetainedFluctuationPropagatorReal

@[expose] public section

/-! The first fixed equation makes the physical slice derivative vanish. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete ConcretePairing CompressedInverse SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U
local notation "⟪" A "," B "⟫" => pairForm1 (aC S) A B

/-- A whole-torus variation with zero retained average has zero ambient
vector average. -/
theorem retainedCritical_slice_raw_average_zero (U : Cfg) (A : Forms)
    (hQ : retainedLinearisingAverage Ω U A = 0) : Q[U] A = 0 := by
  funext c
  exact congrFun hQ ⟨c,by simp [retainedLayerBonds]⟩

/-- The first fluctuation covariance inverts the fine precision on
tangent vectors fixed by the fluctuation projection. -/
theorem retainedCritical_slice_covariance_precision (hG : G.LieInput) (U : Cfg) (J : Forms)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U J)))
    (hFact : retainedFluctuationCovariance hG Ω U J =
      retainedFluctuationProjection hG Ω U J ∘ₗ dirichletG1 hG Ω U J)
    (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC) (hProj : retainedFluctuationProjection hG Ω U J A = A) :
    retainedFluctuationCovariance hG Ω U J (retainedFluctuationFinePrecision hG Ω U J A) = A := by
  rw [hFact,LinearMap.comp_apply,(retainedFluctuationFinePrecision_green hG Ω U J hFine A).2,
    retained_critical_torus_piF1 hG A hA,hProj]

/-- The precision of H₁b has no component along any zero-average
physical variation. -/
theorem retainedCritical_slice_lift_precision_pair (hG : G.LieInput) (U : Cfg)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω))
      (dirichletG1Operator hG Ω U (current (aC S) hG U))))
    (b : Rows) (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC) (hQ : Q[U] A = 0) :
    ⟪A,retainedFluctuationFinePrecision hG Ω U (current (aC S) hG U) (retainedCriticalLiftOne hG U b)⟫ = 0 := by
  let J := current (aC S) hG U
  let F := dirichletG1 hG Ω U J
  let μ := retainedLayerInverseL hG Ω U F (retainedLayerExtendL Ω b)
  let P := piF1 hG (S.ef ⁻¹' Ω)
  have hL : retainedCriticalLiftOne hG U b = F (Qs[U] μ) := by
    dsimp only [retainedCriticalLiftOne,dirichletH1,LinearMap.comp_apply,F,μ,J]
  have hInv := (retainedFluctuationFinePrecision_green hG Ω U J hFine (Qs[U] μ)).1
  rw [hL]
  have hP₀ : P A = A := retained_critical_torus_piF1 hG A hA
  have hPair : ⟪A,P (Qs[U] μ)⟫ = 0 := by
    calc
      ⟪A,P (Qs[U] μ)⟫ = ⟪P A,Qs[U] μ⟫ := (CriticalSequence.piF1_symm hG _ _ _ _).symm
      _ = ⟪Qs[U] μ,A⟫ := by rw [hP₀,pairForm1_symm]
      _ = pairLB S N μ (Q[U] A) := QseqStar_spec S _ _ _ _ _
      _ = 0 := by rw [hQ,map_zero]
  with_reducible exact (congrArg (pairForm1 (aC S) A) hInv).trans hPair
/-- At the first fixed-point center the physical precision and nonlinear
source cancel in every tangent pairing. -/
theorem retainedCritical_slice_stationary_source (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (b : Rows) (hb : ∀ c, b c ∈ G.lie)
    (hb₄ : B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄)
    (hUnits : RetainedPropagatorInvertible hG Ω U)
    (hLift : ∀ i x, retainedCriticalLiftOne hG U b i x ∈ G.lieC) :
    let J := current (aC S) hG U
    let C := retainedFluctuationCovariance hG Ω U J
    let P := retainedFluctuationProjection hG Ω U J
    let F := dirichletG1 hG Ω U J
    let T := retainedFluctuationFinePrecision hG Ω U J
    let A := retainedCriticalSliceCentre d b
    let Nπ (B : Lie[hG]) := retainedPotentialGradient hG (fun A => retainedPotentialPi hG Ω U J d.D A.val) B
    IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG) (retainedLayerGreenKernel hG U F)) →
    C = P ∘ₗ F →
    ∀ Z : Forms, (∀ i x, Z i x ∈ G.lieC) → Q[U] Z = 0 → P Z = Z →
      ⟪Z,J + T A + Nπ (retainedLieProjection hG A)⟫ = 0 := by
  intro J C P F T A Nπ hFine hLayer hC Z hZ hZQ hZP
  let B : Lie[hG] := ⟨retainedCriticalLiftOne hG U b,hLift⟩
  have hB : landauFieldNorm U (fun _ => 1) B.val ≤ a₄ :=
    ((d.lift_bound b (fun c => GaugeGroup.lie_subset_lieC (hb c))).2).trans hb₄
  have hBP : retainedLieProjection hG (retainedCriticalLiftOne hG U b) = B :=
    retainedLieProjection_self hG B
  have hFix := (d.fixed B hB).2
  let W : Lie[hG] := ⟨d.F₁ B,hFix.2.2.1⟩
  have hA : A = (W + B).val := by
    change d.F₁ (retainedLieProjection hG (retainedCriticalLiftOne hG U b)) + retainedCriticalLiftOne hG U b = _
    rw [hBP]
    rfl
  have hN : Nπ (retainedLieProjection hG A) = Nπ (W + B) := by
    rw [hA,retainedLieProjection_self]
  have hW : W.val = -C (J + Nπ (W + B)) := by
    have h := hFix.2.2.2.2.2
    change -C J - C (Nπ (retainedLieProjection hG W.val + B)) = W.val at h
    rw [retainedLieProjection_self] at h
    calc
      _ = -C J - C (Nπ (W + B)) := h.symm
      _ = -C (J + Nπ (W + B)) := by rw [map_add]; abel
  have hCT : C (T Z) = Z := retainedCritical_slice_covariance_precision hG U J hFine hC Z hZ hZP
  have hSym (A B : Forms) : ⟪T A,B⟫ = ⟪A,T B⟫ :=
    retainedFluctuationFinePrecision_symm hG Ω U J hUnits hFine A B
  have hSymC (A B : Forms) : ⟪C A,B⟫ = ⟪A,C B⟫ :=
    retainedFluctuationCovariance_symm hG Ω U J hUnits hFine hLayer A B
  have hL := retainedCritical_slice_lift_precision_pair hG U hFine b Z hZ hZQ
  have hLiftPair : ⟪Z,T B.val⟫ = 0 := by with_reducible exact hL
  have hCancel : ⟪Z,T W.val⟫ = -⟪Z,J + Nπ (W + B)⟫ := by
    rw [hW,map_neg,map_neg,← hSym,← hSymC,hCT]
  rw [hN,hA,Submodule.coe_add,map_add]
  simp only [map_add,hLiftPair,hCancel]
  abel

end

end CoreLean.WalkLocal
