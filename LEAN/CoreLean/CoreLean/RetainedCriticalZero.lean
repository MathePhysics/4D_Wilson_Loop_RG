module

public import CoreLean.RetainedCriticalKernel
public import CoreLean.RetainedDivergenceFixedGreen
public import CoreLean.RetainedDivergenceFixedFieldNorm
public import CoreLean.RetainedFluctuationPropagatorReal
public import CoreLean.RetainedLinearisingPairNorms
public import CoreLean.RetainedSupportRestrictionProof

@[expose] public section

/-! The two projected currents and the zero-data solution at a critical base. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing
  PairConcrete RetainedVariational BlockFormDirichlet CompressedInverse SequenceSymmetry SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U
local notation "P[" hG "]" => piF1 hG (S.ef ⁻¹' Ω)
local notation "⟪" A ", " B "⟫" => pairForm1 (aC S) A B

private theorem retained_critical_projectedGreen_symm (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) (J : Forms)
    (hUnits : RetainedPropagatorInvertible hG ΩD U)
    (hFine : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletGcOperator hG ΩD U J)))
    (hLayer : IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (dirichletGc hG ΩD U J) (ΩD := ΩD))))
    (A B : Forms) :
    ⟪retainedSecondProjectedGreen hG ΩD U J A, B⟫ = ⟪A, retainedSecondProjectedGreen hG ΩD U J B⟫ := by
  let d : Data S N := ⟨fun _ => True, logM, U, J, 1, S.ef ⁻¹' ΩD⟩
  let F := dirichletGc hG ΩD U J
  let L := retainedLayerInverseL hG ΩD U F
  have hF (X Y : Forms) : ⟪F X, Y⟫ = ⟪X, F Y⟫ := by
    refine cinv_symm _ (piF1_idem hG _) (CriticalSequence.piF1_symm hG _ _) (fun X Y hX hY => ?_) hFine X Y
    simp only [dirichletGcOperator, LinearMap.sub_apply, map_sub, LinearMap.sub_apply]
    rw [DAD_symm S hG d hUnits.1 hUnits.2.1 X Y hX hY]
    rw [dirichletDelta2, symOp_symm (pairForm1_symm _)]
  have hTerm (X Y : Forms) :
      ⟪F (Qs[U] (L (Q[U] (F X)))), Y⟫ = pairLB S N (L (Q[U] (F X))) (Q[U] (F Y)) :=
    (hF _ Y).trans (QseqStar_spec S _ _ _ _ _)
  have hT : ⟪F (Qs[U] (L (Q[U] (F A)))), B⟫ = ⟪A, F (Qs[U] (L (Q[U] (F B))))⟫ := by
    rw [hTerm A B, pairForm1_symm _ A, hTerm B A]
    exact (retainedLayerInverseL_symm hG ΩD U F hLayer hF _ _).trans (pairLB_symm S N _ _)
  change ⟪F A - F (Qs[U] (L (Q[U] (F A)))), B⟫ = ⟪A, F B - F (Qs[U] (L (Q[U] (F B))))⟫
  simp only [map_sub, LinearMap.sub_apply, hF A B, hT]

omit [NeZero N] in
private theorem retained_critical_source_zero_of_symmetric (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (hCrit : CriticalField S hG U) (F : Module.End ℂ Forms)
    (hQreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie)
    (hSymm : ∀ A B : Forms, ⟪F A, B⟫ = ⟪A, F B⟫)
    (hP : ∀ A, piF1 hG (S.ef ⁻¹' ΩD) (F A) = F A) (hQ : ∀ A, Q[U] (F A) = 0) :
    F (current (aC S) hG U) = 0 := by
  let J := current (aC S) hG U
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro A
  rw [hSymm J A, pairForm1_symm _ J]
  have hLie := QLieC.piF1_mem hG (S.ef ⁻¹' ΩD) (F A)
  rw [hP A] at hLie
  exact retained_critical_complex_kernel U J hQreal hCrit (F A) hLie (hQ A)

/-- Both physical projections on the Dirichlet domain kill the current
of a critical base field. -/
theorem retained_critical_projected_sources_zero_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (hCrit : CriticalField S hG U) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hMargin : ∀ y ∈ S.Ω 1, ∀ x, dist x y ≤ 2 * sp S.L S.k 1 → x ∈ ΩD)
    (hUnits : RetainedPropagatorInvertible hG ΩD U)
    (hQreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie)
    (hQ : ∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A → ∀ c : retainedLayerBonds S ΩD,
      Q[U] A c.val ∈ G.lieC) :
    let J := current (aC S) hG U
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let F₀ := retainedSecondProjectedGreen hG ΩD U J
    let F₁ := retainedFluctuationCovariance hG ΩD U J
    IsUnit (ckern P (dirichletGcOperator hG ΩD U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (dirichletGc hG ΩD U J) (ΩD := ΩD))) →
    IsUnit (ckern P (dirichletG1Operator hG ΩD U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (dirichletG1 hG ΩD U J) (ΩD := ΩD))) →
    retainedFluctuationQ hG ΩD U ∘ₗ F₁ = 0 →
    F₁ J = 0 ∧ F₀ J = 0 := by
  intro J P F₀ F₁ hFc hLc hF₁ hL₁ hQ₁
  have hP₁ (A : Forms) : P (F₁ A) = F₁ A :=
    (retainedDivergence_projected_green_support hG ΩD U J A).2.2.1
  have hP₀ (A : Forms) : P (F₀ A) = F₀ A :=
    (retainedDivergence_projected_green_support hG ΩD U J A).1
  have hOne (A : Forms) : Q[U] (F₁ A) = 0 := by
    have hQcomp : retainedFluctuationQ hG ΩD U (F₁ A) = 0 :=
      DFunLike.congr_fun hQ₁ A
    exact retainedFluctuation_rawQ_zero hG ΩD U (F₁ A) hRM hMargin
      (hP₁ A) (fun c hc => hQ _ (hP₁ A) ⟨c, hc⟩) hQcomp
  have hZero (A : Forms) : Q[U] (F₀ A) = 0 := by
    have H := retainedDivergence_projected_green_Q_zero hG ΩD U J hLc hQ A
    apply retainedFluctuation_rawQ_zero hG ΩD U (F₀ A) hRM hMargin (hP₀ A)
      (fun c hc => hQ _ (hP₀ A) ⟨c,hc⟩)
    change retainedLayerExtendL ΩD
      (piFun hG (retainedLayerBonds S ΩD) (retainedLinearisingAverage ΩD U (P (F₀ A)))) = 0
    rw [hP₀ A,H,map_zero,map_zero]
  refine ⟨retained_critical_source_zero_of_symmetric hG ΩD U hCrit F₁ hQreal
    (retainedFluctuationCovariance_symm hG ΩD U J hUnits hF₁ hL₁) hP₁ hOne, ?_⟩
  exact retained_critical_source_zero_of_symmetric hG ΩD U hCrit F₀ hQreal
    (retained_critical_projectedGreen_symm hG ΩD U J hUnits hFc hLc) hP₀ hZero

/-- Both physical projections kill the current of a critical base field. -/
theorem retained_critical_projected_sources_zero (hG : G.LieInput) (U : Cfg)
    (hCrit : CriticalField S hG U) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hUnits : RetainedPropagatorInvertible hG Ω U)
    (hQreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie)
    (hQ : ∀ A : Forms, P[hG] A = A → ∀ c : retainedLayerBonds S Ω, Q[U] A c.val ∈ G.lieC) :
    let J := current (aC S) hG U
    let F₀ := retainedSecondProjectedGreen hG Ω U J
    let F₁ := retainedFluctuationCovariance hG Ω U J
    IsUnit (ckern P[hG] (dirichletGcOperator hG Ω U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG) (retainedLayerGreenKernel hG U (dirichletGc hG Ω U J) (ΩD := Ω))) →
    IsUnit (ckern P[hG] (dirichletG1Operator hG Ω U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG) (retainedLayerGreenKernel hG U (dirichletG1 hG Ω U J) (ΩD := Ω))) →
    retainedFluctuationQ hG Ω U ∘ₗ F₁ = 0 →
    F₁ J = 0 ∧ F₀ J = 0 :=
  retained_critical_projected_sources_zero_on_domain hG Ω U hCrit hRM
    (fun _ _ _ _ => Set.mem_univ _) hUnits hQreal hQ

/-- The zero-data fixed solution on the actual Dirichlet domain, for
the physical fixed map and linear lift. -/
theorem retained_critical_fixed_solution_zero_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) {a₄ : ℝ} (ha : 0 ≤ a₄)
    (D : Forms → retainedLayerBonds S ΩD → Mat) (F₀ : Lie[hG] → Forms)
    (H : (retainedLayerBonds S ΩD → Mat) →ₗ[ℂ] Forms)
    (hFixed : let J := current (aC S) hG U
      ∀ A : Lie[hG], landauFieldNorm U (fun _ => 1) A.val ≤ a₄ →
        RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG ΩD U J D A) (F₀ A))
    (hD : D 0 = 0)
    (hJ : let J := current (aC S) hG U; retainedSecondProjectedGreen hG ΩD U J J = 0)
    (hN : let J := current (aC S) hG U
      retainedPotentialGradient hG
        (fun A : Lie[hG] => retainedPotential hG ΩD U J D A.val) 0 = 0) :
    retainedDivergenceFixedSolution hG ΩD U (current (aC S) hG U) D F₀ H 0 = 0 := by
  let J := current (aC S) hG U
  let F := retainedSecondProjectedGreen hG ΩD U J
  have hn : landauFieldNorm U (fun _ => 1) ((0 : Lie[hG]) : Forms) = 0 := by
    rw [← retainedDivergenceFixedFieldEquiv_norm hG U, map_zero, norm_zero]
  have hBall := hFixed (0 : Lie[hG]) (hn.trans_le ha)
  have hFix : retainedDivergenceFixedMapZero hG ΩD U J D 0 0 = 0 := by
    unfold retainedDivergenceFixedMapZero
    simp only [add_zero, Submodule.coe_zero, map_zero]
    change -F J - F (retainedPotentialGradient hG
      (fun A : Lie[hG] => retainedPotential hG ΩD U J D A.val) 0) = 0
    rw [hN, map_zero, hJ, neg_zero, sub_zero]
  have hZero : F₀ (0 : Lie[hG]) = 0 :=
    ((hBall.2.2.2.2.1 (0 : Lie[hG]) (hn.trans_le ha) hFix).symm)
  unfold retainedDivergenceFixedSolution
  dsimp only
  rw [map_zero,map_zero,hZero,add_zero,hD,map_zero,sub_zero]

/-- The projected currents and zero-data solution at a supported critical
base, with the physical operators and lift on that same support. -/
theorem retained_critical_zero_supported (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (hWide : S.IsWide ΩD) (hW : SupportCollar S (S.ef ⁻¹' ΩD)) (hRM : 2*S.L ≤ S.R*S.L^S.mM)
    (hUnits : RetainedPropagatorInvertible hG ΩD U)
    (hQreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie)
    (hQ : ∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A → ∀ c : retainedLayerBonds S ΩD,
      Q[U] A c.val ∈ G.lieC)
    {a₄ : ℝ} (ha : 0 ≤ a₄) (D : Forms → retainedLayerBonds S ΩD → Mat) (F₀ : Lie[hG] → Forms) :
    let J := current (aC S) hG U
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let F := retainedFluctuationCovariance hG ΩD U J
    let F' := retainedSecondProjectedGreen hG ΩD U J
    IsUnit (ckern P (dirichletGcOperator hG ΩD U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (dirichletGc hG ΩD U J) (ΩD := ΩD))) →
    IsUnit (ckern P (dirichletG1Operator hG ΩD U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (dirichletG1 hG ΩD U J) (ΩD := ΩD))) →
    retainedFluctuationQ hG ΩD U ∘ₗ F = 0 →
    (∀ A : Lie[hG], landauFieldNorm U (fun _ => 1) A.val ≤ a₄ →
      RetainedDivergenceFixedOnBall hG U a₄ (retainedDivergenceFixedMapZero hG ΩD U J D A) (F₀ A)) →
    D 0 = 0 →
    retainedPotentialGradient hG (fun A : Lie[hG] => retainedPotential hG ΩD U J D A.val) 0 = 0 →
    SupportedCriticalField S hG (S.ef ⁻¹' ΩD) (restrictSupport S (S.ef ⁻¹' ΩD) U) →
    F J = 0 ∧ F' J = 0 ∧
      retainedDivergenceFixedSolution hG ΩD U J D F₀ (dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD) 0 = 0 := by
  intro J P F F' hFc hLc hF₁ hL₁ hQ₁ hFixed hD hN hCrit
  have hCritU := (retained_support_critical_iff S hG (S.ef ⁻¹' ΩD) hW hRM U).2 hCrit
  have hMargin (y : Tor (ellT S.L S.mT)) (hy : y ∈ S.Ω 1) (x : Tor (ellT S.L S.mT))
      (hd : dist x y ≤ 2*sp S.L S.k 1) : x ∈ ΩD := by
    rcases hWide with h | h
    · rw [h]
      exact Set.mem_univ _
    · exact h x ⟨y,hy,hd.trans (mul_le_mul_of_nonneg_right (by norm_num) (Lattices.sp_pos S.Lpos 1).le)⟩
  obtain ⟨h₀,h₁⟩ := retained_critical_projected_sources_zero_on_domain hG ΩD U
    hCritU hRM hMargin hUnits hQreal hQ hFc hLc hF₁ hL₁ hQ₁
  exact ⟨h₀,h₁,retained_critical_fixed_solution_zero_on_domain hG ΩD U ha D F₀ _
    hFixed hD h₁ hN⟩

/-- The second fixed point and its reconstructed field vanish at zero
layer data when the projected reference current vanishes. -/
theorem retained_critical_solution_zero {hG : G.LieInput}
    {U : Config N (SequenceAverages.N0 S)} {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆) (ha : 0 ≤ a₄)
    (hJ : let J := current (aC S) hG U; retainedSecondProjectedGreen hG Ω U J J = 0)
    (hN : let J := current (aC S) hG U
      retainedPotentialGradient hG
        (fun A : Lie[hG] => retainedPotential hG Ω U J d.D A.val) 0 = 0) :
    retainedCriticalSolution d 0 = 0 := by
  have hD : d.D 0 = 0 := by
    have hb : landauValueNorm (fun _ => 1) (-1) (0 : Forms) = 0 := by
      rw [← retainedLinearisingFineScale_norm, map_zero, norm_zero]
    have hs : 0 ≤ retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B :=
      (mul_nonneg (by norm_num) ha).trans d.argument_small.le
    have h := d.linearising.value_bound 0 (hb.trans_le hs)
    rw [hb, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero,
      ← retainedLinearisingLayerScale_norm] at h
    have he := norm_le_zero_iff.mp h
    exact (retainedLinearisingLayerScale Ω).injective (he.trans (map_zero _).symm)
  exact retained_critical_fixed_solution_zero_on_domain hG Ω U ha d.D d.F₀ _
    (fun A hA => (d.fixed A hA).1) hD hJ hN

end

end CoreLean.WalkLocal
