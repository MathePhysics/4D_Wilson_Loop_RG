module

public import CoreLean.RetainedCriticalKernel
public import CoreLean.RetainedNestedDirichlet

@[expose] public section

/-! The second fixed-point equation from stationarity of the physical action. -/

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
set_option quotPrecheck false in
local notation "Δₐ[" hG ", " U "]" =>
  DeltaAD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω) (aC_ne S)

omit [NeZero N] in
theorem retained_critical_torus_piF1 (hG : G.LieInput) (A : Forms) (hA : ∀ i x, A i x ∈ G.lieC) :
    P[hG] A = A := by
  funext i x
  have hx : x ∈ bondsOf (S.ef ⁻¹' Ω) i := ⟨Set.mem_univ _, Set.mem_univ _⟩
  change (bondsOf (S.ef ⁻¹' Ω) i).indicator (fun y => piProj hG (A i y)) x = A i x
  rw [Set.indicator_of_mem hx, RelativeAverage.piProj_self hG (hA i x)]

private theorem critical_DeltaAD_gauge (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg) (A : Forms)
    (hGauge : retainedFunctionalGauge hG ΩD U A = 0) :
    DeltaAD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (aC_ne S) A =
      hessLin (aC S) hG (aC_ne S) U A +
      Qs[U] (mulW (fun c : LBond S => ((c.ac : ℂ)^2)⁻¹) (Q[U] A)) := by
  simp only [DeltaAD, LinearMap.add_apply, LinearMap.comp_apply]
  change hessLin (aC S) hG (aC_ne S) U A + D0L (aC S) U (retainedFunctionalGauge hG ΩD U A) +
      constraintOp S (fun _ => True) logM U (↑(1 : ℝ) : ℂ) A = _
  simp only [hGauge, map_zero, add_zero, Complex.ofReal_one, constraintOp, one_mul, LinearMap.comp_apply]

private theorem critical_extend_rows_of_zero_off (ΩD : Set (Tor (ellT S.L S.mT)))
    (μ : LBond S → Mat) (hμ : ∀ c ∉ retainedLayerBonds S ΩD, μ c = 0) :
    retainedLayerExtendL ΩD (retainedLayerRestrictL ΩD μ) = μ := by
  classical
  rw [retainedLayerExtendL_eq]
  funext c
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · simp only [extendLayerData,dite_eq_left hc]
    rfl
  · rw [extendLayerData_zero S _ hc,hμ c hc]

private theorem critical_transpose_retained_rows (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (hOff : ∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A →
      ∀ c ∉ retainedLayerBonds S ΩD, Q[U] A c = 0) (μ : LBond S → Mat) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    P (Qs[U] μ) = P (Qs[U] (retainedLayerExtendL ΩD (retainedLayerRestrictL ΩD μ))) := by
  intro P
  have h : ∀ A : Forms, ⟪P (Qs[U] μ) - P (Qs[U] (retainedLayerExtendL ΩD (retainedLayerRestrictL ΩD μ))), A⟫ = 0 := by
    intro A
    simp only [map_sub,LinearMap.sub_apply]
    rw [CriticalSequence.piF1_symm,CriticalSequence.piF1_symm,QseqStar_spec,QseqStar_spec]
    apply sub_eq_zero.mpr
    change ConcretePairing.wpair (fun c : LBond S => ((c.ac^4 : ℝ) : ℂ)) μ (Q[U] (P A)) =
      ConcretePairing.wpair (fun c : LBond S => ((c.ac^4 : ℝ) : ℂ))
        (retainedLayerExtendL ΩD (retainedLayerRestrictL ΩD μ)) (Q[U] (P A))
    rw [wpair_apply,wpair_apply,retainedLayerExtendL_eq]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : c ∈ retainedLayerBonds S ΩD
    · simp only [extendLayerData,dite_eq_left hc]
      rfl
    · rw [hOff (P A) (piF1_idem hG _ A) c hc]
      simp only [mul_zero]
  exact sub_eq_zero.mp ((pairForm1_nondegenerate (a0_pos S)).1 _ h)

/-- The kernel variation yields the actual retained second fixed map
on the given wide Dirichlet domain. -/
theorem retained_critical_fixed_map_of_variation_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (hOff : ∀ B : Forms, piF1 hG (S.ef ⁻¹' ΩD) B = B →
      ∀ c ∉ retainedLayerBonds S ΩD, Q[U] B c = 0)
    (D : Forms → retainedLayerBonds S ΩD → Mat) (A : Forms)
    (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A)
    (hGauge : retainedFunctionalGauge hG ΩD U A = 0)
    (hQreal : ∀ B : Forms, (∀ i x, B i x ∈ G.lie) → ∀ c, Q[U] B c ∈ G.lie)
    (hQ : ∀ B : Forms, piF1 hG (S.ef ⁻¹' ΩD) B = B → ∀ c : retainedLayerBonds S ΩD,
      Q[U] B c.val ∈ G.lieC) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let J := current (aC S) hG U
    let Δₐ := DeltaAD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let B := dirichletH0 hG ΩD U (retainedLayerExtendL ΩD (retainedLinearisingAverage ΩD U A))
    let W := A - B
    let F := cinv P Δₐ
    let T := dirichletGcOperator hG ΩD U J
    let N₀ := retainedPotentialGradient hG (fun X : Lie[hG] => retainedPotential hG ΩD U J D X.val)
    IsUnit (ckern P Δₐ) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG U F (ΩD := ΩD))) →
    IsUnit (ckern P T) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (cinv P T) (ΩD := ΩD))) →
    (∀ δ : Forms, (∀ i x, δ i x ∈ G.lie) → Q[U] δ = 0 →
      ⟪δ, J + (hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG ΩD U J) A +
        N₀ (retainedLieProjection hG A)⟫ = 0) →
    P B = B ∧ P W = W ∧
    retainedDivergenceFixedMapZero hG ΩD U J D (retainedLieProjection hG B)
      (retainedLieProjection hG W) = W := by
  intro P J Δₐ B W F T N₀ hUF hLF hUT hLT hCrit
  let Q := Q[U]
  let Qs := Qs[U]
  let Δ₂ := dirichletDelta2 hG ΩD U J
  let N := N₀ (retainedLieProjection hG A)
  let v := Δ₂ B - J - N
  have hPₗ (X : Forms) : piFun hG (LBond S) (Q (P X)) = Q (P X) := by
    funext c
    have hLie : Q (P X) c ∈ G.lieC := by
      by_cases hc : c ∈ retainedLayerBonds S ΩD
      · exact hQ _ (piF1_idem hG _ X) ⟨c,hc⟩
      · rw [hOff (P X) (piF1_idem hG _ X) c hc]
        exact (GaugeGroup.lieCSubmodule hG).zero_mem
    exact RelativeAverage.piProj_self hG hLie
  obtain ⟨μ, hμ⟩ := retained_critical_source_transpose_range_on_domain hG ΩD U
    (J + (hessLin (aC S) hG (aC_ne S) U - Δ₂) A + N) hCrit hQreal hPₗ
  let μ₁ := (piFun hG (LBond S)) μ
  let μ₀ := retainedLayerExtendL ΩD (retainedLayerRestrictL ΩD μ₁)
  let μa := mulW (fun c : LBond S => ((c.ac : ℂ)^2)⁻¹) (Q A)
  have hμa (c : retainedLayerBonds S ΩD) : μa c.val ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).smul_mem _ (hQ A hA c)
  have hμ₀ (c : retainedLayerBonds S ΩD) : μ₀ c.val ∈ G.lieC := by
    dsimp only [μ₀]
    rw [retainedLayerExtendL_eq,extendLayerData, dif_pos c.property]
    exact proj_mem hG (μ c.val)
  have hμ₀Off (c : LBond S) (hc : c ∉ retainedLayerBonds S ΩD) : μ₀ c = 0 := by
    dsimp only [μ₀]
    rw [retainedLayerExtendL_eq,extendLayerData_zero S _ hc]
  have hμaOff (c : LBond S) (hc : c ∉ retainedLayerBonds S ΩD) : μa c = 0 := by
    change ((c.ac : ℂ)^2)⁻¹ • Q A c = 0
    rw [hOff A hA c hc,smul_zero]
  have hResidual : P (T A) = -P J - P N + P (Qs (μ₀ + μa)) := by
    have hμ' : P (J + (hessLin (aC S) hG (aC_ne S) U - Δ₂) A + N) = P (Qs μ₀) :=
      hμ.trans (critical_transpose_retained_rows hG ΩD U hOff μ₁)
    change P ((Δₐ - Δ₂) A) = _
    rw [LinearMap.sub_apply, critical_DeltaAD_gauge hG ΩD U A hGauge]
    change P (hessLin (aC S) hG (aC_ne S) U A + Qs μa - Δ₂ A) = _
    simp only [map_add, map_sub, LinearMap.sub_apply] at hμ' ⊢
    rw [← hμ']
    abel
  have hB : B = retainedNestedConstrainedResponse hG ΩD U Δₐ (Q A) 0 := by
    have hb : retainedLayerExtendL ΩD (retainedLinearisingAverage ΩD U A) = Q A :=
      critical_extend_rows_of_zero_off ΩD (Q A) (hOff A hA)
    change dirichletH0 hG ΩD U (retainedLayerExtendL ΩD (retainedLinearisingAverage ΩD U A)) = _
    rw [hb]
    simp only [retainedNestedConstrainedResponse, dirichletH0, LinearMap.comp_apply, map_zero,
      sub_zero, zero_add]
    rfl
  obtain ⟨hPB, hQB, ν, hν, hEqB⟩ :=
    retained_nested_response_equations hG ΩD U Δₐ (Q A) 0 hUF hLF hQ
  rw [← hB] at hPB hQB hEqB
  have hW : P W = W := by
    change P (A - B) = A - B
    rw [map_sub, hA, hPB]
  have hWQ (c : retainedLayerBonds S ΩD) : Q W c.val = 0 := by
    change Q (A - B) c.val = 0
    rw [map_sub, Pi.sub_apply, hQB c, RelativeAverage.piProj_self hG (hQ A hA c), sub_self]
  let η : retainedLayerBonds S ΩD → Mat := fun c => μ₀ c.val + μa c.val - ν c
  have hη (c : retainedLayerBonds S ΩD) : η c ∈ G.lieC :=
    (GaugeGroup.lieCSubmodule hG).sub_mem
      ((GaugeGroup.lieCSubmodule hG).add_mem (hμ₀ c) (hμa c)) (hν c)
  have hExt : extendLayerData S η = μ₀ + μa - extendLayerData S ν := by
    classical
    funext c
    change extendLayerData S η c = μ₀ c + μa c - extendLayerData S ν c
    by_cases hc : c ∈ retainedLayerBonds S ΩD
    · simp only [extendLayerData,dite_eq_left hc]
      rfl
    · rw [extendLayerData_zero S _ hc,extendLayerData_zero S _ hc,hμ₀Off c hc,hμaOff c hc,add_zero,sub_zero]
  have hEqW : P (T W) = P v + P (Qs (extendLayerData S η)) := by
    change P (Δₐ B) = P 0 + P (Qs (extendLayerData S ν)) at hEqB
    simp only [map_zero, zero_add] at hEqB
    change P (T (A - B)) = _
    rw [map_sub, map_sub, hResidual, hExt]
    change -P J - P N + P (Qs (μ₀ + μa)) - P ((Δₐ - Δ₂) B) =
      P (Δ₂ B - J - N) + P (Qs (μ₀ + μa - extendLayerData S ν))
    simp only [LinearMap.sub_apply, map_sub]
    rw [hEqB]
    abel
  let Z := retainedNestedConstrainedResponse hG ΩD U T 0 v
  obtain ⟨hPZ, hQZ, η', hη', hEqZ⟩ :=
    retained_nested_response_equations hG ΩD U T 0 v hUT hLT hQ
  have hZero : W = Z := retained_nested_constrained_unique hG ΩD U T v W Z hUT hLT hQ
    hW hPZ (fun c => (hWQ c).trans ((hQZ c).trans
      (RelativeAverage.piProj_self hG (GaugeGroup.lieCSubmodule hG).zero_mem)).symm)
    ⟨η, hη, hEqW⟩ ⟨η', hη', hEqZ⟩
  let Bₗ := retainedLieProjection hG B
  let Wₗ := retainedLieProjection hG W
  have lie_val (X : Forms) (hX : P X = X) : (retainedLieProjection hG X).val = X := by
    have hl : X ∈ lieForms hG := by
      intro i x
      exact hX ▸ QLieC.piF1_mem hG (S.ef ⁻¹' ΩD) X i x
    exact congrArg Subtype.val (retainedLieProjection_self hG ⟨X, hl⟩)
  have hSum : Wₗ + Bₗ = retainedLieProjection hG A := by
    apply Subtype.ext
    change Wₗ.val + Bₗ.val = (retainedLieProjection hG A).val
    rw [lie_val W hW, lie_val B hPB, lie_val A hA]
    exact sub_add_cancel A B
  refine ⟨hPB, hW, ?_⟩
  change retainedDivergenceFixedMapZero hG ΩD U J D Bₗ Wₗ = W
  unfold retainedDivergenceFixedMapZero
  dsimp only
  change -retainedSecondProjectedGreen hG ΩD U J J +
    retainedSecondProjectedGreen hG ΩD U J (Δ₂ Bₗ.val) -
      retainedSecondProjectedGreen hG ΩD U J (N₀ (Wₗ + Bₗ)) = W
  rw [hSum, lie_val B hPB, hZero]
  let K := retainedSecondProjectedGreen hG ΩD U J
  have hZ : Z = K v := by
    simp only [Z, K, retainedNestedConstrainedResponse, retainedSecondProjectedGreen, T,
      dirichletGc, sub_eq_add_neg, zero_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
      LinearMap.comp_apply]
  change -K J + K (Δ₂ B) - K N = Z
  rw [hZ]
  simp only [v, map_sub]
  abel

/-- The actual retained second fixed map at H₀b on the whole torus. -/
theorem retained_critical_fixed_map_of_variation (hG : G.LieInput) (U : Cfg)
    (D : Forms → Rows) (A : Forms) (hA : P[hG] A = A)
    (hGauge : retainedFunctionalGauge hG Ω U A = 0)
    (hQreal : ∀ B : Forms, (∀ i x, B i x ∈ G.lie) → ∀ c, Q[U] B c ∈ G.lie)
    (hQ : ∀ B : Forms, P[hG] B = B → ∀ c : retainedLayerBonds S Ω, Q[U] B c.val ∈ G.lieC) :
    let J := current (aC S) hG U
    let B := retainedCriticalLiftZero hG U (retainedLinearisingAverage Ω U A)
    let W := A - B
    let F := cinv P[hG] Δₐ[hG, U]
    let T := dirichletGcOperator hG Ω U J
    let N₀ := retainedPotentialGradient hG (fun X : Lie[hG] => retainedPotential hG Ω U J D X.val)
    IsUnit (ckern P[hG] Δₐ[hG, U]) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U F (ΩD := Ω))) →
    IsUnit (ckern P[hG] T) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG)
      (retainedLayerGreenKernel hG U (cinv P[hG] T) (ΩD := Ω))) →
    (∀ δ : Forms, (∀ i x, δ i x ∈ G.lie) → Q[U] δ = 0 →
      ⟪δ, J + (hessLin (aC S) hG (aC_ne S) U - dirichletDelta2 hG Ω U J) A +
        N₀ (retainedLieProjection hG A)⟫ = 0) →
    P[hG] B = B ∧ P[hG] W = W ∧
    retainedDivergenceFixedMapZero hG Ω U J D (retainedLieProjection hG B)
      (retainedLieProjection hG W) = W :=
  retained_critical_fixed_map_of_variation_on_domain hG Ω U
    (fun _ _ c hc => (hc (retainedCriticalTorusRow c).property).elim) D A hA hGauge hQreal hQ

end

end CoreLean.WalkLocal
