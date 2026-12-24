module

public import CoreLean.RetainedBackgroundTripleMatch
public import CoreLean.RetainedTripleHessianSources
public import CoreLean.RetainedNestedDirichlet

@[expose] public section

/-! The canonical operator triple of the background current. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  RetainedGauge WalkLocal PairConcrete SFBounds LatticeKappa LatticePaths
  BlockFormDirichlet CompressedInverse SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Ω" => (Set.univ : Set Torus)

/-- The actual Hπ, H₀ and projected second Green on the supported space. -/
def retainedBackgroundTripleOperators (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (J : Forms) :
    RetainedTripleOperators hG ΩD where
  H := retainedTripleCompress hG ΩD ∘ₗ retainedLinearisingHpi hG ΩD U J
  H₀ := retainedTripleCompress hG ΩD ∘ₗ dirichletH0 hG ΩD U ∘ₗ retainedLayerExtendL ΩD
  green := retainedTripleCompress hG ΩD ∘ₗ retainedSecondProjectedGreen hG ΩD U J ∘ₗ
    (retainedTripleFineSpace hG ΩD).subtype

theorem retained_background_triple_H (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (J : Forms)
    (ν : Rows[ΩD]) :
    ((retainedBackgroundTripleOperators hG ΩD U J).H ν).val = retainedLinearisingHpi hG ΩD U J ν :=
  P_cinv (piF1_idem hG (S.ef ⁻¹' ΩD)) _

/-- The physical minimiser already compresses its data to the Lie
algebra, so the triple's ambient lift is the same map. -/
theorem retained_background_triple_lift (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (J : Forms) :
    retainedTripleLift hG ΩD (retainedBackgroundTripleOperators hG ΩD U J) =
      retainedLinearisingHpi hG ΩD U J := by
  apply LinearMap.ext
  intro ν
  change ((retainedBackgroundTripleOperators hG ΩD U J).H (piFun hG _ ν)).val = _
  rw [retained_background_triple_H]
  have hRead (u : Rows[ΩD]) : retainedLayerRestrictL ΩD (retainedLayerExtendL ΩD u) = u := by
    funext c
    change retainedLayerExtendL ΩD u c.val = u c
    rw [retainedLayerExtendL_eq]
    exact dite_eq_left c.property
  have hScale : retainedLayerScale hG (piFun hG _ ν) = retainedLayerScale hG ν := by
    apply WithLp.ofLp_injective
    funext c
    apply Subtype.ext
    change Schur.flat (piProj hG ((c.val.ac : ℂ) • piProj hG (ν c))) =
      Schur.flat (piProj hG ((c.val.ac : ℂ) • ν c))
    rw [proj_smul, proj_smul, piProj_idem]
  simp only [retainedLinearisingHpi, dirichletHpi, retainedLayerInverseL, LinearMap.comp_apply, hRead,
    retainedLayerGreenSolve_apply, hScale]

theorem retained_background_triple_H₀ (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (J : Forms)
    (ν : Rows[ΩD]) :
    ((retainedBackgroundTripleOperators hG ΩD U J).H₀ ν).val =
      dirichletH0 hG ΩD U (retainedLayerExtendL ΩD ν) :=
  P_cinv (piF1_idem hG (S.ef ⁻¹' ΩD)) _

theorem retained_background_triple_green (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (J A : Forms) :
    ((retainedBackgroundTripleOperators hG ΩD U J).green (retainedTripleCompress hG ΩD A)).val =
      retainedSecondProjectedGreen hG ΩD U J A := by
  change piF1 hG (S.ef ⁻¹' ΩD) (retainedSecondProjectedGreen hG ΩD U J (piF1 hG (S.ef ⁻¹' ΩD) A)) = _
  rw [retained_nested_projected_green_compress, retained_nested_projected_green_supported]

/-- The compactly supported operator triple inherits the arbitrary-weight
Hölder and source bounds from the actual divergence-form pair. -/
theorem retained_background_triple_operator_bounds (hG : G.LieInput) (U : Cfg) (J : Forms)
    {δ Bg θ Bd κ γb CT β γ CQ ε : ℝ} (hθ : 0 ≤ θ) (hBd : 0 ≤ Bd)
    (hOps : RetainedDivergenceOperatorsAt hG Ω U 0 0 0 J δ Bg θ Bd κ γb CT 0 β γ CQ)
    (hU : LatticeKappa.IsGField G U) (hComplex : G.carrier ≤ G.complexified)
    (hRM : 1 ≤ S.R * S.L ^ S.mM)
    (hε : 0 ≤ ε) (hεh : ε ≤ 1 / 2)
    (hP : ∀ j ≤ S.k, PlaqBound U (S.toDomSeq.Ω j ∩ nearD S (S.ef ⁻¹' Ω))
      (ε * (a0 S / sp S.L S.k j)^2)) :
    let CΔ := (252 * (N : ℝ) * Real.sqrt N * Real.sqrt N * (S.L : ℝ)^3 * ε) *
      Real.exp ((θ / 2) * (4 + 3 * (S.L : ℝ)))
    RetainedTripleOperatorBounds hG Ω U (retainedBackgroundTripleOperators hG Ω U J)
      β (max 1 ((2 + CΔ) * Bd)) (θ / 2) := by
  intro CΔ
  let op := retainedBackgroundTripleOperators hG Ω U J
  let B := max 1 ((2 + CΔ) * Bd)
  have hCΔ : 0 ≤ CΔ := by unfold CΔ; positivity
  have hB : Bd ≤ B := by
    refine (le_mul_of_one_le_left hBd ?_).trans (le_max_right _ _)
    linarith only [hCΔ]
  have hr : 0 ≤ θ / 2 := div_nonneg hθ (by norm_num)
  have hMove := retained_critical_moved_zero U
  have hJ (V : Cfg) : landauDivergenceCurrent V 0 0 J = J := by
    funext i x
    simp [landauDivergenceCurrent, Ds2, Dbw, Dfw, Ad, D0]
  have hLift := hOps.2.2.1
  have hGreen := hOps.2.2.2.1.1
  dsimp only at hLift hGreen
  rw [hMove, hJ] at hLift hGreen
  have hEst (w : Bp S → ℝ) (hw : landauWeightOfRate (θ / 2) w) (ν : Rows[Ω]) :
      retainedTripleResponseNorm U w β (op.H ν).val ≤ Bd * retainedLinearisingLayerNorm Ω w ν ∧
      retainedTripleResponseNorm U w β (op.H₀ ν).val ≤ Bd * retainedLinearisingLayerNorm Ω w ν := by
    let M := retainedLinearisingLayerNorm Ω w ν
    have hM : 0 ≤ M := retainedLinearisingLayerNorm_nonneg Ω w (fun y => (hw.1 y).le) ν
    have hν := (retainedLinearisingLayerNorm_le Ω w ν hM).1 le_rfl
    have h₁ := hLift (dirichletHpi hG Ω U J) (by simp only [List.mem_cons, true_or]) w _ hr le_rfl hw ν M hM hν
    have h₀ := hLift (dirichletH0 hG Ω U) (by simp only [List.mem_cons, or_true, true_or]) w _ hr le_rfl hw ν M hM hν
    change retainedTripleResponseNorm U w β ((retainedBackgroundTripleOperators hG Ω U J).H ν).val ≤ _ ∧
      retainedTripleResponseNorm U w β ((retainedBackgroundTripleOperators hG Ω U J).H₀ ν).val ≤ _
    rw [retained_background_triple_H, retained_background_triple_H₀]
    exact ⟨by simpa only [retainedLinearisingHpi, LinearMap.comp_apply, retainedLayerExtendL_eq,
      retainedTripleResponseNorm, retainedDivergenceOperatorGradientNorm] using h₁,
      by simpa only [retainedLayerExtendL_eq, retainedTripleResponseNorm,
        retainedDivergenceOperatorGradientNorm] using h₀⟩
  refine ⟨?_, ?_, ?_⟩
  · intro w hw ν _
    have hM := retainedLinearisingLayerNorm_nonneg Ω w (fun y => (hw.1 y).le) ν
    have h := mul_le_mul_of_nonneg_right hB hM
    exact ⟨(hEst w hw ν).1.trans h, (hEst w hw ν).2.trans h⟩
  · let F := retainedTripleHessianSources hG Ω U ∘ₗ (retainedTripleFineSpace hG Ω).subtype ∘ₗ op.H
    refine ⟨F, ?_, ?_⟩
    · intro ν _
      have h := retainedTripleHessianSources_spec hG Ω U (fun i x => hComplex (hU i x)) (op.H ν).val
        (retainedTripleFineSpace_mem_lie hG Ω (op.H ν))
      exact ⟨h.1, h.2.symm⟩
    · intro w hw ν _
      have hTr (i : Fin 4) (x : Fine) (Z : Mat) : ‖Ad (U i x) Z‖ ≤ 2 * ‖Z‖ := by
        rw [GaugeGroup.opNorm_Ad (hU i x)]
        linarith only [norm_nonneg Z]
      have h := retainedTripleHessianSources_bound hG Ω U hRM (β := β) hε hεh hr hTr hP w hw (op.H ν).val
      have hM := retainedLinearisingLayerNorm_nonneg Ω w (fun y => (hw.1 y).le) ν
      exact h.trans (((mul_le_mul_of_nonneg_left (hEst w hw ν).1 (by positivity : 0 ≤ 2 + CΔ)).trans_eq
        (mul_assoc (2 + CΔ) Bd _).symm).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hM))
  · intro w hw s hLie
    let A := retainedTripleSource U s
    have h₀ := hGreen (retainedSecondProjectedGreen hG Ω U J) (by simp only [List.mem_cons, true_or])
      w _ hr le_rfl hw s.1 s.2.1 s.2.2
    change retainedTripleResponseNorm U w β
      ((retainedBackgroundTripleOperators hG Ω U J).green (retainedTripleCompress hG Ω A)).val ≤ _
    rw [retained_background_triple_green]
    let y : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
    have hPos : 0 ≤ retainedDivergenceOperatorSourceNorm U w β s.1 s.2.1 s.2.2 :=
      add_nonneg (add_nonneg (solution_holder_local_norm_nonneg U w hw.1 β (-2) _ y)
        (solution_holder_local_norm_nonneg U w hw.1 β (-2) _ y))
        (solution_holder_norm_nonneg w (fun q => (hw.1 q).le) (-3) _)
    exact h₀.trans (mul_le_mul_of_nonneg_right hB hPos)

end

end CoreLean.RetainedVariational
