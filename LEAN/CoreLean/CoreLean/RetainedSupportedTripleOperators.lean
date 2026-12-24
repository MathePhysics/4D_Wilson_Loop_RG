module

public import CoreLean.RetainedBackgroundTripleOperators
public import CoreLean.RetainedTripleSet
public import CoreLean.RetainedLandauGaugeInitialScale

@[expose] public section

/-! The actual Dirichlet operators in the selected-row triple. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  RetainedGauge WalkLocal PairConcrete BlockFormDirichlet ConcretePairing
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows" => (LBond S → Mat)
local notation "Dir[" Ω "]" => (retainedLayerBonds S Ω → Mat)
local notation "Sel[" Ω "]" => (retainedTripleSetRows Ω → Mat)

/-- Every retained Dirichlet row is read by the first-endpoint triple. -/
def retainedSupportedSelectedIndex (Ω : Set Torus) (c : retainedLayerBonds S Ω) :
    retainedTripleSetRows Ω := ⟨c.val,c.property.1⟩

/-- The Dirichlet lift ignores any additional row with only its first
endpoint in the supported space. -/
def retainedSupportedSelectedRestrict (Ω : Set Torus) : Sel[Ω] →ₗ[ℂ] Dir[Ω] :=
  LinearMap.pi fun c => LinearMap.proj (retainedSupportedSelectedIndex Ω c)

/-- Read the selected layer data directly from the physical input. -/
def retainedSupportedSelectedRead (Ω : Set Torus) : Rows →L[ℂ] Sel[Ω] :=
  ContinuousLinearMap.pi fun c => ContinuousLinearMap.proj c.val

theorem retainedSupportedSelectedRestrict_read (Ω : Set Torus) (ν : Rows) :
    retainedSupportedSelectedRestrict Ω (retainedSupportedSelectedRead Ω ν) = retainedLayerRestrictL Ω ν := rfl

/-- Zero extension of the retained Dirichlet rows to the selected layer. -/
def retainedSupportedSelectedExtend (Ω : Set Torus) : Dir[Ω] →ₗ[ℂ] Sel[Ω] :=
  (retainedSupportedSelectedRead Ω).toLinearMap.comp (retainedLayerExtendL Ω)

theorem retainedSupportedSelectedRestrict_extend (Ω : Set Torus) (ν : Dir[Ω]) :
    retainedSupportedSelectedRestrict Ω (retainedSupportedSelectedExtend Ω ν) = ν := by
  funext c
  change retainedLayerExtendL Ω ν c.val = ν c
  rw [retainedLayerExtendL_eq]
  exact dite_eq_left c.property

theorem retainedSupportedSelectedExtend_mem (hG : G.LieInput) (Ω : Set Torus) (ν : Dir[Ω])
    (hν : ∀ c, ν c ∈ G.lieC) :
    ∀ c, retainedSupportedSelectedExtend Ω ν c ∈ G.lieC := by
  intro c
  change retainedLayerExtendL Ω ν c.val ∈ G.lieC
  rw [retainedLayerExtendL_eq,extendLayerData]
  split_ifs with hc
  · exact hν ⟨c.val,hc⟩
  · exact (G.lieCSubmodule hG).zero_mem

/-- Restricting to the Dirichlet rows preserves the selected norm bound. -/
theorem retainedSupportedSelectedRestrict_norm (Ω : Set Torus)
    (w : Bp S → ℝ) (hw : ∀ y, 0 ≤ w y) (ν : Sel[Ω]) :
    retainedLinearisingLayerNorm Ω w (retainedSupportedSelectedRestrict Ω ν) ≤
      retainedTripleSetLayerNorm Ω w ν := by
  have h := retainedTripleSetLayerNorm_nonneg Ω w hw ν
  apply (retainedLinearisingLayerNorm_le Ω w _ h).2
  intro c
  exact (retainedTripleSetLayerNorm_le Ω w ν h).1 le_rfl (retainedSupportedSelectedIndex Ω c)

theorem retainedSupportedSelectedExtend_norm (Ω : Set Torus)
    (w : Bp S → ℝ) (hw : ∀ y, 0 ≤ w y) (ν : Dir[Ω]) :
    retainedTripleSetLayerNorm Ω w (retainedSupportedSelectedExtend Ω ν) ≤
      retainedLinearisingLayerNorm Ω w ν := by
  have h := retainedLinearisingLayerNorm_nonneg Ω w hw ν
  apply (retainedTripleSetLayerNorm_le Ω w _ h).2
  intro c
  change retainedAverageLayerWeight S w (-1) c.val * ‖retainedLayerExtendL Ω ν c.val‖ ≤ _
  rw [retainedLayerExtendL_eq,extendLayerData]
  split_ifs with hc
  · exact (retainedLinearisingLayerNorm_le Ω w ν h).1 le_rfl ⟨c.val,hc⟩
  · simpa only [norm_zero,mul_zero] using h

/-- Every omitted selected remainder row is an initial-scale row and
its relative nonlinear correction vanishes identically. -/
theorem retained_supported_selected_remainder (Ω : Set Torus) (hΩ : S.IsWide Ω)
    (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : Cfg) (A : Forms) :
    retainedTripleSetRemainder Ω U A =
      retainedSupportedSelectedExtend Ω (retainedConstraintRemainder Ω U A) := by
  funext c
  change (c.val.ac : ℂ)⁻¹ • RemainderLink.Cseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U c.val A =
    retainedLayerExtendL Ω (retainedConstraintRemainder Ω U A) c.val
  rw [retainedLayerExtendL_eq,extendLayerData]
  split_ifs with hc
  · rfl
  · have hZero : c.val.scale = 0 := Nat.eq_zero_of_not_pos
      (fun hp => hc (retained_of_scale_pos S Ω hRM (retained_nested_wide_margin Ω hΩ) c.val hp))
    have hj : c.val.val.1 = 0 := hZero
    have hQ := Qseq_scale_zero S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U A c.val hj
    have hRem : remMap S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U c.val A =
        aC S • A c.val.val.2.2 (crd S 0 c.val.val.2.1) := by
      obtain ⟨⟨⟨j,x,i⟩,hc⟩,hc'⟩ := c
      simp only at hj
      subst j
      rfl
    have hL : RemainderLink.Lseq S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U c.val A =
        aC S • A c.val.val.2.2 (crd S 0 c.val.val.2.1) := by
      rw [RemainderLink.Lseq_apply,RemainderLink.ac_eq,hj,pow_zero,one_mul,hQ]
    rw [RemainderLink.Cseq,hRem,hL,sub_self,smul_zero]

/-- The full principal-data norm controls the actual selected rows. -/
theorem retainedSupportedSelectedRead_norm (Ω : Set Torus)
    (w : Bp S → ℝ) (ν : Rows) {P : ℝ} (hP : 0 ≤ P)
    (h : retainedLinearisingLayerNorm Set.univ w (retainedLayerRestrictL Set.univ ν) ≤ P) :
    retainedTripleSetLayerNorm Ω w (retainedSupportedSelectedRead Ω ν) ≤ P := by
  apply (retainedTripleSetLayerNorm_le Ω w _ hP).2
  intro c
  exact (retainedLinearisingLayerNorm_le Set.univ w _ hP).1 h
    ⟨c.val,Set.mem_univ _,Set.mem_univ _⟩

/-- The physical Dirichlet triple on the rows used by Proposition 26. -/
def retainedSupportedTripleOperators (hG : G.LieInput) (Ω : Set Torus) (U : Cfg) (J : Forms) :
    RetainedTripleSetOperators hG Ω where
  H := (retainedBackgroundTripleOperators hG Ω U J).H.comp (retainedSupportedSelectedRestrict Ω)
  H₀ := (retainedBackgroundTripleOperators hG Ω U J).H₀.comp (retainedSupportedSelectedRestrict Ω)
  green := (retainedBackgroundTripleOperators hG Ω U J).green

theorem retained_supported_triple_lift (hG : G.LieInput) (Ω : Set Torus) (U : Cfg) (J : Forms) :
    retainedTripleSetLift hG Ω (retainedSupportedTripleOperators hG Ω U J) =
      (retainedLinearisingHpi hG Ω U J).comp (retainedSupportedSelectedRestrict Ω) := by
  ext ν : 1
  have h := congrArg (fun L : Dir[Ω] →ₗ[ℂ] Forms => L (retainedSupportedSelectedRestrict Ω ν))
    (retained_background_triple_lift hG Ω U J)
  exact h

theorem retained_supported_triple_H₀ (hG : G.LieInput) (Ω : Set Torus) (U : Cfg) (J : Forms) (ν : Sel[Ω]) :
    ((retainedSupportedTripleOperators hG Ω U J).H₀ ν).val =
      dirichletH0 hG Ω U (retainedLayerExtendL Ω (retainedSupportedSelectedRestrict Ω ν)) :=
  retained_background_triple_H₀ hG Ω U J (retainedSupportedSelectedRestrict Ω ν)

theorem retained_supported_triple_green (hG : G.LieInput) (Ω : Set Torus) (U : Cfg) (J A : Forms) :
    ((retainedSupportedTripleOperators hG Ω U J).green (retainedTripleCompress hG Ω A)).val =
      retainedSecondProjectedGreen hG Ω U J A :=
  retained_background_triple_green hG Ω U J A

/-- The point-26 quadratic operator agrees with the actual Dirichlet one.
The retained inverse already reads only the both-endpoint Dirichlet rows. -/
theorem retained_supported_triple_quadratic (hG : G.LieInput) (Ω : Set Torus) (U : Cfg) (J : Forms) :
    retainedTripleSetQuadraticOperator hG Ω U J (retainedSupportedTripleOperators hG Ω U J) =
      dirichletDelta2 hG Ω U J := by
  let H := retainedTripleSetLift hG Ω (retainedSupportedTripleOperators hG Ω U J)
  let R : Rows →ₗ[ℂ] Sel[Ω] := LinearMap.pi fun c => LinearMap.proj c.val
  let Q := C2 S (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) U
  have hForm : (2 : ℂ) • Q.compr₂ ((pairForm1 (aC S)).flip J ∘ₗ H ∘ₗ R) =
      Q.compr₂ ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG Ω U J)) := by
    apply LinearMap.ext₂
    intro A B
    let ν := Q A B
    change 2*pairForm1 (aC S) (H (R ν)) J = 2*pairLB S N (dirichletHpiTransposeCurrent hG Ω U J) ν
    have he : H (R ν) = dirichletHpi hG Ω U J ν := by
      rw [show H = (retainedLinearisingHpi hG Ω U J).comp (retainedSupportedSelectedRestrict Ω) from
        retained_supported_triple_lift hG Ω U J]
      have hRead : retainedLayerRestrictL Ω (retainedLayerExtendL Ω (retainedLayerRestrictL Ω ν)) =
          retainedLayerRestrictL Ω ν := by
        funext c
        change retainedLayerExtendL Ω (retainedLayerRestrictL Ω ν) c.val = ν c.val
        rw [retainedLayerExtendL_eq]
        exact dite_eq_left c.property
      change dirichletHpi hG Ω U J (retainedLayerExtendL Ω (retainedLayerRestrictL Ω ν)) = _
      simp only [dirichletHpi,retainedLayerInverseL,LinearMap.comp_apply,hRead]
    rw [he,dirichletHpiTransposeCurrent]
    congr 1
    rw [pairForm1_symm]
    exact (transpose_spec _ _ _ _ _ _).symm
  change symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S))
    ((2 : ℂ) • Q.compr₂ ((pairForm1 (aC S)).flip J ∘ₗ H ∘ₗ R)) =
    symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S))
    (Q.compr₂ ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG Ω U J)))
  rw [hForm]

/-- Uniqueness in the wider chart identifies the selected correction
with the physical Dirichlet correction. The additional rows are zero. -/
theorem retained_supported_linearising_agreement (hG : G.LieInput) (Ω : Set Torus)
    (hΩ : S.IsWide Ω) (hRM : 2*S.L ≤ S.R*S.L^S.mM) (U : Cfg) (J : Forms)
    (D : Forms → Dir[Ω]) (D₂ : Forms → Sel[Ω]) (A : Forms) {r₁ r₂ : ℝ}
    (hLie₁ : ∀ c, D A c ∈ G.lieC) (hLie₂ : ∀ c, D₂ A c ∈ G.lieC)
    (hSize₁ : retainedLinearisingLayerNorm Ω (fun _ => 1) (D A) ≤ r₁)
    (hSize₂ : retainedTripleSetLayerNorm Ω (fun _ => 1) (D₂ A) ≤ r₂)
    (hEq₁ : D A = retainedConstraintRemainder Ω U (A-retainedLinearisingHpi hG Ω U J (D A)))
    (hEq₂ : D₂ A = retainedTripleSetRemainder Ω U
      (A-retainedTripleSetLift hG Ω (retainedSupportedTripleOperators hG Ω U J) (D₂ A)))
    (hUni₁ : ∀ ν : Dir[Ω], (∀ c, ν c ∈ G.lieC) →
      retainedLinearisingLayerNorm Ω (fun _ => 1) ν ≤ r₁ →
      ν = retainedConstraintRemainder Ω U (A-retainedLinearisingHpi hG Ω U J ν) → ν = D A)
    (hUni₂ : ∀ ν : Sel[Ω], (∀ c, ν c ∈ G.lieC) →
      retainedTripleSetLayerNorm Ω (fun _ => 1) ν ≤ r₂ →
      ν = retainedTripleSetRemainder Ω U
        (A-retainedTripleSetLift hG Ω (retainedSupportedTripleOperators hG Ω U J) ν) → ν = D₂ A) :
    D₂ A = retainedSupportedSelectedExtend Ω (D A) := by
  let R := retainedSupportedSelectedRestrict (N := N) Ω
  let E := retainedSupportedSelectedExtend (N := N) Ω
  let H := retainedLinearisingHpi hG Ω U J
  have he : D₂ A = E (retainedConstraintRemainder Ω U (A-H (R (D₂ A)))) := by
    refine hEq₂.trans ?_
    rw [retained_supported_triple_lift,LinearMap.comp_apply,retained_supported_selected_remainder Ω hΩ hRM U]
  have hER (ν : Dir[Ω]) : R (E ν) = ν := retainedSupportedSelectedRestrict_extend Ω ν
  rcases le_total r₂ r₁ with h | h
  · have hr : R (D₂ A) = retainedConstraintRemainder Ω U (A-H (R (D₂ A))) :=
      (congrArg R he).trans (hER _)
    have hSize := (retainedSupportedSelectedRestrict_norm Ω (fun _ => 1) (fun _ => zero_le_one) (D₂ A)).trans
      (hSize₂.trans h)
    have hsol := hUni₁ (R (D₂ A)) (fun c => hLie₂ (retainedSupportedSelectedIndex Ω c)) hSize hr
    exact he.trans (congrArg E (hr.symm.trans hsol))
  · have hSize := (retainedSupportedSelectedExtend_norm Ω (fun _ => 1) (fun _ => zero_le_one) (D A)).trans
      (hSize₁.trans h)
    have hSol : E (D A) = retainedTripleSetRemainder Ω U
        (A-retainedTripleSetLift hG Ω (retainedSupportedTripleOperators hG Ω U J) (E (D A))) := by
      rw [retained_supported_triple_lift,LinearMap.comp_apply]
      change E (D A) = retainedTripleSetRemainder Ω U (A-H (R (E (D A))))
      rw [hER,retained_supported_selected_remainder Ω hΩ hRM U,← hEq₁]
    exact (hUni₂ (E (D A)) (retainedSupportedSelectedExtend_mem hG Ω (D A) hLie₁) hSize hSol).symm

end

end CoreLean.RetainedVariational

