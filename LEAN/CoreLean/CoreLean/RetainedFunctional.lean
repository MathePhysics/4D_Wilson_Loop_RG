module

public import CoreLean.RetainedFunctionalStatement
public import CoreLean.RetainedFluctuationPropagatorReal

@[expose] public section

/-! The action identity and its restrictions to the retained Landau slice. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing PairConcrete
  SmallFieldBlocks SFBounds BlockFormDirichlet CompressedInverse SequenceSymmetry
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "Rows[" ΩD "]" => (Layer[ΩD] → Mat)
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))
local notation "B[" A "," F "]" => pairForm1 (aC S) A F

/-- The actual supported lift depends only on the retained layer data. -/
private theorem retainedFunctional_Hpi_restrict (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (ν : LBond S → Mat) :
    retainedLinearisingHpi hG ΩD V J (fun c : Layer[ΩD] => ν c.val) = dirichletHpi hG ΩD V J ν := by
  let d := retainedFunctionalData ΩD V J
  let F := dirichletGpi S hG d
  have hRet : retainedLayerInverseL hG ΩD V F (retainedLayerExtendL ΩD (fun c : Layer[ΩD] => ν c.val)) =
      retainedLayerInverseL hG ΩD V F ν := by
    funext z
    rw [retainedLayerExtendL_eq ΩD, retainedLayerInverseL_apply, retainedLayerInverseL_apply]
    have hData : (fun p : Layer[ΩD] => extendLayerData S (fun c : Layer[ΩD] => ν c.val) p.val) =
        fun p : Layer[ΩD] => ν p.val := by
      funext p
      simp only [extendLayerData, dite_eq_left p.property]
    rw [hData]
  change F (QseqStar S (fun _ => True) LogU V (retainedLayerInverseL hG ΩD V F
    (retainedLayerExtendL ΩD (fun c : Layer[ΩD] => ν c.val)))) =
      F (QseqStar S (fun _ => True) LogU V (retainedLayerInverseL hG ΩD V F ν))
  rw [hRet]

/-- On the diagonal the quadratic correction is exactly twice the current
paired with the lift of the actual retained quadratic average. -/
theorem retainedFunctional_Delta2_diagonal (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J A : Forms) :
    B[A,dirichletDelta2 hG ΩD V J A] =
      2 * B[retainedLinearisingHpi hG ΩD V J (retainedConstraintQuadratic ΩD V A A),J] := by
  let C := C2 S (fun _ => True) LogU V A A
  let μ := dirichletHpiTransposeCurrent hG ΩD V J
  have hPair : B[A,dirichletDelta2 hG ΩD V J A] = 2 * pairLB S N μ C := by
    rw [pairForm1_symm, dirichletDelta2, symOp_spec]
    simp only [LinearMap.compr₂_apply, LinearMap.smul_apply, smul_eq_mul, C, μ]
    ring
  have hTrans : pairLB S N μ C = B[dirichletHpi hG ΩD V J C,J] := by
    rw [pairForm1_symm]
    exact transpose_spec (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N) (dirichletHpi hG ΩD V J) J C
  have hRet : retainedLinearisingHpi hG ΩD V J (retainedConstraintQuadratic ΩD V A A) =
      dirichletHpi hG ΩD V J C := retainedFunctional_Hpi_restrict hG ΩD V J C
  rw [hPair,hTrans,hRet]

/-- The concrete gauge correction is the symmetrisation of the two
currents tested against the physical gauge functions. -/
private theorem retainedFunctional_DeltaPi_pair (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (J A F : Forms) :
    let d := retainedFunctionalData ΩD V J
    let Λ := dirichletGaugeFunction S hG d
    let X := fun W Z : Forms => defect1 V (Λ W) Z + defect3 (aC S) V (Λ W) (Λ Z)
    B[A,dirichletDeltaPi S hG d F] = (2 : ℂ)⁻¹ * (B[X A F,J] + B[X F A,J]) := by
  intro d Λ X
  let W : Forms →ₗ[ℂ] Forms →ₗ[ℂ] Forms :=
    (defect1 V).compl₁₂ Λ LinearMap.id + (defect3 (aC S) V).compl₁₂ Λ Λ
  let β : LinearMap.BilinForm ℂ Forms := W.compr₂ ((pairForm1 (aC S)).flip J)
  have hOp : dirichletDeltaPi S hG d = symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) β := rfl
  have hβ (Y Z : Forms) : β Y Z = B[X Y Z,J] := rfl
  calc
    B[A,dirichletDeltaPi S hG d F] = B[dirichletDeltaPi S hG d F,A] := pairForm1_symm (aC S) A _
    _ = B[symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S)) β F,A] := by rw [hOp]
    _ = (2 : ℂ)⁻¹ * (β F A + β A F) :=
      symOp_spec (BE := pairForm1 (aC S)) (hE := pairForm1_nondegenerate (a0_pos S)) (β := β) F A
    _ = _ := by rw [hβ F A,hβ A F,add_comm]

private theorem retainedFunctional_gaugeFunction_eq (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J A : Forms) :
    dirichletGaugeFunction S hG (retainedFunctionalData ΩD V J) A =
      Gp S hG (fun _ => True) LogU V 1 (S.ef ⁻¹' ΩD) (retainedFunctionalGauge hG ΩD V A) := rfl

private theorem retainedFunctional_Pcal_fixed (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J A : Forms)
    (hA : retainedFunctionalGauge hG ΩD V A = 0) : dirichletPcal hG (retainedFunctionalData ΩD V J) A = A := by
  change A - D0L (aC S) V (dirichletGaugeFunction S hG (retainedFunctionalData ΩD V J) A) = A
  rw [retainedFunctional_gaugeFunction_eq, hA, map_zero, map_zero, sub_zero]

/-- On the physical Landau slice the gauge defect is zero and the
projected quadratic correction has the same pairing as the original. -/
theorem retainedFunctional_landau_pairings (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (hInv : RetainedPropagatorInvertible hG ΩD V) (A₁ A₂ : Forms)
    (h₁ : retainedFunctionalGauge hG ΩD V A₁ = 0) (h₂ : retainedFunctionalGauge hG ΩD V A₂ = 0) :
    B[A₁,dirichletDeltaPi S hG (retainedFunctionalData ΩD V J) A₂] = 0 ∧
    B[A₁,dirichletDelta2pi hG ΩD V J A₂] = B[A₁,dirichletDelta2 hG ΩD V J A₂] := by
  let d := retainedFunctionalData ΩD V J
  let Λ := dirichletGaugeFunction S hG d
  have hΛ₁ : Λ A₁ = 0 := by rw [show Λ A₁ = _ from retainedFunctional_gaugeFunction_eq hG ΩD V J A₁, h₁, map_zero]
  have hΛ₂ : Λ A₂ = 0 := by rw [show Λ A₂ = _ from retainedFunctional_gaugeFunction_eq hG ΩD V J A₂, h₂, map_zero]
  constructor
  · have h := retainedFunctional_DeltaPi_pair hG ΩD V J A₁ A₂
    change B[A₁,dirichletDeltaPi S hG d A₂] = (2 : ℂ)⁻¹ *
      (B[defect1 V (Λ A₁) A₂ + defect3 (aC S) V (Λ A₁) (Λ A₂),J] +
       B[defect1 V (Λ A₂) A₁ + defect3 (aC S) V (Λ A₂) (Λ A₁),J]) at h
    rw [h,hΛ₁,hΛ₂]
    simp only [map_zero, LinearMap.zero_apply, add_zero, mul_zero]
  · change B[A₁,dirichletPcalT hG d (dirichletDelta2 hG ΩD V J (dirichletPcal hG d A₂))] = _
    rw [pairForm1_symm (aC S) A₁,dirichletPcalT_transpose hG d hInv.1 hInv.2.1,
      retainedFunctional_Pcal_fixed hG ΩD V J A₁ h₁,retainedFunctional_Pcal_fixed hG ΩD V J A₂ h₂,
      pairForm1_symm]

theorem retainedFunctional_Hpi_gauge (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (hCurrent : RetainedLandauCurrentClauses hG ΩD V J) (hJ : J = current (aC S) hG V)
    (ν : Rows[ΩD]) : retainedFunctionalGauge hG ΩD V (retainedLinearisingHpi hG ΩD V J ν) = 0 := by
  let d := retainedFunctionalData ΩD V J
  let F := dirichletGpi S hG d
  let H := dirichletHpi hG ΩD V J
  let R := RsD S hG d.inN d.log V 1 d.ΩD
  let μ := retainedLayerExtendL ΩD ν
  have hI : RetainedLandauGaugeIdentities hG ΩD V F H := (hCurrent hJ).2.2.1
  have hcomp : R (retainedLandauDs hG ΩD V (H μ)) = 0 :=
    congrArg (fun K : (LBond S → Mat) →ₗ[ℂ] Scalars => K μ) hI.2.2.2
  have hH : piF1 hG d.ΩD (H μ) = H μ := by
    change piF1 hG d.ΩD (F (QseqStar S d.inN d.log V (retainedLayerInverseL hG ΩD V F μ))) = _
    exact P_cinv (piF1_idem hG d.ΩD) _
  change R (piF0 hG d.ΩD ((Ds1L (aC S) V) (piF1 hG d.ΩD (H μ)))) = 0 at hcomp
  rw [hH,retainedFluctuation_RsD_piF0 hG ΩD V] at hcomp
  exact hcomp

/-- The action in the physical linearising variable, including its
restriction to the actual Landau constraint at the current. -/
private theorem retained_functional_of_background (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (a₃ : ℝ) (D : Forms → Rows[ΩD])
    (hInv : RetainedPropagatorInvertible hG ΩD V)
    (hCurrent : RetainedLandauCurrentClauses hG ΩD V J) :
    RetainedFunctionalAtBackground hG ΩD V J a₃ D := by
  let H := retainedLinearisingHpi hG ΩD V J
  let K := retainedFunctionalGauge hG ΩD V
  let d := retainedFunctionalData ΩD V J
  let Gp₀ := Gp S hG d.inN d.log V 1 d.ΩD
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let Δ'π := dirichletDeltaPi S hG d
  let Δπ := Δ - Δ'π
  let Δ₂ := dirichletDelta2 hG ΩD V J
  let C₂ := fun A : Forms => retainedConstraintQuadratic ΩD V A A
  let D₃ := fun A : Forms => D A - C₂ A
  have hH (ν : Rows[ΩD]) : H ν ∈ CoreLean.lieForms hG := retainedLinearisingHpi_mem hG ΩD V J ν
  have hSplit (A : Forms) : D A = C₂ A + D₃ A := by
    change D A = C₂ A + (D A - C₂ A)
    rw [← add_sub_assoc,add_sub_cancel_left]
  have hC₂ (A : Forms) : pair1 (aC S) A (Δ₂ A) = 2 * pair1 (aC S) (H (C₂ A)) J := by
    simpa only [pairForm1_apply] using retainedFunctional_Delta2_diagonal hG ΩD V J A
  have hΔπ (A : Forms) : Δπ A = hessOp (aC S) hG V A - Δ'π A := rfl
  constructor
  · intro A' hA' hSize
    have hFunc := functional (aC S) hG (aC_ne S) V J H hH D C₂ D₃ hSplit Δ₂ hC₂ hA'
    have hDiff := potential_difference (aC S) hG V J H D D₃ Δπ Δ'π hΔπ A'
    refine ⟨?_, ?_, ?_⟩
    · simpa only [H,D₃,C₂,Δ₂,retainedPotential,pairForm1_apply,LinearMap.sub_apply,hessLin,
        LinearMap.coe_mk,AddHom.coe_mk] using hFunc
    · simpa only [H,D₃,C₂,Δπ,Δ,Δ'π,d,retainedPotential,retainedPotentialPi,pairForm1_apply,hessLin] using hDiff
    · intro hJ hKA'
      have hKH := retainedFunctional_Hpi_gauge hG ΩD V J hCurrent hJ
      have hDiag (A : Forms) (_ : A ∈ CoreLean.lieForms hG) :
          pair1 (aC S) A (Δ'π A) = pair1 (aC S) (gaugeDefect (aC S) V (Gp₀ (K A)) A) J := by
        have h := retainedFunctional_DeltaPi_pair hG ΩD V J A A
        change B[A,Δ'π A] = (2 : ℂ)⁻¹ *
          (B[defect1 V (Gp₀ (K A)) A + defect3 (aC S) V (Gp₀ (K A)) (Gp₀ (K A)),J] +
           B[defect1 V (Gp₀ (K A)) A + defect3 (aC S) V (Gp₀ (K A)) (Gp₀ (K A)),J]) at h
        have hDef : defect1 V (Gp₀ (K A)) A + defect3 (aC S) V (Gp₀ (K A)) (Gp₀ (K A)) =
            gaugeDefect (aC S) V (Gp₀ (K A)) A := by
          funext i x
          simp only [gaugeDefect,defect1,defect3,LinearMap.mk₂_apply,Pi.add_apply,sub_eq_add_neg]
        rw [hDef,pairForm1_apply,pairForm1_apply] at h
        rw [h]
        ring
      have hSym (A : Forms) (_ : A ∈ CoreLean.lieForms hG) (F : Forms) (_ : F ∈ CoreLean.lieForms hG) :
          pair1 (aC S) A (Δ'π F) = pair1 (aC S) F (Δ'π A) := by
        rw [← pairForm1_apply, ← pairForm1_apply, pairForm1_symm (aC S) F]
        exact (deltaPiFor_symm S d (dirichletGaugeFunction S hG d) A F).symm
      have hPt (A F : Forms) : pair1 (aC S) A (dirichletPcalT hG d F) =
          pair1 (aC S) (A - D0 (aC S) V (Gp₀ (K A))) F := by
        rw [← pairForm1_apply, ← pairForm1_apply, pairForm1_symm (aC S) A,
          dirichletPcalT_transpose hG d hInv.1 hInv.2.1, pairForm1_symm]
        rfl
      have hLandau := functional_landau (aC S) hG V J H hH K hKH Gp₀ Δ'π hDiag hSym Δ₂
        (dirichletPcalT hG d) hPt D hA' hKA'
      have hProj : dirichletDelta2pi hG ΩD V J A' =
          dirichletPcalT hG d (Δ₂ (A' - D0 (aC S) V (Gp₀ (K A')))) := rfl
      exact ⟨hLandau.1, by simpa only [H,Δ'π,d,pairForm1_apply] using hLandau.2.1,
        by rw [hProj,pairForm1_apply,pairForm1_apply]; exact hLandau.2.2⟩
  · intro A₁ A₂ h₁ h₂
    exact retainedFunctional_landau_pairings hG ΩD V J hInv A₁ A₂ h₁ h₂

/-- The action in the physical linearising variable, including its
restriction to the actual Landau constraint at the current. -/
theorem retained_functional (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    (a₃ δ₂ C₅ : ℝ) (D : Forms → Rows[ΩD])
    (_hLinear : RetainedLinearisingAt hG ΩD U X J a₃ δ₂ C₅ D)
    (hInv : RetainedPropagatorInvertible hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)))
    (hCurrent : RetainedLandauCurrentClauses hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)) J) :
    RetainedFunctionalAt hG ΩD U X J a₃ D :=
  retained_functional_of_background hG ΩD _ J a₃ D hInv hCurrent

end

end CoreLean.WalkLocal
