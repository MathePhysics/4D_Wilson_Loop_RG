module

public import CoreLean.RetainedPotentialFormulaStatement
public import CoreLean.RetainedPotential

@[expose] public section

/-! The gradient identities and Hessian of the actual retained minimiser. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators ConcretePairing
  BlockFormDirichlet PairConcrete CompressedInverse SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))
local notation "B[" A "," C "]" => pairForm1 (aC S) A C

theorem retainedPotentialGradient_of_directions (hG : G.LieInput)
    {f : Lie[hG] → ℂ} {A : Lie[hG]} (ha : AnalyticAt ℂ f A) (Y : Forms)
    (hY : ∀ C : Lie[hG], HasDerivAt (fun z : ℂ => f (A + z • C)) (B[C.val,Y]) 0) :
    retainedPotentialGradient hG f A = piF1 hG (Set.univ : Set Fine) Y := by
  let P := piF1 hG (Set.univ : Set Fine)
  let Λ := (fderiv ℂ f A).comp (retainedLieProjection hG)
  have hPair (C : Lie[hG]) : B[C.val,P Y] = B[C.val,Y] := by
    rw [← CriticalSequence.piF1_symm hG (Set.univ : Set Fine)]
    exact congrArg (fun D => B[D,Y]) (congrArg Subtype.val (retainedLieProjection_self hG C))
  funext i x
  refine gradRep_spec (aC S) hG (aC_ne S) i x Λ (QLieC.piF1_mem hG _ Y) fun δ hδ => ?_
  let C : Lie[hG] := ⟨δ,hδ⟩
  have h₁ := (retainedPotential_gradRep_pair hG Λ C).symm
  have h₂ := (retainedPotentialGradient_direction hG ha C).unique (hY C)
  exact h₁.trans (h₂.trans (hPair C).symm)

private theorem retainedPotential_Hpi_adjoint (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (J W : Forms) (ν : Rows[ΩD]) :
    wpair (fun c : retainedLayerBonds S ΩD => c.val.ac^4) ν (retainedLinearisingHpiTranspose hG ΩD V J W) =
      B[retainedLinearisingHpi hG ΩD V J ν,W] := by
  let H := dirichletHpi hG ΩD V J
  let Ht := transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N) H
  calc
    _ = pairLB S N (extendLayerData S ν) (Ht W) := by
      rw [extendLayerData_pair]
      simp only [retainedLinearisingHpiTranspose, LinearMap.comp_apply, wpair_apply, Complex.ofReal_pow]
      rfl
    _ = pairLB S N (Ht W) (extendLayerData S ν) := pairLB_symm S N _ _
    _ = B[W,H (extendLayerData S ν)] := transpose_spec _ _ _ _ _ _
    _ = _ := by
      rw [pairForm1_symm, ← retainedLayerExtendL_eq ΩD ν]
      rfl

private theorem retainedPotential_transposed_pair_of_lift (ΩD : Set Torus)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[ΩD])
    (hHt : ∀ W ν, wpair (fun c : retainedLayerBonds S ΩD => c.val.ac^4) ν (Ht W) = B[H ν,W])
    (C W : Forms) (L : Forms →ₗ[ℂ] Rows[ΩD]) :
    B[C,retainedConstraintTranspose ΩD L (Ht W)] = B[H (L C),W] := by
  rw [pairForm1_symm]
  calc
    _ = wpair (fun c : retainedLayerBonds S ΩD => c.val.ac^4) (Ht W) (L C) :=
      transpose_spec _ _ _ _ _ _
    _ = wpair (fun c : retainedLayerBonds S ΩD => c.val.ac^4) (L C) (Ht W) := wpair_symm _ _ _
    _ = _ := hHt W (L C)

theorem retainedPotential_ray_derivative {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {D : Forms → F} {A : Forms} (hD : AnalyticAt ℂ D A) (B : Forms) :
    HasDerivAt (fun t : ℂ => D (A + t • B)) (fderiv ℂ D A B) 0 := by
  have hRay : HasDerivAt (fun t : ℂ => A + t • B) B 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const B).const_add A
  exact hD.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hRay (by simp)

/-- The fine gradient expression with an arbitrary lift and its trace transpose. -/
def retainedPotentialGradientExpressionForLift (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (J : Forms) (H : Rows[ΩD] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[ΩD])
    (D : Forms → Rows[ΩD]) (Δ : Module.End ℂ Forms) (A' : Forms) : Forms :=
  let A := A' - H (D A')
  let d := fderiv ℂ D A'
  let d₃ := fderiv ℂ (fun X => D X - retainedConstraintQuadratic ΩD V X X) A'
  N0 (aC S) hG V A - Δ (H (D A')) -
    retainedConstraintTranspose ΩD d.toLinearMap (Ht (N0 (aC S) hG V A + Δ A)) -
    retainedConstraintTranspose ΩD d₃.toLinearMap (Ht J)

/-- The trace gradient formula for a potential formed with any Lie-valued lift. -/
theorem retained_potential_gradient_of_lift (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified) (J : Forms)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[ΩD]) (hH : ∀ ν, H ν ∈ lieForms hG)
    (hHt : ∀ W ν, wpair (fun c : retainedLayerBonds S ΩD => c.val.ac^4) ν (Ht W) = B[H ν,W])
    (D : Forms → Rows[ΩD])
    (Δ : Module.End ℂ Forms) (hSym : ∀ X ∈ lieForms hG, ∀ Y ∈ lieForms hG, pair1 (aC S) X (Δ Y) =
      pair1 (aC S) Y (Δ X)) (A' : Lie[hG]) (hD : AnalyticAt ℂ D A'.val) :
    retainedPotentialGradient hG (fun B : Lie[hG] => Vpot (aC S) hG V J
      H D
      (fun X => D X - retainedConstraintQuadratic ΩD V X X) Δ B.val) A' =
      piF1 hG (Set.univ : Set Fine) (retainedPotentialGradientExpressionForLift hG ΩD V J H Ht D Δ A'.val) := by
  let D₃ (X : Forms) := D X - retainedConstraintQuadratic ΩD V X X
  let Ψ (B : Lie[hG]) := Vpot (aC S) hG V J H D D₃ Δ B.val
  let A := A'.val - H (D A'.val)
  have hD₃ : AnalyticAt ℂ D₃ A'.val := hD.sub (retainedConstraintQuadratic_analytic ΩD V A'.val)
  have hΨ (B : Lie[hG]) : HasDerivAt (fun z : ℂ => Ψ (A' + z • B))
      (B[B.val,N0 (aC S) hG V A - Δ (H (D A'.val))] -
        B[H (fderiv ℂ D A'.val B.val),N0 (aC S) hG V A + Δ A] -
        B[H (fderiv ℂ D₃ A'.val B.val),J]) 0 := by
    exact hasDerivAt_Vpot (aC S) hG (aC_ne S) hV J H
      hH D D₃ Δ hSym A'.property B.property
      (retainedPotential_ray_derivative hD B.val) (retainedPotential_ray_derivative hD₃ B.val)
  have hLiftA : AnalyticAt ℂ (fun B : Lie[hG] => D B.val) A' :=
    hD.comp (f := fun B : Lie[hG] => B.val) ((lieForms hG).subtypeL.analyticAt A')
  have hAnalytic : AnalyticAt ℂ Ψ A' := retainedPotential_Vpot_analytic hG ΩD V J H D Δ hLiftA
  refine retainedPotentialGradient_of_directions hG hAnalytic _ fun B => ?_
  refine (hΨ B).congr_deriv ?_
  simp only [retainedPotentialGradientExpressionForLift,map_sub]
  rw [retainedPotential_transposed_pair_of_lift ΩD H Ht hHt, retainedPotential_transposed_pair_of_lift ΩD H Ht hHt]
  rw [show Δ A = Δ A'.val - Δ (H (D A'.val)) from map_sub Δ _ _]
  rfl

private theorem retainedPotentialGradient_formula (hG : G.LieInput) (ΩD : Set Torus)
    (V : Cfg) (hV : ∀ i x, V i x ∈ G.complexified) (J : Forms) (D : Forms → Rows[ΩD])
    (Δ : Module.End ℂ Forms) (hSym : ∀ X ∈ lieForms hG, ∀ Y ∈ lieForms hG, pair1 (aC S) X (Δ Y) =
      pair1 (aC S) Y (Δ X)) (A' : Lie[hG]) (hD : AnalyticAt ℂ D A'.val) :
    retainedPotentialGradient hG (fun B : Lie[hG] => Vpot (aC S) hG V J
      (retainedLinearisingHpi hG ΩD V J) D
      (fun X => D X - retainedConstraintQuadratic ΩD V X X) Δ B.val) A' =
      piF1 hG (Set.univ : Set Fine) (retainedPotentialGradientExpression hG ΩD V J D Δ A'.val) :=
  retained_potential_gradient_of_lift hG ΩD V hV J (retainedLinearisingHpi hG ΩD V J)
    (retainedLinearisingHpiTranspose hG ΩD V J) (retainedLinearisingHpi_mem hG ΩD V J)
    (retainedPotential_Hpi_adjoint hG ΩD V J) D Δ hSym A' hD

/-- Both physical potential gradients, with their weighted transposes. -/
theorem retained_potential_gradients (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (hV : ∀ i x, V i x ∈ G.complexified) (J : Forms) (D : Forms → Rows[ΩD])
    (A' : Lie[hG]) (hD : AnalyticAt ℂ D A'.val) :
    RetainedPotentialGradientFormulas hG ΩD V J D A' := by
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let d := retainedFunctionalData ΩD V J
  let Cπ := dirichletDeltaPi S hG d
  have hSym (X : Forms) (hX : X ∈ lieForms hG) (Y : Forms) (hY : Y ∈ lieForms hG) :
      pair1 (aC S) X (Δ Y) = pair1 (aC S) Y (Δ X) :=
    pair1_hessOp_symm (aC S) hG (aC_ne S) V hX hY
  have hSymπ (X : Forms) (hX : X ∈ lieForms hG) (Y : Forms) (hY : Y ∈ lieForms hG) :
      pair1 (aC S) X ((Δ - Cπ) Y) = pair1 (aC S) Y ((Δ - Cπ) X) := by
    have hC : B[X,Cπ Y] = B[Y,Cπ X] :=
      (deltaPiFor_symm S d (dirichletGaugeFunction S hG d) X Y).symm.trans (pairForm1_symm _ _ _)
    change pair1 (aC S) X (Δ Y - Cπ Y) = pair1 (aC S) Y (Δ X - Cπ X)
    rw [pair1_sub_right,pair1_sub_right,hSym X hX Y hY]
    exact congrArg _ hC
  exact ⟨retainedPotentialGradient_formula hG ΩD V hV J D Δ hSym A' hD,
    retainedPotentialGradient_formula hG ΩD V hV J D (Δ - Cπ) hSymπ A' hD⟩

/-- The compressed Green equation gives the three Hessian corrections
on every retained layer input. -/
theorem retained_potential_hessian_minimiser (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (hπ : let d := retainedFunctionalData ΩD V J
      IsUnit (ckern (piF1 hG d.ΩD)
        (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) - dirichletDeltaPi S hG d))) :
    RetainedPotentialHessianMinimiser hG ΩD V J := by
  intro ν μ
  let R := S.ef ⁻¹' ΩD
  let P := piF1 hG R
  let d := retainedFunctionalData ΩD V J
  let H := retainedLinearisingHpi hG ΩD V J
  let F := dirichletGpi S hG d
  let K := retainedFunctionalGauge hG ΩD V
  let Δ := hessLin (aC S) hG (aC_ne S) V
  let Cπ := dirichletDeltaPi S hG (retainedFunctionalData ΩD V J)
  let Qs := QseqStar S (fun _ => True) LogU V
  let T := DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) - Cπ
  have hLift : H ν = F (Qs μ) := by
    unfold H retainedLinearisingHpi dirichletHpi
    simp only [LinearMap.comp_apply]
    rfl
  have hF : F = cinv P T := rfl
  have hUnit : IsUnit (ckern P T) := hπ
  have hInv : P (T (H ν)) = P (Qs μ) := by
    rw [hLift,hF]
    exact P_T_cinv (P := P) (T := T) (piF1_idem hG R) hUnit (Qs μ)
  let Gd := D0L (aC S) V (K (H ν))
  let Qd := constraintOp S (fun _ => True) LogU V 1 (H ν)
  change P (Δ (H ν) + Gd + Qd - Cπ (H ν)) = P (Qs μ) at hInv
  change P (Δ (H ν)) = P (Qs μ + Cπ (H ν) - Gd - Qd)
  simp only [map_add,map_sub] at hInv ⊢
  rw [← hInv]
  abel

/-- The two gradients and the minimiser identity at the physical pair. -/
theorem retained_potential_gradient_lemma (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg)
    (hV : ∀ i x, V i x ∈ G.complexified) (J : Forms) (D : Forms → Rows[ΩD])
    (A' : Lie[hG]) (hD : AnalyticAt ℂ D A'.val)
    (hπ : let d := retainedFunctionalData ΩD V J
      IsUnit (ckern (piF1 hG d.ΩD)
        (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) - dirichletDeltaPi S hG d))) :
    RetainedPotentialGradientFormulas hG ΩD V J D A' ∧ RetainedPotentialHessianMinimiser hG ΩD V J :=
  ⟨retained_potential_gradients hG ΩD V hV J D A' hD, retained_potential_hessian_minimiser hG ΩD V J hπ⟩

end

end CoreLean.WalkLocal
