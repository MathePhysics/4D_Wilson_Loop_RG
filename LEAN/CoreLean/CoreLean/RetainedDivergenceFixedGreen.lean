module

public import CoreLean.RetainedDivergenceFixedPointStatement

@[expose] public section

/-! Support and the linear constraint for the two physical response operators. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete
  BlockFormDirichlet SmallFieldBlocks SFBounds CompressedInverse
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "LogU" => (fun W : Matˣ => LogM (W : Mat))

/-- Both projected Green maps act on the supported fine space. -/
theorem retainedDivergence_projected_green_support (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (f : Forms) :
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    let F₀ := retainedSecondProjectedGreen hG ΩD V J
    let F₁ := retainedFluctuationCovariance hG ΩD V J
    P (F₀ f) = F₀ f ∧ F₀ (P f) = F₀ f ∧ P (F₁ f) = F₁ f ∧ F₁ (P f) = F₁ f := by
  intro P F₀ F₁
  let Fc := dirichletGc hG ΩD V J
  let F := dirichletG1 hG ΩD V J
  have hPc (g : Forms) : P (Fc g) = Fc g :=
    P_cinv (P := P) (T := dirichletGcOperator hG ΩD V J) (piF1_idem hG _) g
  have hcP (g : Forms) : Fc (P g) = Fc g :=
    cinv_P (P := P) (T := dirichletGcOperator hG ΩD V J) (piF1_idem hG _) g
  have hPF (g : Forms) : P (F g) = F g :=
    P_cinv (P := P) (T := dirichletG1Operator hG ΩD V J) (piF1_idem hG _) g
  have hFP (g : Forms) : F (P g) = F g :=
    cinv_P (P := P) (T := dirichletG1Operator hG ΩD V J) (piF1_idem hG _) g
  refine ⟨?_,?_,?_,?_⟩
  · unfold F₀ retainedSecondProjectedGreen
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,hPc,Fc]
  · unfold F₀ retainedSecondProjectedGreen
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,hcP,Fc]
  · unfold F₁ retainedFluctuationCovariance dirichletH1
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,map_sub,hPF,F]
  · unfold F₁ retainedFluctuationCovariance
    simp only [LinearMap.sub_apply,LinearMap.comp_apply,hFP,F]

/-- The second projected Green map has zero retained linear average. -/
theorem retainedDivergence_projected_green_Q_zero (hG : G.LieInput) (ΩD : Set Torus) (V : Cfg) (J : Forms)
    (hUnit : IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
      (retainedLayerGreenKernel hG V (dirichletGc hG ΩD V J))))
    (hQ : ∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A → ∀ c : retainedLayerBonds S ΩD,
      Qseq S (fun _ => True) LogU V A c.val ∈ G.lieC)
    (f : Forms) :
    retainedLinearisingAverage ΩD V (retainedSecondProjectedGreen hG ΩD V J f) = 0 := by
  let P := piF1 hG (S.ef ⁻¹' ΩD)
  let F := dirichletGc hG ΩD V J
  let Q := Qseq S (fun _ => True) LogU V
  let Qs := QseqStar S (fun _ => True) LogU V
  let ν : Rows[ΩD] := fun c => Q (F f) c.val
  let I := retainedLayerInverseL hG ΩD V F
  have hPF (g : Forms) : P (F g) = F g :=
    P_cinv (P := P) (T := dirichletGcOperator hG ΩD V J) (piF1_idem hG _) g
  have hν (c : retainedLayerBonds S ΩD) : ν c ∈ G.lieC := hQ _ (hPF f) c
  have hExt (c : retainedLayerBonds S ΩD) : extendLayerData S ν c.val = ν c := by
    simp only [extendLayerData,dite_eq_left c.property]
  have hI : I (Q (F f)) = I (extendLayerData S ν) := by
    funext c
    simp only [I,retainedLayerInverseL_apply,hExt]
    rfl
  have hR := retained_landau_layer_rightInverse hG ΩD V F hUnit hPF hQ ν hν
  funext c
  change Q (F f - F (Qs (I (Q (F f))))) c.val = 0
  rw [hI,map_sub]
  change ν c - Q (F (Qs (I (extendLayerData S ν)))) c.val = 0
  rw [hR c,sub_self]

end

end CoreLean.WalkLocal
