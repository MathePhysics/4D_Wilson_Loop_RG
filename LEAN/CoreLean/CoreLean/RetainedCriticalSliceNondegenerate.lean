module

public import CoreLean.RetainedCriticalSliceHessian
public import CoreLean.RetainedCriticalSliceFixedDerivative
public import CoreLean.PropagatorsCorDirichletPositivity

@[expose] public section

/-! A kernel vector of the physical Hessian would be fixed by the differentiated contraction. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators BlockFormDirichlet PairConcrete ConcretePairing CompressedInverse SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Z[" hG "," U "]" => (retainedRealFluctuations hG Ω U)
local notation "⟪" A "," B "⟫" => pairForm1 (aC S) A B

/-- Nondegeneracy of the actual slice Hessian. The covariance and fine
precision cancel on tangent fields, and the only remaining term is the
derivative controlled by the physical contraction. -/
theorem retainedCritical_slice_hessian_nondegenerate_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (f : Lie[hG] → ℂ) (A : Lie[hG])
    (hUnits : RetainedPropagatorInvertible hG ΩD U) :
    let Z := retainedRealFluctuations hG ΩD U
    let P₀ := piF1 hG (S.ef ⁻¹' ΩD)
    let J := current (aC S) hG U
    let F := dirichletG1 hG ΩD U J
    let T := retainedFluctuationFinePrecision hG ΩD U J
    let C := retainedFluctuationCovariance hG ΩD U J
    let P := retainedFluctuationProjection hG ΩD U J
    let Nπ := retainedPotentialGradient hG f
    let n := landauFieldNorm U (fun _ => 1)
    IsUnit (ckern P₀ (dirichletG1Operator hG ΩD U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG U F)) →
    C = P ∘ₗ F →
    (∀ h : Z, P h.val = h.val) →
    (∀ g ∈ retainedRealForms hG ΩD, C g ∈ Z) →
    (∀ h : Z, ∀ i x, T h.val i x ∈ G.lie) →
    (∀ h : Z, ∀ i x, fderiv ℂ Nπ A (retainedCriticalSliceTangentLieOn hG ΩD U h) i x ∈ G.lie) →
    (∀ h : Z, n (C (fderiv ℂ Nπ A (retainedCriticalSliceTangentLieOn hG ΩD U h))) ≤ 1/2*n h.val) →
    ∀ h : Z, (∀ z : Z, retainedCriticalSliceHessianOn hG ΩD U f A z h = 0) → h = 0 := by
  intro Z P₀ J F T C P Nπ n hFine hLayer hCF hP hC hTreal hNreal hSmall h hKernel
  let D := fderiv ℂ Nπ A (retainedCriticalSliceTangentLieOn hG ΩD U h)
  let g := T h.val + D
  have hRealG (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : g i x ∈ G.lie :=
    hG.add_mem _ (hTreal h i x) _ (hNreal h i x)
  have hGreal : P₀ g ∈ retainedRealForms hG ΩD := by
    refine ⟨piF1_idem hG _ g,?_⟩
    intro i x
    change (bondsOf (S.ef ⁻¹' ΩD) i).indicator (fun y => piProj hG (g i y)) x ∈ G.lie
    by_cases hx : x ∈ bondsOf (S.ef ⁻¹' ΩD) i
    · rw [Set.indicator_of_mem hx,proj_of_mem hG (G.lie_subset_lieC (hRealG i x))]
      exact hRealG i x
    · rw [Set.indicator_of_notMem hx]
      exact G.zero_mem_lie
  have hRead : C (P₀ g) = C g := by
    rw [hCF,LinearMap.comp_apply,LinearMap.comp_apply]
    have H : F (P₀ g) = F g := cinv_P (T := dirichletG1Operator hG ΩD U J) (piF1_idem hG _) g
    rw [H]
  have hCg : C g ∈ Z := hRead ▸ hC (P₀ g) hGreal
  let v : Z := ⟨C (C g),hC _ hCg.1.1⟩
  have hTest := hKernel v
  rw [retainedCriticalSliceHessianOn_apply] at hTest
  with_reducible change (⟪C (C g),g⟫).re = 0 at hTest
  rw [retainedFluctuationCovariance_symm hG ΩD U J hUnits hFine hLayer] at hTest
  have hCg₀ : C g = 0 := by
    by_contra hne
    exact (real_pair_self_positive (S := S) (C g) hCg.1.1.2 hne).ne' hTest
  have hCT : C (T h.val) = h.val := by
    rw [hCF,LinearMap.comp_apply,(retainedFluctuationFinePrecision_green hG ΩD U J hFine h.val).2,
      h.property.1.1.1,hP h]
  change C (T h.val + D) = 0 at hCg₀
  rw [map_add,hCT] at hCg₀
  have hh : h.val = -(C D) := eq_neg_of_add_eq_zero_left hCg₀
  have hHalf := hSmall h
  change n (C D) ≤ 1 / 2 * n h.val at hHalf
  have hn : n h.val = n (C D) := (congrArg n hh).trans (landauFieldNorm_neg U _ _)
  have hNorm : n h.val ≤ 1 / 2 * n h.val := hn.trans_le hHalf
  have hn₀ : n h.val ≤ 0 := by linarith only [hNorm]
  have hZero : ‖retainedLinearisingFineScale S h.val‖ ≤ 0 := by
    rw [retainedLinearisingFineScale_norm]
    exact (show landauValueNorm (fun _ => 1) (-1) h.val ≤ n h.val from le_max_left _ _).trans hn₀
  apply Subtype.ext
  change h.val = 0
  exact (retainedLinearisingFineScale S).injective
    ((norm_le_zero_iff.1 hZero).trans (map_zero _).symm)

/-- Nondegeneracy on the original torus slice. -/
theorem retainedCritical_slice_hessian_nondegenerate (hG : G.LieInput) (U : Cfg)
    (f : Lie[hG] → ℂ) (A : Lie[hG])
    (hUnits : RetainedPropagatorInvertible hG Ω U) :
    let J := current (aC S) hG U
    let F := dirichletG1 hG Ω U J
    let T := retainedFluctuationFinePrecision hG Ω U J
    let C := retainedFluctuationCovariance hG Ω U J
    let P := retainedFluctuationProjection hG Ω U J
    let Nπ := retainedPotentialGradient hG f
    let n := landauFieldNorm U (fun _ => 1)
    IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG) (retainedLayerGreenKernel hG U F)) →
    C = P ∘ₗ F →
    (∀ h : Z[hG,U], P h.val = h.val) →
    (∀ g ∈ retainedRealForms hG Ω, C g ∈ Z[hG,U]) →
    (∀ h : Z[hG,U], ∀ i x, T h.val i x ∈ G.lie) →
    (∀ h : Z[hG,U], ∀ i x, fderiv ℂ Nπ A (retainedCriticalSliceTangentLie hG U h) i x ∈ G.lie) →
    (∀ h : Z[hG,U], n (C (fderiv ℂ Nπ A (retainedCriticalSliceTangentLie hG U h))) ≤ 1/2*n h.val) →
    ∀ h : Z[hG,U], (∀ z : Z[hG,U], retainedCriticalSliceHessian hG U f A z h = 0) → h = 0 :=
  retainedCritical_slice_hessian_nondegenerate_on_domain hG Ω U f A hUnits

end

end CoreLean.WalkLocal
