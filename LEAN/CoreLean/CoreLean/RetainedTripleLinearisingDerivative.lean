module

public import CoreLean.RetainedDivergenceFixedDerivative

@[expose] public section

/-! The twice differentiated equation of the actual linearising transformation. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages PairConcrete ConcretePairing BlockFormDirichlet Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)

/-- Differentiating the physical linearising equation twice leaves the
same linear operator on the second derivative of the layer correction. -/
theorem retained_triple_linearising_second_equation_for {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [FiniteDimensional ℂ Y] [CompleteSpace Y] (R : Forms → Y)
    (H : Y →ₗ[ℂ] Forms) (D : Forms → Y) (A B : Forms)
    (hD : AnalyticAt ℂ D A)
    (hC : AnalyticAt ℂ R (A - H (D A)))
    (hEq : D =ᶠ[𝓝 A] fun X => R (X - H (D X))) :
    let T := A - H (D A)
    let d := fderiv ℂ D A
    let c := fderiv ℂ R T
    let d₂ := fderiv ℂ (fderiv ℂ D) A B
    let c₂ := fderiv ℂ (fderiv ℂ R) T (B - H (d B))
    ∀ W : Forms, d₂ W + c (H (d₂ W)) = c₂ (W - H (d W)) := by
  intro T d c d₂ c₂ W
  let HL := H.toContinuousLinearMap
  let C := R
  let transform (X : Forms) := X - H (D X)
  have hT : HasFDerivAt transform (ContinuousLinearMap.id ℂ Forms - HL.comp d) A :=
    (hasFDerivAt_id A).sub (HL.hasFDerivAt.comp A hD.differentiableAt.hasFDerivAt)
  have hCNear : ∀ᶠ X in 𝓝 A, AnalyticAt ℂ C (transform X) :=
    hT.continuousAt.tendsto.eventually hC.eventually_analyticAt
  have hFirst : ∀ᶠ X in 𝓝 A, fderiv ℂ D X W = fderiv ℂ C (transform X) (W - H (fderiv ℂ D X W)) := by
    filter_upwards [hD.eventually_analyticAt, hCNear, hEq.eventuallyEq_nhds] with X hDX hCX hEqX
    have h := retainedDivergence_linearising_derivative_equation_for R H D X hDX hCX hEqX W
    rw [map_sub]
    exact eq_sub_of_add_eq h
  let ray (z : ℂ) := A + z • B
  have hRay : HasDerivAt ray B 0 := by
    simpa only [ray, id_eq, one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const B).const_add A
  have hRay₀ : ray 0 = A := by simp only [ray, zero_smul, add_zero]
  have hTRay : HasDerivAt (fun z => transform (ray z)) (B - H (d B)) 0 :=
    hT.comp_hasDerivAt_of_eq 0 hRay hRay₀.symm
  have hC₂ : HasDerivAt (fun z => fderiv ℂ C (transform (ray z))) c₂ 0 :=
    hC.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hTRay (congrArg transform hRay₀.symm)
  have hd₂ : HasDerivAt (fun z => fderiv ℂ D (ray z) W) (d₂ W) 0 := by
    have hD₂ := hD.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hRay hRay₀.symm
    exact (ContinuousLinearMap.apply ℂ Y W).hasFDerivAt.comp_hasDerivAt 0 hD₂
  have hArg : HasDerivAt (fun z => W - H (fderiv ℂ D (ray z) W)) (-H (d₂ W)) 0 :=
    (HL.hasFDerivAt.comp_hasDerivAt 0 hd₂).const_sub W
  have hProduct := hC₂.clm_apply hArg
  have hEvent : (fun z : ℂ => fderiv ℂ D (ray z) W) =ᶠ[𝓝 0]
      fun z => fderiv ℂ C (transform (ray z)) (W - H (fderiv ℂ D (ray z) W)) := by
    have ht : Tendsto ray (𝓝 0) (𝓝 A) := hRay₀ ▸ hRay.continuousAt.tendsto
    exact ht.eventually hFirst
  have he := hd₂.unique (hProduct.congr_of_eventuallyEq hEvent)
  rw [hRay₀] at he
  change d₂ W = c₂ (W - H (d W)) + c (-H (d₂ W)) at he
  rw [map_neg, ← sub_eq_add_neg] at he
  exact (eq_add_of_sub_eq he.symm).symm

/-- Differentiating the physical linearising equation twice leaves the
same linear operator on the second derivative of the layer correction. -/
theorem retained_triple_linearising_second_equation (ΩD : Set Torus) (V : Cfg)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (D : Forms → Rows[ΩD]) (A B : Forms)
    (hD : AnalyticAt ℂ D A)
    (hC : AnalyticAt ℂ (retainedConstraintRemainder ΩD V) (A - H (D A)))
    (hEq : D =ᶠ[𝓝 A] fun X => retainedConstraintRemainder ΩD V (X - H (D X))) :
    let T := A - H (D A)
    let d := fderiv ℂ D A
    let c := fderiv ℂ (retainedConstraintRemainder ΩD V) T
    let d₂ := fderiv ℂ (fderiv ℂ D) A B
    let c₂ := fderiv ℂ (fderiv ℂ (retainedConstraintRemainder ΩD V)) T (B - H (d B))
    ∀ W : Forms, d₂ W + c (H (d₂ W)) = c₂ (W - H (d W)) :=
  retained_triple_linearising_second_equation_for (retainedConstraintRemainder ΩD V) H D A B hD hC hEq

/-- Taking the trace transpose of the actual second derivative equation.
The layer variable solves the same transposed equation as at first order. -/
theorem retained_triple_linearising_second_transposeOn (R₀ : Set (LBond S)) [Fintype R₀]
    (H : (R₀ → Mat) →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] (R₀ → Mat))
    (hHt : ∀ W ν, wpair (fun c : R₀ => c.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W)
    (d c d₂ k : Forms →ₗ[ℂ] (R₀ → Mat))
    (hEq : ∀ W, d₂ W + c (H (d₂ W)) = k (W - H (d W)))
    (μ ρ : (R₀ → Mat)) (hρ : ρ + Ht (retainedConstraintTransposeOn R₀ c ρ) = μ) :
    retainedConstraintTransposeOn R₀ d₂ μ = retainedConstraintTransposeOn R₀ k ρ -
      retainedConstraintTransposeOn R₀ d (Ht (retainedConstraintTransposeOn R₀ k ρ)) := by
  let R := k ∘ₗ (LinearMap.id - H ∘ₗ d)
  have hr := retainedDivergence_transpose_add_equationOn R₀ H Ht hHt d₂ c R hEq ρ
  rw [hρ] at hr
  refine hr.trans ?_
  let Q := wpair (N := N) (fun b : R₀ => b.val.ac ^ 4)
  let P := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let kt := retainedConstraintTransposeOn R₀ k ρ
  let dt := retainedConstraintTransposeOn R₀ d (Ht kt)
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro W
  change P (retainedConstraintTransposeOn R₀ R ρ - (kt - dt)) W = 0
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero]
  calc
    _ = Q ρ (R W) := transpose_spec _ _ _ _ _ _
    _ = Q ρ (k W) - Q ρ (k (H (d W))) := by
      change Q ρ (k (W - H (d W))) = _
      rw [map_sub, map_sub]
    _ = P kt W - P kt (H (d W)) := by
      rw [show P kt W = Q ρ (k W) from transpose_spec _ _ _ _ _ _,
        show P kt (H (d W)) = Q ρ (k (H (d W))) from transpose_spec _ _ _ _ _ _]
    _ = P kt W - P dt W := by
      have hPair : Q (Ht kt) (d W) = P kt (H (d W)) :=
        (wpair_symm _ _ _).trans ((hHt kt (d W)).trans (pairForm1_symm _ _ _))
      rw [show P dt W = Q (Ht kt) (d W) from transpose_spec _ _ _ _ _ _, hPair]

/-- Taking the trace transpose of the actual second derivative equation.
The layer variable solves the same transposed equation as at first order. -/
theorem retained_triple_linearising_second_transpose (ΩD : Set Torus)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[ΩD])
    (hHt : ∀ W ν, wpair (fun c : retainedLayerBonds S ΩD => c.val.ac^4) ν (Ht W) =
      pair1 (aC S) (H ν) W)
    (d c d₂ k : Forms →ₗ[ℂ] Rows[ΩD])
    (hEq : ∀ W, d₂ W + c (H (d₂ W)) = k (W - H (d W)))
    (μ ρ : Rows[ΩD]) (hρ : ρ + Ht (retainedConstraintTranspose ΩD c ρ) = μ) :
    retainedConstraintTranspose ΩD d₂ μ = retainedConstraintTranspose ΩD k ρ -
      retainedConstraintTranspose ΩD d (Ht (retainedConstraintTranspose ΩD k ρ)) :=
  retained_triple_linearising_second_transposeOn (retainedLayerBonds S ΩD) H Ht hHt d c d₂ k hEq μ ρ hρ

omit [NeZero N] in
theorem retainedTripleConstraintTransposeOn_sub (R₀ : Set (LBond S)) [Fintype R₀]
    (F G : Forms →ₗ[ℂ] (R₀ → Mat)) (μ : (R₀ → Mat)) :
    retainedConstraintTransposeOn R₀ (F - G) μ = retainedConstraintTransposeOn R₀ F μ - retainedConstraintTransposeOn R₀ G μ := by
  let P := pairForm1 (aC S) (N := N) (n := SequenceAverages.N0 S)
  let Q := wpair (N := N) (fun b : R₀ => b.val.ac^4)
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro W
  change P (retainedConstraintTransposeOn R₀ (F - G) μ -
    (retainedConstraintTransposeOn R₀ F μ - retainedConstraintTransposeOn R₀ G μ)) W = 0
  simp only [map_sub, LinearMap.sub_apply, sub_eq_zero]
  calc
    _ = Q μ ((F - G) W) := transpose_spec _ _ _ _ _ _
    _ = Q μ (F W) - Q μ (G W) := map_sub (Q μ) _ _
    _ = _ := by
      rw [show P (retainedConstraintTransposeOn R₀ F μ) W = Q μ (F W) from transpose_spec _ _ _ _ _ _,
        show P (retainedConstraintTransposeOn R₀ G μ) W = Q μ (G W) from transpose_spec _ _ _ _ _ _]

omit [NeZero N] in
theorem retainedTripleConstraintTranspose_sub (ΩD : Set Torus)
    (F G : Forms →ₗ[ℂ] Rows[ΩD]) (μ : Rows[ΩD]) :
    retainedConstraintTranspose ΩD (F - G) μ = retainedConstraintTranspose ΩD F μ - retainedConstraintTranspose ΩD G μ :=
  retainedTripleConstraintTransposeOn_sub (retainedLayerBonds S ΩD) F G μ

/-- The leading quadratic trace transpose cancels before any weighted
bound is taken on the twice differentiated cubic correction. -/
theorem retained_triple_linearising_cubic_second_transposeOn (R₀ : Set (LBond S)) [Fintype R₀]
    (H : (R₀ → Mat) →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] (R₀ → Mat))
    (hHt : ∀ W ν, wpair (fun c : R₀ => c.val.ac^4) ν (Ht W) = pair1 (aC S) (H ν) W)
    (d c d₂ k q : Forms →ₗ[ℂ] (R₀ → Mat))
    (hEq : ∀ W, d₂ W + c (H (d₂ W)) = k (W - H (d W)))
    (μ ρ : (R₀ → Mat)) (hρ : ρ + Ht (retainedConstraintTransposeOn R₀ c ρ) = μ) :
    retainedConstraintTransposeOn R₀ (d₂ - q) μ = retainedConstraintTransposeOn R₀ (k - q) ρ -
      retainedConstraintTransposeOn R₀ q (Ht (retainedConstraintTransposeOn R₀ c ρ)) -
      retainedConstraintTransposeOn R₀ d (Ht (retainedConstraintTransposeOn R₀ k ρ)) := by
  have he := retained_triple_linearising_second_transposeOn R₀ H Ht hHt d c d₂ k hEq μ ρ hρ
  rw [retainedTripleConstraintTransposeOn_sub, retainedTripleConstraintTransposeOn_sub, he, ← hρ, map_add]
  abel

/-- The leading quadratic trace transpose cancels before any weighted
bound is taken on the twice differentiated cubic correction. -/
theorem retained_triple_linearising_cubic_second_transpose (ΩD : Set Torus)
    (H : Rows[ΩD] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[ΩD])
    (hHt : ∀ W ν, wpair (fun c : retainedLayerBonds S ΩD => c.val.ac^4) ν (Ht W) = pair1 (aC S) (H ν) W)
    (d c d₂ k q : Forms →ₗ[ℂ] Rows[ΩD])
    (hEq : ∀ W, d₂ W + c (H (d₂ W)) = k (W - H (d W)))
    (μ ρ : Rows[ΩD]) (hρ : ρ + Ht (retainedConstraintTranspose ΩD c ρ) = μ) :
    retainedConstraintTranspose ΩD (d₂ - q) μ = retainedConstraintTranspose ΩD (k - q) ρ -
      retainedConstraintTranspose ΩD q (Ht (retainedConstraintTranspose ΩD c ρ)) -
      retainedConstraintTranspose ΩD d (Ht (retainedConstraintTranspose ΩD k ρ)) :=
  retained_triple_linearising_cubic_second_transposeOn (retainedLayerBonds S ΩD) H Ht hHt d c d₂ k q hEq μ ρ hρ

end

end CoreLean.WalkLocal
