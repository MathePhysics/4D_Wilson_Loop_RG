import CoreLean.PairDirichletG1Layer
import CoreLean.PairDirichletFirstOrderAnalytic

/-! Holomorphy of the supported corrected operators in the current. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators
  ConcretePairing PairConcrete BlockFormDirichlet SFBounds SFAnalytic CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U
set_option quotPrecheck false in
local notation "data[" U "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, U, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

set_option maxRecDepth 4096 in
/-- At fixed background the retained layer inverse is analytic in an
analytic Green family wherever its layer kernel is invertible. -/
theorem retainedLayerInverseL_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    {F : E → Module.End ℂ Forms} {p₀ : E}
    (hF : ∀ A : Forms, AnalyticAt ℂ (fun p => F p A) p₀)
    (hUnit : IsUnit (kerLin (retainedLayerGreenKernel hG U (F p₀) (ΩD := ΩD))))
    (ν : LBond S → Mat) :
    AnalyticAt ℂ (fun p => retainedLayerInverseL hG ΩD U (F p) ν) p₀ := by
  classical
  let R := retainedLayerBonds S ΩD
  let H := L2 R (lieCE hG)
  let T (p : E) : Module.End ℂ H := kerLin (retainedLayerGreenKernel hG U (F p))
  let toH := retainedLayerScaleL hG (ΩD := ΩD) ∘ₗ retainedLayerRestrictL ΩD
  let fromH := retainedLayerExtendL ΩD ∘ₗ retainedLayerUnscaleL hG
  let A := toH ν
  let B := toH ∘ₗ Q[U]
  have hT (v : H) : AnalyticAt ℂ (fun p => T p v) p₀ := by
    let x := Qs[U] (extendLayerData S (retainedLayerUnscale hG v))
    have he (p : E) : T p v = B (F p x) := by
      apply PiLp.ext
      intro b
      exact retainedLayerGreenKernel_apply hG U (F p) v b
    exact ((B.toContinuousLinearMap.analyticAt _).comp_of_eq (hF x) rfl).congr
      (Filter.Eventually.of_forall fun p => (he p).symm)
  have hCorner : IsUnit (ckern (1 : Module.End ℂ H) (T p₀)) := by
    simpa only [ckern, one_mul, mul_one, sub_self, add_zero] using hUnit
  have hInv := cinv_analyticAt (1 : Module.End ℂ H) hT hCorner A
  simp only [cinv_one] at hInv
  exact (fromH.toContinuousLinearMap.analyticAt _).comp_of_eq hInv rfl

private theorem retainedLayerLift_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : GaugeGroup N} (hG : G.LieInput) (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) {F : E → Module.End ℂ Forms} {p₀ : E}
    (hF : ∀ A : Forms, AnalyticAt ℂ (fun p => F p A) p₀)
    (hLayer : IsUnit (kerLin (retainedLayerGreenKernel hG U (F p₀) (ΩD := ΩD))))
    (ν : LBond S → Mat) :
    AnalyticAt ℂ (fun p => F p (Qs[U] (retainedLayerInverseL hG ΩD U (F p) ν))) p₀ := by
  have hInv := retainedLayerInverseL_analyticAt hG ΩD U hF hLayer ν
  have hLift := ((Qs[U]).toContinuousLinearMap.analyticAt _).comp_of_eq hInv rfl
  exact clm_apply_analyticAt (eclm_analyticAt hF) hLift

private def flattenFormL (S : SeqDom) :
    Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] ((Fin 4 × Site (SequenceAverages.N0 S)) → Mat) :=
  LinearMap.pi fun b => LinearMap.proj b.2 ∘ₗ LinearMap.proj b.1

private theorem pairForm1_flatten (A B : Forms) :
    pairForm1 (aC S) A B =
      wpair (fun _ : Fin 4 × Fine => (aC S)^4) (flattenFormL S A) (flattenFormL S B) := by
  simp only [pairForm1_apply', wpair_apply, Fintype.sum_prod_type, flattenFormL,
    LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]

/-- The fine-field pairing is analytic in both fields. -/
theorem pairForm1_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E → Forms} {p₀ : E} (hA : AnalyticAt ℂ A p₀) (hB : AnalyticAt ℂ B p₀) :
    AnalyticAt ℂ (fun p => pairForm1 (aC S) (A p) (B p)) p₀ := by
  let T := (flattenFormL S (N := N)).toContinuousLinearMap
  have hTA : AnalyticAt ℂ (fun p => flattenFormL S (A p)) p₀ := (T.analyticAt _).comp_of_eq hA rfl
  have hTB : AnalyticAt ℂ (fun p => flattenFormL S (B p)) p₀ := (T.analyticAt _).comp_of_eq hB rfl
  simpa only [pairForm1_flatten] using wpair_analyticAt (fun _ : Fin 4 × Fine => (aC S)^4) hTA hTB

/-- Analyticity of the physical transpose of a family of layer lifts
applied to an analytic fine current. -/
theorem layer_transpose_analyticAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H : E → (LBond S → Mat) →ₗ[ℂ] Forms} {J : E → Forms} {p₀ : E}
    (hH : ∀ ν, AnalyticAt ℂ (fun p => H p ν) p₀) (hJ : AnalyticAt ℂ J p₀) :
    AnalyticAt ℂ (fun p => transpose (pairLB S N) (pairForm1 (aC S))
      (pairLB_nondegenerate S N) (H p) (J p)) p₀ := by
  let w := fun _ : Fin 4 × Fine => (aC S)^4
  let T (p : E) := flattenFormL S ∘ₗ H p
  have hT (ν : LBond S → Mat) : AnalyticAt ℂ (fun p => T p ν) p₀ :=
    ((flattenFormL S).toContinuousLinearMap.analyticAt _).comp_of_eq (hH ν) rfl
  have hJ' : AnalyticAt ℂ (fun p => flattenFormL S (J p)) p₀ :=
    ((flattenFormL S).toContinuousLinearMap.analyticAt _).comp_of_eq hJ rfl
  have h := transpose_analyticAt (pairLB S N) (pairLB_nondegenerate S N) w hT hJ'
  refine h.congr (Filter.Eventually.of_forall fun p => ?_)
  apply sub_eq_zero.mp
  apply (pairLB_nondegenerate S N).1
  intro ν
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero, transpose_spec]
  change wpair w (flattenFormL S (J p)) (T p ν) =
    pairLB S N (transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N)
      (H p) (J p)) ν
  rw [transpose_spec, pairForm1_flatten]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
-- Use the same transpose analytic theorem after flattening the fine-form pairing.
/-- Holomorphy of the supported transposed current in the current field,
with the background held fixed. -/
theorem dirichletHpiTransposeCurrent_analyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    {J : E → Forms} {p₀ : E} (hJ : AnalyticAt ℂ J p₀) :
    let d := data[U,J p₀,ΩD]
    let F (p : E) := dirichletGpi S hG {d with J := J p}
    IsUnit (ckern (piF1 hG d.ΩD)
      (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) - dirichletDeltaPi S hG d)) →
    IsUnit (kerLin (retainedLayerGreenKernel hG U (F p₀) (ΩD := ΩD))) →
    AnalyticAt ℂ (fun p => dirichletHpiTransposeCurrent hG ΩD U (J p)) p₀ := by
  intro d F hπ hLayer
  have hF : ∀ A : Forms, AnalyticAt ℂ (fun p => F p A) p₀ :=
    dirichletGpi_analyticAt_current S hG d hJ hπ
  have hH (ν : LBond S → Mat) :
      AnalyticAt ℂ (fun p => dirichletHpi hG ΩD U (J p) ν) p₀ := by
    exact retainedLayerLift_analyticAt hG ΩD U hF hLayer ν
  exact layer_transpose_analyticAt hH hJ

private def dirichletDelta2CurrentValue (U : Config N (SequenceAverages.N0 S)) (A : Forms) :
    (LBond S → Mat) →ₗ[ℂ] Forms where
  toFun μ := symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S))
    ((C2 S (fun _ => True) logM U).compr₂ ((2 : ℂ) • pairLB S N μ)) A
  map_add' μ ν := by
    apply sub_eq_zero.mp
    apply (pairForm1_nondegenerate (a0_pos S)).1
    intro X
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    simp only [symOp_spec, LinearMap.compr₂_apply, LinearMap.smul_apply, smul_eq_mul,
      map_add, LinearMap.add_apply]
    ring
  map_smul' t μ := by
    apply sub_eq_zero.mp
    apply (pairForm1_nondegenerate (a0_pos S)).1
    intro X
    rw [map_sub, LinearMap.sub_apply, sub_eq_zero]
    simp only [symOp_spec, LinearMap.compr₂_apply, LinearMap.smul_apply, smul_eq_mul,
      map_smul, RingHom.id_apply]
    ring
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
-- The current enters through the first-order perturbation and the transpose of its layer solve.
/-- At fixed background the supported fluctuation Green inverse is
analytic in the current wherever its three compressed kernels are units. -/
theorem dirichletG1_analyticAt_current {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    {J : E → Forms} {p₀ : E} (hJ : AnalyticAt ℂ J p₀) (A : Forms) :
    let d := data[U,J p₀,ΩD]
    let P := piF1 hG d.ΩD
    IsUnit (ckern P
      (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) - dirichletDeltaPi S hG d)) →
    IsUnit (kerLin (retainedLayerGreenKernel hG U (dirichletGpi S hG d) (ΩD := ΩD))) →
    IsUnit (ckern P (dirichletG1Operator hG ΩD U (J p₀))) →
    AnalyticAt ℂ (fun p => dirichletG1 hG ΩD U (J p) A) p₀ := by
  intro d P hπ hLayer hG1
  let Λ := dirichletGaugeFunction S hG d
  let T := DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S)
  have hΔ₁ (Y : Forms) :
      AnalyticAt ℂ (fun p => dirichletDeltaPi S hG {d with J := J p} Y) p₀ := by
    have h := ((deltaPiCurrentL S d Λ Y).toContinuousLinearMap.analyticAt _).comp hJ
    exact h.congr (Filter.Eventually.of_forall fun p => deltaPiCurrentL_apply S d Λ Y (J p))
  have hCurrent := dirichletHpiTransposeCurrent_analyticAt hG ΩD U hJ hπ hLayer
  have hΔ₂ (Y : Forms) :
      AnalyticAt ℂ (fun p => dirichletDelta2pi hG ΩD U (J p) Y) p₀ := by
    let L := dirichletPcalT hG d ∘ₗ dirichletDelta2CurrentValue U (dirichletPcal hG d Y)
    exact (L.toContinuousLinearMap.analyticAt _).comp_of_eq hCurrent rfl
  have hT (Y : Forms) : AnalyticAt ℂ (fun p => dirichletG1Operator hG ΩD U (J p) Y) p₀ := by
    change AnalyticAt ℂ (fun p => T Y -
      (dirichletDeltaPi S hG {d with J := J p} Y + dirichletDelta2pi hG ΩD U (J p) Y)) p₀
    exact analyticAt_const.sub ((hΔ₁ Y).add (hΔ₂ Y))
  exact cinv_analyticAt P hT hG1 A

set_option maxRecDepth 4096 in
/-- The supported layer response (H_1) is analytic in the current at
fixed background when both vector and layer inverse constructions
have invertible kernels. -/
theorem dirichletH1_analyticAt_current {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    {J : E → Forms} {p₀ : E} (hJ : AnalyticAt ℂ J p₀) (ν : LBond S → Mat) :
    let d := data[U,J p₀,ΩD]
    let P := piF1 hG d.ΩD
    IsUnit (ckern P
      (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) - dirichletDeltaPi S hG d)) →
    IsUnit (kerLin (retainedLayerGreenKernel hG U (dirichletGpi S hG d) (ΩD := ΩD))) →
    IsUnit (ckern P (dirichletG1Operator hG ΩD U (J p₀))) →
    IsUnit (kerLin (retainedLayerGreenKernel hG U (dirichletG1 hG ΩD U (J p₀)) (ΩD := ΩD))) →
    AnalyticAt ℂ (fun p => dirichletH1 hG ΩD U (J p) ν) p₀ := by
  intro d P hπ hYπ hG1 hY1
  exact retainedLayerLift_analyticAt hG ΩD U
    (fun A => dirichletG1_analyticAt_current hG ΩD U hJ A hπ hYπ hG1) hY1 ν

end

end CoreLean.WalkLocal
