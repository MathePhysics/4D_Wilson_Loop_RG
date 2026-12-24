module

public import CoreLean.RetainedTripleHessianSources

@[expose] public section

/-! Joint analytic dependence of the physical triple gradient sources. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing
  SmallFieldBlocks SFBounds SFAnalytic BlockFormDirichlet RetainedVariational Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Source" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Forms
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Space[" hG "," ΩD "]" => retainedTripleFineSpace hG ΩD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem triple_linear_family_analyticAt {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [FiniteDimensional ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [FiniteDimensional ℂ Y] {F : E → X →ₗ[ℂ] Y} {q₀ : E}
    (hF : ∀ x, AnalyticAt ℂ (fun q => F q x) q₀) :
    AnalyticAt ℂ (fun q => (F q).toContinuousLinearMap) q₀ := by
  let b := Module.finBasis ℂ X
  let M (i : Fin (Module.finrank ℂ X)) := ContinuousLinearMap.smulRightL ℂ X Y
    (LinearMap.toContinuousLinearMap (b.coord i))
  have hEq (q : E) : (F q).toContinuousLinearMap = ∑ i, M i (F q (b i)) := by
    apply ContinuousLinearMap.ext
    intro x
    change F q x = (∑ i, M i (F q (b i))) x
    rw [ContinuousLinearMap.coe_sum',Finset.sum_apply]
    change F q x = ∑ i, b.repr x i • F q (b i)
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul (F q) _ _
  simp only [hEq]
  exact Finset.analyticAt_fun_sum _ fun i _ => ((M i).analyticAt _).comp (hF (b i))

/-- The canonical layer projection of the lift is fixed throughout an
analytic family of triples. -/
theorem retainedTripleLift_analyticAt (hG : G.LieInput) (ΩD : Set Torus)
    {op : E → RetainedTripleOperators hG ΩD} {q₀ : E}
    (hH : ∀ ν : Rows[ΩD], AnalyticAt ℂ (fun q => (op q).H ν) q₀) :
    AnalyticAt ℂ (fun q => (retainedTripleLift hG ΩD (op q)).toContinuousLinearMap) q₀ := by
  apply triple_linear_family_analyticAt
  intro ν
  let π := piFun hG (retainedLayerBonds S ΩD)
  exact ((Space[hG,ΩD]).subtypeL.analyticAt _).comp (hH (π ν))

/-- The adjoint family uses the same fine and layer trace pairings as
the estimates. -/
theorem retainedTripleLiftTranspose_analyticAt (ΩD : Set Torus)
    {H : E → (Rows[ΩD] →ₗ[ℂ] Forms)} {q₀ : E}
    (hH : AnalyticAt ℂ (fun q => (H q).toContinuousLinearMap) q₀) :
    AnalyticAt ℂ (fun q => (retainedDivergenceLiftTranspose ΩD (H q)).toContinuousLinearMap) q₀ := by
  let Q := wpair (N := N) (fun c : retainedLayerBonds S ΩD => (c.val.ac : ℂ)^4)
  have hQ : Q.Nondegenerate := by
    simpa only [Q,Complex.ofReal_pow] using
      (wpair_nondegenerate (N := N) (fun c : retainedLayerBonds S ΩD => c.val.ac^4)
        fun c => pow_pos c.val.ac_pos 4)
  let T := retainedTraceTransposeCLM (X := Rows[ΩD]) (Y := Forms) Q (pairForm1 (aC S)) hQ
  exact (T.analyticAt _).comp (f := fun q => (H q).toContinuousLinearMap) hH

/-- Joint analyticity of the cubic action gradient on Lie fields follows
from the derivative of the scalar cubic action potential. -/
theorem retainedTriple_N0_analyticAt (hG : G.LieInput) {V : E → Cfg} {A : E → Forms} {q₀ : E}
    (hV : ∀ i x, AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀) (hA : AnalyticAt ℂ A q₀)
    (hLie : ∀ᶠ q in 𝓝 q₀, (∀ i x, V q i x ∈ G.complexified) ∧ A q ∈ lieForms hG) :
    AnalyticAt ℂ (fun q => N0 (aC S) hG (V q) (A q)) q₀ := by
  let P (q : E × Forms) := V0 (aC S) hG (V q.1) q.2
  let p := (q₀,A q₀)
  have hf : AnalyticAt ℂ (fun q : E × Forms => q.1) p := analyticAt_fst
  have hV' (i : Fin 4) (x : Fine) : AnalyticAt ℂ (fun q : E × Forms => (V q.1 i x : Mat)) p :=
    (hV i x).comp_of_eq (f := fun q : E × Forms => q.1) hf rfl
  have hp : AnalyticAt ℂ P p := retainedPotential_V0_of_family hG hV' analyticAt_snd
  have hd := (partial_fderiv_joint_analyticAt hp).comp (f := fun q => (q,A q)) (analyticAt_id.prod hA)
  apply analyticAt_pi_iff.2
  intro i
  apply analyticAt_pi_iff.2
  intro x
  let L := LinearMap.toContinuousLinearMap (gradRep (aC S) hG i x)
  apply ((L.analyticAt _).comp hd).congr
  filter_upwards [hLie] with q hq
  exact (N0_eq_gradRep (aC S) hG (aC_ne S) hq.1 hq.2 i x).symm

/-- The quadratic retained row polynomial is analytic in both its chart
parameter and its perturbing field. -/
theorem retainedTriple_quadratic_joint (ΩD : Set Torus) {V : E → Cfg} {q₀ : E} (A : Forms)
    (hQ : ∀ X Y : Forms, AnalyticAt ℂ (fun q => retainedConstraintQuadratic ΩD (V q) X Y) q₀) :
    AnalyticAt ℂ (fun q : E × Forms => retainedConstraintQuadratic ΩD (V q.1) q.2 q.2) (q₀,A) := by
  let P (q : E × Forms) := retainedConstraintQuadraticL ΩD (V q.1)
  have hf : AnalyticAt ℂ (fun q : E × Forms => q.1) (q₀,A) := analyticAt_fst
  have hP (X Y : Forms) : AnalyticAt ℂ (fun q : E × Forms => P q X Y) (q₀,A) :=
    (hQ X Y).comp_of_eq (f := fun q : E × Forms => q.1) hf rfl
  have hA (Y : Forms) : AnalyticAt ℂ (fun q : E × Forms => P q q.2 Y) (q₀,A) := by
    let L (q : E × Forms) := ((ContinuousLinearMap.apply ℂ Rows[ΩD] Y).comp (P q)).toLinearMap
    exact analyticAt_linearMap_apply (T := L) (fun X => hP X Y) analyticAt_snd
  exact analyticAt_linearMap_apply (T := fun q : E × Forms => (P q q.2).toLinearMap) hA analyticAt_snd

/-- Each divergence and gradient in a physical source is analytic with
the background links. -/
theorem retainedTripleSource_analyticAt {V : E → Cfg} {f : E → Source} {q₀ : E}
    (hV : ∀ i x, AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀) (hf : AnalyticAt ℂ f q₀) :
    AnalyticAt ℂ (fun q => retainedTripleSource (V q) (f q)) q₀ := by
  have hK : AnalyticAt ℂ (fun q => (f q).1) q₀ := analyticAt_fst.comp (f := f) hf
  have hR : AnalyticAt ℂ (fun q => (f q).2) q₀ := analyticAt_snd.comp (f := f) hf
  have hψ : AnalyticAt ℂ (fun q => (f q).2.1) q₀ := analyticAt_fst.comp (f := fun q => (f q).2) hR
  have hp : AnalyticAt ℂ (fun q => (f q).2.2) q₀ := analyticAt_snd.comp (f := fun q => (f q).2) hR
  apply analyticAt_pi_iff.2
  intro i
  apply analyticAt_pi_iff.2
  intro x
  let d (j : Fin 4) (q : E) := if j ≠ i then Dbw (aC S) (V q) j ((f q).1 j i) x else 0
  have hDb (j : Fin 4) : AnalyticAt ℂ (d j) q₀ := by
    by_cases h : j ≠ i
    · have H (y : Fine) : AnalyticAt ℂ (fun q => (f q).1 j i y) q₀ :=
        analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hK j) i) y
      simpa only [d,if_pos h] using Dbw_analyticAt_of_links (aC S) hV H j x
    · simpa only [d,if_neg h] using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : Mat)) q₀)
  have hDψ := Dfw_analyticAt_of_links (aC S) hV (fun y => analyticAt_pi_iff.1 hψ y) i x
  have hh := (Finset.analyticAt_fun_sum Finset.univ fun j _ => hDb j).add hDψ
  exact hh.add (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hp i) x)

/-- The quadratic forcing is analytic with the physical background,
the current and the supported lift. -/
theorem retainedTriple_quadratic_operator_analyticAt (hG : G.LieInput) (ΩD : Set Torus)
    {V : E → Cfg} {J A : E → Forms} {op : E → RetainedTripleOperators hG ΩD} {q₀ : E}
    (hJ : AnalyticAt ℂ J q₀) (hA : AnalyticAt ℂ A q₀)
    (hH : ∀ ν : Rows[ΩD], AnalyticAt ℂ (fun q => (op q).H ν) q₀)
    (hQ : ∀ X Y : Forms, AnalyticAt ℂ (fun q => retainedConstraintQuadratic ΩD (V q) X Y) q₀)
    (hSym : ∀ᶠ q in 𝓝 q₀, ∀ X Y : Forms,
      retainedConstraintQuadratic ΩD (V q) X Y = retainedConstraintQuadratic ΩD (V q) Y X) :
    AnalyticAt ℂ (fun q => retainedTripleQuadraticOperator hG ΩD (V q) (J q) (op q) (A q)) q₀ := by
  let H (q : E) := retainedTripleLift hG ΩD (op q)
  let Ht (q : E) := retainedDivergenceLiftTranspose ΩD (H q)
  let P (q : E) := retainedConstraintQuadraticL ΩD (V q)
  have hHt := retainedTripleLiftTranspose_analyticAt ΩD (retainedTripleLift_analyticAt hG ΩD hH)
  have hμ : AnalyticAt ℂ (fun q => Ht q (J q)) q₀ := clm_apply_analyticAt hHt hJ
  have hP (Y : Forms) : AnalyticAt ℂ (fun q => P q (A q) Y) q₀ := by
    let L (q : E) := ((ContinuousLinearMap.apply ℂ Rows[ΩD] Y).comp (P q)).toLinearMap
    exact analyticAt_linearMap_apply (T := L) (fun X => hQ X Y) hA
  have hL := triple_linear_family_analyticAt (F := fun q => (P q (A q)).toLinearMap) hP
  have h₂ : AnalyticAt ℂ (fun q => (2 : ℂ) • P q (A q)) q₀ := hL.fun_const_smul
  let T := retainedTripleTransposeCLM (N := N) ΩD
  have h := clm_apply_analyticAt ((T.analyticAt _).comp h₂) hμ
  refine h.congr ?_
  filter_upwards [hSym] with q hq
  exact (retainedTripleQuadraticOperator_apply hG ΩD (V q) (J q) (op q) hq (A q)).symm

/-- The analytic trace formula works on any finite set of selected layer rows. -/
theorem retainedTriple_gradient_source_jointOn (hG : G.LieInput) (ΩD : Set Torus)
    (R : Set (LBond S)) [Fintype R]
    {V : E → Cfg} {J : E → Forms}
    (H : E → (R → Mat) →ₗ[ℂ] Forms) (Ht : E → Forms →ₗ[ℂ] (R → Mat))
    (Q : E → Forms →L[ℂ] Forms →L[ℂ] (R → Mat))
    (D : E × Forms → (R → Mat)) {q₀ : E} (A : Space[hG,ΩD])
    (hV : ∀ i x, AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀)
    (hJ : AnalyticAt ℂ J q₀) (hD : AnalyticAt ℂ D (q₀,A.val))
    (hH : AnalyticAt ℂ (fun q => (H q).toContinuousLinearMap) q₀)
    (hHt : AnalyticAt ℂ (fun q => (Ht q).toContinuousLinearMap) q₀)
    (hHLie : ∀ q ν, H q ν ∈ lieForms hG)
    (hQ : ∀ X Y : Forms, AnalyticAt ℂ (fun q => Q q X Y) q₀)
    (hVlie : ∀ᶠ q in 𝓝 q₀, ∀ i x, V q i x ∈ G.complexified) :
    let X := Space[hG,ΩD]
    let T (z : E × X) := z.2.val-H z.1 (D (z.1,z.2.val))
    let Δ (q : E) := hessLin (aC S) hG (aC_ne S) (V q)
    let Y (z : E × X) := N0 (aC S) hG (V z.1) (T z)
    let d (z : E × X) := fderiv ℂ (fun W => D (z.1,W)) z.2.val
    let d₃ (z : E × X) := fderiv ℂ (fun W => D (z.1,W)-Q z.1 W W) z.2.val
    let F (z : E × X) := retainedTripleHessianSources hG ΩD (V z.1) (H z.1 (D (z.1,z.2.val)))
    AnalyticAt ℂ (fun z : E × X =>
      (-(F z).1,-(F z).2.1,piF1 hG (S.ef ⁻¹' ΩD)
        (Y z-(F z).2.2-retainedConstraintTransposeOn R (d z).toLinearMap (Ht z.1 (Y z+Δ z.1 (T z)))-
          retainedConstraintTransposeOn R (d₃ z).toLinearMap (Ht z.1 (J z.1)))))
      (q₀,A) := by
  intro X T Δ Y d d₃ F

  let p := (q₀,A)
  let P := LinearMap.toContinuousLinearMap (piF1 hG (S.ef ⁻¹' ΩD))
  let coord (z : E × X) : E × Forms := (z.1,z.2.val)
  let D₃ (q : E × Forms) := D q - Q q.1 q.2 q.2
  let v (z : E × X) := D (coord z)
  let hv (z : E × X) := H z.1 (v z)
  let μ₁ (z : E × X) := Ht z.1 (Y z + Δ z.1 (T z))
  let μ₂ (z : E × X) := Ht z.1 (J z.1)
  let s (z : E × X) := retainedTripleHessianSources hG ΩD (V z.1) (hv z)
  have hA : AnalyticAt ℂ (fun z : E × X => z.2.val) p :=
    (X.subtypeL.analyticAt _).comp analyticAt_snd
  have hc : AnalyticAt ℂ coord p := analyticAt_fst.prod hA


  have hf : AnalyticAt ℂ (fun z : E × X => z.1) p := analyticAt_fst
  have hHL : AnalyticAt ℂ (fun z : E × X => (H z.1).toContinuousLinearMap) p :=
    hH.comp_of_eq (f := fun z : E × X => z.1) hf rfl
  have hHtL : AnalyticAt ℂ (fun z : E × X => (Ht z.1).toContinuousLinearMap) p :=
    hHt.comp_of_eq (f := fun z : E × X => z.1) hf rfl
  have hν : AnalyticAt ℂ v p := hD.comp (f := coord) hc
  have hv' : AnalyticAt ℂ hv p := clm_apply_analyticAt hHL hν
  have hT : AnalyticAt ℂ T p := hA.sub hv'
  have hV' (i : Fin 4) (x : Fine) : AnalyticAt ℂ (fun z : E × X => (V z.1 i x : Mat)) p :=
    (hV i x).comp_of_eq (f := fun z : E × X => z.1) hf rfl
  have hTlie (z : E × X) : T z ∈ lieForms hG := (lieForms hG).sub_mem
    (retainedTripleFineSpace_mem_lie hG ΩD z.2) (hHLie z.1 (v z))
  have hY : AnalyticAt ℂ Y p := retainedTriple_N0_analyticAt hG hV' hT
    ((continuous_fst.continuousAt.tendsto.eventually hVlie).mono fun z hz => ⟨hz,hTlie z⟩)
  have hΔ (Q : Forms) : AnalyticAt ℂ (fun z : E × X => Δ z.1 Q) p :=
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (hessOp_analyticAt_of_links hG (aC S) hV' Q i)
  have hμ₁ : AnalyticAt ℂ μ₁ p :=
    clm_apply_analyticAt hHtL (hY.add (analyticAt_linearMap_apply hΔ hT))
  have hJ' : AnalyticAt ℂ (fun z : E × X => J z.1) p :=
    hJ.comp_of_eq (f := fun z : E × X => z.1) hf rfl
  have hμ₂ : AnalyticAt ℂ μ₂ p := clm_apply_analyticAt hHtL hJ'
  have hQd : AnalyticAt ℂ (fun q : E × Forms => Q q.1 q.2 q.2) (q₀,A.val) := by
    have hr (X Y : Forms) : AnalyticAt ℂ (fun q : E × Forms => Q q.1 X Y) (q₀,A.val) :=
      (hQ X Y).comp_of_eq analyticAt_fst rfl
    have hq (Y : Forms) : AnalyticAt ℂ (fun q : E × Forms => Q q.1 q.2 Y) (q₀,A.val) := by
      let L (q : E × Forms) := ((ContinuousLinearMap.apply ℂ (R → Mat) Y).comp (Q q.1)).toLinearMap
      exact analyticAt_linearMap_apply (T := L) (fun X => hr X Y) analyticAt_snd
    exact analyticAt_linearMap_apply (T := fun q : E × Forms => (Q q.1 q.2).toLinearMap) hq analyticAt_snd
  have hD₃ : AnalyticAt ℂ D₃ (q₀,A.val) := hD.sub hQd
  have hd : AnalyticAt ℂ d p := (partial_fderiv_joint_analyticAt hD).comp_of_eq (f := coord) hc rfl
  have hd₃ : AnalyticAt ℂ d₃ p := (partial_fderiv_joint_analyticAt hD₃).comp_of_eq (f := coord) hc rfl
  let L := retainedTripleTransposeOnCLM (N := N) R
  have hh₁ := clm_apply_analyticAt ((L.analyticAt _).comp hd) hμ₁
  have hh₂ := clm_apply_analyticAt ((L.analyticAt _).comp hd₃) hμ₂
  have hs : AnalyticAt ℂ s p := retainedTripleHessianSources_analyticAt hG ΩD hV' hv'
  have hsK : AnalyticAt ℂ (fun z => (s z).1) p := analyticAt_fst.comp (f := s) hs
  have hsR : AnalyticAt ℂ (fun z => (s z).2) p := analyticAt_snd.comp (f := s) hs
  have hsψ : AnalyticAt ℂ (fun z => (s z).2.1) p := analyticAt_fst.comp (f := fun z => (s z).2) hsR
  have hsp : AnalyticAt ℂ (fun z => (s z).2.2) p := analyticAt_snd.comp (f := fun z => (s z).2) hsR
  have hp := (P.analyticAt _).comp (((hY.sub hsp).sub hh₁).sub hh₂)
  exact hsK.neg.prod (hsψ.neg.prod hp)

/-- The canonical gradient source is jointly analytic in the actual
triple and its supported perturbation. -/
theorem retainedTriple_gradient_source_joint (hG : G.LieInput) (ΩD : Set Torus)
    {V : E → Cfg} {J : E → Forms} {op : E → RetainedTripleOperators hG ΩD}
    (D : E × Forms → Rows[ΩD]) {q₀ : E} (A : Space[hG,ΩD])
    (hV : ∀ i x, AnalyticAt ℂ (fun q => (V q i x : Mat)) q₀)
    (hJ : AnalyticAt ℂ J q₀) (hD : AnalyticAt ℂ D (q₀,A.val))
    (hH : ∀ ν : Rows[ΩD], AnalyticAt ℂ (fun q => (op q).H ν) q₀)
    (hQ : ∀ X Y : Forms, AnalyticAt ℂ (fun q => retainedConstraintQuadratic ΩD (V q) X Y) q₀)
    (hVlie : ∀ᶠ q in 𝓝 q₀, ∀ i x, V q i x ∈ G.complexified) :
    let H (q : E) := retainedTripleLift hG ΩD (op q)
    let F (q : E) := retainedTripleHessianSources hG ΩD (V q) ∘ₗ H q
    AnalyticAt ℂ (fun z : E × Space[hG,ΩD] =>
      retainedTripleGradientSource hG ΩD (V z.1) (J z.1) (op z.1) (fun X => D (z.1,X)) (F z.1) z.2.val)
      (q₀,A) := by
  intro H F
  exact retainedTriple_gradient_source_jointOn hG ΩD (retainedLayerBonds S ΩD) H
    (fun q => retainedDivergenceLiftTranspose ΩD (H q)) (fun q => retainedConstraintQuadraticL ΩD (V q))
    D A hV hJ hD (retainedTripleLift_analyticAt hG ΩD hH)
    (retainedTripleLiftTranspose_analyticAt ΩD (retainedTripleLift_analyticAt hG ΩD hH))
    (fun q ν => retainedTripleLift_mem hG ΩD (op q) ν) hQ hVlie
end

end CoreLean.WalkLocal
