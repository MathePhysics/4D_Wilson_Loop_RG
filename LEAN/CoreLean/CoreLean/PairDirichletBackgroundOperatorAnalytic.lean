import CoreLean.PairDirichletQuadraticAnalytic
import CoreLean.PairDirichletG1Analytic
import CoreLean.PropagatorsCorAnalyticWide

/-! Holomorphy of the supported corrections with a varying background. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkBridge
  ConcretePairing PairConcrete BlockFormDirichlet SFBounds SFAnalytic CompressedInverse
  BlockFormDirichlet.LayerBump MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "LayerFields" => LBond S → Mat
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U
set_option quotPrecheck false in
local notation "data[" S "," U "," J "," ΩD "]" =>
  (⟨fun _ => True, logM, U, J, 1, SeqDom.ef S ⁻¹' ΩD⟩ : Data S N)
set_option quotPrecheck false in
local notation "layerUnit[" S "," hG "," ΩD "," U "," F "]" =>
  IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG)
    (retainedLayerGreenKernel hG U F (ΩD := ΩD)))

/-- Applying a pointwise analytic linear-map family to an analytic input
is analytic when the domain of the linear maps is finite dimensional. -/
theorem analyticAt_linearMap_apply {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    {T : E → V →ₗ[ℂ] W} {f : E → V} {p₀ : E}
    (hT : ∀ v, AnalyticAt ℂ (fun p => T p v) p₀) (hf : AnalyticAt ℂ f p₀) :
    AnalyticAt ℂ (fun p => T p (f p)) p₀ := by
  let b := Module.finBasis ℂ V
  have he (p : E) : T p (f p) = ∑ i, b.repr (f p) i • T p (b i) := by
    calc
      _ = T p (∑ i, b.repr (f p) i • b i) :=
        congrArg (T p) (b.sum_repr (f p)).symm
      _ = _ := by simp only [map_sum, map_smul]
  simp only [he]
  refine Finset.analyticAt_fun_sum _ fun i _ => ?_
  have h := ((b.coord i).toContinuousLinearMap.analyticAt _).comp_of_eq hf rfl
  exact h.smul (hT (b i))

private theorem analyticAt_of_bilinear_coordinates {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    (B : LinearMap.BilinForm ℂ V) (hB : B.Nondegenerate)
    {f : E → V} {p₀ : E} (hf : ∀ v, AnalyticAt ℂ (fun p => B (f p) v) p₀) :
    AnalyticAt ℂ f p₀ := by
  let b := Module.finBasis ℂ V
  let db := B.dualBasis hB b
  have he (p : E) : f p = ∑ i, B (f p) (b i) • db i := by
    apply (B.toDual hB).injective
    apply b.ext
    intro j
    change B (f p) (b j) = B (∑ i, B (f p) (b i) • db i) (b j)
    have hd (i) : B (db i) (b j) = if j = i then 1 else 0 :=
      LinearMap.BilinForm.apply_dualBasis_left hB b i j
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      hd, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hSum : AnalyticAt ℂ (fun p => ∑ i, B (f p) (b i) • db i) p₀ :=
    Finset.analyticAt_fun_sum _ fun i _ => (hf (b i)).smul analyticAt_const
  exact hSum.congr (Filter.Eventually.of_forall fun p => (he p).symm)

private theorem QseqStar_background_analyticAt {U : E → Config N (SequenceAverages.N0 S)} {p₀ : E}
    (hQ : ∀ A : Forms, AnalyticAt ℂ (fun p => Q[U p] A) p₀) (ν : LayerFields) :
    AnalyticAt ℂ (fun p => Qs[U p] ν) p₀ := by
  unfold SequenceAverages.QseqStar pairLB
  exact transpose_analyticAt _ _ _ hQ analyticAt_const

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- The retained layer inverse is analytic when the background average
and fine Green operator are analytic. -/
theorem retainedLayerInverseL_background_analyticAt {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) {U : E → Config N (SequenceAverages.N0 S)}
    {F : E → Module.End ℂ Forms} {p₀ : E}
    (hQ : ∀ A : Forms, AnalyticAt ℂ (fun p => Q[U p] A) p₀)
    (hF : ∀ A : Forms, AnalyticAt ℂ (fun p => F p A) p₀)
    (hUnit : layerUnit[S,hG,ΩD,U p₀,F p₀])
    (ν : LayerFields) :
    AnalyticAt ℂ (fun p => retainedLayerInverseL hG ΩD (U p) (F p) ν) p₀ := by
  classical
  let R := retainedLayerBonds S ΩD
  let H := L2 R (lieCE hG)
  let T (p : E) : Module.End ℂ H :=
    kerLin (ι := R) (V := lieCE hG) (retainedLayerGreenKernel hG (U p) (F p) (ΩD := ΩD))
  let toH := retainedLayerScaleL hG (ΩD := ΩD) ∘ₗ retainedLayerRestrictL ΩD
  let fromH := retainedLayerExtendL ΩD ∘ₗ retainedLayerUnscaleL hG
  have hT (v : H) : AnalyticAt ℂ (fun p => T p v) p₀ := by
    let u := extendLayerData S (retainedLayerUnscale hG v)
    let x (p : E) := Qs[U p] u
    have hx : AnalyticAt ℂ x p₀ := QseqStar_background_analyticAt hQ u
    have hy := clm_apply_analyticAt (eclm_analyticAt hF) hx
    have hz := analyticAt_linearMap_apply hQ hy
    have he (p : E) : T p v = toH (Q[U p] (F p (x p))) := by
      apply PiLp.ext
      intro b
      exact retainedLayerGreenKernel_apply hG (U p) (F p) v b
    exact ((toH.toContinuousLinearMap.analyticAt _).comp_of_eq hz rfl).congr
      (Filter.Eventually.of_forall fun p => (he p).symm)
  have hCorner : IsUnit (ckern (1 : Module.End ℂ H) (T p₀)) := by
    simpa only [ckern, one_mul, mul_one, sub_self, add_zero] using hUnit
  have hInv := cinv_analyticAt (1 : Module.End ℂ H) hT hCorner (toH ν)
  simp only [cinv_one] at hInv
  exact (fromH.toContinuousLinearMap.analyticAt _).comp_of_eq hInv rfl

/-- The layer response of an analytic fine Green operator is analytic
at every invertible retained kernel. -/
theorem retainedLayerLift_background_analyticAt {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) {U : E → Config N (SequenceAverages.N0 S)}
    {F : E → Module.End ℂ Forms} {p₀ : E}
    (hQ : ∀ A : Forms, AnalyticAt ℂ (fun p => Q[U p] A) p₀)
    (hF : ∀ A : Forms, AnalyticAt ℂ (fun p => F p A) p₀)
    (hUnit : layerUnit[S,hG,ΩD,U p₀,F p₀])
    (ν : LayerFields) :
    AnalyticAt ℂ (fun p => F p (Qs[U p] (retainedLayerInverseL hG ΩD (U p) (F p) ν))) p₀ := by
  have hL := retainedLayerInverseL_background_analyticAt hG ΩD hQ hF hUnit ν
  have hQs := analyticAt_linearMap_apply (QseqStar_background_analyticAt hQ) hL
  exact clm_apply_analyticAt (eclm_analyticAt hF) hQs

/-- The covariant divergence is analytic in the links and in the input field. -/
theorem Ds1L_background_analyticAt {U : E → Config N (SequenceAverages.N0 S)}
    {A : E → Forms} {p₀ : E}
    (hU : ∀ i x, AnalyticAt ℂ (fun p => (U p i x : Mat)) p₀) (hA : AnalyticAt ℂ A p₀) :
    AnalyticAt ℂ (fun p => Ds1L (aC S) (U p) (A p)) p₀ := by
  refine pi_analyticAt fun x => ?_
  simp only [Ds1L_apply, Ds1]
  exact Finset.analyticAt_fun_sum _ fun i _ => Dbw_analyticAt_of_links (aC S) hU
    (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA i)) i x

/-- The covariant gradient is analytic in the links and in the input field. -/
theorem D0L_background_analyticAt {U : E → Config N (SequenceAverages.N0 S)}
    {f : E → Scalars} {p₀ : E}
    (hU : ∀ i x, AnalyticAt ℂ (fun p => (U p i x : Mat)) p₀) (hf : AnalyticAt ℂ f p₀) :
    AnalyticAt ℂ (fun p => D0L (aC S) (U p) (f p)) p₀ :=
  analyticAt_pi_iff.2 fun i => pi_analyticAt (Dfw_analyticAt_of_links (aC S) hU (analyticAt_pi_iff.1 hf) i)

private theorem symOp_background_analyticAt {β : E → LinearMap.BilinForm ℂ Forms} {p₀ : E}
    (hβ : ∀ A B : Forms, AnalyticAt ℂ (fun p => β p A B) p₀) (A : Forms) :
    AnalyticAt ℂ (fun p => symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S))
      (β p) A) p₀ := by
  refine analyticAt_of_bilinear_coordinates _ (pairForm1_nondegenerate (a0_pos S)) fun B => ?_
  simp only [symOp_spec]
  have hHalf : AnalyticAt ℂ (fun _ : E => (2 : ℂ)⁻¹) p₀ := analyticAt_const
  exact hHalf.fun_mul ((hβ A B).add (hβ B A))

private theorem brk_analyticAt {f g : E → Mat} {p₀ : E}
    (hf : AnalyticAt ℂ f p₀) (hg : AnalyticAt ℂ g p₀) :
    AnalyticAt ℂ (fun p => brk (f p) (g p)) p₀ :=
  (hf.fun_mul hg).sub (hg.fun_mul hf)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
-- Analyticity of the gauge defect follows by pairing the two defect terms with the current.
/-- The concrete first-order correction is analytic under simultaneous
variation of the background links and the current. -/
theorem dirichletDeltaPi_background_analyticAt {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) {U : E → Config N (SequenceAverages.N0 S)}
    {J : E → Forms} {p₀ : E}
    (hU : ∀ i x, AnalyticAt ℂ (fun p => (U p i x : Mat)) p₀) (hJ : AnalyticAt ℂ J p₀)
    (hGp : ∀ f : Scalars, AnalyticAt ℂ
      (fun p => Gp S hG (fun _ => True) logM (U p) 1 (S.ef ⁻¹' ΩD) f) p₀)
    (hR : ∀ f : Scalars, AnalyticAt ℂ
      (fun p => RsD S hG (fun _ => True) logM (U p) 1 (S.ef ⁻¹' ΩD) f) p₀)
    (A : Forms) :
    AnalyticAt ℂ (fun p => dirichletDeltaPi S hG data[S,U p,J p,ΩD] A) p₀ := by
  let Λ (p : E) := dirichletGaugeFunction S hG data[S,U p,J p,ΩD]
  have hΛ (A : Forms) : AnalyticAt ℂ (fun p => Λ p A) p₀ := by
    have hDs := Ds1L_background_analyticAt hU
      (show AnalyticAt ℂ (fun _ : E => A) p₀ from analyticAt_const)
    have h := analyticAt_linearMap_apply hGp (analyticAt_linearMap_apply hR hDs)
    exact h
  let β (p : E) : LinearMap.BilinForm ℂ Forms :=
    ((defect1 (U p)).compl₁₂ (Λ p) LinearMap.id +
      (defect3 (aC S) (U p)).compl₁₂ (Λ p) (Λ p)).compr₂ ((pairForm1 (aC S)).flip (J p))
  have hβ (A B : Forms) : AnalyticAt ℂ (fun p => β p A B) p₀ := by
    have hDefect₁ : AnalyticAt ℂ (fun p => defect1 (U p) (Λ p A) B) p₀ := by
      refine analyticAt_pi_iff.2 fun i => pi_analyticAt fun x => ?_
      change AnalyticAt ℂ (fun p =>
        Complex.I • brk (Λ p A x) (B i x) -
          Complex.I • brk (B i x) (Ad (U p i x) (Λ p A (x + unit _ i)))) p₀
      exact ((brk_analyticAt (analyticAt_pi_iff.1 (hΛ A) x) analyticAt_const).fun_const_smul).sub
        ((brk_analyticAt analyticAt_const
          (Ad_analyticAt (hU i x) (analyticAt_pi_iff.1 (hΛ A) _))).fun_const_smul)
    have hDefect₃ : AnalyticAt ℂ (fun p => defect3 (aC S) (U p) (Λ p A) (Λ p B)) p₀ := by
      have hD := D0L_background_analyticAt hU (hΛ B)
      refine analyticAt_pi_iff.2 fun i => pi_analyticAt fun x => ?_
      change AnalyticAt ℂ (fun p => -(Complex.I • brk (Λ p A x) (D0L (aC S) (U p) (Λ p B) i x))) p₀
      exact ((brk_analyticAt (analyticAt_pi_iff.1 (hΛ A) x)
        (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hD i) x)).fun_const_smul).neg
    have hPair := pairForm1_analyticAt (S := S) (hDefect₁.add hDefect₃) hJ
    exact hPair.congr (Filter.Eventually.of_forall fun p => rfl)
  exact symOp_background_analyticAt hβ A

set_option maxRecDepth 4096 in
/-- The supported quadratic correction is analytic in its quadratic
coefficient and its transposed current. -/
theorem dirichletDelta2_background_analyticAt {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) {U : E → Config N (SequenceAverages.N0 S)}
    {J : E → Forms} {p₀ : E}
    (hC2 : ∀ A B : Forms, AnalyticAt ℂ (fun p => C2 S (fun _ => True) logM (U p) A B) p₀)
    (hμ : AnalyticAt ℂ (fun p => dirichletHpiTransposeCurrent hG ΩD (U p) (J p)) p₀)
    (A : Forms) : AnalyticAt ℂ (fun p => dirichletDelta2 hG ΩD (U p) (J p) A) p₀ := by
  refine symOp_background_analyticAt (β := fun p => (C2 S (fun _ => True) logM (U p)).compr₂
    ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG ΩD (U p) (J p)))) (fun B C => ?_) A
  have hPair := wpair_analyticAt (fun c : LBond S => ((c.ac ^ 4 : ℝ) : ℂ)) hμ (hC2 B C)
  exact hPair.fun_const_smul (c := (2 : ℂ))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
/-- The corrected Green operators and their lifts are jointly analytic along
analytic families of backgrounds and currents at which the four inverses exist. -/
theorem dirichlet_corrected_background_analyticAt {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) {U : E → Config N (SequenceAverages.N0 S)}
    {J : E → Forms} {p₀ : E}
    (hU : ∀ i x, AnalyticAt ℂ (fun p => (U p i x : Mat)) p₀) (hJ : AnalyticAt ℂ J p₀)
    (hQ : ∀ A : Forms, AnalyticAt ℂ (fun p => Q[U p] A) p₀)
    (hGp : ∀ f : Scalars, AnalyticAt ℂ
      (fun p => Gp S hG (fun _ => True) logM (U p) 1 (S.ef ⁻¹' ΩD) f) p₀)
    (hR : ∀ f : Scalars, AnalyticAt ℂ
      (fun p => RsD S hG (fun _ => True) logM (U p) 1 (S.ef ⁻¹' ΩD) f) p₀)
    (hC2 : ∀ A B : Forms, AnalyticAt ℂ (fun p => C2 S (fun _ => True) logM (U p) A B) p₀) :
    let d (p : E) := data[S,U p,J p,ΩD]
    let P := piF1 hG (S.ef ⁻¹' ΩD)
    IsUnit (ckern P (DeltaAD S hG (d p₀).inN logM (U p₀) 1 (d p₀).ΩD (aC_ne S) -
      dirichletDeltaPi S hG (d p₀))) →
    layerUnit[S,hG,ΩD,U p₀,dirichletGpi S hG (d p₀)] →
    IsUnit (ckern P (dirichletG1Operator hG ΩD (U p₀) (J p₀))) →
    layerUnit[S,hG,ΩD,U p₀,dirichletG1 hG ΩD (U p₀) (J p₀)] →
    (∀ A : Forms, AnalyticAt ℂ (fun p => dirichletGpi S hG (d p) A) p₀) ∧
    (∀ ν : LayerFields, AnalyticAt ℂ (fun p => dirichletHpi hG ΩD (U p) (J p) ν) p₀) ∧
    (∀ A : Forms, AnalyticAt ℂ (fun p => dirichletG1 hG ΩD (U p) (J p) A) p₀) ∧
    ∀ ν : LayerFields, AnalyticAt ℂ (fun p => dirichletH1 hG ΩD (U p) (J p) ν) p₀ := by
  intro d P hUnitπ hUnitYπ hUnit₁ hUnitY₁
  have hΔ (A : Forms) := DeltaAD_analyticAt_of_constituents S hG (S.ef ⁻¹' ΩD) hU hR
    (constraintOp_analyticAt_of_average S hQ 1) A
  have hΔπ := dirichletDeltaPi_background_analyticAt hG ΩD hU hJ hGp hR
  let Tπ (p : E) := DeltaAD S hG (d p).inN logM (U p) 1 (d p).ΩD (aC_ne S) -
    dirichletDeltaPi S hG (d p)
  have hTπ (A : Forms) : AnalyticAt ℂ (fun p => Tπ p A) p₀ := (hΔ A).sub (hΔπ A)
  have hπ (A : Forms) : AnalyticAt ℂ (fun p => dirichletGpi S hG (d p) A) p₀ :=
    cinv_analyticAt P hTπ hUnitπ A
  have hHπ (ν : LayerFields) : AnalyticAt ℂ (fun p => dirichletHpi hG ΩD (U p) (J p) ν) p₀ :=
    retainedLayerLift_background_analyticAt hG ΩD hQ hπ hUnitYπ ν
  have hμ : AnalyticAt ℂ (fun p => dirichletHpiTransposeCurrent hG ΩD (U p) (J p)) p₀ :=
    layer_transpose_analyticAt hHπ hJ
  have hΔ₂ := dirichletDelta2_background_analyticAt hG ΩD hC2 hμ
  have hPcal (A : Forms) : AnalyticAt ℂ (fun p => dirichletPcal hG (d p) A) p₀ := by
    have hDs := Ds1L_background_analyticAt hU
      (show AnalyticAt ℂ (fun _ : E => A) p₀ from analyticAt_const)
    have hΛ := analyticAt_linearMap_apply hGp (analyticAt_linearMap_apply hR hDs)
    exact analyticAt_const.sub (D0L_background_analyticAt hU hΛ)
  have hPcalT (A : Forms) : AnalyticAt ℂ (fun p => dirichletPcalT hG (d p) A) p₀ := by
    have hDs := Ds1L_background_analyticAt hU
      (show AnalyticAt ℂ (fun _ : E => A) p₀ from analyticAt_const)
    have hΛ := analyticAt_linearMap_apply hR (analyticAt_linearMap_apply hGp hDs)
    exact analyticAt_const.sub (D0L_background_analyticAt hU hΛ)
  have hΔ₂π (A : Forms) : AnalyticAt ℂ (fun p => dirichletDelta2pi hG ΩD (U p) (J p) A) p₀ :=
    (analyticAt_linearMap_apply hPcalT (analyticAt_linearMap_apply hΔ₂ (hPcal A)) :
      AnalyticAt ℂ (fun p => dirichletPcalT hG (d p)
        (dirichletDelta2 hG ΩD (U p) (J p) (dirichletPcal hG (d p) A))) p₀)
  have hT₁ (A : Forms) : AnalyticAt ℂ (fun p => dirichletG1Operator hG ΩD (U p) (J p) A) p₀ :=
    (hΔ A).sub ((hΔπ A).add (hΔ₂π A))
  have hG1 (A : Forms) : AnalyticAt ℂ (fun p => dirichletG1 hG ΩD (U p) (J p) A) p₀ :=
    cinv_analyticAt P hT₁ hUnit₁ A
  exact ⟨hπ, hHπ, hG1, retainedLayerLift_background_analyticAt hG ΩD hQ hG1 hUnitY₁⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4200000 in
/-- On the retained wide Dirichlet chart all four corrected operators are
jointly analytic in the background and current wherever their fine and
layer inverses exist. -/
theorem dirichlet_corrected_background_analyticAt_of_wide_regular (G : GaugeGroup N)
    (hGc : IsClosed G.mats) (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ))
    (L : ℕ) (hL : 3 ≤ L) {a_sf : ℝ} (ha_sf : 0 < a_sf) :
    ∃ m : ℕ, ∃ a : ℝ, 0 < a ∧ a ≤ a_sf ∧
      ∀ S : SeqDom, S.L = L → m ≤ S.mM → 21 * S.L ≤ S.R →
        10 * S.L ^ S.mM < S.L ^ S.mT →
        (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
        ∀ ΩD : Set (Tor (ellT S.L S.mT)),
          (∀ (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R), GridDirichlet S hM hR ΩD) →
          WideDom S (S.ef ⁻¹' ΩD) →
          ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
            LatticeKappa.IsGField G U →
            S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
          ∀ (X : Form1 N (SequenceAverages.N0 S)),
            (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
          ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
            (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
          ∀ J : Form1 N (SequenceAverages.N0 S),
          let V (p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) :=
            AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p.1)
          let d (p : Form1 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)) := data[S,V p,p.2,ΩD]
          let p₀ := (X, J)
          let P := piF1 hG (S.ef ⁻¹' ΩD)
          IsUnit (ckern P (DeltaAD S hG (d p₀).inN logM (V p₀) 1 (d p₀).ΩD (aC_ne S) -
            dirichletDeltaPi S hG (d p₀))) →
          layerUnit[S,hG,ΩD,V p₀,dirichletGpi S hG (d p₀)] →
          IsUnit (ckern P (dirichletG1Operator hG ΩD (V p₀) J)) →
          layerUnit[S,hG,ΩD,V p₀,dirichletG1 hG ΩD (V p₀) J] →
          (∀ A : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun p => dirichletGpi S hG (d p) A) p₀) ∧
          (∀ ν : LBond S → Mat, AnalyticAt ℂ (fun p => dirichletHpi hG ΩD (V p) p.2 ν) p₀) ∧
          (∀ A : Form1 N (SequenceAverages.N0 S), AnalyticAt ℂ (fun p => dirichletG1 hG ΩD (V p) p.2 A) p₀) ∧
          ∀ ν : LBond S → Mat, AnalyticAt ℂ (fun p => dirichletH1 hG ΩD (V p) p.2 ν) p₀ := by
  obtain ⟨m, aG, haG, haGsf, hScalars⟩ :=
    retained_propagators_analyticAt_of_wide_regular G hGc hG hconn L hL ha_sf
  obtain ⟨aQ, haQ, hQseq⟩ := Qseq_analyticAt_of_wide_regular G hGc L hL
  obtain ⟨aC2, haC2, hC2wide⟩ := C2_background_analyticAt_of_wide_regular G hGc L hL
  refine ⟨m, min aG (min aQ aC2), lt_min haG (lt_min haQ haC2), (min_le_left _ _).trans haGsf, ?_⟩
  intro S hSL hm hR hSize hn ΩD hGrid hWide U α₀ hα₀ hU hReg X hXlie α₁ hα₁ hX hSmall J
  have hGsize := hSmall.trans (min_le_left _ _)
  have hQsize := (hSmall.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hCsize := (hSmall.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hScalar := hScalars S hSL hm hR hSize ΩD hGrid hWide U α₀ hα₀ hU hReg X hXlie α₁ hα₁ hX hGsize
  have hQ := hQseq S hSL hR hn hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hQsize
  have hC2 := hC2wide S hSL hR hn hWide U α₀ hα₀ hU hReg X α₁ hα₁ hX hCsize
  let F := Form1 N (SequenceAverages.N0 S)
  let V (p : F × F) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p.1)
  have hFst : AnalyticAt ℂ (Prod.fst : F × F → F) (X, J) := analyticAt_fst
  have hSnd : AnalyticAt ℂ (Prod.snd : F × F → F) (X, J) := analyticAt_snd
  have hV (i) (x) : AnalyticAt ℂ (fun p => (V p i x : Mat)) (X, J) := by
    have h := (truncated_moveC_analyticAt S (S.ef ⁻¹' ΩD) U X i x).comp hFst
    exact h
  have hQ' (A : F) : AnalyticAt ℂ (fun p => Qseq S (fun _ => True) logM (V p) A) (X, J) := by
    have h := (hQ A).comp hFst
    exact h
  have hGp' (f : Form0 N (SequenceAverages.N0 S)) : AnalyticAt ℂ
      (fun p => Gp S hG (fun _ => True) logM (V p) 1 (S.ef ⁻¹' ΩD) f) (X, J) := by
    have h := (hScalar.1 f).comp hFst
    exact h
  have hR' (f : Form0 N (SequenceAverages.N0 S)) : AnalyticAt ℂ
      (fun p => RsD S hG (fun _ => True) logM (V p) 1 (S.ef ⁻¹' ΩD) f) (X, J) := by
    have h := (hScalar.2.2.2.1 f).comp hFst
    exact h
  have hC2' (A B : F) : AnalyticAt ℂ (fun p => C2 S (fun _ => True) logM (V p) A B) (X, J) := by
    refine analyticAt_pi_iff.2 fun c => ?_
    have h := (hC2 A B c).comp hFst
    exact h
  exact dirichlet_corrected_background_analyticAt (U := V) hG ΩD hV hSnd hQ' hGp' hR' hC2'

end

end CoreLean.WalkLocal
