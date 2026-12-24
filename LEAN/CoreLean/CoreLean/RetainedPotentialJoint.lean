module

public import CoreLean.RetainedPotentialCubic
public import CoreLean.RetainedPairOperatorsAnalytic
public import CoreLean.RetainedComplexCurrentProjectionAnalytic

@[expose] public section

/-! Joint holomorphy of the physical potentials and their trace derivatives. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete BlockFormDirichlet LayerBump
  SFBounds SFAnalytic RelativeAverage
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" ΩD "]" => (retainedLayerBonds S ΩD → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "V[" A "]" => landauValueNorm (fun _ => 1) (-1) A

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {p₀ : E}

omit [NeZero N] in
private theorem retainedPotential_action_of_links {U : E → Cfg}
    (hU : ∀ i x, AnalyticAt ℂ (fun p => (U p i x : Mat)) p₀) :
    AnalyticAt ℂ (fun p => action (U p)) p₀ := by
  simp only [action]
  refine Finset.analyticAt_fun_sum _ fun x _ =>
    Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ => ?_
  by_cases hij : i < j
  · simp only [ite_eq_left hij,actionTerm]
    exact analyticAt_const.sub (ntr_analyticAt (reW_analyticAt (hol_analyticAt U hU (plaqPath i j x))))
  · simpa only [ite_eq_right hij] using (analyticAt_const : AnalyticAt ℂ (fun _ : E => (0 : ℂ)) p₀)

omit [NeZero N] in
private theorem retainedPotential_pair_of_family {A B : E → Forms}
    (hA : AnalyticAt ℂ A p₀) (hB : AnalyticAt ℂ B p₀) :
    AnalyticAt ℂ (fun p => pair1 (aC S) (A p) (B p)) p₀ := by
  let P := pairL (N := N) (n := SequenceAverages.N0 S) (aC S)
  exact (P.analyticAt_bilinear (A p₀,B p₀)).comp (f := fun p : E => (A p,B p)) (hA.prod hB)

theorem retainedPotential_V0_of_family (hG : G.LieInput) {U : E → Cfg} {A : E → Forms}
    (hU : ∀ i x, AnalyticAt ℂ (fun p => (U p i x : Mat)) p₀) (hA : AnalyticAt ℂ A p₀) :
    AnalyticAt ℂ (fun p => V0 (aC S) hG (U p) (A p)) p₀ := by
  have hMove (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun p => (expMul (aC S) (A p) (U p) i x : Mat)) p₀ := by
    let I : Cfg := fun _ _ => 1
    have ha : AnalyticAt ℂ (fun p => aC S • A p) p₀ := hA.fun_const_smul
    have hExp := (moveC_analyticAt I (aC S • A p₀) i x).comp (f := fun p => aC S • A p) ha
    have hv := hExp.fun_mul (hU i x)
    refine hv.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.comp_apply,I,AverageHolo.moveC,Units.val_mul,Units.val_one,mul_one,expMul,
      Pi.smul_apply,smul_smul]
  have hJ := RetainedVariational.complexCurrent_analyticAt_of_links S hG U p₀ hU
  have hΔ : ∀ B : Forms, AnalyticAt ℂ (fun p => hessLin (aC S) hG (aC_ne S) (U p) B) p₀ :=
    fun B => analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (hessOp_analyticAt_of_links hG (aC S) hU B i)
  have hΔA := analyticAt_linearMap_apply hΔ hA
  have hL := retainedPotential_pair_of_family hA hJ
  have hHalf : AnalyticAt ℂ (fun _ : E => (1 / 2 : ℂ)) p₀ := analyticAt_const
  have hQ := hHalf.fun_mul (retainedPotential_pair_of_family hA hΔA)
  exact (((retainedPotential_action_of_links hMove).sub
    (retainedPotential_action_of_links hU)).sub hL).sub hQ

private theorem retainedPotential_Vpot_of_family (hG : G.LieInput) (ΩD : Set Torus)
    {U : E → Cfg} {J A : E → Forms} (D : E → Forms → Rows[ΩD]) {Δ : E → Module.End ℂ Forms}
    (hU : ∀ i x, AnalyticAt ℂ (fun p => (U p i x : Mat)) p₀) (hJ : AnalyticAt ℂ J p₀)
    (hA : AnalyticAt ℂ A p₀) (hR : AnalyticAt ℂ (fun p => D p (A p)) p₀)
    (hC₂ : ∀ B C : Forms, AnalyticAt ℂ (fun p => retainedConstraintQuadratic ΩD (U p) B C) p₀)
    (hH : ∀ ν : Rows[ΩD], AnalyticAt ℂ (fun p => retainedLinearisingHpi hG ΩD (U p) (J p) ν) p₀)
    (hΔ : ∀ B : Forms, AnalyticAt ℂ (fun p => Δ p B) p₀) :
    AnalyticAt ℂ (fun p => Vpot (aC S) hG (U p) (J p) (retainedLinearisingHpi hG ΩD (U p) (J p))
      (D p) (fun W => D p W - retainedConstraintQuadratic ΩD (U p) W W) (Δ p) (A p)) p₀ := by
  let Q (p : E) := retainedConstraintQuadraticL ΩD (U p)
  have hQA (B : Forms) : AnalyticAt ℂ (fun p => Q p (A p) B) p₀ := by
    let P (p : E) : Forms →ₗ[ℂ] Rows[ΩD] := ((Q p).flip B).toLinearMap
    exact analyticAt_linearMap_apply (T := P) (fun C => hC₂ C B) hA
  have hQAA : AnalyticAt ℂ (fun p => Q p (A p) (A p)) p₀ :=
    analyticAt_linearMap_apply (T := fun p => (Q p (A p)).toLinearMap) hQA hA
  have hHR := analyticAt_linearMap_apply hH hR
  have hHR₃ := analyticAt_linearMap_apply hH (hR.sub hQAA)
  have hΔHR := analyticAt_linearMap_apply hΔ hHR
  have h₁ := (retainedPotential_pair_of_family hHR₃ hJ).neg
  have h₂ := retainedPotential_pair_of_family hA hΔHR
  have h₃ : AnalyticAt ℂ (fun p => (1 / 2 : ℂ) * pair1 (aC S)
      (retainedLinearisingHpi hG ΩD (U p) (J p) (D p (A p)))
      (Δ p (retainedLinearisingHpi hG ΩD (U p) (J p) (D p (A p))))) p₀ :=
    analyticAt_const.fun_mul (retainedPotential_pair_of_family hHR hΔHR)
  have h₄ := retainedPotential_V0_of_family hG hU (hA.sub hHR)
  exact ((h₁.sub h₂).add h₃).add h₄

/-- The two physical scalar potentials are analytic along an analytic
family of their actual coefficients and linearising values. -/
theorem retainedPotential_scalars_of_family (hG : G.LieInput) (ΩD : Set Torus)
    {U : E → Cfg} {J A : E → Forms} (D : E → Forms → Rows[ΩD])
    (hU : ∀ i x, AnalyticAt ℂ (fun p => (U p i x : Mat)) p₀) (hJ : AnalyticAt ℂ J p₀)
    (hA : AnalyticAt ℂ A p₀) (hD : AnalyticAt ℂ (fun p => D p (A p)) p₀)
    (hC₂ : ∀ B C : Forms, AnalyticAt ℂ (fun p => retainedConstraintQuadratic ΩD (U p) B C) p₀)
    (hH : ∀ ν : Rows[ΩD], AnalyticAt ℂ (fun p => retainedLinearisingHpi hG ΩD (U p) (J p) ν) p₀)
    (hΔ' : ∀ B : Forms, AnalyticAt ℂ (fun p =>
      dirichletDeltaPi S hG (retainedFunctionalData ΩD (U p) (J p)) B) p₀) :
    AnalyticAt ℂ (fun p => retainedPotential hG ΩD (U p) (J p) (D p) (A p)) p₀ ∧
    AnalyticAt ℂ (fun p => retainedPotentialPi hG ΩD (U p) (J p) (D p) (A p)) p₀ := by
  let Δ (p : E) := hessLin (aC S) hG (aC_ne S) (U p)
  let Δπ (p : E) := Δ p - dirichletDeltaPi S hG (retainedFunctionalData ΩD (U p) (J p))
  have hΔ (B : Forms) : AnalyticAt ℂ (fun p => Δ p B) p₀ :=
    analyticAt_pi_iff.2 fun i => analyticAt_pi_iff.2 (hessOp_analyticAt_of_links hG (aC S) hU B i)
  have hΔπ (B : Forms) : AnalyticAt ℂ (fun p => Δπ p B) p₀ := (hΔ B).sub (hΔ' B)
  constructor
  · unfold retainedPotential
    exact retainedPotential_Vpot_of_family (U := U) (J := J) (A := A) (Δ := Δ)
      hG ΩD D hU hJ hA hD hC₂ hH hΔ
  · unfold retainedPotentialPi
    exact retainedPotential_Vpot_of_family (U := U) (J := J) (A := A) (Δ := Δπ)
      hG ΩD D hU hJ hA hD hC₂ hH hΔπ

end Family

/-- The physical gradient is holomorphic also in the parameters
when its scalar potential is jointly holomorphic. -/
theorem retainedPotentialGradient_joint_analytic (hG : G.LieInput) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E × Lie[hG] → ℂ} {p₀ : E} {A₀ : Lie[hG]}
    (hf : AnalyticAt ℂ f (p₀,A₀)) :
    AnalyticAt ℂ (fun q : E × Lie[hG] => retainedPotentialGradient hG (fun A => f (q.1,A)) q.2) (p₀,A₀) := by
  let L := retainedPotentialGradientL (S := S) hG
  have hD := partial_fderiv_joint_analyticAt hf
  have hL : AnalyticAt ℂ (fun Λ : (Lie[hG] →L[ℂ] ℂ) => L Λ)
      (fderiv ℂ (fun A => f (p₀,A)) A₀) :=
    ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := Lie[hG] →L[ℂ] ℂ) (F := Forms) L _
  have h := hL.comp (f := fun q : E × Lie[hG] => fderiv ℂ (fun A => f (q.1,A)) q.2) hD
  exact h.congr (Filter.Eventually.of_forall fun q =>
    retainedPotentialGradientL_apply hG (fun A => f (q.1,A)) q.2)

private theorem retainedPotential_lift_chart (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    {γ δ B : ℝ} {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ}
    (hLandau : RetainedLandauOperatorsAt hG ΩD U X J γ δ B Bβ Bmix) (ν : Rows[ΩD]) :
    AnalyticAt ℂ (fun p : Forms × Forms => retainedLinearisingHpi hG ΩD
      (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p.1)) p.2 ν) (X,J) := by
  obtain ⟨_,_,_,_,_,_,hLift,_⟩ := hLandau.1
  change AnalyticAt ℂ (fun p : Forms × Forms => dirichletHpi hG ΩD
    (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p.1)) p.2 (retainedLayerExtendL ΩD ν)) (X,J)
  rw [retainedLayerExtendL_eq ΩD ν]
  exact (hLift (extendLayerData S ν)).1

private theorem retainedPotential_correction_chart (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    {γ δ B : ℝ} {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ}
    (hLandau : RetainedLandauOperatorsAt hG ΩD U X J γ δ B Bβ Bmix) (A : Forms) :
    AnalyticAt ℂ (fun p : Forms × Forms => dirichletDeltaPi S hG
      (retainedFunctionalData ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p.1)) p.2) A) (X,J) := by
  obtain ⟨_,_,_,_,_,hCorrection,_,_⟩ := hLandau.1
  exact (hCorrection A).2.2.1

private theorem retainedPotential_quadratic_chart (ΩD : Set Torus) (U : Cfg) (X : Forms)
    (hAverage : RetainedPairAverageAnalytic ΩD U X) (B C : Forms) :
    AnalyticAt ℂ (fun p : Forms => retainedConstraintQuadratic ΩD
      (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) p)) B C) X := by
  let L := (retainedLayerRestrictL (N := N) ΩD).toContinuousLinearMap
  exact (L.analyticAt _).comp (hAverage.quadratic B C)

/-- The two physical scalar potentials in a parametrised retained chart. -/
def retainedPotentialFamily (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) {E : Type*}
    (Xf Jf : E → Forms) (Df : E × Forms → Rows[ΩD]) (q : E × Lie[hG]) : ℂ :=
  retainedPotential hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (Xf q.1)))
    (Jf q.1) (fun A => Df (q.1,A)) q.2.val

def retainedPotentialPiFamily (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) {E : Type*}
    (Xf Jf : E → Forms) (Df : E × Forms → Rows[ΩD]) (q : E × Lie[hG]) : ℂ :=
  retainedPotentialPi hG ΩD (AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (Xf q.1)))
    (Jf q.1) (fun A => Df (q.1,A)) q.2.val

private theorem retained_potentials_joint_values (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    {γ δ B : ℝ} {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ}
    (hLandau : RetainedLandauOperatorsAt hG ΩD U X J γ δ B Bβ Bmix)
    (hAverage : RetainedPairAverageAnalytic ΩD U X)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p₀ : E) (Xf Jf : E → Forms) (hX₀ : Xf p₀ = X) (hJ₀ : Jf p₀ = J)
    (hX : AnalyticAt ℂ Xf p₀) (hJ : AnalyticAt ℂ Jf p₀)
    (Df : E × Forms → Rows[ΩD]) (A₀ : Lie[hG]) (hDf : AnalyticAt ℂ Df (p₀,A₀.val)) :
    AnalyticAt ℂ (retainedPotentialFamily hG ΩD U Xf Jf Df) (p₀,A₀) ∧
    AnalyticAt ℂ (retainedPotentialPiFamily hG ΩD U Xf Jf Df) (p₀,A₀) := by
  let F := ↥(Lie[hG])
  let p : E × F := (p₀,A₀)
  let Xq (q : E × F) := Xf q.1
  let Uq (q : E × F) := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (Xq q))
  let Jq (q : E × F) := Jf q.1
  let Aq (q : E × F) : Forms := q.2.val
  let Rq (q : E × F) := Df (q.1,Aq q)
  have hp₁ : AnalyticAt ℂ (fun q : E × F => q.1) p := analyticAt_fst
  have hp₂ : AnalyticAt ℂ (fun q : E × F => q.2) p := analyticAt_snd
  have hAq : AnalyticAt ℂ Aq p := ((lieForms hG).subtypeL.analyticAt A₀).comp hp₂
  have hRq : AnalyticAt ℂ Rq p := hDf.comp (f := fun q : E × F => (q.1,Aq q)) (hp₁.prod hAq)
  have hJq : AnalyticAt ℂ Jq p := hJ.comp hp₁
  have hXq : AnalyticAt ℂ Xq p := hX.comp hp₁
  have hp : (Xq p,Jq p) = (X,J) := Prod.ext hX₀ hJ₀
  have hChart : AnalyticAt ℂ (fun q : E × F => (Xq q,Jq q)) p := hXq.prod hJq
  have hUq (i : Fin 4) (x : Site (SequenceAverages.N0 S)) :
      AnalyticAt ℂ (fun q => (Uq q i x : Mat)) p :=
    (truncated_moveC_analyticAt S (S.ef ⁻¹' ΩD) U X i x).comp_of_eq (f := Xq) hXq hX₀
  have hHq (ν : Rows[ΩD]) : AnalyticAt ℂ (fun q => retainedLinearisingHpi hG ΩD (Uq q) (Jq q) ν) p :=
    (retainedPotential_lift_chart hG ΩD U X J hLandau ν).comp_of_eq (f := fun q => (Xq q,Jq q)) hChart hp
  have hCq (A B : Forms) : AnalyticAt ℂ (fun q => retainedConstraintQuadratic ΩD (Uq q) A B) p :=
    (retainedPotential_quadratic_chart ΩD U X hAverage A B).comp_of_eq (f := Xq) hXq hX₀
  have hΔ' (A : Forms) : AnalyticAt ℂ (fun q =>
      dirichletDeltaPi S hG (retainedFunctionalData ΩD (Uq q) (Jq q)) A) p :=
    (retainedPotential_correction_chart hG ΩD U X J hLandau A).comp_of_eq
      (f := fun q => (Xq q,Jq q)) hChart hp
  unfold retainedPotentialFamily retainedPotentialPiFamily
  exact retainedPotential_scalars_of_family (U := Uq) (J := Jq) (A := Aq)
    hG ΩD (fun q A => Df (q.1,A)) hUq hJq hAq hRq hCq hHq hΔ'

/-- Joint holomorphy on the actual retained charts of the background,
the current and the linearising fixed point. -/
theorem retained_potentials_joint (hG : G.LieInput) (ΩD : Set Torus) (U : Cfg) (X J : Forms)
    {γ δ B : ℝ} {Bβ : ℝ → ℝ} {Bmix : ℝ → ℝ → ℝ}
    (hLandau : RetainedLandauOperatorsAt hG ΩD U X J γ δ B Bβ Bmix)
    (hAverage : RetainedPairAverageAnalytic ΩD U X)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p₀ : E) (Xf Jf : E → Forms) (hX₀ : Xf p₀ = X) (hJ₀ : Jf p₀ = J)
    (hX : AnalyticAt ℂ Xf p₀) (hJ : AnalyticAt ℂ Jf p₀)
    (Df : E × Forms → Rows[ΩD]) (A₀ : Lie[hG]) (hDf : AnalyticAt ℂ Df (p₀,A₀.val)) :
    let f := retainedPotentialFamily hG ΩD U Xf Jf Df
    let g := retainedPotentialPiFamily hG ΩD U Xf Jf Df
    AnalyticAt ℂ f (p₀,A₀) ∧ AnalyticAt ℂ g (p₀,A₀) ∧
      AnalyticAt ℂ (fun q : E × Lie[hG] => retainedPotentialGradient hG (fun A => f (q.1,A)) q.2) (p₀,A₀) ∧
      AnalyticAt ℂ (fun q : E × Lie[hG] => retainedPotentialGradient hG (fun A => g (q.1,A)) q.2) (p₀,A₀) := by
  obtain ⟨hf,hg⟩ := retained_potentials_joint_values hG ΩD U X J hLandau hAverage
    p₀ Xf Jf hX₀ hJ₀ hX hJ Df A₀ hDf
  exact ⟨hf,hg,retainedPotentialGradient_joint_analytic hG hf,retainedPotentialGradient_joint_analytic hG hg⟩

end

end CoreLean.WalkLocal
