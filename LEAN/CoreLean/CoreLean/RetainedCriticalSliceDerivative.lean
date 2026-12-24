module

public import CoreLean.RetainedCriticalSliceStationary
public import CoreLean.RetainedFunctional
public import CoreLean.RetainedPotentialGradient
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! The exact first variation on the affine Landau slice. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete ConcretePairing CompressedInverse SFBounds Filter Topology
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "⟪" A "," B "⟫" => pairForm1 (aC S) A B

/-- The physical slice action after the linearising substitution, on the given Dirichlet domain. -/
theorem retainedCritical_slice_action_expansion_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (D : Forms → retainedLayerBonds S ΩD → Mat) {a₃ : ℝ} (hF : RetainedFunctionalAtBackground hG ΩD U (current (aC S) hG U) a₃ D)
    (A : Lie[hG]) (hP : piF1 hG (S.ef ⁻¹' ΩD) A.val = A.val) (hA : landauValueNorm (fun _ => 1) (-1) A.val ≤ a₃)
    (hGauge : retainedFunctionalGauge hG ΩD U A.val = 0) :
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG ΩD U J
    let T := retainedFluctuationFinePrecision hG ΩD U J
    let Qop := constraintOp S (fun _ => True) logM U 1
    action (expMul (aC S) (A.val - H (D A.val)) U) =
      action U + ⟪A.val,J⟫ + (1 / 2 : ℂ) * ⟪A.val,T A.val⟫ +
        retainedPotentialPi hG ΩD U J D A.val - (1 / 2 : ℂ) * ⟪A.val,Qop A.val⟫ := by
  intro J H T Qop
  let d := retainedFunctionalData ΩD U J
  let Δ := hessLin (aC S) hG (aC_ne S) U
  let Δπ := dirichletDeltaPi S hG d
  let Δ₂ := dirichletDelta2 hG ΩD U J
  let Δ₂π := dirichletDelta2pi hG ΩD U J
  let P := piF1 hG (S.ef ⁻¹' ΩD)
  have ⟨hAction,hDifference,hReduced⟩ := hF.1 A.val A.property hA
  have hDr := hReduced rfl hGauge
  have hPot : retainedPotential hG ΩD U J D A.val = retainedPotentialPi hG ΩD U J D A.val :=
    sub_eq_zero.1 (hDifference.trans hDr.2.1)
  have hPi : ⟪A.val,Δπ A.val⟫ = 0 := (hF.2 A.val A.val hGauge hGauge).1
  have hPi₂ : ⟪A.val,Δ₂π A.val⟫ = ⟪A.val,Δ₂ A.val⟫ := hDr.2.2.symm
  have hPrec : ⟪A.val,T A.val⟫ =
      ⟪A.val,(Δ - Δ₂) A.val⟫ + ⟪A.val,Qop A.val⟫ := by
    unfold T retainedFluctuationFinePrecision
    simp only [LinearMap.comp_apply]
    with_reducible change ⟪A.val,P (dirichletG1Operator hG ΩD U J (P A.val))⟫ = _
    rw [← CriticalSequence.piF1_symm,hP]
    unfold dirichletG1Operator DeltaAD
    with_reducible change ⟪A.val,(Δ + D0L (aC S) U ∘ₗ retainedFunctionalGauge hG ΩD U +
      constraintOp S (fun _ => True) logM U ((1 : ℝ) : ℂ) - (Δπ + Δ₂π)) A.val⟫ = _
    simp only [LinearMap.add_apply,LinearMap.sub_apply,LinearMap.comp_apply,hGauge,map_zero,add_zero,
      Complex.ofReal_one,map_add,map_sub,hPi,hPi₂,zero_add,Qop]
    ring
  with_reducible
    change action (expMul (aC S) (A.val - H (D A.val)) U) +
      ⟪A.val - H (D A.val),J - J⟫ =
      action U + ⟪A.val,J⟫ + (1 / 2 : ℂ) * ⟪A.val,(Δ - Δ₂) A.val⟫ +
        retainedPotential hG ΩD U J D A.val at hAction
  rw [sub_self,map_zero,add_zero,hPot] at hAction
  rw [hAction,hPrec]
  ring

private theorem criticalSlice_action_expansion (hG : G.LieInput) (U : Cfg)
    (D : Forms → Rows) {a₃ : ℝ} (hF : RetainedFunctionalAtBackground hG Ω U (current (aC S) hG U) a₃ D)
    (A : Lie[hG]) (hA : landauValueNorm (fun _ => 1) (-1) A.val ≤ a₃)
    (hGauge : retainedFunctionalGauge hG Ω U A.val = 0) :
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG Ω U J
    let T := retainedFluctuationFinePrecision hG Ω U J
    let Qop := constraintOp S (fun _ => True) logM U 1
    action (expMul (aC S) (A.val - H (D A.val)) U) =
      action U + ⟪A.val,J⟫ + (1 / 2 : ℂ) * ⟪A.val,T A.val⟫ +
        retainedPotentialPi hG Ω U J D A.val - (1 / 2 : ℂ) * ⟪A.val,Qop A.val⟫ :=
  retainedCritical_slice_action_expansion_on_domain hG Ω U D hF A
    (retained_critical_torus_piF1 hG A.val A.property) hA hGauge

private theorem criticalSlice_constraint_pair_shift_const (U : Cfg) (A Z : Forms)
    (hQ : Q[U] Z = 0) (t : ℂ) :
    ⟪A + t • Z,constraintOp S (fun _ => True) logM U 1 (A + t • Z)⟫ =
      ⟪A,constraintOp S (fun _ => True) logM U 1 A⟫ := by
  have he : Q[U] (A + t • Z) = Q[U] A := by
    rw [map_add,map_smul,hQ,smul_zero,add_zero]
  let w := mulW (N := N) (fun c : LBond S => (1 : ℂ) * (((c.ac : ℝ) : ℂ) ^ 2)⁻¹)
  have hPair (B : Forms) :
      ⟪B,constraintOp S (fun _ => True) logM U 1 B⟫ = pairLB S N (w (Q[U] B)) (Q[U] B) := by
    rw [pairForm1_symm (aC S) B]
    exact QseqStar_spec S _ _ _ (w (Q[U] B)) B
  rw [hPair,hPair,he]

private theorem criticalSlice_quadratic_derivative (T : Forms →ₗ[ℂ] Forms)
    (hSym : ∀ A B : Forms, ⟪A,T B⟫ = ⟪B,T A⟫) (A Z : Forms) :
    HasDerivAt (fun t : ℂ => (1 / 2 : ℂ) * ⟪A + t • Z,T (A + t • Z)⟫) ⟪Z,T A⟫ 0 := by
  let B : Forms →L[ℂ] Forms →L[ℂ] ℂ := (pairForm1 (aC S)).toContinuousBilinearMap
  let C := T.toContinuousLinearMap
  let L (t : ℂ) := A + t • Z
  have hL : HasDerivAt L Z 0 := by
    simpa only [L,id_eq,one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const Z).const_add A
  have hC : HasDerivAt (fun t => C (L t)) (T Z) 0 := C.hasFDerivAt.comp_hasDerivAt 0 hL
  have h := (B.hasDerivAt_of_bilinear (fun _ => hL) (fun _ => hC)).const_mul (1 / 2 : ℂ)
  rw [show L 0 = A by simp [L]] at h
  change HasDerivAt _ ((1 / 2 : ℂ) * (⟪A,T Z⟫ + ⟪Z,T A⟫)) 0 at h
  rw [hSym A Z] at h
  have he : (1 / 2 : ℂ) * (⟪Z,T A⟫ + ⟪Z,T A⟫) = ⟪Z,T A⟫ := by ring
  rw [he] at h
  exact h
private theorem criticalSlice_action_ray_expansion (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (D : Forms → retainedLayerBonds S ΩD → Mat) {a₃ : ℝ}
    (A Z : Lie[hG]) (hSize : landauValueNorm (fun _ => 1) (-1) A.val < a₃)
    (hPA : piF1 hG (S.ef ⁻¹' ΩD) A.val = A.val) (hPZ : piF1 hG (S.ef ⁻¹' ΩD) Z.val = Z.val)
    (hGauge : retainedFunctionalGauge hG ΩD U A.val = 0)
    (hZg : retainedFunctionalGauge hG ΩD U Z.val = 0) (hZQ : Q[U] Z.val = 0)
    (hF : RetainedFunctionalAtBackground hG ΩD U (current (aC S) hG U) a₃ D) :
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG ΩD U J
    let T := retainedFluctuationFinePrecision hG ΩD U J
    let Qop := constraintOp S (fun _ => True) logM U 1
    let ray (t : ℂ) := A.val + t • Z.val
    ∀ᶠ t : ℂ in 𝓝 0, action (expMul (aC S) (ray t - H (D (ray t))) U) =
      action U + ⟪ray t,J⟫ + (1 / 2 : ℂ) * ⟪ray t,T (ray t)⟫ +
      retainedPotentialPi hG ΩD U J D (ray t) - (1 / 2 : ℂ) * ⟪A.val,Qop A.val⟫ := by
  intro J H T Qop ray
  let X := retainedLinearisingFineScale (N := N) S
  have hRay : Continuous ray := continuous_const.add (continuous_id.smul continuous_const)
  have hSmall : ∀ᶠ t : ℂ in 𝓝 0, landauValueNorm (fun _ => 1) (-1) (ray t) ≤ a₃ := by
    have hC : Continuous (fun t : ℂ => ‖X (ray t)‖) := (X.continuous.comp hRay).norm
    have h₀ : ‖X (ray 0)‖ < a₃ := by
      rw [show ray 0 = A.val by simp [ray],retainedLinearisingFineScale_norm]
      exact hSize
    filter_upwards [hC.continuousAt.eventually_lt continuousAt_const h₀] with t ht
    exact (retainedLinearisingFineScale_norm _).symm.trans_le ht.le
  filter_upwards [hSmall] with t ht
  have hGauge' : retainedFunctionalGauge hG ΩD U (ray t) = 0 := by
    change retainedFunctionalGauge hG ΩD U (A.val + t • Z.val) = 0
    rw [map_add,map_smul,hGauge,hZg,smul_zero,zero_add]
  have haform : (A + t • Z).val = ray t := rfl
  have hn : landauValueNorm (fun _ => 1) (-1) (A + t • Z).val ≤ a₃ := by rwa [haform]
  have hg : retainedFunctionalGauge hG ΩD U (A + t • Z).val = 0 := by rwa [haform]
  have he : action (expMul (aC S) (ray t - H (D (ray t))) U) =
      action U + ⟪ray t,J⟫ + (1 / 2 : ℂ) * ⟪ray t,T (ray t)⟫ +
      retainedPotentialPi hG ΩD U J D (ray t) - (1 / 2 : ℂ) * ⟪ray t,Qop (ray t)⟫ := by
    have hp : piF1 hG (S.ef ⁻¹' ΩD) (A+t • Z).val = (A+t • Z).val := by
      change piF1 hG (S.ef ⁻¹' ΩD) (A.val+t • Z.val) = A.val+t • Z.val
      rw [map_add,map_smul,hPA,hPZ]
    have he := retainedCritical_slice_action_expansion_on_domain hG ΩD U D hF (A+t • Z) hp hn hg
    rw [haform] at he
    with_reducible exact he
  have hConst : ⟪ray t,Qop (ray t)⟫ = ⟪A.val,Qop A.val⟫ :=
    criticalSlice_constraint_pair_shift_const U A.val Z.val hZQ t
  exact he.trans (by rw [hConst])

private theorem criticalSlice_action_derivative_complex (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (D : Forms → retainedLayerBonds S ΩD → Mat) {a₃ : ℝ} (A Z : Lie[hG])
    (hPA : piF1 hG (S.ef ⁻¹' ΩD) A.val = A.val) (hPZ : piF1 hG (S.ef ⁻¹' ΩD) Z.val = Z.val)
    (hGauge : retainedFunctionalGauge hG ΩD U A.val = 0)
    (hZg : retainedFunctionalGauge hG ΩD U Z.val = 0) (hZQ : Q[U] Z.val = 0) :
    let J := current (aC S) hG U
    let T := retainedFluctuationFinePrecision hG ΩD U J
    let H := retainedLinearisingHpi hG ΩD U J
    let f (A : Lie[hG]) := retainedPotentialPi hG ΩD U J D A.val
    RetainedFunctionalAtBackground hG ΩD U J a₃ D →
    (∀ A B : Forms, ⟪T A,B⟫ = ⟪A,T B⟫) →
    landauValueNorm (fun _ => 1) (-1) A.val < a₃ → AnalyticAt ℂ f A →
    HasDerivAt (fun t : ℂ =>
      action (expMul (aC S) (A.val + t • Z.val - H (D (A.val + t • Z.val))) U))
      ⟪Z.val,J + T A.val + retainedPotentialGradient hG f A⟫ 0 := by
  intro J T H f hF hSym hSize hf

  let ray (t : ℂ) : Lie[hG] := A + t • Z
  let g (t : ℂ) := action (expMul (aC S) ((ray t).val - H (D (ray t).val)) U)
  let c := (1 / 2 : ℂ) * ⟪A.val,constraintOp S (fun _ => True) logM U 1 A.val⟫
  have he : g =ᶠ[𝓝 0] fun t : ℂ => action U + ⟪(ray t).val,J⟫ +
      (1 / 2 : ℂ) * ⟪(ray t).val,T (ray t).val⟫ + f (ray t) - c := by
    have hray := criticalSlice_action_ray_expansion hG ΩD U D A Z hSize hPA hPZ hGauge hZg hZQ hF
    filter_upwards [hray] with t ht
    have hfval : (ray t).val = A.val + t • Z.val := rfl
    change action (expMul (aC S) ((ray t).val - H (D (ray t).val)) U) =
      action U + ⟪(ray t).val,J⟫ + (1 / 2 : ℂ) * ⟪(ray t).val,T (ray t).val⟫ +
        retainedPotentialPi hG ΩD U J D (ray t).val - c
    rw [hfval]
    with_reducible exact ht
  have hLin : HasDerivAt (fun t : ℂ => ⟪(ray t).val,J⟫) ⟪Z.val,J⟫ 0 := by
    have he (t : ℂ) : ⟪(ray t).val,J⟫ = ⟪A.val,J⟫ + t * ⟪Z.val,J⟫ := by
      change ⟪A.val + t • Z.val,J⟫ = _
      simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul]
    simp only [he]
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0 : ℂ)).mul_const ⟪Z.val,J⟫).const_add ⟪A.val,J⟫
  have hQ : HasDerivAt (fun t : ℂ => (1 / 2 : ℂ) * ⟪(ray t).val,T (ray t).val⟫) ⟪Z.val,T A.val⟫ 0 := by
    have h := criticalSlice_quadratic_derivative T
      (fun A B => (pairForm1_symm (aC S) A (T B)).trans (hSym B A)) A.val Z.val
    refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    have he : (ray t).val = A.val + t • Z.val := rfl
    dsimp only
    rw [he]
  have hV : HasDerivAt (fun t : ℂ => f (ray t)) ⟪Z.val,retainedPotentialGradient hG f A⟫ 0 :=
    retainedPotentialGradient_direction hG hf Z
  have hD₀ : HasDerivAt (fun t : ℂ => action U + ⟪(ray t).val,J⟫ +
      (1 / 2 : ℂ) * ⟪(ray t).val,T (ray t).val⟫ + f (ray t) - c)
      (⟪Z.val,J⟫ + ⟪Z.val,T A.val⟫ + ⟪Z.val,retainedPotentialGradient hG f A⟫) 0 :=
    (((hLin.const_add (action U)).add hQ).add hV).sub_const c
  have hD : HasDerivAt g ⟪Z.val,J + T A.val + retainedPotentialGradient hG f A⟫ 0 := by
    rw [map_add,map_add]
    exact hD₀.congr_of_eventuallyEq he
  exact hD

/-- The action derivative on the affine slice of a physical Dirichlet domain. -/
theorem retainedCritical_slice_action_derivative_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    {a₃ : ℝ} (D : Forms → retainedLayerBonds S ΩD → Mat)
    (A Z : Lie[hG]) (hPA : piF1 hG (S.ef ⁻¹' ΩD) A.val = A.val)
    (hPZ : piF1 hG (S.ef ⁻¹' ΩD) Z.val = Z.val)
    (hGauge : retainedFunctionalGauge hG ΩD U A.val = 0)
    (hZg : retainedFunctionalGauge hG ΩD U Z.val = 0) (hZQ : Q[U] Z.val = 0) :
    let J := current (aC S) hG U
    let T := retainedFluctuationFinePrecision hG ΩD U J
    let f (A : Lie[hG]) := retainedPotentialPi hG ΩD U J D A.val
    let H := retainedLinearisingHpi hG ΩD U J
    let transform (B : Forms) := B - H (D B)
    RetainedFunctionalAtBackground hG ΩD U J a₃ D →
    (∀ A B : Forms, ⟪T A,B⟫ = ⟪A,T B⟫) →
    landauValueNorm (fun _ => 1) (-1) A.val < a₃ → AnalyticAt ℂ f A →
    HasDerivAt (fun t : ℝ => (action (AverageHolo.moveC U (aC S • transform (A.val + (t : ℂ) • Z.val)))).re)
      ⟪Z.val,J + T A.val + retainedPotentialGradient hG f A⟫.re 0 := by
  intro J T f H transform hF hSym hSize hf
  let p (t : ℂ) := action (expMul (aC S) (transform (A.val + t • Z.val)) U)
  let q := ⟪Z.val,J + T A.val + retainedPotentialGradient hG f A⟫
  have hD : HasDerivAt p q 0 := by
    with_reducible
      exact criticalSlice_action_derivative_complex hG ΩD U D A Z
        hPA hPZ hGauge hZg hZQ hF hSym hSize hf
  have hReal : HasDerivAt (fun t : ℝ => (p (t : ℂ)).re) q.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hD.comp_ofReal
  change HasDerivAt (fun t : ℝ => (action (AverageHolo.moveC U (aC S • transform (A.val + (t : ℂ) • Z.val)))).re) q.re 0
  refine hReal.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change (action (AverageHolo.moveC U (aC S • transform (A.val + (t : ℂ) • Z.val)))).re = (p (t : ℂ)).re
  dsimp only [p]
  have he (W : Forms) : AverageHolo.moveC U (aC S • W) = expMul (aC S) W U := by
    funext i x
    simp only [AverageHolo.moveC,expMul,Pi.smul_apply,smul_smul]
  rw [he]

/-- The exact derivative of the action on the real affine torus slice. -/
theorem retainedCritical_slice_action_derivative (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (A Z : Lie[hG]) (hGauge : retainedFunctionalGauge hG Ω U A.val = 0)
    (hZg : retainedFunctionalGauge hG Ω U Z.val = 0) (hZQ : Q[U] Z.val = 0) :
    let a₃ := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
    let J := current (aC S) hG U
    let T := retainedFluctuationFinePrecision hG Ω U J
    let f (A : Lie[hG]) := retainedPotentialPi hG Ω U J d.D A.val
    RetainedFunctionalAtBackground hG Ω U J a₃ d.D →
    (∀ A B : Forms, ⟪T A,B⟫ = ⟪A,T B⟫) →
    landauValueNorm (fun _ => 1) (-1) A.val < a₃ → AnalyticAt ℂ f A →
    HasDerivAt (fun t : ℝ => retainedCriticalSliceAction d (A.val + (t : ℂ) • Z.val))
      ⟪Z.val,J + T A.val + retainedPotentialGradient hG f A⟫.re 0 :=
  retainedCritical_slice_action_derivative_on_domain hG Ω U d.D A Z
    (retained_critical_torus_piF1 hG A.val A.property) (retained_critical_torus_piF1 hG Z.val Z.property)
    hGauge hZg hZQ
/-- The action derivative at the actual first fixed-point center
vanishes along every tangent of its retained Landau slice. -/
theorem retainedCritical_slice_stationary (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (b : Rows) (hb : ∀ c, b c ∈ G.lie)
    (hb₄ : B_H * retainedLinearisingLayerNorm Ω (fun _ => 1) b ≤ a₄)
    (hUnits : RetainedPropagatorInvertible hG Ω U)
    (hLift : ∀ i x, retainedCriticalLiftOne hG U b i x ∈ G.lieC)
    (hMem : retainedCriticalSliceCentre d b ∈ retainedCriticalSlice hG U a₄ b) :
    let a₃ := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
    let J := current (aC S) hG U
    let C := retainedFluctuationCovariance hG Ω U J
    let P := retainedFluctuationProjection hG Ω U J
    let F := dirichletG1 hG Ω U J
    let f (B : Lie[hG]) := retainedPotentialPi hG Ω U J d.D B.val
    IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG) (retainedLayerGreenKernel hG U F)) →
    C = P ∘ₗ F →
    RetainedFunctionalAtBackground hG Ω U J a₃ d.D →
    AnalyticOnNhd ℂ f {A | landauValueNorm (fun _ => 1) (-1) A.val < a₃} →
    ∀ Z : Forms, (∀ i x, Z i x ∈ G.lieC) → Q[U] Z = 0 → retainedFunctionalGauge hG Ω U Z = 0 → P Z = Z →
      HasDerivAt (fun t : ℝ => retainedCriticalSliceAction d (retainedCriticalSliceCentre d b + (t : ℂ) • Z)) 0 0 := by
  intro a₃ J C P F f hFine hLayer hC hFunc hPot Z hZ hZQ hZg hP
  let A : Lie[hG] := ⟨retainedCriticalSliceCentre d b,fun i x => GaugeGroup.lie_subset_lieC (hMem.1 i x)⟩
  let Z' : Lie[hG] := ⟨Z,hZ⟩
  let B := retainedCriticalLiftOne hG U b
  have hBn : landauFieldNorm U (fun _ => 1) B ≤ a₄ :=
    ((d.lift_bound b (fun c => GaugeGroup.lie_subset_lieC (hb c))).2).trans hb₄
  have hAn : landauFieldNorm U (fun _ => 1) (A.val - B) ≤ a₄ := hMem.2.2.2
  have hA : landauValueNorm (fun _ => 1) (-1) A.val < a₃ := by
    have h := landauFieldNorm_add_le U (fun _ => 1) (fun _ => zero_le_one) (A.val-B) B
    rw [sub_add_cancel] at h
    exact (le_max_left _ _).trans_lt (h.trans_lt (by linarith only [hAn,hBn,d.argument_small]))
  have hSym (X Y : Forms) :
      ⟪retainedFluctuationFinePrecision hG Ω U J X,Y⟫ =
        ⟪X,retainedFluctuationFinePrecision hG Ω U J Y⟫ :=
    retainedFluctuationFinePrecision_symm hG Ω U J hUnits hFine X Y
  have hAn : AnalyticAt ℂ f A := hPot A hA
  have hd₀ := retainedCritical_slice_action_derivative hG U d A Z' hMem.2.2.1 hZg hZQ
  have hd : HasDerivAt (fun t : ℝ => retainedCriticalSliceAction d (A.val + (t : ℂ) • Z))
      ⟪Z,J + retainedFluctuationFinePrecision hG Ω U J A.val + retainedPotentialGradient hG f A⟫.re 0 := by
    with_reducible exact hd₀ hFunc hSym hA hAn
  have hs₀ := retainedCritical_slice_stationary_source hG U d b hb hb₄ hUnits hLift
  have hs : ⟪Z,J + retainedFluctuationFinePrecision hG Ω U J A.val +
      retainedPotentialGradient hG f (retainedLieProjection hG A.val)⟫ = 0 := by
    with_reducible exact hs₀ hFine hLayer hC Z hZ hZQ hP
  have hA' : retainedLieProjection hG (retainedCriticalSliceCentre d b) = A := retainedLieProjection_self hG A
  rw [hA'] at hs
  have hZero := congrArg Complex.re hs
  rw [Complex.zero_re] at hZero
  simpa only [hZero] using hd

end

end CoreLean.WalkLocal
