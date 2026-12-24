module

public import CoreLean.RetainedPotentialStatement
public import CoreLean.RetainedPotentialOrders

@[expose] public section

/-! The trace representative of the physical potential derivative. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators ConcretePairing PotentialOrders PairConcrete
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

theorem retainedLieProjection_self (hG : G.LieInput) (A : Lie[hG]) :
    retainedLieProjection hG A.val = A := by
  apply Subtype.ext
  funext i x
  change piF1 hG Set.univ A.val i x = A.val i x
  simp [piF1,bondsOf,RelativeAverage.piProj_self hG (A.property i x)]

private theorem retainedPotential_gradRep_term (hG : G.LieInput) (Λ : Forms →L[ℂ] ℂ)
    (i : Fin 4) (x : Fine) (Z : GaugeGroup.lieCSubmodule hG) :
    (aC S)^4 * ntr ((Z : Mat) * gradRep (aC S) hG i x Λ) = Λ (single1 i x Z.val) := by
  let L : GaugeGroup.lieCSubmodule hG →ₗ[ℂ] ℂ := Λ.toLinearMap.comp
    ((LinearMap.single ℂ (fun _ : Fin 4 => Fine → Mat) i).comp
      ((LinearMap.single ℂ (fun _ : Fine => Mat) x).comp (GaugeGroup.lieCSubmodule hG).subtype))
  change (aC S)^4 * ntr ((Z : Mat) * (((aC S)^4)⁻¹ • ((trEquiv hG).symm L : Mat))) = _
  have hTr := trEquiv_symm_spec hG L Z
  rw [Matrix.mul_smul,ntr_smul,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero 4 (aC_ne S)),one_mul,hTr]
  rfl

/-- The existing bondwise trace representatives pair with every fine
complex Lie-valued form to give the original functional. -/
theorem retainedPotential_gradRep_pair (hG : G.LieInput) (Λ : Forms →L[ℂ] ℂ) (A : Lie[hG]) :
    pairForm1 (aC S) A.val (fun i x => gradRep (aC S) hG i x Λ) = Λ A.val := by
  have hSum : (∑ i : Fin 4, ∑ x : Fine, single1 i x (A.val i x)) = A.val := by
    funext i x
    simp only [Finset.sum_apply,single1]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single x]
      · simp
      · intro z _ hz; simp [Pi.single_eq_of_ne hz.symm]
      · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj.symm]
    · simp
  simp only [pairForm1_apply,pair1,pair0]
  calc
    _ = ∑ i : Fin 4, ∑ x : Fine, Λ (single1 i x (A.val i x)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => ?_
      exact retainedPotential_gradRep_term hG Λ i x ⟨A.val i x,A.property i x⟩
    _ = ∑ i : Fin 4, Λ (∑ x : Fine, single1 i x (A.val i x)) :=
      Finset.sum_congr rfl fun i _ => (map_sum Λ _ _).symm
    _ = Λ (∑ i : Fin 4, ∑ x : Fine, single1 i x (A.val i x)) := (map_sum Λ _ _).symm
    _ = Λ A.val := congrArg Λ hSum

/-- The trace representative is a continuous linear operation on the
derivative restricted to the fine complex Lie space. -/
def retainedPotentialGradientL (hG : G.LieInput) : (Lie[hG] →L[ℂ] ℂ) →L[ℂ] Forms :=
  let Lf : Type := ↥(Lie[hG])
  let p : Forms →L[ℂ] Lf := retainedLieProjection (S := S) hG
  let R : (Lf →L[ℂ] ℂ) →ₗ[ℂ] (Forms →L[ℂ] ℂ) :=
    { toFun := fun Λ => Λ.comp p
      map_add' := fun Λ Γ => ContinuousLinearMap.ext fun A => rfl
      map_smul' := fun c Λ => ContinuousLinearMap.ext fun A => rfl }
  let L : (Lf →L[ℂ] ℂ) →ₗ[ℂ] Forms := LinearMap.pi fun i : Fin 4 => LinearMap.pi fun x : Fine =>
    (gradRep (aC S) hG i x).comp R
  { toLinearMap := L
    cont := by
      change Continuous (fun Λ : Lf →L[ℂ] ℂ => L Λ)
      exact LinearMap.continuous_of_finiteDimensional (𝕜 := ℂ)
        (E := Lf →L[ℂ] ℂ) (F' := Forms) L }

theorem retainedPotentialGradientL_apply (hG : G.LieInput) (f : Lie[hG] → ℂ) (A : Lie[hG]) :
    retainedPotentialGradientL hG (fderiv ℂ f A) = retainedPotentialGradient hG f A := by
  funext i x
  rfl

/-- The gradient gives exactly the derivative in each physical Lie direction. -/
theorem retainedPotentialGradient_direction (hG : G.LieInput) {f : Lie[hG] → ℂ} {A : Lie[hG]}
    (ha : AnalyticAt ℂ f A) (B : Lie[hG]) :
    HasDerivAt (fun z : ℂ => f (A + z • B)) (pairForm1 (aC S) B.val (retainedPotentialGradient hG f A)) 0 := by
  let Λ := (fderiv ℂ f A).comp (retainedLieProjection hG)
  have hPair : pairForm1 (aC S) B.val (retainedPotentialGradient hG f A) = fderiv ℂ f A B := by
    have h := retainedPotential_gradRep_pair hG Λ B
    change pairForm1 (aC S) B.val (retainedPotentialGradient hG f A) =
      fderiv ℂ f A (retainedLieProjection hG B.val) at h
    rwa [retainedLieProjection_self] at h
  have hRay : HasDerivAt (fun z : ℂ => A + z • B) B 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const B).const_add A
  have hp : A + (0 : ℂ) • B = A := by simp
  rw [hPair]
  exact ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hRay hp.symm

/-- An analytic potential of cubic order has the stated Taylor orders
and derivative pairing for its actual physical gradient. -/
theorem retainedPotential_properties_of_order (hG : G.LieInput) {a₃ : ℝ} (ha₃ : 0 < a₃)
    {f : Lie[hG] → ℂ}
    (hA : AnalyticOnNhd ℂ f {A : Lie[hG] | landauValueNorm (fun _ => 1) (-1) (A : Forms) < a₃})
    (hF : Order f 3) : RetainedPotentialProperties hG a₃ f := by
  let L := retainedPotentialGradientL (S := S) hG
  have hEq : retainedPotentialGradient hG f = fun A => L (fderiv ℂ f A) := by
    funext A
    exact (retainedPotentialGradientL_apply hG f A).symm
  have h0 : (0 : Lie[hG]) ∈ {A : Lie[hG] | landauValueNorm (fun _ => 1) (-1) (A : Forms) < a₃} := by
    have hZ := retainedLinearisingFineScale_norm (S := S) (0 : Forms)
    rw [map_zero,norm_zero] at hZ
    simpa only [Set.mem_setOf_eq,Submodule.coe_zero,← hZ] using ha₃
  have hF' := hF.fderiv_two (hA 0 h0)
  have hGradZero : retainedPotentialGradient hG f 0 = 0 := by
    rw [hEq]
    change L (fderiv ℂ f 0) = 0
    rw [hF.of_succ.fderiv_zero,map_zero]
  have hGradDerivZero : fderiv ℂ (retainedPotentialGradient hG f) 0 = 0 := by
    rw [hEq]
    have hD := L.hasFDerivAt.comp 0 hF'.hasFDerivAt_zero
    rw [ContinuousLinearMap.comp_zero] at hD
    exact hD.fderiv
  refine ⟨hA,?_,⟨hF.value_zero (n := 2),hF.of_succ.fderiv_zero,hF'.fderiv_zero⟩,
    hGradZero,hGradDerivZero,?_⟩
  · intro A hAm
    rw [hEq]
    exact (L.analyticAt _).comp ((hA A hAm).fderiv)
  · intro A hAm B
    exact retainedPotentialGradient_direction hG (hA A hAm) B

end

end CoreLean.WalkLocal
