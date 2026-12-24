module

public import CoreLean.RetainedSupportedTripleOperators

@[expose] public section

/-! Attachment of the regional fixed-point solution to the actual Dirichlet fixed point. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators
  RetainedGauge WalkLocal PairConcrete BlockFormDirichlet ConcretePairing Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Dir[" Ω "]" => (retainedLayerBonds S Ω → Mat)
local notation "Sel[" Ω "]" => (retainedTripleSetRows Ω → Mat)
local notation "Space[" hG "," Ω "]" => retainedTripleFineSpace hG Ω
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG

/-- The supported trace gradient depends only on the germ of the
potential on the supported fine space. -/
theorem retained_supported_gradient_of_potentials (hG : G.LieInput) (Ω : Set Torus)
    (A : Space[hG,Ω]) (f g : Lie[hG] → ℂ)
    (hf : AnalyticAt ℂ f (retainedLieProjection hG A.val))
    (hg : AnalyticAt ℂ g (retainedLieProjection hG A.val))
    (he : ∀ᶠ B : Space[hG,Ω] in 𝓝 A,
      f ⟨B.val,retainedTripleFineSpace_mem_lie hG Ω B⟩ =
      g ⟨B.val,retainedTripleFineSpace_mem_lie hG Ω B⟩) :
    retainedTripleCompress hG Ω (retainedPotentialGradient hG f (retainedLieProjection hG A.val)) =
      retainedTripleCompress hG Ω (retainedPotentialGradient hG g (retainedLieProjection hG A.val)) := by
  let P := piF1 hG (S.ef ⁻¹' Ω)
  let a := retainedLieProjection hG A.val
  let df := retainedPotentialGradient hG f a
  let dg := retainedPotentialGradient hG g a
  have ha : a.val = A.val :=
    congrArg Subtype.val (retainedLieProjection_self hG ⟨A.val,retainedTripleFineSpace_mem_lie hG Ω A⟩)
  apply Subtype.ext
  change P df = P dg
  apply sub_eq_zero.1
  apply (pairForm1_nondegenerate (a0_pos S)).1
  intro W
  let B := retainedTripleCompress hG Ω W
  let b : Lie[hG] := ⟨B.val,retainedTripleFineSpace_mem_lie hG Ω B⟩
  have hMap : Tendsto (fun t : ℂ => A+t•B) (𝓝 0) (𝓝 A) := by
    have hc : Continuous (fun t : ℂ => A+t•B) := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul,add_zero] using (hc.continuousAt (x := (0 : ℂ))).tendsto
  have hRay : (fun t : ℂ => f (a+t•b)) =ᶠ[𝓝 0] fun t => g (a+t•b) := by
    filter_upwards [hMap.eventually he] with t ht
    have hEq : a+t•b =
        (⟨(A+t•B).val,retainedTripleFineSpace_mem_lie hG Ω (A+t•B)⟩ : Lie[hG]) := by
      apply Subtype.ext
      change a.val+t•B.val = A.val+t•B.val
      rw [ha]
    rwa [hEq]
  have hpf := retainedPotentialGradient_direction hG hf b
  have hpg := retainedPotentialGradient_direction hG hg b
  have h := hRay.deriv_eq
  rw [hpf.deriv,hpg.deriv] at h
  rw [map_sub,LinearMap.sub_apply,sub_eq_zero]
  rw [CriticalSequence.piF1_symm hG (S.ef ⁻¹' Ω),CriticalSequence.piF1_symm hG (S.ef ⁻¹' Ω)]
  rw [pairForm1_symm (aC S) df,pairForm1_symm (aC S) dg]
  exact h

/-- On the supported fine space the regional forced map is the actual
second Dirichlet fixed-point map when the nonlinear corrections agree. -/
theorem retained_supported_triple_fixed_map_eq (hG : G.LieInput) (Ω : Set Torus) (U : Cfg) (J : Forms)
    (D : Forms → Dir[Ω]) (D₂ : Forms → Sel[Ω])
    (B f A : Space[hG,Ω]) (hf : f.val = retainedSecondProjectedGreen hG Ω U J J)
    (hD : AnalyticAt ℂ D (A+B).val) (hD₂ : AnalyticAt ℂ D₂ (A+B).val)
    (he : ∀ᶠ W : Space[hG,Ω] in 𝓝 (A+B),
      retainedSupportedSelectedRestrict Ω (D₂ W.val) = D W.val) :
    (retainedTripleSetFixedMap hG Ω U J (retainedSupportedTripleOperators hG Ω U J) D₂ B f A).val =
      retainedDivergenceFixedMapZero hG Ω U J D
        ⟨B.val,retainedTripleFineSpace_mem_lie hG Ω B⟩
        ⟨A.val,retainedTripleFineSpace_mem_lie hG Ω A⟩ := by
  let op := retainedSupportedTripleOperators hG Ω U J
  let a := retainedLieProjection hG (A+B).val
  let L := retainedLinearisingHpi hG Ω U J
  let R := retainedSupportedSelectedRestrict (N := N) Ω
  let p (W : Lie[hG]) := retainedTripleSetPotential hG Ω U J op D₂ W.val
  let q (W : Lie[hG]) := retainedPotential hG Ω U J D W.val
  let W₀ : Lie[hG] := ⟨(A+B).val,retainedTripleFineSpace_mem_lie hG Ω (A+B)⟩
  have ha : a = W₀ := retainedLieProjection_self hG W₀
  have hp : AnalyticAt ℂ p a := retainedTripleSet_potential_analytic hG Ω U J op D₂ a (by rwa [ha])
  have hD₁ : AnalyticAt ℂ (fun W : Lie[hG] => D W.val) a := by
    let I : Lie[hG] →L[ℂ] Forms := (lieForms hG).subtypeL
    have hAt : AnalyticAt ℂ D a.val := by rwa [ha]
    exact hAt.comp (f := I) (I.analyticAt a)
  have hq : AnalyticAt ℂ q a :=
    retainedPotential_Vpot_analytic hG Ω U J L D (hessLin (aC S) hG (aC_ne S) U) hD₁
  have hPot : ∀ᶠ W : Space[hG,Ω] in 𝓝 (A+B),
      p ⟨W.val,retainedTripleFineSpace_mem_lie hG Ω W⟩ =
      q ⟨W.val,retainedTripleFineSpace_mem_lie hG Ω W⟩ := he.mono fun W hW => by
    have hQ : R (retainedTripleSetQuadratic Ω U W.val W.val) =
        retainedConstraintQuadratic Ω U W.val W.val := rfl
    unfold p q retainedTripleSetPotential retainedPotential Vpot
    rw [retained_supported_triple_lift]
    simp only [LinearMap.comp_apply,map_sub]
    change R (D₂ W.val) = D W.val at hW
    rw [hW,hQ]
  have hGrad := retained_supported_gradient_of_potentials hG Ω (A+B) p q hp hq hPot
  have hEqA : (⟨A.val,retainedTripleFineSpace_mem_lie hG Ω A⟩ : Lie[hG]) +
      ⟨B.val,retainedTripleFineSpace_mem_lie hG Ω B⟩ = a := by rw [ha]; rfl
  unfold retainedTripleSetFixedMap retainedDivergenceFixedMapZero
  change -f.val + (op.green (retainedTripleCompress hG Ω (retainedTripleSetQuadraticOperator hG Ω U J op B.val))).val -
    (op.green (retainedTripleCompress hG Ω (retainedPotentialGradient hG p a))).val = _
  rw [hf,retained_supported_triple_quadratic,hGrad,retained_supported_triple_green,retained_supported_triple_green,hEqA]

end

end CoreLean.RetainedVariational

