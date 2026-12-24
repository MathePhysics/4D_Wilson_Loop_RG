module

public import CoreLean.RetainedPotentialGradientReal
public import CoreLean.RetainedCriticalSecondEquation
public import CoreLean.RetainedVariationalMinimum
public import CoreLean.RetainedFluctuationPropagatorRealCurrent
public import CoreLean.RetainedDivergenceFixedAdjointInput

@[expose] public section

/-! The physical Vπ and its gradient on the real small-field chart. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete ConcretePairing BlockFormDirichlet
  RetainedVariational SFBounds Filter Topology
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "v[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "⟪" A "," B "⟫" => pairForm1 (aC S) A B

private theorem criticalSlice_hess_pair_real (hG : G.LieInput) (U : Cfg)
    (hU : LatticeKappa.IsGField G U) (X Y : Forms)
    (hX : ∀ i x, X i x ∈ G.lie) (hY : ∀ i x, Y i x ∈ G.lie) :
    (⟪X,hessLin (aC S) hG (aC_ne S) U Y⟫).im = 0 := by
  let Δ := hessLin (aC S) hG (aC_ne S) U
  have hSym : ⟪X,Δ Y⟫ = ⟪Y,Δ X⟫ := by
    simp only [pairForm1_apply]
    exact pair1_hessOp_symm (aC S) hG (aC_ne S) U
      (fun i x => GaugeGroup.lie_subset_lieC (hX i x)) (fun i x => GaugeGroup.lie_subset_lieC (hY i x))
  have hd (A : Forms) (hA : ∀ i x, A i x ∈ G.lie) : (⟪A,Δ A⟫).im = 0 :=
    ((congrArg Complex.im (pairForm1_symm (aC S) A (Δ A)))).trans
      (BlockFormDirichlet.LayerBump.retained_hessian_diagonal_real S hG U hU A hA)
  have hSum : ∀ i x, (X + Y) i x ∈ G.lie := fun i x => hG.add_mem _ (hX i x) _ (hY i x)
  have h := hd (X + Y) hSum
  simp only [map_add,LinearMap.add_apply,Complex.add_im,hd X hX,hd Y hY,← hSym,zero_add,add_zero] at h
  linarith only [h]

private theorem criticalSlice_real_expMul (U : Cfg) (hU : LatticeKappa.IsGField G U)
    (A : Forms) (hA : ∀ i x, A i x ∈ G.lie) :
    LatticeKappa.IsGField G (expMul (aC S) A U) := by
  intro i x
  change expU ((Complex.I * aC S) • A i x) * U i x ∈ G.carrier
  exact G.carrier.mul_mem ((hA i x).2 (a0 S)) (hU i x)

/-- The actual scalar Vπ is real when the physical lift, the two
linearising coefficients and the first correction are real. -/
theorem retainedCritical_potential_pi_real_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (hU : LatticeKappa.IsGField G U) (D : Forms → (retainedLayerBonds S ΩD → Mat)) (A : Forms)
    (hA : ∀ i x, A i x ∈ G.lie) :
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG ΩD U J
    let Δπ := dirichletDeltaPi S hG (retainedFunctionalData ΩD U J)
    (∀ μ : (retainedLayerBonds S ΩD → Mat), (∀ c, μ c ∈ G.lie) → ∀ i x, H μ i x ∈ G.lie) →
    (∀ c, D A c ∈ G.lie) →
    (∀ c, retainedConstraintQuadratic ΩD U A A c ∈ G.lie) →
    (∀ X : Forms, (∀ i x, X i x ∈ G.lie) → ∀ i x, piF1 hG (S.ef ⁻¹' ΩD) (Δπ X) i x ∈ G.lie) →
    (retainedPotentialPi hG ΩD U J D A).im = 0 := by
  intro J H Δπ hH hD hC hπ
  let v := H (D A)
  let w := H (D A - retainedConstraintQuadratic ΩD U A A)
  let T := A - v
  let Δ := hessLin (aC S) hG (aC_ne S) U
  have hv : ∀ i x, v i x ∈ G.lie := hH _ hD
  have hw : ∀ i x, w i x ∈ G.lie := hH _ fun c => by
    change D A c - retainedConstraintQuadratic ΩD U A A c ∈ G.lie
    rw [sub_eq_add_neg]
    exact hG.add_mem _ (hD c) _ (G.neg_mem_lie (hC c))
  have hT : ∀ i x, T i x ∈ G.lie := fun i x => by
    change A i x - v i x ∈ G.lie
    rw [sub_eq_add_neg]
    exact hG.add_mem _ (hA i x) _ (G.neg_mem_lie (hv i x))
  have hJ i x := retainedFluctuation_current_hermitian hG U hU.gauge i x
  have hPairJ (B : Forms) (hB : ∀ i x, B i x ∈ G.lie) :
      (⟪B,J⟫).im = 0 := retained_pair_hermitian_im B J (fun i x => (hB i x).1) hJ
  have hPart (B : Forms) (hB : ∀ i x, B i x ∈ G.lie) :
      (⟪B,(Δ - Δπ) v⟫).im = 0 := by
    rw [LinearMap.sub_apply,map_sub,Complex.sub_im,criticalSlice_hess_pair_real hG U hU B v hB hv]
    have hvP : piF1 hG (S.ef ⁻¹' ΩD) v = v :=
      retainedDivergence_Hpi_supported hG ΩD U J (D A)
    have hDsym : ⟪Δπ v,B⟫ = ⟪v,Δπ B⟫ :=
      deltaPiFor_symm S (retainedFunctionalData ΩD U J)
        (dirichletGaugeFunction S hG (retainedFunctionalData ΩD U J)) v B
    have hSym : ⟪B,Δπ v⟫ = ⟪v,Δπ B⟫ := (pairForm1_symm (aC S) B (Δπ v)).trans hDsym
    have he : ⟪v,Δπ B⟫ = ⟪v,piF1 hG (S.ef ⁻¹' ΩD) (Δπ B)⟫ := by
      rw [← CriticalSequence.piF1_symm,hvP]
    rw [hSym,he,retained_pair_hermitian_im v _ (fun i x => (hv i x).1) (fun i x => (hπ B hB i x).1),sub_self]
  have imHalf (z : ℂ) : (((1 / 2 : ℂ) * z)).im = (1 / 2 : ℝ) * z.im := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,Complex.im_ofReal_mul]
  have hV₀ : (V0 (aC S) hG U T).im = 0 := by
    change (action (expMul (aC S) T U) - action U - ⟪T,J⟫ - (1 / 2 : ℂ) * ⟪T,Δ T⟫).im = 0
    rw [Complex.sub_im,Complex.sub_im,Complex.sub_im,
      action_im_zero_of_real S G (criticalSlice_real_expMul U hU T hT),action_im_zero_of_real S G hU,
      hPairJ T hT,imHalf,criticalSlice_hess_pair_real hG U hU T T hT hT]
    ring
  change (-⟪w,J⟫ - ⟪A,(Δ - Δπ) v⟫ + (1 / 2 : ℂ) * ⟪v,(Δ - Δπ) v⟫ + V0 (aC S) hG U T).im = 0
  rw [Complex.add_im,Complex.add_im,Complex.sub_im,Complex.neg_im,hPairJ w hw,
    hPart A hA,imHalf,hPart v hv,hV₀]
  ring

/-- Real scalar values on the physical small ball give the real
potential gradient used by the first fixed map. -/
theorem retainedCritical_potential_pi_gradient_real_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (D : Forms → (retainedLayerBonds S ΩD → Mat)) {a₃ : ℝ} (A : Lie[hG]) (hA : ∀ i x, A.val i x ∈ G.lie)
    (hSize : v[A.val] < a₃) :
    let J := current (aC S) hG U
    let f (A : Lie[hG]) := retainedPotentialPi hG ΩD U J D A.val
    (∀ B : Forms, (∀ i x, B i x ∈ G.lie) → v[B] < a₃ → (retainedPotentialPi hG ΩD U J D B).im = 0) →
    AnalyticAt ℂ f A →
    ∀ i x, retainedPotentialGradient hG f A i x ∈ G.lie := by
  intro J f hReal hf
  apply retainedPotentialGradient_real_of_lines hG hf
  intro B hB
  let X := retainedLinearisingFineScale (N := N) S
  let z (t : ℝ) : Forms := A.val + (t : ℂ) • B.val
  have hZ : Continuous z := continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hC : Continuous (fun t => ‖X (z t)‖) := (X.continuous.comp hZ).norm
  have h0 : ‖X (z 0)‖ < a₃ := by
    rw [show z 0 = A.val by simp [z],retainedLinearisingFineScale_norm]
    exact hSize
  filter_upwards [hC.continuousAt.eventually_lt continuousAt_const h0] with t ht
  have hz (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : z t i x ∈ G.lie :=
    hG.add_mem _ (hA i x) _ (G.smul_mem_lie (hB i x) t)
  exact hReal (z t) hz ((retainedLinearisingFineScale_norm _).symm.trans_lt ht)


/-- The actual scalar Vπ is real when the physical lift, the two
linearising coefficients and the first correction are real. -/
theorem retainedCritical_potential_pi_real (hG : G.LieInput) (U : Cfg)
    (hU : LatticeKappa.IsGField G U) (D : Forms → Rows) (A : Forms)
    (hA : ∀ i x, A i x ∈ G.lie) :
    let J := current (aC S) hG U
    let H := retainedLinearisingHpi hG Ω U J
    let Δπ := dirichletDeltaPi S hG (retainedFunctionalData Ω U J)
    (∀ μ : Rows, (∀ c, μ c ∈ G.lie) → ∀ i x, H μ i x ∈ G.lie) →
    (∀ c, D A c ∈ G.lie) →
    (∀ c, retainedConstraintQuadratic Ω U A A c ∈ G.lie) →
    (∀ X : Forms, (∀ i x, X i x ∈ G.lie) → ∀ i x, piF1 hG (S.ef ⁻¹' Ω) (Δπ X) i x ∈ G.lie) →
    (retainedPotentialPi hG Ω U J D A).im = 0 :=
  retainedCritical_potential_pi_real_on_domain hG Ω U hU D A hA

/-- Real scalar values on the physical small ball give the real
potential gradient used by the first fixed map. -/
theorem retainedCritical_potential_pi_gradient_real (hG : G.LieInput) (U : Cfg)
    (D : Forms → Rows) {a₃ : ℝ} (A : Lie[hG]) (hA : ∀ i x, A.val i x ∈ G.lie)
    (hSize : v[A.val] < a₃) :
    let J := current (aC S) hG U
    let f (A : Lie[hG]) := retainedPotentialPi hG Ω U J D A.val
    (∀ B : Forms, (∀ i x, B i x ∈ G.lie) → v[B] < a₃ → (retainedPotentialPi hG Ω U J D B).im = 0) →
    AnalyticAt ℂ f A →
    ∀ i x, retainedPotentialGradient hG f A i x ∈ G.lie :=
  retainedCritical_potential_pi_gradient_real_on_domain hG Ω U D A hA hSize
end

end CoreLean.WalkLocal
