module

public import CoreLean.RetainedCriticalSliceMinimum
public import CoreLean.RetainedCriticalSlicePositive
public import CoreLean.RetainedCriticalCurrentTorus

@[expose] public section

/-! The first divergence fixed point is the strict minimum of the physical slice. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators BlockFormDirichlet
  PairConcrete ConcretePairing CompressedInverse SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Z[" hG "," U "]" => (retainedRealFluctuations hG Ω U)
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "v[" A "]" => landauValueNorm (fun _ => 1) (-1) A
local notation "⟪" A "," B "⟫" => pairForm1 (aC S) A B

/-- **The first fixed point as a minimum.** The physical real operator
identities are those of the Landau and fluctuation propagator results,
with the same linearising map and fixed point selected at the pair. -/
theorem retained_critical_slice_minimum (hG : G.LieInput) (hGc : IsClosed G.mats) (U : Cfg)
    {α₀ a₄ B_H C₆ B₁ δ₁ : ℝ} (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (ha₄ : 0 < a₄) (hRM : 2 * S.L ≤ S.R * S.L^S.mM)
    (hU : LatticeKappa.IsGField G U) (hUnits : RetainedPropagatorInvertible hG Ω U)
    (hQreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie) :
    let a₃ := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
    let J := current (aC S) hG U
    let F := dirichletG1 hG Ω U J
    let T := retainedFluctuationFinePrecision hG Ω U J
    let H := retainedLinearisingHpi hG Ω U J
    let Δπ := dirichletDeltaPi S hG (retainedFunctionalData Ω U J)
    IsUnit (ckern (piF1 hG (S.ef ⁻¹' Ω)) (dirichletG1Operator hG Ω U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG) (retainedLayerGreenKernel hG U F)) →
    RetainedFluctuationClaims hG Ω U 0 J B₁ δ₁ →
    RetainedLandauCurrentClauses hG Ω U J →
    RetainedFunctionalAtBackground hG Ω U J a₃ d.D →
    RetainedPotentialProperties hG a₃ (fun A : Lie[hG] => retainedPotentialPi hG Ω U J d.D A.val) →
    (∀ B : Forms, (∀ i x, B i x ∈ G.lie) → ∀ i x, T B i x ∈ G.lie) →
    (∀ μ : Rows, (∀ c, μ c ∈ G.lie) → ∀ i x, H μ i x ∈ G.lie) →
    (∀ B : Forms, (∀ i x, B i x ∈ G.lie) → ∀ i x, piF1 hG (S.ef ⁻¹' Ω) (Δπ B) i x ∈ G.lie) →
    (∀ B : Forms, (∀ i x, B i x ∈ G.lie) → v[B] < a₃ → ∀ c, d.D B c ∈ G.lie) →
    (∀ B : Forms, (∀ i x, B i x ∈ G.lie) → ∀ c, retainedConstraintQuadratic Ω U B B c ∈ G.lie) →
    (∀ b : Rows, (∀ c, b c ∈ G.lie) → ∀ i x, retainedCriticalLiftOne hG U b i x ∈ G.lie) →
    RetainedCriticalSliceMinimumAt d := by
  intro a₃ J F T H Δπ hFine hLayer hFluct hLandau hFunc hPot hTreal hHreal hΔπ hDreal hC₂ hLiftReal
  let f (A : Lie[hG]) := retainedPotentialPi hG Ω U J d.D A.val
  let C := retainedFluctuationCovariance hG Ω U J
  let P := retainedFluctuationProjection hG Ω U J
  have hMove : AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) (0 : Forms)) = U := by
    have hTrunc : truncD S (S.ef ⁻¹' Ω) (0 : Forms) = 0 := by
      funext i x
      unfold truncD
      split <;> rfl
    rw [hTrunc,RelativeAverage.moveC_zero]
  unfold RetainedFluctuationClaims at hFluct
  dsimp only at hFluct
  have hJ₀ : J = current (aC S) hG (AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) (0 : Forms))) := by rw [hMove]
  have hU₀ : LatticeKappa.IsGField G (AverageHolo.moveC U (truncD S (S.ef ⁻¹' Ω) (0 : Forms))) := hMove.symm ▸ hU
  have hAlgebra := hFluct.2.1 hJ₀
  have hRange := (hFluct.2.2 hJ₀ hU₀).2.2.1
  rw [hMove] at hAlgebra hRange
  have hProjection (A : Z[hG,U]) : P A.val = A.val :=
    hAlgebra.2.2.2.2.2.2.1 A.val A.property.1.1.1 A.property.1.2 A.property.2
  have hCF : C = P ∘ₗ F := hAlgebra.2.2.2.2.2.2.2.1
  have hC : ∀ A ∈ retainedRealForms hG Ω, C A ∈ Z[hG,U] := by
    intro A hA
    have hm : C A ∈ Set.range (fun B : retainedRealForms hG Ω => C B.val) := ⟨⟨A,hA⟩,rfl⟩
    rw [hRange] at hm
    exact hm
  have hFpos (A : Forms) (hA : ∀ i x, A i x ∈ G.lie) (hne : A ≠ 0) : 0 < (⟪F A,A⟫).re := by
    have h := ((hLandau rfl).2.2.2.2 hU).2.1
    have hSet : F ∈ ({dirichletGpi S hG (retainedFunctionalData Ω U J),F} : Set (Module.End ℂ Forms)) :=
      Set.mem_insert_of_mem _ (Set.mem_singleton _)
    exact h F hSet A (retained_critical_torus_piF1 hG A (fun i x => GaugeGroup.lie_subset_lieC (hA i x))) hA hne
  have hJ (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : J i x ∈ G.lie := by
    have h := RetainedVariational.supportCurrent_mem_lie hG Set.univ U hU i x
    rwa [RetainedVariational.supportCurrent_univ S hG U] at h
  have hScalarReal (B : Forms) (hB : ∀ i x, B i x ∈ G.lie) (hBsize : v[B] < a₃) :
      (retainedPotentialPi hG Ω U J d.D B).im = 0 :=
    retainedCritical_potential_pi_real hG U hU d.D B hB hHreal (hDreal B hB hBsize) (hC₂ B hB) hΔπ
  have hGradReal (B : Lie[hG]) (hB : ∀ i x, B.val i x ∈ G.lie) (hBsize : v[B.val] < a₃) :
      ∀ i x, retainedPotentialGradient hG f B i x ∈ G.lie :=
    retainedCritical_potential_pi_gradient_real hG U d.D B hB hBsize hScalarReal (hPot.1 B hBsize)
  have hSym (A B : Forms) : ⟪T A,B⟫ = ⟪A,T B⟫ :=
    retainedFluctuationFinePrecision_symm hG Ω U J hUnits hFine A B
  intro b hb hb₄
  let B := retainedCriticalLiftOne hG U b
  have hBreal := hLiftReal b hb
  have hBc (i : Fin 4) (x : Site (SequenceAverages.N0 S)) : B i x ∈ G.lieC :=
    GaugeGroup.lie_subset_lieC (hBreal i x)
  let B' : Lie[hG] := ⟨B,hBc⟩
  have hBn : landauFieldNorm U (fun _ => 1) B ≤ a₄ :=
    ((d.lift_bound b (fun c => GaugeGroup.lie_subset_lieC (hb c))).2).trans hb₄
  have hQB : retainedLinearisingAverage Ω U B = b := by
    have hQ (A : Forms) (hA : piF1 hG (S.ef ⁻¹' Ω) A = A) (c : retainedLayerBonds S Ω) :
        Q[U] A c.val ∈ G.lieC := by
      -- The support of the retained inverse supplies the complex Lie condition.
      have hAc : ∀ i x, A i x ∈ G.lieC := by rw [← hA]; exact QLieC.piF1_mem hG _ _
      choose R hR I hI h using fun i x => RelativeAverage.lieC_parts (hAc i x)
      have hRI : A = R + Complex.I • I := by
        funext i x
        exact (h i x).1
      rw [hRI,map_add,map_smul,Pi.add_apply,Pi.smul_apply]
      exact (GaugeGroup.lieCSubmodule hG).add_mem (GaugeGroup.lie_subset_lieC (hQreal R hR c.val))
        ((GaugeGroup.lieCSubmodule hG).smul_mem _ (GaugeGroup.lie_subset_lieC (hQreal I hI c.val)))
    funext c
    change Q[U] (dirichletH1 hG Ω U J (retainedLayerExtendL Ω b)) c.val = b c
    rw [retainedLayerExtendL_eq Ω b]
    exact retained_landau_layer_rightInverse hG Ω U F hLayer
      (P_cinv (piF1_idem hG _)) hQ b (fun c => GaugeGroup.lie_subset_lieC (hb c)) c
  have hRB : retainedFunctionalGauge hG Ω U B = 0 := by
    have hg := (hLandau rfl).2.2.2.1.2.2.2
    have hAt := LinearMap.congr_fun hg (retainedLayerExtendL Ω b)
    have hP : piF1 hG (S.ef ⁻¹' Ω) B = B := retained_critical_torus_piF1 hG B hBc
    change RsD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω)
      (piF0 hG (S.ef ⁻¹' Ω) (Ds1L (aC S) U (piF1 hG (S.ef ⁻¹' Ω) B))) = 0 at hAt
    rw [hP,retainedFluctuation_RsD_piF0] at hAt
    exact hAt
  have hMem := retainedCritical_slice_centre_mem hG hGc U d ha₄.le hRM hQreal b hb hb₄
    hJ hBreal hQB hRB hC hGradReal
  refine ⟨hMem,?_⟩
  have hCompare := retainedCritical_slice_strict_comparison hG U d b hRM hQreal hMem hBn
  with_reducible refine hCompare hSym hFunc hPot ?_ ?_
  · intro h
    obtain ⟨hReal,hQ,hR⟩ := (retainedCritical_fluctuation_iff hG U hRM hQreal h.val).1 h.property
    have hZ (i : Fin 4) (x : Site (SequenceAverages.N0 S)) := GaugeGroup.lie_subset_lieC (hReal i x)
    have hStationary := retainedCritical_slice_stationary hG U d b hb hb₄ hUnits hBc hMem
    have hAnalytic := hPot.1
    with_reducible exact hStationary hFine hLayer hCF hFunc hAnalytic h.val hZ hQ hR (hProjection h)
  intro A hA
  have hPos := retainedCritical_slice_hessian_pos hG hGc U d ha₄ hUnits B' A hA.1 hBn hA.2.2.2
  with_reducible exact hPos hFine hLayer hCF hProjection hC hTreal hFpos hPot hGradReal
end

end CoreLean.WalkLocal
