module

public import CoreLean.RetainedLinearisingPairJoint
public import CoreLean.RetainedCriticalReference
public import CoreLean.RetainedFluctuationPropagatorRealCurrent
public import CoreLean.RetainedPotential

@[expose] public section

/-! The action and real operator inputs for the two critical solutions
at the normalized physical reference pair. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators ConcretePairing
  PairConcrete RetainedGauge RetainedVariational BlockFormDirichlet Blocks SFBounds SmallFieldBlocks CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Lie[" hG "]" => lieForms (n := SequenceAverages.N0 S) hG
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "Rows" => (retainedLayerBonds S Ω → Mat)
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "P[" hG "]" => piF1 hG (S.ef ⁻¹' Ω)
set_option quotPrecheck false in
local notation "Δₐ[" hG ", " U "]" =>
  DeltaAD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' Ω) (aC_ne S)

/-- The action and both potentials use the selected physical D. -/
theorem retained_critical_functional_and_potentials_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    {B θ c₄ κ κ' δ r₃ C₂ C₃ C_Q C_K : ℝ} (D : Forms → retainedLayerBonds S ΩD → Mat)
    (hδ : 0 ≤ δ) (hc₄ : 0 < c₄) (hC₃ : 0 ≤ C₃) (hκ : 0 ≤ κ)
    (hr : 0 < retainedLinearisingRadius S.L c₄ κ κ' B)
    (hInv : RetainedPropagatorInvertible hG ΩD U)
    (hU : ∀ i x, U i x ∈ G.complexified)
    (hR : RetainedConstraintRemainderAt ΩD U δ c₄ r₃ C₂ C₃ C_Q C_K) :
    let J := current (aC S) hG U
    let r := retainedLinearisingRadius S.L c₄ κ κ' B
    let C₅ := (1 + κ') * (1 + B) * (2 * κ + 18 * κ' + 72 * S.L / c₄)
    RetainedLinearisingAt hG ΩD U 0 J r θ C₅ D →
    RetainedLinearisingPairAt ΩD U (retainedLinearisingHpi hG ΩD U J) B θ c₄ κ κ' D →
    RetainedLandauCurrentClauses hG ΩD U J →
    RetainedFunctionalAtBackground hG ΩD U J r D ∧
    RetainedPotentialProperties hG r (fun A : Lie[hG] => retainedPotential hG ΩD U J D A.val) ∧
    RetainedPotentialProperties hG r (fun A : Lie[hG] => retainedPotentialPi hG ΩD U J D A.val) := by
  intro J r C₅ hLin hPair hCurrent
  let H := retainedLinearisingHpi hG ΩD U J
  have hV : AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) (0 : Forms)) = U := by
    have ht : truncD S (S.ef ⁻¹' ΩD) (0 : Forms) = 0 := by
      funext i x
      unfold truncD
      split <;> rfl
    rw [ht,RelativeAverage.moveC_zero]
  have hF := retained_functional hG ΩD U 0 J r θ C₅ D hLin
    (by rwa [hV]) (by rwa [hV])
  unfold RetainedFunctionalAt at hF
  rw [hV] at hF
  have hH (ν : retainedLayerBonds S ΩD → Mat) : ∀ i x, H ν i x ∈ G.lieC := retainedLinearisingHpi_mem hG ΩD U J ν
  have hAn : AnalyticOnNhd ℂ (fun A : Lie[hG] => D A.val)
      {A | landauValueNorm (fun _ => 1) (-1) A.val < r} := by
    intro A hA
    have hAv : landauValueNorm (fun _ => 1) (-1) A.val < r := hA
    exact (hPair.analytic A.val hAv.le).comp ((lieForms hG).subtype.toContinuousLinearMap.analyticAt A)
  have hD₀ (A : Lie[hG]) (hA : landauValueNorm (fun _ => 1) (-1) A.val < r) :
      retainedLinearisingLayerNorm ΩD (fun _ => 1) (D A.val) ≤
        (2 * κ) * landauValueNorm (fun _ => 1) (-1) A.val^2 ∧
      D A.val = retainedConstraintRemainder ΩD U (A.val - H (D A.val)) :=
    ⟨hPair.value_bound A.val hA.le, (hPair.solves A.val hA.le).2⟩
  have hProperties := retained_potentials_of_fixedPoint hG ΩD U J hU H hH D hr
    (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hκ) hδ hc₄ hC₃ hR hAn hD₀
  exact ⟨hF, hProperties (hessLin (aC S) hG (aC_ne S) U),
    hProperties (hessLin (aC S) hG (aC_ne S) U - dirichletDeltaPi S hG (retainedFunctionalData ΩD U J))⟩

/-- The action and both potentials use the selected physical D. -/
theorem retained_critical_functional_and_potentials (hG : G.LieInput) (U : Cfg)
    {α₀ a₄ B_H C₆ δ r₃ C₂ C₃ C_Q C_K : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (hδ : 0 ≤ δ) (hc₄ : 0 < d.c₄) (hC₃ : 0 ≤ C₃) (hκ : 0 ≤ d.κ) (ha₄ : 0 < a₄)
    (hInv : RetainedPropagatorInvertible hG Ω U)
    (hU : ∀ i x, U i x ∈ G.complexified)
    (hR : RetainedConstraintRemainderAt Ω U δ d.c₄ r₃ C₂ C₃ C_Q C_K) :
    let J := current (aC S) hG U
    let r := retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B
    RetainedLandauCurrentClauses hG Ω U J →
    RetainedFunctionalAtBackground hG Ω U J r d.D ∧
    RetainedPotentialProperties hG r (fun A : Lie[hG] => retainedPotential hG Ω U J d.D A.val) ∧
    RetainedPotentialProperties hG r (fun A : Lie[hG] => retainedPotentialPi hG Ω U J d.D A.val) := by
  intro J r hCurrent
  exact retained_critical_functional_and_potentials_on_domain hG Ω U d.D hδ hc₄ hC₃ hκ
    ((mul_pos (by norm_num) ha₄).trans d.argument_small) hInv hU hR d.base_linearising d.linearising hCurrent

/-- The weighted sequence estimate gives a uniform unweighted norm
bound at the physical reference. -/
theorem retained_critical_reference_Q_bound_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    {δ CQ : ℝ} (hδ : 0 ≤ δ) (hBounds : RetainedAverageWeighted S hG U δ CQ) (A : Forms) :
    retainedLinearisingLayerNorm ΩD (fun _ => 1) (retainedLinearisingAverage ΩD U A) ≤
      2 * retainedAverageWeightLoss S δ * landauValueNorm (fun _ => 1) (-1) A := by
  let v := landauValueNorm (fun _ => 1) (-1) A
  have hv : 0 ≤ v := retainedLinearisingValue_nonneg (fun _ => 1) (fun _ => zero_le_one) A
  have hW : RetainedAverageWeight S δ (fun _ => 1) := retainedLinearisingWeight_one (δ / 8) (by positivity)
  have hLoss : 0 ≤ retainedAverageWeightLoss S δ := by unfold retainedAverageWeightLoss; positivity
  have hq : 0 ≤ 2 * retainedAverageWeightLoss S δ * v := by positivity
  apply (retainedLinearisingLayerNorm_le ΩD _ _ hq).2
  intro c
  apply (hBounds.weighted_bounds _ hW (-1) (by norm_num)).1 A v hv _ c.val
  intro i x
  exact landauValue_sample_le (fun _ => 1) (-1) A i x

/-- The weighted sequence estimate gives a uniform unweighted norm
bound at the physical reference. -/
theorem retained_critical_reference_Q_bound (hG : G.LieInput) (U : Cfg)
    {δ CQ : ℝ} (hδ : 0 ≤ δ) (hBounds : RetainedAverageWeighted S hG U δ CQ) (A : Forms) :
    retainedLinearisingLayerNorm Ω (fun _ => 1) (retainedLinearisingAverage Ω U A) ≤
      2 * retainedAverageWeightLoss S δ * landauValueNorm (fun _ => 1) (-1) A :=
  retained_critical_reference_Q_bound_on_domain hG Ω U hδ hBounds A

/-- The two physical lifts and the first precision preserve real forms.
The gauge correction is real after its physical fine projection. -/
theorem retained_critical_reference_real_operators_on_domain (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    (hU : LatticeKappa.IsGField G U) (hUc : ∀ i x, U i x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hInv : RetainedPropagatorInvertible hG ΩD U)
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie)
    (h₂ : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    (hC₂ : ∀ A B : Forms, (∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) →
      ∀ c, C2 S (fun _ => True) logM U A B c ∈ G.lie) :
    let J := current (aC S) hG U
    let Δπ := dirichletDeltaPi S hG (retainedFunctionalData ΩD U J)
    let Fπ := dirichletGpi S hG (retainedFunctionalData ΩD U J)
    let F₁ := dirichletG1 hG ΩD U J
    IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (DeltaAD S hG (fun _ => True) logM U 1 (S.ef ⁻¹' ΩD) (aC_ne S) - Δπ)) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG U Fπ)) →
    IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S ΩD) (V := lieCE hG) (retainedLayerGreenKernel hG U F₁)) →
    (∀ A : Forms, piF1 hG (S.ef ⁻¹' ΩD) A = A → (∀ i x, A i x ∈ G.lie) → ∀ i x, retainedFluctuationFinePrecision hG ΩD U J A i x ∈ G.lie) ∧
    (∀ ν : (retainedLayerBonds S ΩD → Mat), (∀ c, ν c ∈ G.lie) → ∀ i x, retainedLinearisingHpi hG ΩD U J ν i x ∈ G.lie) ∧
    (∀ ν : (retainedLayerBonds S ΩD → Mat), (∀ c, ν c ∈ G.lie) → ∀ i x, dirichletH1 hG ΩD U J (retainedLayerExtendL ΩD ν) i x ∈ G.lie) ∧
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ i x, (piF1 hG (S.ef ⁻¹' ΩD)) (Δπ A) i x ∈ G.lie) ∧
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, retainedConstraintQuadratic ΩD U A A c ∈ G.lie) := by
  intro J Δπ Fπ F₁ hπ hπLayer h₁ h₁Layer
  have hJ : ∀ i x, (J i x).conjTranspose = J i x :=
    retainedFluctuation_current_hermitian hG U hU.gauge
  have hPrec := retainedFluctuation_corrected_precision_real hG ΩD U J hU hUc hW hInv hQ hJ
    h₂ hC₂ hπ hπLayer
  have hF₁ := retainedFluctuation_green_mem_real hG ΩD U J h₁ hPrec
  have hRealLayer (ν : (retainedLayerBonds S ΩD → Mat)) (hν : ∀ c, ν c ∈ G.lie) (c : LBond S) :
      retainedLayerExtendL ΩD ν c ∈ G.lie := by
    rw [retainedLayerExtendL_eq]
    by_cases hc : c ∈ retainedLayerBonds S ΩD
    · simpa only [extendLayerData,dif_pos hc] using hν ⟨c,hc⟩
    · simpa only [extendLayerData,dif_neg hc] using G.zero_mem_lie
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A hPA hA
    exact (hPrec A ⟨hPA,hA⟩).2
  · intro ν hν
    exact (retainedFluctuation_Hpi_real_at_gauge hG ΩD U J hU hW hInv hQ hJ hπ hπLayer
      (retainedLayerExtendL ΩD ν) (hRealLayer ν hν)).2
  · intro ν hν
    exact (retainedFluctuation_H1_real hG ΩD U J h₁Layer (fun A hA => hQ A hA.2) hF₁
      (retainedLayerExtendL ΩD ν) (hRealLayer ν hν)).2
  · intro A hA
    exact retained_landau_deltaPi_mem_lie hG ΩD U J hU.gauge hW hInv.1 hInv.2.1 hJ A (fun i x => (hA i x).1)
  · intro A hA c
    exact hC₂ A A hA hA c.val


/-- The two physical lifts and the first precision preserve real forms.
The gauge correction is real after its physical fine projection. -/
theorem retained_critical_reference_real_operators (hG : G.LieInput) (U : Cfg)
    (hU : LatticeKappa.IsGField G U) (hUc : ∀ i x, U i x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      (Wf S U y x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    (hInv : RetainedPropagatorInvertible hG Ω U)
    (hQ : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, Q[U] A c ∈ G.lie)
    (h₂ : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    (hC₂ : ∀ A B : Forms, (∀ i x, A i x ∈ G.lie) → (∀ i x, B i x ∈ G.lie) →
      ∀ c, C2 S (fun _ => True) logM U A B c ∈ G.lie) :
    let J := current (aC S) hG U
    let Δπ := dirichletDeltaPi S hG (retainedFunctionalData Ω U J)
    let Fπ := dirichletGpi S hG (retainedFunctionalData Ω U J)
    let F₁ := dirichletG1 hG Ω U J
    IsUnit (ckern P[hG] (Δₐ[hG, U] - Δπ)) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG) (retainedLayerGreenKernel hG U Fπ)) →
    IsUnit (ckern P[hG] (dirichletG1Operator hG Ω U J)) →
    IsUnit (kerLin (ι := retainedLayerBonds S Ω) (V := lieCE hG) (retainedLayerGreenKernel hG U F₁)) →
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ i x, retainedFluctuationFinePrecision hG Ω U J A i x ∈ G.lie) ∧
    (∀ ν : Rows, (∀ c, ν c ∈ G.lie) → ∀ i x, retainedLinearisingHpi hG Ω U J ν i x ∈ G.lie) ∧
    (∀ ν : Rows, (∀ c, ν c ∈ G.lie) → ∀ i x, retainedCriticalLiftOne hG U ν i x ∈ G.lie) ∧
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ i x, P[hG] (Δπ A) i x ∈ G.lie) ∧
    (∀ A : Forms, (∀ i x, A i x ∈ G.lie) → ∀ c, retainedConstraintQuadratic Ω U A A c ∈ G.lie) := by
  intro J Δπ Fπ F₁ hπ hπLayer h₁ h₁Layer
  obtain ⟨hT,hH,hH₁,hπR,h₂R⟩ :=
    retained_critical_reference_real_operators_on_domain hG Ω U hU hUc hW hInv hQ h₂ hC₂ hπ hπLayer h₁ h₁Layer
  exact ⟨fun A hA => hT A
    (retained_critical_torus_piF1 hG A (fun i x => G.lie_subset_lieC (hA i x))) hA,hH,hH₁,hπR,h₂R⟩

/-- The real chart provides a small invariant ball for the actual D.
The result extends to its full open ball, with the same selected map. -/
theorem retained_critical_reference_transform_real_on_domain (hG : G.LieInput) (hGc : IsClosed G.mats)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Cfg)
    {B θ c₄ κ κ' δ r₃ C₂ C₃ C_Q C_K t : ℝ} (D : Forms → retainedLayerBonds S ΩD → Mat)
    (hB : 1 ≤ B) (hθ : 0 < θ) (hθδ : θ ≤ δ / 8) (hc₄ : 0 < c₄)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hκ : κ = (C₂ + 1) * (S.L : ℝ)^2)
    (hκ' : κ' = (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ)
    (hR : RetainedConstraintRemainderAt ΩD U δ c₄ r₃ C₂ C₃ C_Q C_K)
    (hCreal : ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      landauValueNorm (fun _ => 1) (-1) A < t → ∀ c, retainedConstraintRemainder ΩD U A c ∈ G.lie)
    (ht : 0 < t) :
    let H := retainedLinearisingHpi hG ΩD U (current (aC S) hG U)
    let r := retainedLinearisingRadius S.L c₄ κ κ' B
    let C₅ := (1 + κ') * (1 + B) * (2 * κ + 18 * κ' + 72 * S.L / c₄)
    RetainedLinearisingAt hG ΩD U 0 (current (aC S) hG U) r θ C₅ D →
    RetainedLinearisingPairAt ΩD U H B θ c₄ κ κ' D →
    RetainedLinearisingHBound ΩD U H B θ →
    (∀ ν : (retainedLayerBonds S ΩD → Mat), (∀ c, ν c ∈ G.lie) → ∀ i x, H ν i x ∈ G.lie) →
    ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      landauValueNorm (fun _ => 1) (-1) A < retainedLinearisingRadius S.L c₄ κ κ' B →
      (∀ c, D A c ∈ G.lie) ∧ ∀ i x, (A-H (D A)) i x ∈ G.lie := by
  intro H r C₅ hLin hPair hH hHreal A hA hAv
  let c := min c₄ ((S.L : ℝ) * t / 2)
  have hL : 0 < (S.L : ℝ) := by exact_mod_cast S.Lpos
  have hc : 0 < c := lt_min hc₄ (by positivity)
  have hcc : c ≤ c₄ := min_le_left _ _
  have hcT : c ≤ (S.L : ℝ) * t / 2 := min_le_right _ _
  let ε := retainedLinearisingRadius S.L c κ κ' B
  have hκp : 0 < κ := by rw [hκ]; positivity
  have hκ'p : 0 < κ' := by rw [hκ']; unfold retainedAverageWeightLoss; positivity
  have hε : 0 < ε := (retainedLinearisingRadius_conditions (S := S) (zero_le_one.trans hB) hc hκp hκ'p).1
  have hRs := retainedConstraintRemainder_shrink hc hcc hC₃ hR
  have hCReal (B : Forms) (hB : ∀ i x, B i x ∈ G.lie)
      (hBv : (S.L : ℝ) * landauValueNorm (fun _ => 1) (-1) B ≤ c) :
      ∀ c, retainedConstraintRemainder ΩD U B c ∈ G.lie := by
    apply hCreal B hB
    by_contra! h
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left h hL.le))
      (hBv.trans_lt (hcT.trans_lt (half_lt_self (mul_pos hL ht))))
  have hCanon := retained_critical_linearising_real_on_domain hG hGc ΩD U H hcc hB hθ hθδ hc hC₂ hC₃
    hH hRs hHreal hCReal D
  have hd := hPair
  rw [hκ, hκ'] at hd
  have hRealSmall (B : Forms) (hRB : ∀ i x, B i x ∈ G.lie)
      (hV : landauValueNorm (fun _ => 1) (-1) B < ε) : ∀ c, D B c ∈ G.lie := by
    have hv := hV.le
    unfold ε at hv
    rw [hκ, hκ'] at hv
    exact (hCanon hd B hRB hv).1
  have hD : ∀ c, D A c ∈ G.lie :=
    retained_critical_linearising_real_of_small_ball_on_domain hG ΩD U (current (aC S) hG U) D
      hLin hε hRealSmall A hA hAv
  refine ⟨hD, fun i x => ?_⟩
  change A i x - H (D A) i x ∈ G.lie
  rw [sub_eq_add_neg]
  exact hG.add_mem _ (hA i x) _ (G.neg_mem_lie (hHreal _ hD i x))

/-- The real chart provides a small invariant ball for the actual D.
The result extends to its full open ball, with the same selected map. -/
theorem retained_critical_reference_transform_real (hG : G.LieInput) (hGc : IsClosed G.mats) (U : Cfg)
    {α₀ a₄ B_H C₆ δ r₃ C₂ C₃ C_Q C_K t : ℝ}
    (d : RetainedCriticalSolutionData hG U α₀ a₄ B_H C₆)
    (hB : 1 ≤ d.B) (hθ : 0 < d.θ) (hθδ : d.θ ≤ δ / 8) (hc₄ : 0 < d.c₄)
    (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hκ : d.κ = (C₂ + 1) * (S.L : ℝ)^2)
    (hκ' : d.κ' = (C₃ + 1) * (S.L : ℝ) * retainedAverageWeightLoss S δ)
    (hR : RetainedConstraintRemainderAt Ω U δ d.c₄ r₃ C₂ C₃ C_Q C_K)
    (hCharts : RetainedCriticalChartsAt S G U t) (ht : 0 < t) :
    let H := retainedLinearisingHpi hG Ω U (current (aC S) hG U)
    RetainedLinearisingHBound Ω U H d.B d.θ →
    (∀ ν : Rows, (∀ c, ν c ∈ G.lie) → ∀ i x, H ν i x ∈ G.lie) →
    ∀ A : Forms, (∀ i x, A i x ∈ G.lie) →
      landauValueNorm (fun _ => 1) (-1) A < retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B →
      (∀ c, d.D A c ∈ G.lie) ∧ ∀ i x, retainedCriticalTransform d A i x ∈ G.lie := by
  intro H hH hHreal A hA hAv
  change (∀ c, d.D A c ∈ G.lie) ∧ ∀ i x, (A-H (d.D A)) i x ∈ G.lie
  with_reducible
    exact retained_critical_reference_transform_real_on_domain hG hGc Ω U d.D hB hθ hθδ hc₄ hC₂ hC₃
      hκ hκ' hR hCharts.remainder_real ht d.base_linearising d.linearising hH hHreal A hA hAv

end

end CoreLean.WalkLocal
