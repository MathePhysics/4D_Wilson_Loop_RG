import CoreLean.PairDirichletBackgroundOperatorAnalytic

/-! The supported operators for the second equation. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  SmallFieldBlocks SFBounds ConcretePairing CompressedInverse BlockFormDirichlet MultiscaleAverages
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "LayerFields" => LBond S → Mat
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
set_option hygiene false in
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
set_option hygiene false in
local notation "size[" V "," ρ "," p "]" => dirichletWeightedFieldNorm V ρ p

/-- The vector operator corrected by the unprojected second variation. -/
def dirichletGcOperator {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (J : Forms) : Module.End ℂ Forms :=
  DeltaAD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S) -
    dirichletDelta2 hG ΩD V J

/-- The supported Green inverse for the second equation. -/
def dirichletGc {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (J : Forms) : Module.End ℂ Forms :=
  cinv (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletGcOperator hG ΩD V J)

/-- The layer response of the uncorrected supported vector Green operator. -/
def dirichletH0 {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) :
    LayerFields →ₗ[ℂ] Forms :=
  let F := Green[hG,V,ΩD]
  F ∘ₗ QseqStar S (fun _ => True) logM V ∘ₗ retainedLayerInverseL hG ΩD V F

set_option maxRecDepth 4096 in
/-- The unprojected quadratic estimate supplies the contraction for
the supported inverse, series and weighted bounds of the second equation. -/
theorem retained_dirichlet_Gc_of_weighted_correction {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    (hUnit : RetainedPropagatorInvertible hG ΩD V) (J : Forms)
    (base : Bp S) {ρ B C₂ : ℝ} (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hC₂ : 0 ≤ C₂)
    (hSmall : B * C₂ ≤ 1 / 2)
    (hGreen : ∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
      size[V,ρ,base] (Green[hG,V,ΩD] A) ≤ B * M)
    (hSecond : ∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 1 base x * ‖A i x‖ ≤ M) →
      ∀ i x, fineAveragingWeight S ρ 3 base x * ‖dirichletDelta2 hG ΩD V J A i x‖ ≤ C₂ * M) :
    IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletGcOperator hG ΩD V J)) ∧
    (∀ A : Forms, HasSum (fun n : ℕ =>
      ((Green[hG,V,ΩD] * dirichletDelta2 hG ΩD V J)^n) (Green[hG,V,ΩD] A))
      (dirichletGc hG ΩD V J A)) ∧
    ∀ (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
      size[V,ρ,base] (dirichletGc hG ΩD V J A) ≤ 2 * B * M ∧
      size[V,ρ,base] (dirichletGc hG ΩD V J A - Green[hG,V,ΩD] A) ≤ (2 * (B * C₂) * B) * M := by
  refine retained_dirichlet_perturbed_vector_weighted hG hUnit
    (dirichletDelta2 hG ΩD V J) base hρ (mul_nonneg hB hC₂) hSmall ?_ hGreen
  intro A _
  have hSize := dirichletWeightedFieldNorm_nonneg V ρ base A
  have hValue (i : Fin 4) (x : Fine) : fineAveragingWeight S ρ 1 base x * ‖A i x‖ ≤
      size[V,ρ,base] A := by
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc p.1) p.1 := mem_blk_bc S x
    rw [fineAveragingWeight_eq_of_mem_block hx, Real.rpow_one]
    exact ((dirichletWeightedFieldNorm_le_iff V ρ base A).mp le_rfl).1 p i x hx
  have h := hGreen (dirichletDelta2 hG ΩD V J A) (C₂ * size[V,ρ,base] A)
    (mul_nonneg hC₂ hSize) (hSecond A _ hSize hValue)
  exact h.trans_eq (by ring)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
/-- On a regular wide background, the actual layer quadratic estimate
gives the second inverse with a uniform contraction coefficient. -/
theorem retained_dirichlet_Gc_of_wide_regular (G : GaugeGroup N) (hGc : IsClosed G.mats)
    (hG : G.LieInput) (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ a K : ℝ, 0 < a ∧ 0 ≤ K ∧ ∀ S : SeqDom, S.L = L → 21 * S.L ≤ S.R →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) →
      ∀ {ΩD : Set (Tor (ellT S.L S.mT))}, WideDom S (S.ef ⁻¹' ΩD) →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α₀ : ℝ), 0 ≤ α₀ →
        LatticeKappa.IsGField G U →
        S.toDomSeq.RegWide G S.mM U α₀ (dirichletRegularSites S ΩD) →
      ∀ (X : Form1 N (SequenceAverages.N0 S)),
        (∀ i x, x ∈ nearD S (S.ef ⁻¹' ΩD) → X i x ∈ G.lieC) →
      ∀ α₁ : ℝ, 0 ≤ α₁ → RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α₁ →
        (S.L : ℝ) ^ S.mM * α₀ + α₁ ≤ a →
      let V := AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X)
      ∀ (J : Form1 N (SequenceAverages.N0 S)) {ρ B γ₂ : ℝ}, 0 ≤ ρ → 0 ≤ B → 0 ≤ γ₂ →
        RetainedPropagatorInvertible hG ΩD V →
        (∀ b : LBond S, b.ac ^ 3 * ‖dirichletHpiTransposeCurrent hG ΩD V J b‖ ≤ γ₂) →
        let q := B * (48 * (N : ℝ) * K * averagingWeightLoss S ρ ^ 2 * γ₂)
        q ≤ 1 / 2 →
        (∀ (base : Bp S) (A : Form1 N (SequenceAverages.N0 S)) (M : ℝ), 0 ≤ M →
          (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
          size[V,ρ,base] (Green[hG,V,ΩD] A) ≤ B * M) →
        IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletGcOperator hG ΩD V J)) ∧
        (∀ A : Form1 N (SequenceAverages.N0 S), HasSum (fun n : ℕ =>
          ((Green[hG,V,ΩD] * dirichletDelta2 hG ΩD V J)^n) (Green[hG,V,ΩD] A))
          (dirichletGc hG ΩD V J A)) ∧
        ∀ (base : Bp S) (A : Form1 N (SequenceAverages.N0 S)) (M : ℝ), 0 ≤ M →
          (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
          size[V,ρ,base] (dirichletGc hG ΩD V J A) ≤ 2 * B * M ∧
          size[V,ρ,base] (dirichletGc hG ΩD V J A - Green[hG,V,ΩD] A) ≤ (2 * q * B) * M := by
  obtain ⟨a, K, ha, hK, hQuadratic⟩ := dirichletDelta2_weighted_of_wide_regular G hGc hG hconn L hL
  refine ⟨a, K, ha, hK, ?_⟩
  intro S hSL hR hn ΩD hWide U α₀ hα₀ hU hReg X hXlie α₁ hα₁ hX hSmall V J ρ B γ₂ hρ hB hγ₂
    hUnit hCurrent q hq hGreen
  let C₂ := 48 * (N : ℝ) * K * averagingWeightLoss S ρ ^ 2 * γ₂
  have hC₂ : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  have hReady (base : Bp S) :=
    retained_dirichlet_Gc_of_weighted_correction hG hUnit J base hρ hB hC₂ hq (hGreen base)
      (hQuadratic S hSL hR hn hWide U α₀ hα₀ hU hReg X hXlie α₁ hα₁ hX hSmall J hγ₂ hρ hCurrent base)
  let centre : Bp S := ⟨bc S.toDomSeq 0, bc_mem_detB S 0⟩
  exact ⟨(hReady centre).1, (hReady centre).2.1, fun base => (hReady base).2.2⟩

open scoped Classical in
set_option maxRecDepth 4096 in
/-- The weighted estimate for the uncorrected layer response. -/
theorem retained_dirichlet_H0_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (V : Config N (SequenceAverages.N0 S))
    (base : Bp S) {ρ θ C M K B : ℝ}
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (hρt : ρ ≤ θ / 2) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hRM : 18 * (S.L : ℝ) ≤ RM) (hSum : S.toContSeq.r1 1 (θ / 2) ≤ RM)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (ν : LayerFields) (hν : ∀ p, layerAveragingWeight S ρ 1 base p * ‖ν p‖ ≤ M) :
    let F := Green[hG,V,ΩD]
    let T := kerLin (retainedLayerGreenKernel hG V F (ΩD := ΩD))
    IsUnit T →
    (∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
      ‖(Ring.inverse T (single p Z)).ofLp b‖ ≤ C *
        Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖) →
    (∀ (A : Forms) (M' : ℝ), 0 ≤ M' →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M') →
      size[V,ρ,base] (F A) ≤ B * M') →
    let c₁ := 8 * Real.exp ((θ / 2) * (S.L + 2)) * S.toContSeq.c1 1 (θ / 2)
    size[V,ρ,base] (dirichletH0 hG ΩD V ν) ≤
      B * (24 * (N : ℝ) * K * averagingWeightLoss S ρ) * (C * c₁ * Real.sqrt N) * M :=
  retained_layer_response_weighted hG V Green[hG,V,ΩD] base
    hρ hθ hρt hC hM hK hRM hSum hRow ν hν

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

set_option maxRecDepth 4096 in
/-- The second Green inverse is analytic when the two constituent
operators are analytic and the supported inverse exists. -/
theorem dirichletGc_analyticAt {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) {V : E → Config N (SequenceAverages.N0 S)}
    {J : E → Forms} {p₀ : E}
    (hΔ : ∀ A : Forms, AnalyticAt ℂ (fun p => DeltaAD S hG (fun _ => True) logM
      (V p) 1 (S.ef ⁻¹' ΩD) (aC_ne S) A) p₀)
    (hΔ₂ : ∀ A : Forms, AnalyticAt ℂ (fun p => dirichletDelta2 hG ΩD (V p) (J p) A) p₀)
    (hUnit : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletGcOperator hG ΩD (V p₀) (J p₀))))
    (A : Forms) : AnalyticAt ℂ (fun p => dirichletGc hG ΩD (V p) (J p) A) p₀ := by
  have hT (B : Forms) : AnalyticAt ℂ (fun p => dirichletGcOperator hG ΩD (V p) (J p) B) p₀ :=
    (hΔ B).sub (hΔ₂ B)
  exact SFAnalytic.cinv_analyticAt (piF1 hG (S.ef ⁻¹' ΩD)) hT hUnit A

set_option maxRecDepth 4096 in
/-- The uncorrected layer response is analytic at every invertible
retained layer kernel of the uncorrected Green operator. -/
theorem dirichletH0_analyticAt {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) {V : E → Config N (SequenceAverages.N0 S)} {p₀ : E}
    (hQ : ∀ A : Forms, AnalyticAt ℂ (fun p => Qseq S (fun _ => True) logM (V p) A) p₀)
    (hF : ∀ A : Forms, AnalyticAt ℂ (fun p => Green[hG,V p,ΩD] A) p₀)
    (hT : IsUnit (kerLin (retainedLayerGreenKernel hG (V p₀) Green[hG,V p₀,ΩD] (ΩD := ΩD))))
    (ν : LayerFields) : AnalyticAt ℂ (fun p => dirichletH0 hG ΩD (V p) ν) p₀ :=
  retainedLayerLift_background_analyticAt hG ΩD hQ hF hT ν

end

end CoreLean.WalkLocal
