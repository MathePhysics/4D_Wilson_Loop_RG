import CoreLean.RetainedFluctuationPropagator
import CoreLean.WalkPhysicalBlockBounds

/-! Physical block estimates for the retained fluctuation covariance. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SmallFieldBlocks SFBounds PairConcrete SequenceOperators
  ConcretePairing CompressedInverse SequenceIndex BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "LayerFields" => LBond S → Mat
local notation "a₀" => a0 S
local notation "spacing[" p "]" => (a₀ * aB S p)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)

set_option maxRecDepth 4096 in
/-- The retained compression of the average in the layer order-one norm. -/
theorem retainedFluctuation_Q_weighted_value {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    {ρ K : ℝ} (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hRM : 18 * (S.L : ℝ) ≤ RM)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (base : Bp S) (A : Forms) (hA : piF1 hG (S.ef ⁻¹' ΩD) A = A)
    {M : ℝ} (hM : 0 ≤ M) (hValue : ∀ i x, fineAveragingWeight S ρ 1 base x * ‖A i x‖ ≤ M) :
    ∀ c : LBond S, layerAveragingWeight S ρ 1 base c * ‖retainedFluctuationQ hG ΩD V A c‖ ≤
      Real.sqrt N * (8 * K * averagingWeightLoss S ρ * M) := by
  classical
  have hAvg := (qseq_weighted_bounds_of_rows S V hK hRow hRM hρ (σ := 1) (by norm_num) base).1 A M hM hValue
  intro c
  let w := layerAveragingWeight S ρ 1 base c
  have hw : 0 ≤ w := by
    dsimp only [w, layerAveragingWeight]
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg c.ac_pos.le _)
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · simp only [retainedFluctuationQ, retainedLayerExtendL, retainedLayerRestrictL, LinearMap.comp_apply,
      LinearMap.pi_apply, dite_eq_left hc, LinearMap.proj_apply, piFun, LinearMap.coe_mk,
      AddHom.coe_mk, hA]
    calc
      _ ≤ w * (Real.sqrt N * ‖Qseq S (fun _ => True) logM V A c‖) :=
        mul_le_mul_of_nonneg_left (opNorm_proj_le hG _) hw
      _ = Real.sqrt N * (w * ‖Qseq S (fun _ => True) logM V A c‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hAvg c) (Real.sqrt_nonneg _)
  · simp only [retainedFluctuationQ, retainedLayerExtendL, LinearMap.comp_apply,
      LinearMap.pi_apply, dite_eq_right hc, LinearMap.zero_apply, norm_zero, mul_zero]
    dsimp only [averagingWeightLoss]
    positivity

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
-- The weights on the fine and layer fields match at the retained average.
/-- The weighted layer term of the fluctuation covariance follows from
the weighted fine Green and minimiser estimates. -/
theorem retainedFluctuation_layer_term_weighted {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    {ρ K Bv Bh : ℝ} (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hBv : 0 ≤ Bv)
    (hRM : 18 * (S.L : ℝ) ≤ RM)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (base : Bp S) (f : Forms) {M : ℝ} (hM : 0 ≤ M) :
    let F := dirichletG1 hG ΩD V J
    let H := dirichletH1 hG ΩD V J
    let Q := retainedFluctuationQ hG ΩD V
    dirichletWeightedFieldNorm V ρ base (F f) ≤ Bv * M →
    (∀ (ν : LayerFields) (m : ℝ), 0 ≤ m →
      (∀ c, layerAveragingWeight S ρ 1 base c * ‖ν c‖ ≤ m) →
      dirichletWeightedFieldNorm V ρ base (H ν) ≤ Bh * m) →
    dirichletWeightedFieldNorm V ρ base (H (Q (F f))) ≤
      Bh * (Real.sqrt N * (8 * K * averagingWeightLoss S ρ * (Bv * M))) := by
  intro F H Q hGreen hMinimiser
  have hP : piF1 hG (S.ef ⁻¹' ΩD) (F f) = F f :=
    P_cinv (T := dirichletG1Operator hG ΩD V J) (piF1_idem hG _) _
  have hValue (i : Fin 4) (x : Fine) : fineAveragingWeight S ρ 1 base x * ‖F f i x‖ ≤ Bv * M := by
    let p : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hx : x ∈ block[p] := mem_blk_bc S x
    rw [fineAveragingWeight_eq_of_mem_block hx, Real.rpow_one]
    exact ((dirichletWeightedFieldNorm_le_iff V ρ base (F f)).mp hGreen).1 p i x hx
  have hQ := retainedFluctuation_Q_weighted_value hG ΩD V hρ hK hRM hRow base (F f) hP
    (mul_nonneg hBv hM) hValue
  exact hMinimiser _ _ (by dsimp only [averagingWeightLoss]; positivity) hQ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
-- Apply the arbitrary-source contraction after estimating the uncorrected response.
/-- The corrected Green response to a supported scalar gradient in the
weighted field norm, using the relative inverse bound. -/
theorem retainedFluctuation_weighted_gradient_response {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)} (J : Forms)
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c : ℝ}
    (hPhys : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8) (hScale : 4 * Real.log S.L ≤ (r / 8) * RM)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hβ₀ : 0 ≤ β₀) (hBβ : 0 ≤ Bβ) (hB'₀ : 0 ≤ B'₀)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (base : Bp S) (ψ : Scalars) (hψP : piF0 hG (S.ef ⁻¹' ΩD) ψ = ψ)
    {M : ℝ} (hM : 0 ≤ M)
    (hψ : ∀ p : Bp S, weight[ρ,p,base] * scalarCutoffNorm U p ε (determiningCutoff p) ψ ≤
      spacing[p] ^ (-2 : ℝ) * M) :
    let F := dirichletG1 hG ΩD V J
    let G₀ := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    (∀ A : Forms, dirichletWeightedFieldNorm V ρ base (F A) ≤
      2 * dirichletWeightedFieldNorm V ρ base (G₀ A)) →
    dirichletWeightedFieldNorm V ρ base (F (retainedFluctuationD hG ΩD V ψ)) ≤
      2 * ((S.L : ℝ) ^ (4 : ℝ) * max (768 * Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2)) (2 * B'₀) * c) * M := by
  intro F G₀ hRel
  let P₁ := piF1 hG (S.ef ⁻¹' ΩD)
  let K := (S.L : ℝ) ^ (4 : ℝ) * max (768 * Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2)) (2 * B'₀) * c
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hSum base)
  have hComp : F (retainedFluctuationD hG ΩD V ψ) = F (D0L (aC S) V ψ) := by
    change F (P₁ (D0L (aC S) V (piF0 hG (S.ef ⁻¹' ΩD) ψ))) = _
    rw [hψP]
    exact cinv_P (P := P₁) (T := dirichletG1Operator hG ΩD V J) (piF1_idem hG _) _
  have hG₀ : dirichletWeightedFieldNorm V ρ base (G₀ (D0L (aC S) V ψ)) ≤ K * M := by
    refine dirichletWeightedFieldNorm_of_pointwise fun y i x hx => ?_
    have hv := retained_vector_scalar_gradient_weighted hG hPhys hρ hρr hScale hRM hβ₀ hBβ hB'₀
      y base x hx (hSum y) ψ hM hψ i
    have hFirst : (S.L : ℝ) ^ (4 : ℝ) * (768 * Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2)) * c ≤ K := by
      dsimp only [K]
      gcongr
      exact le_max_left _ _
    have hSecond : (S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c ≤ K := by
      dsimp only [K]
      gcongr
      exact le_max_right _ _
    have ha : 0 ≤ spacing[y] := mul_nonneg (a0_pos S).le (aB_pos S y).le
    have hScale' (t σ : ℝ) (ht : t ≤ K) :
        t * spacing[y]^σ * M ≤ spacing[y]^σ * (K * M) := by
      rw [mul_assoc, mul_left_comm (spacing[y]^σ)]
      exact mul_le_mul_of_nonneg_right ht (mul_nonneg (Real.rpow_nonneg ha _) hM)
    exact ⟨hv.1.trans (hScale' _ _ hFirst), fun b κ => (hv.2 b κ).trans (hScale' _ _ hSecond)⟩
  rw [hComp]
  exact ((hRel _).trans (mul_le_mul_of_nonneg_left hG₀ (by norm_num))).trans_eq (by dsimp only [K]; ring)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
-- Absorb the cubed source spacing by half the original rate.
/-- A bound of the weighted field response gives the physical value
and gradient block bounds at a quarter of the layer decay rate. -/
theorem retainedFluctuation_block_bounds_of_weighted
    (V : Config N (SequenceAverages.N0 S)) (C : Module.End ℂ Forms)
    {θ K B₁ : ℝ} (hθ : 0 < θ) (hK : 0 ≤ K) (hRM : 12 * Real.log S.L ≤ θ * RM)
    (hB₁ : (S.L : ℝ)^3 * K ≤ B₁)
    (hWeighted : ∀ (p : Bp S) (f : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S (θ / 2) 3 p x * ‖f i x‖ ≤ M) →
      dirichletWeightedFieldNorm V (θ / 2) p (C f) ≤ K * M)
    (y p : Bp S) (x : Fine) (hx : x ∈ block[y])
    (b : Bool) (i κ : Fin 4) (f : Forms) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ j z, ‖f j z‖ ≤ M) (hSupp : ∀ j z, z ∉ block[p] → f j z = 0) :
    ‖C f i x‖ ≤ (B₁ * Real.exp (-(θ / 4) * dB S y p)) * (spacing[y]^2 * M) ∧
    ‖vectorSignedDiff b (aC S) V κ (C f) i x‖ ≤
      (B₁ * Real.exp (-(θ / 4) * dB S y p)) * (spacing[y] * M) := by
  have ha (q : Bp S) : 0 < spacing[q] := mul_pos (a0_pos S) (aB_pos S q)
  have hSrc (j : Fin 4) (z : Fine) :
      fineAveragingWeight S (θ / 2) 3 p z * ‖f j z‖ ≤ spacing[p]^3 * M := by
    by_cases hz : z ∈ block[p]
    · rw [fineAveragingWeight_eq_of_mem_block hz, Real.rpow_ofNat,
        show dB S p p = 0 from S.dF_self p.1, mul_zero, Real.exp_zero, one_mul]
      exact mul_le_mul_of_nonneg_left (hf j z) (pow_nonneg (ha p).le _)
    · rw [hSupp j z hz, norm_zero, mul_zero]
      exact mul_nonneg (pow_nonneg (ha p).le _) hM
  have hε : Real.log S.L / RM ≤ θ / 12 := by
    rw [div_le_div_iff₀ S.RMS_pos (by norm_num)]
    simpa only [mul_comm] using hRM
  let d := dB S y p
  let W := Real.exp (θ / 2 * d)
  have hW : 0 < W := Real.exp_pos _
  have hRatio : spacing[p] ≤ ((S.L : ℝ) * Real.exp (θ / 12 * d)) * spacing[y] := by
    have h : aB S p ≤ (S.L : ℝ) * Real.exp ((Real.log S.L / RM) * d) * aB S y := by
      simpa only [aB, d, dB, mul_right_comm (S.L : ℝ)] using (pow_sc_le_dF S y.1 p.1).1
    have he := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hε (dB_nonneg S y p))
    have hLp : 0 ≤ (S.L : ℝ) := Nat.cast_nonneg _
    calc
      _ ≤ a₀ * (((S.L : ℝ) * Real.exp ((Real.log S.L / RM) * d)) * aB S y) :=
        mul_le_mul_of_nonneg_left h (a0_pos S).le
      _ ≤ a₀ * (((S.L : ℝ) * Real.exp (θ / 12 * d)) * aB S y) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hLp) (aB_pos S y).le)
          (a0_pos S).le
      _ = _ := by ring
  have hRatio3 : spacing[p]^3 ≤
      (S.L : ℝ)^3 * Real.exp (θ / 4 * d) * spacing[y]^3 := by
    refine (pow_le_pow_left₀ (ha p).le hRatio 3).trans_eq ?_
    calc
      _ = (S.L : ℝ)^3 * (Real.exp (θ / 12 * d))^3 * spacing[y]^3 := by ring
      _ = _ := by
        rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * (θ / 12 * d) = θ / 4 * d by norm_num <;> ring]
  have hNorm := hWeighted p f (spacing[p]^3 * M) (mul_nonneg (pow_nonneg (ha p).le _) hM) hSrc
  have hB : K * (spacing[p]^3 * M) ≤ B₁ * Real.exp (θ / 4 * d) * (spacing[y]^3 * M) := by
    calc
      _ ≤ K * (((S.L : ℝ)^3 * Real.exp (θ / 4 * d) * spacing[y]^3) * M) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hRatio3 hM) hK
      _ = ((S.L : ℝ)^3 * K) * Real.exp (θ / 4 * d) * (spacing[y]^3 * M) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hB₁ (Real.exp_pos _).le) (mul_nonneg (pow_nonneg (ha y).le _) hM)
  have hOut := (dirichletWeightedFieldNorm_le_iff V (θ / 2) p (C f)).mp hNorm
  have hExp : W * Real.exp (-(θ / 4) * d) = Real.exp (θ / 4 * d) := by
    rw [show W = Real.exp (θ / 2 * d) from rfl, ← Real.exp_add]
    congr 1
    ring
  constructor
  · apply le_of_mul_le_mul_left _ (mul_pos hW (ha y))
    calc
      _ ≤ K * (spacing[p]^3 * M) := hOut.1 y i x hx
      _ ≤ B₁ * Real.exp (θ / 4 * d) * (spacing[y]^3 * M) := hB
      _ = _ := by
        change _ = (W * spacing[y]) * ((B₁ * Real.exp (-(θ / 4) * d)) * (spacing[y]^2 * M))
        rw [← hExp]
        ring
  · apply le_of_mul_le_mul_left _ (mul_pos hW (pow_pos (ha y) 2))
    calc
      _ ≤ K * (spacing[p]^3 * M) := hOut.2 y b i κ x hx
      _ ≤ B₁ * Real.exp (θ / 4 * d) * (spacing[y]^3 * M) := hB
      _ = _ := by
        change _ = (W * spacing[y]^2) * ((B₁ * Real.exp (-(θ / 4) * d)) * (spacing[y] * M))
        rw [← hExp]
        ring

end

end CoreLean.WalkLocal
