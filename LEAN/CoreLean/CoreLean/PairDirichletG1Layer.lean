import CoreLean.PairDirichletG1
import CoreLean.PairDirichletLayerComparison

/-! The retained layer inverse for the supported fluctuation Green operator. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds
  SequenceAverages SequenceIndex SequenceOperators ConcretePairing BlockFormDirichlet PairConcrete
  CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "Qs[" U "]" => QseqStar S (fun _ => True) logM U
local notation "Green[" hG "," V "," ΩD "]" =>
  GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)

set_option maxRecDepth 4096 in
/-- A weighted fine-operator difference bounds the difference of its
scaled layer entries. -/
theorem retained_scaled_layer_entry_sub_le_of_weighted_diff (V : Config N (SequenceAverages.N0 S))
    (F H : Module.End ℂ Forms) {ρ K BΔ : ℝ} (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hΔ : 0 ≤ BΔ)
    (hRM : 18 * (S.L : ℝ) ≤ RM)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (hDiff : ∀ (base : Bp S) (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
      dirichletWeightedFieldNorm V ρ base (F A - H A) ≤ BΔ * M)
    (b p : LBond S) (Z : Mat) :
    ‖scaledLayerAverageGreenEntry S V F b p Z -
      scaledLayerAverageGreenEntry S V H b p Z‖ ≤
      (192 * (N : ℝ) * K^2 * averagingWeightLoss S ρ ^ 2 * BΔ) *
        Real.exp (-(ρ * dB S (layerInitialCenter b) (layerInitialCenter p))) * ‖Z‖ := by
  let D := F - H
  rw [← scaledLayerAverageGreenEntry_sub]
  refine scaledLayerAverageGreenEntry_le S V D hK hΔ hρ hRM hRow ?_ b p Z
  intro base A M hM hA i x
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := mem_blk_bc S x
  rw [fineAveragingWeight_eq_of_mem_block hx, Real.rpow_one]
  exact ((dirichletWeightedFieldNorm_le_iff V ρ base (D A)).mp (hDiff base A M hM hA)).1 y i x hx

set_option maxRecDepth 4096 in
/-- The difference of the scaled layer entries with and without both
corrections, obtained by testing the weighted Green difference. -/
theorem retained_dirichlet_G1_scaled_layer_entry_sub_le {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (V : Config N (SequenceAverages.N0 S))
    (J : Forms) {ρ K BΔ : ℝ} (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hΔ : 0 ≤ BΔ)
    (hRM : 18 * (S.L : ℝ) ≤ RM)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (hDiff : ∀ (base : Bp S) (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
      dirichletWeightedFieldNorm V ρ base (dirichletG1 hG ΩD V J A - Green[hG,V,ΩD] A) ≤ BΔ * M)
    (b p : LBond S) (Z : Mat) :
    ‖scaledLayerAverageGreenEntry S V (dirichletG1 hG ΩD V J) b p Z -
      scaledLayerAverageGreenEntry S V Green[hG,V,ΩD] b p Z‖ ≤
      (192 * (N : ℝ) * K^2 * averagingWeightLoss S ρ ^ 2 * BΔ) *
        Real.exp (-(ρ * dB S (layerInitialCenter b) (layerInitialCenter p))) * ‖Z‖ :=
  retained_scaled_layer_entry_sub_le_of_weighted_diff V
    (dirichletG1 hG ΩD V J) Green[hG,V,ΩD] hρ hK hΔ hRM hRow hDiff b p Z
open scoped Classical in
set_option maxRecDepth 4096 in
/-- Invert the supported layer operator with both corrections at the
end of the background disc. -/
theorem retained_dirichlet_G1_layer_inverse_of_disc {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (U : ℂ → Config N (SequenceAverages.N0 S))
    (J : Forms) {R r ρ δ γ β₀ ε B₀ Bβ B'₀ B'β K BΔ : ℝ}
    (hR : 1 < R) (hr : 0 < r) (hδ : 0 < δ) (hδr : δ ≤ r / 8) (hδρ : δ ≤ ρ)
    (hγ : 0 < γ) (hB₀ : 0 ≤ B₀) (hK : 0 ≤ K) (hΔ : 0 ≤ BΔ)
    (hRM : 18 * (S.L : ℝ) ≤ RM)
    (hSpacing : 3 * (Real.log S.L / RM) ≤ r / 2)
    (hSum : S.toContSeq.r1 1 (r / 4) ≤ RM)
    (hSumδ : S.toContSeq.r1 1 (δ / 4) ≤ RM)
    (hP : ∀ z ∈ Metric.ball (0 : ℂ) R,
      VectorPhysicalPropagatorClaims hG ΩD (U 0) (U z) r β₀ ε B₀ Bβ B'₀ B'β)
    (hRow : ∀ z ∈ Metric.ball (0 : ℂ) R, ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S (U z) A q‖ ≤ K * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (hQ : ∀ z₀ ∈ Metric.ball (0 : ℂ) R, ∀ A : Forms, AnalyticAt ℂ (fun z => Q[U z] A) z₀)
    (hF : ∀ z₀ ∈ Metric.ball (0 : ℂ) R, ∀ A : Forms,
      AnalyticAt ℂ (fun z => Green[hG,U z,ΩD] A) z₀)
    (hReal : ∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) →
      ∀ c : retainedLayerBonds S ΩD,
        Q[U 0] (Green[hG,U 0,ΩD] (Qs[U 0] (extendLayerData S ν))) c.val ∈ G.lie)
    (hPos : ∀ ν : retainedLayerBonds S ΩD → Mat, (∀ c, ν c ∈ G.lie) →
      γ * (∑ c : retainedLayerBonds S ΩD, c.val.ac ^ 6 * hs2 (ν c)) ≤
        (pairLB S N (extendLayerData S ν)
          (Q[U 0] (Green[hG,U 0,ΩD] (Qs[U 0] (extendLayerData S ν))))).re) :
    let B := B₀ * (S.L : ℝ)^3 * S.toContSeq.c1 1 (r / 4)
    let E := 192 * (N : ℝ) * K^2 * averagingWeightLoss S (r / 8)^2 * B
    let CΔ := 192 * (N : ℝ) * K^2 * averagingWeightLoss S ρ ^ 2 * BΔ
    (∀ (base : Bp S) (A : Forms) (M : ℝ), 0 ≤ M →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M) →
      dirichletWeightedFieldNorm (U 1) ρ base
        (dirichletG1 hG ΩD (U 1) J A - Green[hG,U 1,ΩD] A) ≤ BΔ * M) →
    Real.sqrt N * (CΔ + 2 * E / R) * layerKernelSummationConstant S δ ≤ γ / 4 →
    let H := retainedLayerGreenKernel hG (U 1) (dirichletG1 hG ΩD (U 1) J) (ΩD := ΩD)
    IsUnit (kerLin H) ∧
    ∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
      ‖(Ring.inverse (kerLin H) (single p Z)).ofLp b‖ ≤
        2 / γ * Real.exp (-(min (δ / 2)
          (γ * δ / (6 * (Real.sqrt N * (E + 1)) * layerKernelSummationConstant S δ))) *
          dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖ := by
  intro B E CΔ hDiff hSmall H
  have hρ : 0 ≤ ρ := hδ.le.trans hδρ
  have h0 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) R := by
    rwa [Metric.mem_ball, dist_zero_right, norm_one]
  have hCΔ : 0 ≤ CΔ := by dsimp only [CΔ]; positivity
  refine retainedLayerGreenInverse_of_disc hG U (dirichletG1 hG ΩD (U 1) J)
    hR hr hδ hδr hγ hB₀ hK hCΔ hRM hSpacing hSum hSumδ hP hRow hQ hF hReal hPos ?_ hSmall
  intro b p Z
  have hEntry := retained_dirichlet_G1_scaled_layer_entry_sub_le hG (U 1) J
    hρ hK hΔ hRM (hRow 1 h0) hDiff b.val p.val Z
  refine hEntry.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr ?_) hCΔ) (norm_nonneg Z))
  rw [neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_right hδρ (dB_nonneg S _ _))

open scoped Classical in
/-- The inverse of the retained layer block in the physical weighted
layer norms, including its zero extension off the retained bonds. -/
theorem retainedLayerInverseL_weighted {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (F : Module.End ℂ Forms) (base : Bp S) {ρ θ C M : ℝ}
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (hρt : ρ ≤ θ / 2) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hRM : 2 * (S.L : ℝ) ≤ RM) (hSum : S.toContSeq.r1 1 (θ / 2) ≤ RM)
    (ν : LBond S → Mat) (hν : ∀ p, layerAveragingWeight S ρ 1 base p * ‖ν p‖ ≤ M) :
    let T := kerLin (retainedLayerGreenKernel hG V F (ΩD := ΩD))
    IsUnit T →
    (∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
      ‖(Ring.inverse T (single p Z)).ofLp b‖ ≤ C *
        Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖) →
    let c₁ := 8 * Real.exp ((θ / 2) * (S.L + 2)) * S.toContSeq.c1 1 (θ / 2)
    ∀ b, layerAveragingWeight S ρ 3 base b * ‖retainedLayerInverseL hG ΩD V F ν b‖ ≤
      C * c₁ * (Real.sqrt N * M) := by
  intro T hUnit hEntry c₁ b
  let R := retainedLayerBonds S ΩD
  let w (p : R) := Real.exp (ρ * dB S (layerInitialCenter p.val) base)
  have hw (p : R) : 0 < w p := Real.exp_pos _
  have hWeight (b p : R) : w b ≤
      Real.exp (θ / 2 * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * w p := by
    dsimp only [w]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hTri := S.dF_triangle (layerInitialCenter b.val).1 (layerInitialCenter p.val).1 base.1
    change dB S (layerInitialCenter b.val) base ≤
      dB S (layerInitialCenter b.val) (layerInitialCenter p.val) +
        dB S (layerInitialCenter p.val) base at hTri
    have hMul := mul_le_mul_of_nonneg_left hTri hρ
    have hRate := mul_le_mul_of_nonneg_right hρt (dB_nonneg S (layerInitialCenter b.val) (layerInitialCenter p.val))
    linarith
  have hSum' (p : R) : (∑ b : R,
      Real.exp (-(θ / 2) * dB S (layerInitialCenter p.val) (layerInitialCenter b.val))) ≤ c₁ := by
    simpa only [neg_mul] using sum_retained_layer_exp ΩD hRM
      (show 0 < θ / 2 by positivity) hSum (layerInitialCenter p.val)
  have hDatum (p : R) : w p * p.val.ac * ‖ν p.val‖ ≤ M := by
    simpa only [w, layerAveragingWeight, Real.rpow_one, dB, layerInitialCenter] using hν p.val
  have hInv := (retainedLayerGreenInverse_weighted hG V F hC w hw hWeight hSum'
    (fun p : R => ν p.val) hDatum hUnit hEntry).2
  rw [retainedLayerInverseL_apply]
  by_cases hb : b ∈ retainedLayerBonds S ΩD
  · let p : R := ⟨b,hb⟩
    have h := hInv p
    simpa only [extendLayerData, dite_eq_left hb, retainedLayerGreenSolve_apply,
      AddHom.coe_mk, layerAveragingWeight, Real.rpow_ofNat, w, dB, layerInitialCenter, p] using h
  · rw [extendLayerData_zero _ _ hb, norm_zero, mul_zero]
    dsimp only [c₁, Summation.ContSeq.c1]
    positivity

/-- The supported response to layer data with both corrections included. -/
def dirichletH1 {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) :
    (LBond S → Mat) →ₗ[ℂ] Forms :=
  let F := dirichletG1 hG ΩD V J
  F ∘ₗ Qs[V] ∘ₗ retainedLayerInverseL hG ΩD V F

open scoped Classical in
set_option maxRecDepth 4096 in
/-- Weighted bound on the supported layer response, with the factor
from the inverse layer matrix, the transpose average and the fine
Green operator. -/
theorem retained_layer_response_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (V : Config N (SequenceAverages.N0 S)) (F : Module.End ℂ Forms)
    (base : Bp S) {ρ θ C M K B : ℝ}
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (hρt : ρ ≤ θ / 2) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hRM : 18 * (S.L : ℝ) ≤ RM) (hSum : S.toContSeq.r1 1 (θ / 2) ≤ RM)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (ν : LBond S → Mat) (hν : ∀ p, layerAveragingWeight S ρ 1 base p * ‖ν p‖ ≤ M) :
    let T := kerLin (retainedLayerGreenKernel hG V F (ΩD := ΩD))
    IsUnit T →
    (∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
      ‖(Ring.inverse T (single p Z)).ofLp b‖ ≤ C *
        Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖) →
    (∀ (A : Forms) (M' : ℝ), 0 ≤ M' →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M') →
      dirichletWeightedFieldNorm V ρ base (F A) ≤ B * M') →
    let c₁ := 8 * Real.exp ((θ / 2) * (S.L + 2)) * S.toContSeq.c1 1 (θ / 2)
    dirichletWeightedFieldNorm V ρ base (F (Qs[V] (retainedLayerInverseL hG ΩD V F ν))) ≤
      B * (24 * (N : ℝ) * K * averagingWeightLoss S ρ) * (C * c₁ * Real.sqrt N) * M := by
  intro T hUnit hEntry hGreen c₁
  let μ := retainedLayerInverseL hG ΩD V F ν
  let CInv := C * c₁ * (Real.sqrt N * M)
  let CQ := 24 * (N : ℝ) * K * averagingWeightLoss S ρ
  have hc₁ : 0 ≤ c₁ := by dsimp only [c₁, Summation.ContSeq.c1]; positivity
  have hCInv : 0 ≤ CInv := by dsimp only [CInv]; positivity
  have hCQ : 0 ≤ CQ := by dsimp only [CQ, averagingWeightLoss]; positivity
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 18) (Nat.cast_nonneg S.L)).trans hRM
  have hLayer (p : LBond S) : layerAveragingWeight S ρ 3 base p * ‖μ p‖ ≤ CInv :=
    retainedLayerInverseL_weighted hG ΩD V F base hρ hθ hρt hC hM hRM₂ hSum ν hν hUnit hEntry p
  have hAverage := (qseq_weighted_bounds_of_rows S V hK hRow hRM hρ
    (σ := 3) (by norm_num) base).2 μ CInv hCInv hLayer
  have h := hGreen (Qs[V] μ) (CQ * CInv) (mul_nonneg hCQ hCInv) hAverage
  exact h.trans_eq (by dsimp only [CQ, CInv]; ring)

open scoped Classical in
/-- The weighted response estimate for the supported fluctuation minimiser. -/
theorem retained_dirichlet_H1_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} (V : Config N (SequenceAverages.N0 S)) (J : Forms)
    (base : Bp S) {ρ θ C M K B : ℝ}
    (hρ : 0 ≤ ρ) (hθ : 0 < θ) (hρt : ρ ≤ θ / 2) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hK : 0 ≤ K) (hRM : 18 * (S.L : ℝ) ≤ RM) (hSum : S.toContSeq.r1 1 (θ / 2) ≤ RM)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    (ν : LBond S → Mat) (hν : ∀ p, layerAveragingWeight S ρ 1 base p * ‖ν p‖ ≤ M) :
    let F := dirichletG1 hG ΩD V J
    let T := kerLin (retainedLayerGreenKernel hG V F (ΩD := ΩD))
    IsUnit T →
    (∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
      ‖(Ring.inverse T (single p Z)).ofLp b‖ ≤ C *
        Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖) →
    (∀ (A : Forms) (M' : ℝ), 0 ≤ M' →
      (∀ i x, fineAveragingWeight S ρ 3 base x * ‖A i x‖ ≤ M') →
      dirichletWeightedFieldNorm V ρ base (F A) ≤ B * M') →
    let c₁ := 8 * Real.exp ((θ / 2) * (S.L + 2)) * S.toContSeq.c1 1 (θ / 2)
    dirichletWeightedFieldNorm V ρ base (dirichletH1 hG ΩD V J ν) ≤
      B * (24 * (N : ℝ) * K * averagingWeightLoss S ρ) * (C * c₁ * Real.sqrt N) * M :=
  retained_layer_response_weighted hG V (dirichletG1 hG ΩD V J) base
    hρ hθ hρt hC hM hK hRM hSum hRow ν hν

/-- The physical transpose of the supported fluctuation minimiser on the current. -/
def dirichletH1TransposeCurrent {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S)) (J : Forms) :
    LBond S → Mat :=
  transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N) (dirichletH1 hG ΩD V J) J

open scoped Classical in
set_option maxRecDepth 4096 in
/-- The transposed fluctuation current has order minus three with
the same averaging and inverse factors as the first-order current. -/
theorem dirichletH1TransposeCurrent_le {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    (hUnit : RetainedPropagatorInvertible hG ΩD V) (J : Forms)
    (hG1 : IsUnit (ckern (piF1 hG (S.ef ⁻¹' ΩD)) (dirichletG1Operator hG ΩD V J)))
    (base : Bp S) {θ C B K γ : ℝ}
    (hθ : 0 < θ) (hC : 0 ≤ C) (hB : 0 ≤ B) (hK : 0 ≤ K) (hγ : 0 ≤ γ)
    (hRM : 18 * (S.L : ℝ) ≤ RM) (hSum : S.toContSeq.r1 1 (θ / 2) ≤ RM)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S V A q‖ ≤ K * (((S.L : ℝ) ^ q.1) ^ 4)⁻¹ * ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖) :
    let F := dirichletG1 hG ΩD V J
    let T := kerLin (retainedLayerGreenKernel hG V F (ΩD := ΩD))
    IsUnit T →
    (∀ (b p : retainedLayerBonds S ΩD) (Z : lieCE hG),
      ‖(Ring.inverse T (single p Z)).ofLp b‖ ≤ C *
        Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter p.val)) * ‖Z‖) →
    (∀ i x, fineAveragingWeight S 0 1 base x * ‖F J i x‖ ≤ B * γ) →
    let c₁ := 8 * Real.exp ((θ / 2) * (S.L + 2)) * S.toContSeq.c1 1 (θ / 2)
    let M := 8 * K * averagingWeightLoss S 0 * (B * γ)
    ∀ c : LBond S, c.ac ^ 3 * ‖dirichletH1TransposeCurrent hG ΩD V J c‖ ≤
      C * c₁ * (Real.sqrt N * M) := by
  intro F T hT hEntry hGreen c₁ M c
  let ν := Q[V] (F J)
  have hF (A B : Forms) : pairForm1 (aC S) (F A) B = pairForm1 (aC S) A (F B) :=
    dirichletG1_symm hG hUnit J A B hG1
  have hTranspose : dirichletH1TransposeCurrent hG ΩD V J = retainedLayerInverseL hG ΩD V F ν :=
    retained_layer_response_transpose hG ΩD V F hT hF J
  have hν : ∀ p, layerAveragingWeight S 0 1 base p * ‖ν p‖ ≤ M :=
    (qseq_weighted_bounds_of_rows S V hK hRow hRM
      (ρ := 0) (σ := 1) le_rfl (by norm_num) base).1 (F J) (B * γ) (mul_nonneg hB hγ) hGreen
  have hM : 0 ≤ M := by dsimp only [M, averagingWeightLoss]; positivity
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 18) (Nat.cast_nonneg S.L)).trans hRM
  have h := retainedLayerInverseL_weighted hG ΩD V F base le_rfl hθ (by positivity)
    hC hM hRM₂ hSum ν hν hT hEntry c
  rw [hTranspose]
  simpa only [layerAveragingWeight, zero_mul, Real.exp_zero, one_mul, Real.rpow_ofNat] using h

end

end CoreLean.WalkLocal
