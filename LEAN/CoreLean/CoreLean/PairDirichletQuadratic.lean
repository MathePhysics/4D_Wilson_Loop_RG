import CoreLean.PairDirichletMinimiser
import CoreLean.PairDirichletLayerSolve
import CoreLean.PairQuadraticWeighted
import CoreLean.PairQuadraticProbeLevels

/-! The quadratic correction with the supported minimiser. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators ConcretePairing
  BlockFormDirichlet PairConcrete SFBounds CompressedInverse SequenceSymmetry
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Layer" => LBond S
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "Q[" U "]" => Qseq S (fun _ => True) logM U
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
set_option quotPrecheck false in
local notation "data[" ΩD "," U "," J "]" =>
  (⟨fun _ => True, logM, U, J, 1, S.ef ⁻¹' ΩD⟩ : Data S N)

/-- The transpose of the supported minimiser applied to the fine current. -/
def dirichletHpiTransposeCurrent {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (J : Forms) :
    Layer → Mat :=
  transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N)
    (dirichletHpi hG ΩD U J) J

set_option maxRecDepth 4096 in
/-- The supported transposed current vanishes off the retained layer bonds. -/
theorem dirichletHpiTransposeCurrent_zero {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (J : Forms) :
    let d := data[ΩD,U,J]
    let F := dirichletGpi S hG d
    UnitG' S hG d → UnitMD S hG d →
    IsUnit (ckern (piF1 hG d.ΩD)
      (DeltaAD S hG d.inN d.log U 1 d.ΩD (aC_ne S) - dirichletDeltaPi S hG d)) →
    IsUnit (kerLin (retainedLayerGreenKernel hG U F (ΩD := ΩD))) →
    ∀ c ∉ retainedLayerBonds S ΩD, dirichletHpiTransposeCurrent hG ΩD U J c = 0 := by
  intro d F hK0 hKD hKπ hF c hc
  rw [dirichletHpiTransposeCurrent, dirichletHpi_transpose_current hG ΩD U J hK0 hKD hKπ hF,
    retainedLayerInverseL_apply]
  exact extendLayerData_zero S _ hc

/-- The Dirichlet quadratic correction paired with the transposed current
on the retained layer bonds. -/
def dirichletDelta2 {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (J : Forms) :
    Module.End ℂ Forms :=
  symOp (pairForm1 (aC S)) (pairForm1_nondegenerate (a0_pos S))
    ((C2 S (fun _ => True) logM U).compr₂
      ((2 : ℂ) • pairLB S N (dirichletHpiTransposeCurrent hG ΩD U J)))

theorem dirichletDelta2_pair {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (J : Forms)
    (h2 : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0) (A B : Forms) :
    pairForm1 (aC S) A (dirichletDelta2 hG ΩD U J B) =
      2 * pairLB S N (dirichletHpiTransposeCurrent hG ΩD U J)
        (C2 S (fun _ => True) logM U A B) := by
  have hSwap : C2 S (fun _ => True) logM U B A = C2 S (fun _ => True) logM U A B :=
    funext fun c => RemainderLink.C2_symm S _ _ U c (h2 c) B A
  rw [pairForm1_symm, dirichletDelta2, symOp_spec]
  simp only [LinearMap.compr₂_apply, LinearMap.smul_apply, smul_eq_mul, hSwap]
  ring

/-- The same correction in the manuscript's polarisation formula. -/
theorem dirichletDelta2_minimiser_pair {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (J : Forms)
    (h2 : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0) (A B : Forms) :
    pairForm1 (aC S) A (dirichletDelta2 hG ΩD U J B) =
      2 * pairForm1 (aC S) (dirichletHpi hG ΩD U J (C2 S (fun _ => True) logM U A B)) J := by
  rw [dirichletDelta2_pair hG ΩD U J h2, pairForm1_symm]
  exact congrArg (fun z : ℂ => 2 * z) (transpose_spec _ _ _ _ _ _)

open scoped Classical in
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
-- The current bound composes the compressed inverse and the two physical weights.
/-- The transposed Dirichlet current has order minus three by composing
the weighted Green, averaging and layer inverse bounds. -/
theorem dirichletHpiTransposeCurrent_le {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (J : Forms)
    (p : Bp S) {θ C B K γ : ℝ} (hθ : 0 < θ) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hRM : 18 * (S.L : ℝ) ≤ RM)
    (hSum : S.toContSeq.r1 1 (θ / 2) ≤ RM)
    (hRow : ∀ (A : Forms) (q : ℕ × Fine × Fin 4), q ∈ QB S →
      ‖Qat S U A q‖ ≤ K * (((S.L : ℝ)^q.1)^4)⁻¹ *
        ∑ b ∈ Bq S q.1 q.2.1 q.2.2, ‖A b.2 b.1‖)
    :
    let d := data[ΩD,U,J]
    let F := dirichletGpi S hG d
    let L := Ring.inverse (kerLin (retainedLayerGreenKernel hG U F (ΩD := ΩD)))
    UnitG' S hG d → UnitMD S hG d →
    IsUnit (ckern (piF1 hG d.ΩD)
      (DeltaAD S hG d.inN d.log d.U d.aa d.ΩD (aC_ne S) - dirichletDeltaPi S hG d)) →
    IsUnit (kerLin (retainedLayerGreenKernel hG U F (ΩD := ΩD))) →
    (∀ (b q : retainedLayerBonds S ΩD) (Z : lieCE hG),
      ‖(L (single q Z)).ofLp b‖ ≤ C *
        Real.exp (-θ * dB S (layerInitialCenter b.val) (layerInitialCenter q.val)) * ‖Z‖) →
    (∀ i x, fineAveragingWeight S 0 1 p x * ‖F J i x‖ ≤ B * γ) →
    let c₁ := 8 * Real.exp ((θ / 2) * (S.L + 2)) * S.toContSeq.c1 1 (θ / 2)
    let M := 8 * K * averagingWeightLoss S 0 * (B * γ)
    ∀ c : Layer, c.ac ^ 3 * ‖dirichletHpiTransposeCurrent hG ΩD U J c‖ ≤
      C * c₁ * (Real.sqrt N * M) := by
  intro d F L hK0 hKD hKπ hU hEntry hGreen c₁ M c
  change c.ac ^ 3 * ‖transpose (pairLB S N) (pairForm1 (aC S)) (pairLB_nondegenerate S N)
    (dirichletHpi hG ΩD U J) J c‖ ≤ _
  rw [dirichletHpi_transpose_current hG ΩD U J hK0 hKD hKπ hU, retainedLayerInverseL_apply]
  have hRM₂ : 2 * (S.L : ℝ) ≤ RM :=
    (mul_le_mul_of_nonneg_right (by norm_num : (2 : ℝ) ≤ 18) (Nat.cast_nonneg S.L)).trans hRM
  by_cases hc : c ∈ retainedLayerBonds S ΩD
  · let b : retainedLayerBonds S ΩD := ⟨c,hc⟩
    let ν (q : retainedLayerBonds S ΩD) := Q[U] (F J) q.val
    have hAvg := (qseq_weighted_bounds_of_rows S U hK hRow hRM
      (ρ := 0) (σ := 1) le_rfl (by norm_num) p).1 (F J) (B * γ) (mul_nonneg hB hγ) hGreen
    have hν (q : retainedLayerBonds S ΩD) : 1 * q.val.ac * ‖ν q‖ ≤ M := by
      simpa only [layerAveragingWeight, zero_mul, Real.exp_zero, Real.rpow_one, one_mul]
        using hAvg q.val
    have hDist (q q' : retainedLayerBonds S ΩD) : (1 : ℝ) ≤
        Real.exp (θ / 2 * dB S (layerInitialCenter q.val) (layerInitialCenter q'.val)) * 1 := by
      rw [mul_one]
      exact Real.one_le_exp (mul_nonneg (by positivity) (dB_nonneg S _ _))
    have hSum' (q : retainedLayerBonds S ΩD) : (∑ q' : retainedLayerBonds S ΩD,
        Real.exp (-(θ / 2) * dB S (layerInitialCenter q.val) (layerInitialCenter q'.val))) ≤ c₁ := by
      simpa only [neg_mul] using
        sum_retained_layer_exp ΩD hRM₂ (show 0 < θ / 2 by positivity) hSum (layerInitialCenter q.val)
    have h := (retainedLayerGreenInverse_weighted hG U F (θ := θ) (C := C)
      hC (fun _ => 1) (fun _ => zero_lt_one) hDist hSum' ν hν hU hEntry).2 b
    simpa only [extendLayerData, dite_eq_left hc, retainedLayerGreenSolve_apply,
      AddHom.coe_mk, one_mul] using h
  · rw [extendLayerData_zero _ _ hc, norm_zero, mul_zero]
    dsimp only [c₁, M, Summation.ContSeq.c1, averagingWeightLoss]
    positivity

/-- The weighted quadratic correction at a supported pair. -/
theorem dirichletDelta2_weighted_of_probe {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (J : Forms)
    (h2 : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    {K γ ρ : ℝ} (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ)
    (hRM : 18 * (S.L : ℝ) ≤ RM)
    (hCurrent : ∀ c, c.ac ^ 3 * ‖dirichletHpiTransposeCurrent hG ΩD U J c‖ ≤ γ)
    (hProbe : ∀ (A : Forms) (i : Fin 4) (x : Fine) (Z : Mat) (c : Layer) (m : ℝ), 0 ≤ m →
      (∀ e ∈ layerAverageSupport S c, ‖A e.2 e.1‖ ≤ m) →
      ‖C2 S (fun _ => True) logM U (sgl S i x Z) A c‖ ≤
        if (x, i) ∈ layerAverageSupport S c
        then K * c.ac * ((a0 S)^4 / c.ac^4) * ‖Z‖ * m else 0)
    (p : Bp S) (A : Forms) (M : ℝ) (hM : 0 ≤ M)
    (hA : ∀ i x, fineAveragingWeight S ρ 1 p x * ‖A i x‖ ≤ M)
    (i : Fin 4) (x : Fine) :
    fineAveragingWeight S ρ 3 p x * ‖dirichletDelta2 hG ΩD U J A i x‖ ≤
      48 * (N : ℝ) * K * averagingWeightLoss S ρ ^ 2 * γ * M :=
  layer_quadratic_weighted_of_probe S (C2 S (fun _ => True) logM U)
    (dirichletDelta2 hG ΩD U J) (dirichletHpiTransposeCurrent hG ΩD U J)
    (dirichletDelta2_pair hG ΩD U J h2) hK hγ hρ hRM hCurrent hProbe p A M hM hA i x

/-- The pointwise bound on the supported quadratic correction in terms
of the values in the retained layer boxes through the tested bond. -/
theorem dirichletDelta2_local_of_probe {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (J : Forms)
    (h2 : ∀ c, ContDiffAt ℂ 2 (remMap S (fun _ => True) logM U c) 0)
    {K γ : ℝ} (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM)
    (hZero : ∀ c ∉ retainedLayerBonds S ΩD, dirichletHpiTransposeCurrent hG ΩD U J c = 0)
    (hCurrent : ∀ c, c.ac ^ 3 * ‖dirichletHpiTransposeCurrent hG ΩD U J c‖ ≤ γ)
    (hProbe : ∀ (A : Forms) (i : Fin 4) (x : Fine) (Z : Mat) (c : Layer) (m : ℝ), 0 ≤ m →
      (∀ e ∈ layerAverageSupport S c, ‖A e.2 e.1‖ ≤ m) →
      ‖C2 S (fun _ => True) logM U (sgl S i x Z) A c‖ ≤
        if (x, i) ∈ layerAverageSupport S c
        then K * c.ac * ((a0 S)^4 / c.ac^4) * ‖Z‖ * m else 0)
    (A : Forms) (i : Fin 4) (x : Fine) (M : ℝ) (hM : 0 ≤ M)
    (hLocal : ∀ c ∈ retainedLayerBonds S ΩD, (x, i) ∈ layerAverageSupport S c →
      ∀ e ∈ layerAverageSupport S c, ‖A e.2 e.1‖ ≤ M) :
    vectorBlockSpacing S x ^ 2 * ‖dirichletDelta2 hG ΩD U J A i x‖ ≤
      48 * (N : ℝ) * (K * (S.L : ℝ)^2 * γ * M) :=
  layer_quadratic_local_of_probe S (C2 S (fun _ => True) logM U)
    (dirichletDelta2 hG ΩD U J) (dirichletHpiTransposeCurrent hG ΩD U J)
    (dirichletDelta2_pair hG ΩD U J h2) hK hγ hRM (retainedLayerBonds S ΩD)
    hZero hCurrent hProbe A i x M hM hLocal

/-- The supported quadratic correction in the physical weighted norm,
from the small level data and the bound on the transposed current. -/
theorem dirichletDelta2_weighted_of_small_level_data :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ {G : GaugeGroup N} (hG : G.LieInput)
        (ΩD : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) (J : Forms)
        (hn : ∀ l, 4 * hS S + 4 ≤ MultiscaleAverages.nn (hS S) S.mT S.k l)
        {e : ℝ} (he : 0 ≤ e) (heδ : e ≤ δ)
        (hData : ∀ c : Layer, LayerAverageLevelData S U c e)
        {γ ρ : ℝ} (hγ : 0 ≤ γ) (hρ : 0 ≤ ρ) (hRM : 18 * (S.L : ℝ) ≤ RM)
        (hCurrent : ∀ c, c.ac ^ 3 * ‖dirichletHpiTransposeCurrent hG ΩD U J c‖ ≤ γ)
        (p : Bp S) (A : Forms) (M : ℝ) (hM : 0 ≤ M)
        (hA : ∀ i x, fineAveragingWeight S ρ 1 p x * ‖A i x‖ ≤ M)
        (i : Fin 4) (x : Fine),
      fineAveragingWeight S ρ 3 p x * ‖dirichletDelta2 hG ΩD U J A i x‖ ≤
        48 * (N : ℝ) * K * averagingWeightLoss S ρ ^ 2 * γ * M := by
  obtain ⟨δ, K, hδ, hK, hProbe⟩ := C2_single_le_of_small_level_data (N := N) S
  refine ⟨δ, K, hδ, hK, ?_⟩
  intro G hG ΩD U J hn e he heδ hData γ ρ hγ hρ hRM hCurrent p A M hM hA i x
  have hBounds (c : Layer) := hProbe U c hn he heδ (hData c)
  exact dirichletDelta2_weighted_of_probe hG ΩD U J
    (fun c => (hBounds c).1) hK hγ hρ hRM hCurrent
    (fun A' j y Z c m hm hA' => (hBounds c).2 A' j y Z m hm hA') p A M hM hA i x

end

end CoreLean.WalkLocal
