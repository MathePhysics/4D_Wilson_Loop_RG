import CoreLean.RetainedFluctuationPropagatorC5
import CoreLean.RetainedLandauOperatorsRoughFirst
import CoreLean.PairWeightedInverse

/-! The signed cutoff Hölder output of the first correction on a rough input. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
  BlockFormDirichlet CompressedInverse
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a0 S * aB S p)
local notation "wt[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2600000 in
-- Use the cutoff estimates of the plain commutator source and the scalar-gradient source.
/-- The rough first-order vertex estimates imply the signed determining-cutoff
estimate whenever the scalar potential is controlled at the input exponent. -/
theorem retained_landau_rough_first_cutoff_of_sources {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β β₀ ε B₀ Bβ B'₀ B'β c M K : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hUnit : RetainedPropagatorInvertible hG ΩD V)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hBβ : 0 ≤ Bβ) (hB'β : 0 ≤ B'β) (hβ : 0 ≤ β) (hβ₀ : β ≤ β₀) (hβ₁ : β ≤ 1)
    (hβε : β + ε ≤ 1) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (base y : Bp S) (hSum : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (J A : Forms) (b : Bool) (i κ : Fin 4) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let F := GsD S hG (fun _ => True) logM V 1 d.ΩD (aC_ne S)
    let l := dirichletGaugeFunction S hG d A
    let m := mVert (aC S) V J l
    let ψ := RsD S hG d.inN d.log V 1 d.ΩD (Gp S hG d.inN d.log V 1 d.ΩD (currentVertexSource S d A l))
    let cut (W : Forms) := wt[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
      (vectorSignedDiff b (aC S) V κ W i)
    let Z := 2 ^ 15 * (S.L : ℝ)^2
    (∀ i x, fineAveragingWeight S ρ 3 base x * ‖m i x‖ ≤ M) →
    (∀ p : Bp S, wt[ρ,p,base] * scalarCutoffNorm U p (β + ε) (determiningCutoff p) ψ ≤ spacing[p]^(-2 : ℝ) * K) →
    cut (F (dirichletDeltaPi S hG d A)) ≤
      spacing[y]^(-2 : ℝ) * ((S.L : ℝ) ^ (4 : ℝ) * (1 + Z) * c * (Bβ * (Real.sqrt N * M) + 2 * B'β * K)) := by
  intro d F l m ψ cut Z hm hψ
  let X := F (dirichletDeltaPi S hG d A)
  let u := F m
  let v := F (D0L (aC S) V ψ)
  have hm' := retainedFluctuation_block_source_of_fine_weight ρ M base m hm
  have hu := retainedFluctuation_vector_plain_weighted_cutoff_any hG hProp.vector hr hρ hρr hScale
    hRM hBβ hβ hβ₀ hβ₁ base y hSum m hM hm' b i κ
  have hv := retainedFluctuation_vector_scalar_gradient_cutoff hG hProp.vector hρ hρr hScale
    hRM hB'β hβ hβ₀ hβ₁ hβε base y hSum ψ hK hψ b i κ
  have hEq : (2 : ℂ) • X = u + v := by
    dsimp only [X, u, v]
    rw [← map_smul, dirichletDeltaPi_current_vertex S hG d hUnit.1 hUnit.2.1 A, map_add]
  have hSumCut : cut (u + v) ≤ cut u + cut v := by
    dsimp only [cut]
    rw [map_add, Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (retainedFluctuation_cutoffNorm_add_le V y β _ _ _) (Real.exp_pos _).le
  have hX : X = (2⁻¹ : ℂ) • (u + v) := by rw [← hEq, smul_smul]; norm_num
  have hXcut : cut X ≤ (1 / 2) * cut (u + v) := by
    rw [hX]
    let g := vectorSignedDiff b (aC S) V κ (u + v) i
    have hh : scalarCutoffNorm V y β (determiningCutoff y) ((2⁻¹ : ℂ) • g) ≤
        (1 / 2 : ℝ) * scalarCutoffNorm V y β (determiningCutoff y) g := by
      simpa only [norm_inv, Complex.norm_ofNat, one_div] using
        retainedFluctuation_cutoffNorm_smul_le V y β (determiningCutoff y) (2⁻¹ : ℂ) g
    change cut ((2⁻¹ : ℂ) • (u + v)) ≤ _
    simp only [cut, map_smul, Pi.smul_apply]
    change wt[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y) ((2⁻¹ : ℂ) • g) ≤ _
    exact (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le).trans_eq (by change _ = (1 / 2) * (wt[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y) g); ring)
  have hCut₀ : 0 ≤ cut (u + v) := by
    dsimp only [cut, scalarCutoffNorm]
    exact mul_nonneg (Real.exp_pos _).le (add_nonneg Transports.holderNorm_nonneg (norm_nonneg _))
  have hBound : cut u + cut v ≤
      spacing[y]^(-2 : ℝ) * ((S.L : ℝ) ^ (4 : ℝ) * (1 + Z) * c * (Bβ * (Real.sqrt N * M) + 2 * B'β * K)) :=
    (add_le_add hu hv).trans_eq (by dsimp only [Z]; ring)
  exact (hXcut.trans (by linarith only [hCut₀])).trans (hSumCut.trans hBound)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1800000 in
-- Use the left resolvent after splitting the corrected field into its rough and regular parts.
/-- The cutoff Hölder estimate of the correction difference follows
from the rough-input cutoff bound and the usual correction on the regular difference. -/
theorem retained_landau_rough_difference_cutoff {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (V : Config N (SequenceAverages.N0 S))
    (C : Module.End ℂ Forms) (f : Forms) (y base : Bp S) (ρ β Krough Kregular : ℝ)
    (b : Bool) (i κ : Fin 4) (hUnit : RetainedPropagatorInvertible hG ΩD V) :
    let D := S.ef ⁻¹' ΩD
    let P := piF1 hG D
    let T := DeltaAD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let F := GsD S hG (fun _ => True) logM V 1 D (aC_ne S)
    let H := cinv P (T - C)
    let A := F f
    let E := H f - A
    let cut (W : Forms) := wt[ρ,y,base] * scalarCutoffNorm V y β (determiningCutoff y)
      (vectorSignedDiff b (aC S) V κ W i)
    IsUnit (ckern P (T - C)) →
    cut (F (C A)) ≤ Krough →
    (∀ W : Forms, P W = W → cut (F (C W)) ≤ Kregular * dirichletWeightedFieldNorm V ρ base W) →
    cut E ≤ Krough + Kregular * dirichletWeightedFieldNorm V ρ base E := by
  intro D P T F H A E cut hH hRough hRegular
  have hPP := piF1_idem hG D
  have hPH : P (H f) = H f := P_cinv (T := T - C) hPP f
  have hPA : P A = A := P_cinv (T := T) hPP f
  have hPE : P E = E := by dsimp only [E]; rw [map_sub, hPH, hPA]
  have hSolve : H f = A + F (C (H f)) :=
    compressed_solution_eq_add P T C hPP hUnit.2.2 hPH (P_T_cinv hPP hH f)
  have hDiff : E = F (C (H f)) := by
    change H f - A = F (C (H f))
    exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact hSolve)
  have hSplit : H f = A + E := by dsimp only [E]; abel
  have hEq : E = F (C A) + F (C E) := by
    calc
      E = F (C (H f)) := hDiff
      _ = F (C (A + E)) := congrArg (fun W => F (C W)) hSplit
      _ = _ := by rw [map_add C, map_add F]
  have hTriangle (U W : Forms) : cut (U + W) ≤ cut U + cut W := by
    dsimp only [cut]
    rw [map_add, Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (retainedFluctuation_cutoffNorm_add_le V y β _ _ _) (Real.exp_pos _).le
  calc
    cut E = cut (F (C A) + F (C E)) := congrArg cut hEq
    _ ≤ cut (F (C A)) + cut (F (C E)) := hTriangle _ _
    _ ≤ _ := add_le_add hRough (hRegular E hPE)

end

end CoreLean.WalkLocal
