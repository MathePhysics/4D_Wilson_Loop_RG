import CoreLean.RetainedLandauOperatorsRoughGauge

/-! The value and signed-gradient size of the rough gauge function. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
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
set_option maxHeartbeats 2300000 in
-- The mixed kernel supplies the raw term and the projection supplies the remaining smooth source.
/-- Local cutoff Hölder control of a one-form suffices for the gauge
function and its signed gradient. No pointwise gradient of the one-form is assumed. -/
theorem retained_landau_gauge_rough_norm {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c M MH : ℝ}
    (hProp : PhysicalPropagatorBounds hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8) (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hr : 0 ≤ r) (hB₀ : 0 ≤ B₀) (hB'₀ : 0 ≤ B'₀) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (y base : Bp S) (x : Fine) (hx : x ∈ block[y])
    (A J : Forms) (hM : 0 ≤ M) (hMH : 0 ≤ MH) (hA : ∀ i z, A i z ∈ G.lieC)
    (hW : ∀ p : Bp S, ∀ i z, z ∈ block[p] → wt[ρ,p,base] * ‖A i z‖ ≤ spacing[p]^(-1 : ℝ) * M)
    (hH : ∀ p : Bp S, ∀ i,
      wt[ρ,p,base] * scalarCutoffNorm U p ε (determiningCutoff p) (A i) ≤ spacing[p]^(-1 : ℝ) * MH) :
    let d : Data S N := ⟨fun _ => True, logM, V, J, 1, S.ef ⁻¹' ΩD⟩
    let l := dirichletGaugeFunction S hG d A
    let B := (S.L : ℝ) ^ (4 : ℝ) * B₀ * c
    let B' := (S.L : ℝ) ^ (4 : ℝ) * (2 * B'₀) * c
    wt[ρ,y,base] * ‖l x‖ ≤ (B + 4 * B^2) * M ∧
      ∀ b κ, wt[ρ,y,base] * ‖physicalScalarDifference S V b κ l x‖ ≤
        spacing[y]⁻¹ * (B' * MH + 4 * B^2 * M) := by
  intro d l B B'
  let F := Gp S hG d.inN d.log V 1 d.ΩD
  let P := PsD S hG d.inN d.log V 1 d.ΩD
  let f := Ds1L (aC S) V A
  let g := P f
  obtain ⟨hValue, hProjection⟩ := retained_landau_gauge_rough_value hG hProp hρ hρr hScale hr hB₀
    hSum y base x hx A J hM hA hW
  have hρr' : ρ ≤ r / 8 := hρr.trans (by linarith)
  have hScale' : 4 * Real.log S.L ≤ (r / 8) * RM := hScale.trans
    (mul_le_mul_of_nonneg_right (by linarith) S.RMS_pos.le)
  have hSum' : (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c := by
    refine (Finset.sum_le_sum fun p _ => ?_).trans (hSum y)
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg S y p)))
  refine ⟨hValue, fun b κ => ?_⟩
  have hRaw : wt[ρ,y,base] * ‖physicalScalarDifference S V b κ (F f) x‖ ≤ spacing[y]⁻¹ * (B' * MH) := by
    have h := retained_landau_scalar_mixed_weighted hG hProp.scalar hρ hρr' hScale'
      (by norm_num : |(-1 : ℝ)| ≤ 4) hB'₀ hRM y base x hx hSum' A hMH hA hH b κ
    rw [Real.rpow_neg_one] at h
    exact h.trans_eq (by dsimp only [B']; ring)
  rw [show l = F f - F g from retained_landau_gauge_function_split hG d A, map_sub, Pi.sub_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (Real.exp_pos _).le).trans ?_
  rw [mul_add]
  exact (add_le_add hRaw (hProjection b κ)).trans_eq (by ring)

end

end CoreLean.WalkLocal
