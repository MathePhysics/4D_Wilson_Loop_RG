module

public import CoreLean.RetainedCriticalMoveBounds
public import CoreLean.RetainedLandauGaugeSecondOrder
public import CoreLean.RetainedPlaquetteFields
public import CoreLean.RetainedFunctionalStatement

@[expose] public section

/-! The three physical bounds of the critical configuration theorem. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
  RetainedVariational RetainedGauge LatticeKappa SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Ω" => (Set.univ : Set (Tor (ellT S.L S.mT)))
local notation "𝑛[" U ", " A "]" => landauFieldNorm U (fun _ => 1) A
local notation "𝑛₃[" A "]" => landauValueNorm (fun _ => 1) (-3) A

/-- The critical-current estimate and the two regional second-difference
bounds give the sum of the three norms in physical units. -/
theorem retained_critical_three_norms (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ cb CJ : ℝ, 0 < cb ∧ 0 ≤ CJ ∧
    ∀ (S : SeqDom), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM →
      8 * (S.L : ℝ)^2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) →
      S.IsWide (Set.univ : Set (Tor (ellT S.L S.mT))) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S))
      (α₀ ρ r B : ℝ), 0 ≤ α₀ → 0 ≤ ρ → 0 ≤ r →
      RegularField S hG U α₀ → (∀ i x, A i x ∈ G.lie) →
      𝑛[U, A] ≤ ρ → retainedFunctionalGauge (S := S) hG Set.univ U A = 0 →
      RetainedGlobalGreenClaims (S := S) hG Set.univ U r B →
      Real.sqrt N * α₀ ≤ 1 / 512 → ρ ≤ 1 / 512 →
      α₀ + 10 * ρ ≤ cb →
      (1 + CJ) * (α₀ + 10 * ρ) ≤ 1 / (48 * Real.sqrt N) →
      ρ ≤ min 1 (1 / (48 * Real.sqrt N)) → 4 * (512 * N : ℝ) * ρ ≤ 1 →
      CriticalField S hG (AverageHolo.moveC U (aC S • A)) →
      𝑛[U, A] + 𝑛₃[Ds2 (aC S) U (D1 (aC S) U A)] + 𝑛₃[fun i => Lap (aC S) U (A i)] ≤
        ρ + 2 * aprioriRegionalCoefficient S.L N B 1 * ((1 + CJ) * (α₀ + 10 * ρ) + ρ) := by
  obtain ⟨cb, CJ, hcb, hCJ, hRegCrit⟩ := retained_regularField_of_critical_plaquettes hG hGc L hL
  refine ⟨cb, CJ, hcb, hCJ, ?_⟩
  intro S hSL hRM hRM' hWide U A α₀ ρ r B hα₀ hρ hr hU hA hAn hGauge hGreen
    hαSmall hρSmall hPsmall hηSmall hρ₁ hQuad hCrit
  let β := α₀ + 10 * ρ
  let η := (1 + CJ) * β
  let W := AverageHolo.moveC U (aC S • A)
  let C := aprioriRegionalCoefficient S.L N B 1
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hη : 0 ≤ η := mul_nonneg (by linarith) hβ
  have hGField : LatticeKappa.IsGField G W := by
    intro i x
    exact G.carrier.mul_mem (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hA i x) (a0 S))) (hU.1 i x)
  have hP := nearbyCritical_moved_plaquettes hG S U A hα₀ hU hρ hAn hαSmall hρSmall
  have hW : RegularField S hG W η := hRegCrit S hSL hRM W hGField hCrit β hβ hPsmall hP
  have hη₀ : α₀ ≤ η := calc
    _ ≤ β := le_add_of_nonneg_right (by positivity)
    _ ≤ η := le_mul_of_one_le_left hβ (by linarith)
  have hU' : RegularField S hG U η := retained_regularField_mono hG S U hη₀ hU
  have hVal (j : ℕ) (hj : j ≤ S.k) (i : Fin 4) (x : Site (SequenceAverages.N0 S))
      (hx : S.ef x ∈ S.Ω j) : sp S.L S.k j * ‖A i x‖ ≤ ρ :=
    (mul_le_mul_of_nonneg_right (regional_spacing_le hj hx) (norm_nonneg _)).trans
      (gauge_field_norm_pointwise U A hAn i x).1
  have hAbs : (4 * (512 * N : ℝ)) * (η + ρ) * ρ ≤ η + ρ := by
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (add_nonneg hη hρ) hQuad
  have hReg := gauge_apriori_regional_of_first_order hG hGc hconn hRM hRM' hWide U A
    (fun i x => G.lie_subset_lieC (hA i x)) hη hρ hρ hηSmall hρ₁ hAbs hr zero_le_one
    hU' hW hGauge hVal hGreen (hAn.trans (by rw [one_mul]; exact le_add_of_nonneg_left hη))
  have hD : 𝑛₃[Ds2 (aC S) U (D1 (aC S) U A)] ≤ C * (η + ρ) := by
    apply landauValueNorm_le
    intro i x
    have h := (hReg (S.toDomSeq.sc x) (S.toDomSeq.sc_le x) i x (S.ef_mem_sc x)).2.2.1
    simpa only [landauSiteWeight, neg_neg, Real.rpow_ofNat, one_mul, vectorBlockSpacing, sp, a0, C, mul_comm] using h
  have hLap : 𝑛₃[fun i => Lap (aC S) U (A i)] ≤ C * (η + ρ) := by
    apply landauValueNorm_le
    intro i x
    have h := (hReg (S.toDomSeq.sc x) (S.toDomSeq.sc_le x) i x (S.ef_mem_sc x)).2.2.2
    simpa only [landauSiteWeight, neg_neg, Real.rpow_ofNat, one_mul, vectorBlockSpacing, sp, a0, C, mul_comm] using h
  exact (add_le_add (add_le_add hAn hD) hLap).trans_eq (by change _ = ρ + 2 * C * (η + ρ); ring)

end

end CoreLean.WalkLocal