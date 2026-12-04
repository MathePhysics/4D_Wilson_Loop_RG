import CoreLean.RetainedLandauOperatorsRoughVector
import CoreLean.PairDirichletVectorGradient

/-! The uncorrected rough response as input to the Landau gauge function. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators PairConcrete SmallFieldBlocks SFBounds
  CompressedInverse Transports
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Tensor" => Fin 4 → Forms
local notation "logM" => fun W : Matˣ => LogM (W : Mat)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" p "]" => (a0 S * aB S p)
local notation "wt[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2400000 in
-- Extract a pointwise value from the cutoff and transfer its transported seminorm to the reference field.
/-- The rough uncorrected response has the value and cutoff Hölder
control needed for the mixed scalar estimate on its gauge function. -/
theorem retained_landau_rough_vector_input_sizes {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε B₀ Bβ B'₀ B'β c M α : ℝ}
    (hP : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hρr : ρ ≤ r / 8) (hScale : 4 * Real.log S.L ≤ (r / 8) * RM)
    (hRM : 8 * (S.L : ℝ)^2 ≤ RM) (hBβ : 0 ≤ Bβ) (hε : 0 ≤ ε) (hεβ : ε ≤ β₀) (hε' : ε ≤ 1)
    (hWide : WideDom S (S.ef ⁻¹' ΩD)) (hU : LatticeKappa.IsGField G U)
    (X : Forms) (hα : 0 ≤ α) (hαs : 32 * (S.L : ℝ) * α ≤ 1)
    (hReg : RegCovFieldOn S (nearD S (S.ef ⁻¹' ΩD)) U X α)
    (hMove : V = AverageHolo.moveC U (truncD S (S.ef ⁻¹' ΩD) X))
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (base : Bp S) (J : Tensor) (hM : 0 ≤ M) (hJ : ∀ ν i x, J ν i x ∈ G.lieC)
    (hWeight : ∀ p : Bp S, ∀ ν i x, x ∈ block[p] → wt[ρ,p,base] * ‖J ν i x‖ ≤ spacing[p]^(-2 : ℝ) * M)
    (b : Bool) :
    let F := GsD S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) (aC_ne S)
    let A := F (physicalVectorDivergence b (aC S) V J)
    let K := (S.L : ℝ) ^ (4 : ℝ) * (Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2)) * c
    (∀ i x, A i x ∈ G.lieC) ∧
    (∀ (y : Bp S) i x, x ∈ block[y] → wt[ρ,y,base] * ‖A i x‖ ≤ spacing[y]^(-1 : ℝ) * (768 * K * M)) ∧
    ∀ (y : Bp S) i, wt[ρ,y,base] * scalarCutoffNorm U y ε (determiningCutoff y) (A i) ≤
      spacing[y]^(-1 : ℝ) * ((1 + 12 * (S.L : ℝ) * α) * K * M) := by
  intro F A K
  let D := S.ef ⁻¹' ΩD
  let P := piF1 hG D
  let Z := 2 ^ 15 * (S.L : ℝ)^2
  have hPA : P A = A := P_cinv (piF1_idem hG D) _
  have hLie (i : Fin 4) (x : Fine) : A i x ∈ G.lieC := by
    rw [← hPA]
    exact QLieC.piF1_mem hG D A i x
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  have hRM' : 3 * (S.L : ℝ) ≤ RM := by
    have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
    nlinarith only [hRM, hL3, mul_nonneg (Nat.cast_nonneg (α := ℝ) S.L) (sub_nonneg.mpr hL3)]
  have hCut (y : Bp S) (i : Fin 4) :
      scalarCutoffNorm V y ε (determiningCutoff y) (A i) ≤ spacing[y]^(-1 : ℝ) * (K * M) / wt[ρ,y,base] := by
    have h := retained_landau_rough_vector_weighted_holder hG hP hr hρ hρr hScale
      (by norm_num : |(-2 : ℝ)| ≤ 4) hBβ hε hεβ y base (determiningCutoff y) zero_le_one hZ
      (determiningCutoff_holder hRM y hε hε') (hSum y) J hM hJ hWeight b i
    have hh := h.1
    change scalarCutoffNorm V y ε (determiningCutoff y) (A i) ≤ _ at hh
    rw [show (-2 : ℝ) + 1 = -1 by norm_num] at hh
    exact hh.trans_eq (by dsimp only [K, Z]; ring)
  refine ⟨hLie, ?_, ?_⟩
  · intro y i x hx
    have hNorm : ‖hmulL (determiningCutoff y) (A i)‖ ≤
        spacing[y]^(-1 : ℝ) * (K * M) / wt[ρ,y,base] :=
      (le_add_of_nonneg_left holderNorm_nonneg).trans (hCut y i)
    have hv := (norm_le_pi_norm _ x).trans hNorm
    have hCut₀ := determiningCutoff_lower hRM y x hx
    have hCut₀' : 0 ≤ determiningCutoff y x := (by norm_num : (0 : ℝ) ≤ 1 / 768).trans hCut₀
    change ‖(determiningCutoff y x : ℂ) • A i x‖ ≤ _ at hv
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hCut₀'] at hv
    have hh := (mul_le_mul_of_nonneg_right hCut₀ (norm_nonneg (A i x))).trans hv
    have hw : 0 < wt[ρ,y,base] := Real.exp_pos _
    have hh' := (le_div_iff₀ hw).1 hh
    linarith only [hh']
  · intro y i
    have hc := scalarCutoffNorm_background_le G hWide hRM' U hU X hα hαs hReg y hε'
      (determiningCutoff y) (determiningCutoff_holder hRM y hε hε') (A i)
    rw [← hMove] at hc
    have hF : 0 ≤ 1 + 12 * (S.L : ℝ) * α := by positivity
    have hw : 0 < wt[ρ,y,base] := Real.exp_pos _
    refine (mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left (hCut y i) hF)) hw.le).trans_eq ?_
    field_simp [hw.ne'] <;> ring

end

end CoreLean.WalkLocal
