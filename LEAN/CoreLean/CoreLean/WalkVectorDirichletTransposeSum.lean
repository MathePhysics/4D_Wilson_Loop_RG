module

public import CoreLean.WalkVectorDirichletNorms

@[expose] public section

/-! The single-block and uniform norm estimates for the transposed remainder. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge PartitionUnity SFBounds SmallFieldBlocks
  SequenceOperators CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Op" => Module.End ℂ Forms
/-- The retained projector preserves the source block. The output overlap
then bounds the whole transposed remainder in the block and operator norms. -/
theorem vector_dirichlet_transposed_remainder_of_factors
    (U : Config N (SequenceAverages.N0 S)) (hM3 : 3 ≤ S.mM)
    {b c δ : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(δ * S.dF y.1 z.1)) ≤ c) :
    let D := S.ef ⁻¹' ΩD
    let P : Op := piF1 hG D
    let Vt := vectorDirichletFactorT hG hM hR hme heM hD U
    let Rt : Op := ∑ q, P * Vt q * P
    let B := 48 * (Real.sqrt N * b)
    (∀ q, (toDomainsDirichlet S hM hR hD).InD q → ∀ (p : Bp S) (J : Forms) (m : ℝ),
      0 ≤ m → (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) → P J = J →
      ∀ i x, ‖(P * Vt q) J i x‖ ≤ b * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) →
    (∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖Rt J i x‖ ≤ B * Real.exp (-(δ * S.dF (bc S.toDomSeq x) p.1)) * m) ∧
    ‖LinearMap.toContinuousLinearMap Rt‖ ≤ B * c := by
  classical
  dsimp only
  intro hFac
  let D := S.ef ⁻¹' ΩD
  let P : Op := piF1 hG D
  let Vt := vectorDirichletFactorT hG hM hR hme heM hD U
  let Lt (q : (WalkBridge.toScales S hM hR).Idx) : Op := P * Vt q * P
  let rt : Op := ∑ q, Lt q
  let bl (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let d (y z : Bp S) := S.dF y.1 z.1
  let b' := Real.sqrt N * b
  have hb' : 0 ≤ b' := mul_nonneg (Real.sqrt_nonneg _) hb
  have hPN (J : Forms) (m : ℝ) (hm : 0 ≤ m) (hJ : ∀ i x, ‖J i x‖ ≤ m) (i : Fin 4) (x : Fine) :
      ‖P J i x‖ ≤ Real.sqrt N * m := by
    change ‖(bondsOf D i).indicator (fun z => piProj hG (J i z)) x‖ ≤ _
    by_cases hx : x ∈ bondsOf D i
    · rw [Set.indicator_of_mem hx]
      exact (WalkGSeries.norm_piProj_le hG _).trans (mul_le_mul_of_nonneg_left (hJ i x) (Real.sqrt_nonneg _))
    · rw [Set.indicator_of_notMem hx, norm_zero]
      positivity
  have hOut (q : (WalkBridge.toScales S hM hR).Idx) (J : Forms) (i : Fin 4)
      (x : Fine) (hx : bl x ∉ ptsB hM hR q) : Lt q J i x = 0 := by
    change (bondsOf D i).indicator (fun z => piProj hG (Vt q (P J) i z)) x = 0
    by_cases hz : x ∈ bondsOf D i
    · rw [Set.indicator_of_mem hz, vector_dirichlet_transpose_vanish hM hR hme heM hD hG U q (P J) i x hx]
      simpa using proj_smul hG (0 : ℂ) (0 : Mat)
    · exact Set.indicator_of_notMem hz _
  have hRow (q : (WalkBridge.toScales S hM hR).Idx) (p : Bp S) (J : Forms) (m : ℝ)
      (hJ : ∀ i x, ‖J i x‖ ≤ m) (hSrc : ∀ i x, bl x ≠ p → J i x = 0) (i : Fin 4) (x : Fine) :
      ‖Lt q J i x‖ ≤ b' * Real.exp (-(δ * d (bl x) p)) * m := by
    have hm : 0 ≤ m := (norm_nonneg _).trans (hJ i x)
    by_cases hq : (toDomainsDirichlet S hM hR hD).InD q
    · have hPS (j z) (hz : bc S.toDomSeq z ≠ p.1) : P J j z = 0 := by
        change (bondsOf D j).indicator (fun t => piProj hG (J j t)) z = 0
        by_cases h : z ∈ bondsOf D j
        · rw [Set.indicator_of_mem h, hSrc j z (fun e => hz (congrArg Subtype.val e))]
          simpa using proj_smul hG (0 : ℂ) (0 : Mat)
        · exact Set.indicator_of_notMem h _
      exact (hFac q hq p (P J) (Real.sqrt N * m) (mul_nonneg (Real.sqrt_nonneg _) hm)
        (hPN J m hm hJ) hPS (piF1_idem hG D J) i x).trans_eq (by dsimp only [b', d, bl]; ring)
    · have hH (f : Forms) : HL (hWDir S hM hR hD q) f = 0 := by
        funext i x
        change (hWDir S hM hR hD q x : ℂ) • f i x = 0
        simp [hWDir, Domains.hpu, hq]
      have hV (f : Forms) : Vt q f = 0 := by
        dsimp only [Vt]
        simp only [vectorDirichletFactorT, mul_apply_eq_comp, hH]
      dsimp only [Lt]
      rw [mul_apply_eq_comp, mul_apply_eq_comp, hV, map_zero, Pi.zero_apply, Pi.zero_apply, norm_zero]
      positivity
  have hBlock := WalkGSeries.sum_blocks_on_output Lt (ptsB hM hR) bl d hb'
    (card_ptsB_le hM hR hM3) hOut hRow
  refine ⟨fun p J m hJ hSrc i x => hBlock p J m hJ
    (fun j z hz => hSrc j z (fun h => hz (Subtype.ext h))) i x, ?_⟩
  have hPoint := WalkGSeries.sup_of_blocks rt bl d (show 0 ≤ 48 * b' by positivity) hsum hBlock
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity : 0 ≤ (48 * b') * c) fun f => ?_
  have hF (i : Fin 4) (x : Fine) : ‖f i x‖ ≤ ‖f‖ := (norm_le_pi_norm (f i) x).trans (norm_le_pi_norm f i)
  have hB : 0 ≤ (48 * b') * c * ‖f‖ := by positivity
  exact (pi_norm_le_iff_of_nonneg hB).2 fun i =>
    (pi_norm_le_iff_of_nonneg hB).2 fun x => hPoint f ‖f‖ hF i x

end CoreLean.WalkLocal
