import CoreLean.RetainedConstraintRemainderStatement
import CoreLean.RetainedLandauDivergenceInverse
import CoreLean.RetainedAverageWeightedGeometry

/-! The trace transpose estimate from the actual support of a layer row. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceIndex PairConcrete ConcretePairing
  BlockFormDirichlet BlockFormDirichlet.LayerBump SFBounds
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Layer[" ΩD "]" => retainedLayerBonds S ΩD
local notation "Torus" => Tor (ellT S.L S.mT)

/-- The fine spacing of the initial point of a support bond does not
exceed the spacing of the corresponding layer row. -/
theorem constraintRemainder_support_spacing
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {c : LBond S} {b : Fine × Fin 4} (hb : b ∈ layerAverageSupport S c) :
    vectorBlockSpacing S b.1 ≤ c.ac := by
  have hsc := (retainedAverage_support_scales hRM c hb).1
  have h₁ : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h₁ hsc) (a0_pos S).le
  change a0 S * (S.L : ℝ) ^ S.toDomSeq.sc b.1 ≤ c.ac
  have hc : c.ac = a0 S * (S.L : ℝ) ^ c.scale := by
    simp only [LBond.ac, LBond.scale, sp, mul_comm]
  rw [hc]
  exact h

-- Take the transpose in the physical pairings and test a single fine bond.
/-- A layer-row operator whose one-bond kernel has the physical volume
factor has a bounded trace transpose in order minus three. -/
theorem retainedConstraintTranspose_of_kernel (ΩD : Set Torus)
    (F : Forms →ₗ[ℂ] (Layer[ΩD] → Mat))
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {K : ℝ} (hK : 0 ≤ K)
    (hKernel : ∀ (i : Fin 4) (x : Fine) (Z : Mat) (c : Layer[ΩD]),
      ‖F (sgl S i x Z) c‖ ≤ if (x, i) ∈ layerAverageSupport S c.val
        then K * ((a0 S)^4 / c.val.ac^4) * ‖Z‖ else 0)
    (μ : Layer[ΩD] → Mat) {M : ℝ} (hM : 0 ≤ M)
    (hμ : RetainedPairLayerBound ΩD (fun _ => 1) (-3) μ M) :
    landauValueNorm (fun _ => 1) (-3) (retainedConstraintTranspose ΩD F μ) ≤
      16 * (N : ℝ) * K * M := by
  classical
  apply landauValueNorm_le
  intro i x
  let w := vectorBlockSpacing S x ^ 3
  let a := a0 S
  have hw : 0 ≤ w := pow_nonneg (vectorBlockSpacing_pos S x).le _
  let D := retainedConstraintTranspose ΩD F μ
  change landauSiteWeight (fun _ => 1) x * vectorBlockSpacing S x ^ (-(-3 : ℝ)) *
    ‖D i x‖ ≤ _
  rw [show landauSiteWeight (fun _ => 1) x = 1 from rfl, one_mul, neg_neg,
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  change w * ‖D i x‖ ≤ _
  have hBd : ∀ c : Layer[ΩD], c.val.ac ^ 3 * ‖μ c‖ ≤ M := by
    intro c
    have h := hμ c
    change 1 * c.val.ac ^ (-(-3 : ℝ)) * ‖μ c‖ ≤ M at h
    rw [one_mul, neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  let T : Finset (Layer[ΩD]) := Finset.univ.filter fun c => (x, i) ∈ layerAverageSupport S c.val
  have hCard : T.card ≤ 16 := by
    refine (Finset.card_le_card_of_injOn (fun c : Layer[ΩD] => c.val)
      (s := T) (t := layerAveragesThrough S x i) ?_ ?_).trans (retainedAverage_support_card hRM x i)
    · intro c hc
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2⟩
    · intro c _ c' _ h
      exact Subtype.ext h
  have hCount : (T.card : ℝ) ≤ 16 := by exact_mod_cast hCard
  have hNonneg : 0 ≤ 16 * K * M := by positivity
  refine (pairForm1_single_weighted_norm_le S D i x hNonneg ?_).trans_eq (by ring)
  intro Z
  rw [pairForm1_symm]
  change w * ‖pairForm1 (aC S) (retainedConstraintTranspose ΩD F μ) (sgl S i x Z)‖ ≤ _
  rw [retainedConstraintTranspose, transpose_spec, wpair_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw).trans ?_
  rw [Finset.mul_sum]
  let bound := a ^ 4 * K * M * ‖Z‖
  have hTerm (c : Layer[ΩD]) :
      w * ‖(c.val.ac : ℂ) ^ 4 * ntr (μ c * F (sgl S i x Z) c)‖ ≤
        if (x, i) ∈ layerAverageSupport S c.val then bound else 0 := by
    have h := hKernel i x Z c
    by_cases hb : (x, i) ∈ layerAverageSupport S c.val
    · rw [if_pos hb] at h ⊢
      have hμx : w * ‖μ c‖ ≤ M := by
        have hle := constraintRemainder_support_spacing hRM hb
        exact (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le hle 3) (norm_nonneg _)).trans (hBd c)
      have hc : 0 < c.val.ac ^ 4 := pow_pos c.val.ac_pos _
      have hin := (norm_ntr_mul_le (μ c) (F (sgl S i x Z) c)).trans
        (mul_le_mul (hs_le_opNorm (NeZero.pos N) _) (hs_le_opNorm (NeZero.pos N) _)
          (hs_nonneg _) (norm_nonneg _))
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg c.val.ac_pos.le]
      calc
        _ ≤ w * (c.val.ac ^ 4 * (‖μ c‖ * ‖F (sgl S i x Z) c‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hin hc.le) hw
        _ = (w * ‖μ c‖) * (c.val.ac ^ 4 * ‖F (sgl S i x Z) c‖) := by ring
        _ ≤ M * (c.val.ac ^ 4 * (K * (a ^ 4 / c.val.ac ^ 4) * ‖Z‖)) :=
          mul_le_mul hμx (mul_le_mul_of_nonneg_left h hc.le) (by positivity) hM
        _ = bound := by dsimp only [bound]; field_simp [c.val.ac_pos.ne'] <;> ring
    · rw [if_neg hb] at h ⊢
      rw [norm_eq_zero.mp (le_antisymm h (norm_nonneg _))]
      simp [ntr]
  calc
    _ ≤ ∑ c : Layer[ΩD], if (x, i) ∈ layerAverageSupport S c.val then bound else 0 :=
      Finset.sum_le_sum fun c _ => hTerm c
    _ = (T.card : ℝ) * bound := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 16 * bound := mul_le_mul_of_nonneg_right hCount (by dsimp only [bound]; positivity)
    _ = _ := by dsimp only [bound, a]; ring

end

end CoreLean.WalkLocal
