module

public import CoreLean.RetainedConstraintRemainderStatement
public import CoreLean.RetainedLandauDivergenceInverse
public import CoreLean.RetainedAverageWeightedGeometry

@[expose] public section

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

/-- Trace transpose on any selected finite set of physical layer rows. -/
def retainedConstraintTransposeOn (C : Set (LBond S)) [Fintype C]
    (F : Forms →ₗ[ℂ] (C → Mat)) : (C → Mat) →ₗ[ℂ] Forms :=
  transpose (pairForm1 (aC S)) (wpair fun c : C => c.val.ac^4)
    (pairForm1_nondegenerate (a0_pos S)) F

-- Take the transpose in the physical pairings and test a single fine bond.
/-- The order-minus-three trace transpose with the fine and layer weights
distributed through the supported one-bond kernel. -/
theorem retainedConstraintTransposeOn_of_weighted_kernel (C : Set (LBond S)) [Fintype C]
    (F : Forms →ₗ[ℂ] (C → Mat))
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (wf wl : Bp S → ℝ) (hf : ∀ y, 0 < wf y) (hl : ∀ y, 0 ≤ wl y)
    {K : ℝ} (hK : 0 ≤ K)
    (hKernel : ∀ (i : Fin 4) (x : Fine) (Z : Mat) (c : C),
      landauSiteWeight wf x * ‖F (sgl S i x Z) c‖ ≤ if (x, i) ∈ layerAverageSupport S c.val
        then wl (layerInitialCenter c.val) * (K * ((a0 S)^4 / c.val.ac^4) * ‖Z‖) else 0)
    (μ : C → Mat) {M : ℝ} (hM : 0 ≤ M)
    (hμ : ∀ c : C, retainedAverageLayerWeight S wl (-3) c.val * ‖μ c‖ ≤ M) :
    landauValueNorm wf (-3) (retainedConstraintTransposeOn C F μ) ≤
      16 * (N : ℝ) * K * M := by
  classical
  apply landauValueNorm_le
  intro i x
  let wx := landauSiteWeight wf x
  let sp₃ := vectorBlockSpacing S x ^ 3
  let w := wx * sp₃
  let a := a0 S
  have hx : 0 < wx := hf _
  have hs : 0 ≤ sp₃ := pow_nonneg (vectorBlockSpacing_pos S x).le _
  have hw : 0 ≤ w := mul_nonneg hx.le hs
  let D := retainedConstraintTransposeOn C F μ
  change wx * vectorBlockSpacing S x ^ (-(-3 : ℝ)) * ‖D i x‖ ≤ _
  rw [neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  change w * ‖D i x‖ ≤ _
  have hBd : ∀ c : C, wl (layerInitialCenter c.val) * c.val.ac ^ 3 * ‖μ c‖ ≤ M := by
    intro c
    have h := hμ c
    change wl (layerInitialCenter c.val) * c.val.ac ^ (-(-3 : ℝ)) * ‖μ c‖ ≤ M at h
    rw [neg_neg, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    exact h
  let T : Finset (C) := Finset.univ.filter fun c => (x, i) ∈ layerAverageSupport S c.val
  have hCard : T.card ≤ 16 := by
    refine (Finset.card_le_card_of_injOn (fun c : C => c.val)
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
  change w * ‖pairForm1 (aC S) (retainedConstraintTransposeOn C F μ) (sgl S i x Z)‖ ≤ _
  rw [retainedConstraintTransposeOn, transpose_spec, wpair_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw).trans ?_
  rw [Finset.mul_sum]
  let bound := a ^ 4 * K * M * ‖Z‖
  have hTerm (c : C) :
      w * ‖(c.val.ac : ℂ) ^ 4 * ntr (μ c * F (sgl S i x Z) c)‖ ≤
        if (x, i) ∈ layerAverageSupport S c.val then bound else 0 := by
    have h := hKernel i x Z c
    by_cases hb : (x, i) ∈ layerAverageSupport S c.val
    · rw [ite_eq_left hb] at h ⊢
      have hμx : wl (layerInitialCenter c.val) * sp₃ * ‖μ c‖ ≤ M := by
        have hle := constraintRemainder_support_spacing hRM hb
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vectorBlockSpacing_pos S x).le hle 3) (hl _))
          (norm_nonneg _)).trans (hBd c)
      have hc : 0 < c.val.ac ^ 4 := pow_pos c.val.ac_pos _
      have hin := (norm_ntr_mul_le (μ c) (F (sgl S i x Z) c)).trans
        (mul_le_mul (hs_le_opNorm (NeZero.pos N) _) (hs_le_opNorm (NeZero.pos N) _)
          (hs_nonneg _) (norm_nonneg _))
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg c.val.ac_pos.le]
      calc
        _ ≤ w * (c.val.ac ^ 4 * (‖μ c‖ * ‖F (sgl S i x Z) c‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hin hc.le) hw
        _ = (sp₃ * ‖μ c‖) * (c.val.ac ^ 4 * (wx * ‖F (sgl S i x Z) c‖)) := by dsimp only [w]; ring
        _ ≤ (sp₃ * ‖μ c‖) * (c.val.ac ^ 4 *
            (wl (layerInitialCenter c.val) * (K * (a ^ 4 / c.val.ac ^ 4) * ‖Z‖))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h hc.le) (mul_nonneg hs (norm_nonneg _))
        _ = (wl (layerInitialCenter c.val) * sp₃ * ‖μ c‖) * (c.val.ac ^ 4 * (K * (a ^ 4 / c.val.ac ^ 4) * ‖Z‖)) := by ring
        _ ≤ M * (c.val.ac ^ 4 * (K * (a ^ 4 / c.val.ac ^ 4) * ‖Z‖)) :=
          mul_le_mul_of_nonneg_right hμx (by positivity)
        _ = bound := by dsimp only [bound]; field_simp [c.val.ac_pos.ne']
    · rw [ite_eq_right hb] at h ⊢
      have he := nonpos_of_mul_nonpos_right h hx
      rw [norm_eq_zero.mp (le_antisymm he (norm_nonneg _))]
      simp [ntr]
  calc
    _ ≤ ∑ c : C, if (x, i) ∈ layerAverageSupport S c.val then bound else 0 :=
      Finset.sum_le_sum fun c _ => hTerm c
    _ = (T.card : ℝ) * bound := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ 16 * bound := mul_le_mul_of_nonneg_right hCount (by dsimp only [bound]; positivity)
    _ = _ := by dsimp only [bound, a]; ring

-- Take the transpose in the physical pairings and test a single fine bond.
/-- The order-minus-three trace transpose with the fine and layer weights
distributed through the supported one-bond kernel. -/
theorem retainedConstraintTranspose_of_weighted_kernel (ΩD : Set Torus)
    (F : Forms →ₗ[ℂ] (Layer[ΩD] → Mat))
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (wf wl : Bp S → ℝ) (hf : ∀ y, 0 < wf y) (hl : ∀ y, 0 ≤ wl y)
    {K : ℝ} (hK : 0 ≤ K)
    (hKernel : ∀ (i : Fin 4) (x : Fine) (Z : Mat) (c : Layer[ΩD]),
      landauSiteWeight wf x * ‖F (sgl S i x Z) c‖ ≤ if (x, i) ∈ layerAverageSupport S c.val
        then wl (layerInitialCenter c.val) * (K * ((a0 S)^4 / c.val.ac^4) * ‖Z‖) else 0)
    (μ : Layer[ΩD] → Mat) {M : ℝ} (hM : 0 ≤ M)
    (hμ : RetainedPairLayerBound ΩD wl (-3) μ M) :
    landauValueNorm wf (-3) (retainedConstraintTranspose ΩD F μ) ≤
      16 * (N : ℝ) * K * M := by
  exact retainedConstraintTransposeOn_of_weighted_kernel (retainedLayerBonds S ΩD)
    F hRM wf wl hf hl hK hKernel μ hM hμ

/-- The original order-minus-three trace bound at unit weights. -/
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
  refine retainedConstraintTranspose_of_weighted_kernel ΩD F hRM (fun _ => 1) (fun _ => 1)
    (fun _ => zero_lt_one) (fun _ => zero_le_one) hK ?_ μ hM hμ
  intro i x Z c
  simpa only [landauSiteWeight, one_mul] using hKernel i x Z c

end

end CoreLean.WalkLocal
