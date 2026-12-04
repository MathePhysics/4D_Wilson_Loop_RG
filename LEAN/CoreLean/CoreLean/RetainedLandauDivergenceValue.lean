import CoreLean.RetainedLandauDivergenceInverse

/-! The uncorrected Green bound in the norm of the divergence-form proposition. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators Transports
  VecUnits
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2700000 in
-- Sum the uncorrected value and derivative estimates with the same arbitrary weight.
/-- The uncorrected vector Green estimate in the field norm for an
arbitrary positive determining-block weight of Landau's rate. -/
theorem retained_landau_vector_plain_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r β₀ ε B₀ Bβ B'₀ B'β c : ℝ}
    (hP : VectorPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (hScale : 4 * Real.log S.L ≤ (r / 8) * RM) (hB₀ : 0 ≤ B₀)
    (w : Bp S → ℝ) (hw : landauWeightOfRate (r / 8) w)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r - 2 * (r / 8)) * dB S y p))) ≤ c)
    (f : Forms) :
    landauFieldNorm V w
      (GsD S hG (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
        (PairConcrete.aC_ne S) f) ≤
      (S.L : ℝ) ^ (4 : ℝ) * B₀ * c * landauValueNorm w (-3) f := by
  classical
  let F := GsD S hG (fun _ => True) (fun W : Matˣ => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)
    (PairConcrete.aC_ne S)
  let M := landauValueNorm w (-3) f
  let center (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let fpart (p : Bp S) := WalkGSeries.rst center p f
  let Λ (p : Bp S) := spacing[p]^(-3 : ℝ) * M / w p
  have hSpacing (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hSp (z : Fine) : vectorBlockSpacing S z = spacing[center z] := by
    unfold vectorBlockSpacing aB center
    rw [sc_bc]
  have hM : 0 ≤ M := by
    refine le_trans ?_ (landauValue_sample_le w (-3) f 0 0)
    exact mul_nonneg (mul_nonneg (hw.1 _).le (Real.rpow_nonneg (vectorBlockSpacing_pos S 0).le _))
      (norm_nonneg _)
  have hΛ (p : Bp S) : 0 ≤ Λ p :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (hSpacing p).le _) hM) (hw.1 p).le
  have hSupp (p : Bp S) : SuppIn (↑block[p] : Set Fine) (fpart p) := by
    intro i x hx
    apply ite_eq_right
    intro hx'
    apply hx
    change x ∈ block[p]
    have he : bc S.toDomSeq x = p.1 := congrArg Subtype.val hx'
    simpa only [he] using mem_blk_bc S x
  have hNorm (p : Bp S) (i : Fin 4) (x : Fine) : ‖fpart p i x‖ ≤ Λ p := by
    change ‖if center x = p then f i x else 0‖ ≤ _
    split_ifs with hx
    · apply (le_div_iff₀ (hw.1 p)).mpr
      have h := landauValue_sample_le w (-3) f i x
      change w (center x) * vectorBlockSpacing S x ^ (-(-3 : ℝ)) * ‖f i x‖ ≤ M at h
      rw [hSp, hx, neg_neg] at h
      have hs : spacing[p]^3 ≠ 0 := pow_ne_zero _ (hSpacing p).ne'
      calc
        _ = (spacing[p]^3 * (spacing[p]^3)⁻¹) * (‖f i x‖ * w p) := by
          rw [mul_inv_cancel₀ hs, one_mul]
        _ = (spacing[p]^3)⁻¹ * (w p * spacing[p]^3 * ‖f i x‖) := by ring
        _ ≤ (spacing[p]^3)⁻¹ * M := mul_le_mul_of_nonneg_left
          (by simpa only [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h)
          (inv_nonneg.mpr (pow_nonneg (hSpacing p).le _))
        _ = spacing[p]^(-3 : ℝ) * M := by
          rw [show (-3 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg_natCast, zpow_neg, zpow_natCast]
    · rw [norm_zero]; exact hΛ p
  have hMass (p : Bp S) : w p * Λ p ≤ spacing[p]^(-3 : ℝ) * M := by
    dsimp only [Λ]
    field_simp [(hw.1 p).ne'] <;> rfl
  have hKernel (y : Bp S) {q v : ℝ}
      (hv : v ≤ ∑ p : Bp S, B₀ * spacing[y]^q * Real.exp (-(r * dB S y p)) * Λ p) :
      w y * v ≤ (S.L : ℝ) ^ (4 : ℝ) * B₀ * c * spacing[y]^((-3 : ℝ) + q) * M := by
    have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
    have h := GlobalBounds.weighted_kernel_bound (Finset.univ : Finset (Bp S))
      (fun p => S.toDomSeq.sc p.1) (dB S) w Λ
      (δ := r) (θ := r / 8) (B₀ := B₀) (p := q) hL (a0_pos S) S.RMS_pos hScale
      (by norm_num : |(-3 : ℝ)| ≤ 4) hB₀ hM (dB_nonneg S)
      (fun p p' => sc_sub_le_dF S p.1 p'.1) hw.2 (fun p => (hw.1 p).le) hΛ
      (fun p _ => by simpa only [mul_comm a₀, aB] using hMass p) (y := y) (hSum y)
      (by simpa only [mul_comm a₀, aB] using hv)
    simpa only [mul_comm a₀, aB] using h
  have hSplit : F f = ∑ p : Bp S, F (fpart p) := by
    conv_lhs => rw [← WalkGSeries.sum_rst center f]
    rw [map_sum]
  change landauFieldNorm V w (F f) ≤ (S.L : ℝ) ^ (4 : ℝ) * B₀ * c * M
  apply max_le
  · apply landauValueNorm_le
    intro i x
    let y := center x
    have hx : x ∈ block[y] := mem_blk_bc S x
    have h := hKernel y (q := 2) (v := ‖F f i x‖) (by
      rw [hSplit, Finset.sum_apply, Finset.sum_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      have hh := (hP.pointwise y p x hx true i 0 (fpart p) (Λ p) (hΛ p) (hNorm p) (hSupp p)).1
      refine hh.trans_eq ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      ring)
    rw [show (-3 : ℝ) + 2 = -1 by norm_num, Real.rpow_neg_one] at h
    rw [hSp, show -(-1 : ℝ) = 1 by norm_num, Real.rpow_one]
    change w y * spacing[y] * ‖F f i x‖ ≤ _
    calc
      _ = spacing[y] * (w y * ‖F f i x‖) := by ring
      _ ≤ spacing[y] * ((S.L : ℝ) ^ (4 : ℝ) * B₀ * c * spacing[y]⁻¹ * M) :=
        mul_le_mul_of_nonneg_left h (hSpacing y).le
      _ = (S.L : ℝ) ^ (4 : ℝ) * B₀ * c * M * (spacing[y] * spacing[y]⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (hSpacing y).ne', mul_one]
  · apply landauValueNorm_le
    intro i x
    let y := center x
    have hx : x ∈ block[y] := mem_blk_bc S x
    have h := hKernel y (q := 1) (v := ‖vectorSignedDiff true (a₀ : ℂ) V i.1 (F f) i.2 x‖) (by
      rw [hSplit, map_sum, Finset.sum_apply, Finset.sum_apply]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      have hh :=
        (hP.pointwise y p x hx true i.2 i.1 (fpart p) (Λ p) (hΛ p) (hNorm p) (hSupp p)).2.1
      refine hh.trans_eq ?_
      rw [Real.rpow_one]
      ring)
    rw [show (-3 : ℝ) + 1 = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast] at h
    rw [hSp, show -(-2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hDer : vectorSignedDiff true (a₀ : ℂ) V i.1 (F f) i.2 x =
        Dfw (a₀ : ℂ) V i.1 (F f i.2) x := by
      rw [vectorSignedDiff_apply]
      rfl
    change w y * spacing[y]^2 * ‖Dfw (a₀ : ℂ) V i.1 (F f i.2) x‖ ≤ _
    rw [← hDer]
    calc
      _ = spacing[y]^2 * (w y * ‖vectorSignedDiff true (a₀ : ℂ) V i.1 (F f) i.2 x‖) := by ring
      _ ≤ spacing[y]^2 * ((S.L : ℝ) ^ (4 : ℝ) * B₀ * c * (spacing[y]^2)⁻¹ * M) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = (S.L : ℝ) ^ (4 : ℝ) * B₀ * c * M * (spacing[y]^2 * (spacing[y]^2)⁻¹) := by ring
      _ = _ := by rw [mul_inv_cancel₀ (pow_pos (hSpacing y) 2).ne', mul_one]

end

end CoreLean.WalkLocal
