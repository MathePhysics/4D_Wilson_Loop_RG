import CoreLean.RetainedLandauDivergenceScalar
import CoreLean.DeterminingBlockCutoff
import CoreLean.PairDirichletScalarResponse

/-! Scalar divergence responses in the cutoff Hölder norms and arbitrary weights. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SequenceOperators SFBounds SmallFieldBlocks Transports PairConcrete
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "logM" => fun W : Matˣ => LogM (W : Mat)

private theorem landauScalarHolder_sum_le (V : Config N (SequenceAverages.N0 S))
    (y : Bp S) (β : ℝ) (g : Bp S → Scalars) :
    holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => ∑ p, g p) + ‖∑ p, g p‖ ≤
      ∑ p, (holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => g p) + ‖g p‖) := by
  have h₁ : holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => ∑ p, g p) ≤
      ∑ p, holderNorm S.L (S.toDomSeq.sc y.1) V β (fun (_ : Unit) => g p) := by
    have he : (fun (_ : Unit) => ∑ p, g p) = fun (_ : Unit) x => ∑ p, g p x := by
      funext i x
      rw [Finset.sum_apply]
    rw [he]
    exact holderNorm_sum_le S Finset.univ g
  rw [Finset.sum_add_distrib]
  exact add_le_add h₁ (norm_sum_le Finset.univ g)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
-- Sum the uncut inputs by source block and the output in its transported cutoff norm.
/-- The supported scalar Green response to a physical divergence has
weighted cutoff Hölder order minus two for value sources of order minus three. -/
theorem retained_landau_scalar_divergence_cutoff_weighted {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {U V : Config N (SequenceAverages.N0 S)}
    {r ρ β₀ ε β B₀ Bβ B'₀ B'β c M : ℝ}
    (hP : ScalarPhysicalPropagatorClaims hG ΩD U V r β₀ ε B₀ Bβ B'₀ B'β)
    (w : Bp S → ℝ) (hw : landauWeightOfRate ρ w)
    (hScale : 4 * Real.log S.L ≤ ρ * RM) (hRM : 8 * (S.L : ℝ)^2 ≤ RM)
    (hβ : 0 ≤ β) (hβ₁ : β ≤ 1) (hβ₀ : β ≤ β₀)
    (hBβ : 0 ≤ Bβ) (hM : 0 ≤ M)
    (hSum : ∀ y : Bp S, (∑ p : Bp S, Real.exp (-((r - 2 * ρ) * dB S y p))) ≤ c)
    (f : Forms) (hf : ∀ i z, f i z ∈ G.lieC)
    (hWeight : ∀ (p : Bp S) i z, z ∈ block[p] → w p * ‖f i z‖ ≤ spacing[p]^(-3 : ℝ) * M) :
    let F := Gp S hG (fun _ => True) logM V 1 (S.ef ⁻¹' ΩD) ∘ₗ Ds1L (aC S) V
    let C := (S.L : ℝ)^(4 : ℝ) * Bβ * (1 + 2 ^ 15 * (S.L : ℝ)^2) * c
    ∀ y : Bp S, w y * spacing[y]^2 * scalarCutoffNorm V y β (determiningCutoff y) (F f) ≤ C * M := by
  classical
  intro F C y
  let Z := 2 ^ 15 * (S.L : ℝ)^2
  let center (z : Fine) : Bp S := ⟨bc S.toDomSeq z, bc_mem_detB S z⟩
  let fp (p : Bp S) := WalkGSeries.rst center p f
  let Λ (p : Bp S) := spacing[p]^(-3 : ℝ) * M / w p
  have hSpacing (p : Bp S) : 0 < spacing[p] := mul_pos (a0_pos S) (aB_pos S p)
  have hΛ (p : Bp S) : 0 ≤ Λ p :=
    div_nonneg (mul_nonneg (Real.rpow_nonneg (hSpacing p).le _) hM) (hw.1 p).le
  have hBlock (p : Bp S) (z : Fine) (hp : center z = p) : z ∈ block[p] := by
    have h := congrArg Subtype.val hp
    simpa only [show bc S.toDomSeq z = p.1 from h] using mem_blk_bc S z
  have hζ := determiningCutoff_holder hRM y hβ hβ₁
  have hRows (p : Bp S) : scalarCutoffNorm V y β (determiningCutoff y) (F (fp p)) ≤
      (Bβ * (1 + Z)) * spacing[y] * Real.exp (-(r * dB S y p)) * Λ p := by
    have hData : ∀ i z, fp p i z ∈ G.lieC := by
      intro i z
      dsimp only [fp, WalkGSeries.rst]
      split_ifs
      · exact hf i z
      · exact (G.lieCSubmodule hG).zero_mem
    have hSupp : ∀ i z, aB S p ≤ (Blocks.dinf z p.1 : ℝ) → fp p i z = 0 := by
      intro i z hz
      exact ite_eq_right fun h => (not_lt.mpr hz) (dinf_lt_of_blk S (hBlock p z h))
    have hNorm : ∀ i z, ‖fp p i z‖ ≤ Λ p := by
      intro i z
      dsimp only [fp, WalkGSeries.rst]
      split_ifs with hz
      · exact (le_div_iff₀ (hw.1 p)).mpr
          (by rw [mul_comm]; exact hWeight p i z (hBlock p z hz))
      · rw [norm_zero]; exact hΛ p
    have h := (hP.sourceHolder y p β hβ hβ₀ (determiningCutoff y) 1 Z
      (by norm_num) (by dsimp only [Z]; positivity) hζ false false 0 (fp p) (Λ p)
      (hΛ p) hData hSupp hNorm).1.1
    rw [physicalScalarDivergence_backward] at h
    exact h.trans_eq (by ring)
  let g (p : Bp S) := hmulL (determiningCutoff y) (F (fp p))
  have hSplit : hmulL (determiningCutoff y) (F f) = ∑ p, g p := by
    conv_lhs => rw [← WalkGSeries.sum_rst center f]
    rw [map_sum, map_sum]
  have hLocal : scalarCutoffNorm V y β (determiningCutoff y) (F f) ≤
      ∑ p, (Bβ * (1 + Z)) * spacing[y] * Real.exp (-(r * dB S y p)) * Λ p := by
    change holderNorm S.L (S.toDomSeq.sc y.1) V β
      (fun (_ : Unit) => hmulL (determiningCutoff y) (F f)) +
        ‖hmulL (determiningCutoff y) (F f)‖ ≤ _
    rw [hSplit]
    exact (landauScalarHolder_sum_le V y β g).trans (Finset.sum_le_sum fun p _ => hRows p)
  have hMass (p : Bp S) : w p * Λ p ≤ spacing[p]^(-3 : ℝ) * M := by
    dsimp only [Λ]
    field_simp [(hw.1 p).ne'] <;> rfl
  have hL : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hB : 0 ≤ Bβ * (1 + Z) := by dsimp only [Z]; positivity
  have h := GlobalBounds.weighted_kernel_bound (Finset.univ : Finset (Bp S))
    (fun p => S.toDomSeq.sc p.1) (dB S) w Λ
    (δ := r) (θ := ρ) (B₀ := Bβ * (1 + Z)) (p := 1) hL (a0_pos S) S.RMS_pos hScale
    (by norm_num : |(-3 : ℝ)| ≤ 4) hB hM (dB_nonneg S)
    (fun p p' => sc_sub_le_dF S p.1 p'.1) hw.2 (fun p => (hw.1 p).le) hΛ
    (fun p _ => by simpa only [mul_comm a₀, aB] using hMass p) (y := y) (hSum y)
    (by simpa only [Real.rpow_one, mul_comm a₀, aB] using hLocal)
  have hWeighted : w y * scalarCutoffNorm V y β (determiningCutoff y) (F f) ≤
      (S.L : ℝ)^(4 : ℝ) * (Bβ * (1 + Z)) * c * spacing[y]^(-(2 : ℕ) : ℝ) * M := by
    simpa only [show (-3 : ℝ) + 1 = -(2 : ℕ) by norm_num, mul_comm a₀, aB] using h
  rw [Real.rpow_neg_natCast, zpow_neg, zpow_natCast] at hWeighted
  have hs := mul_pos (a0_pos S) (aB_pos S y)
  calc
    _ = spacing[y]^2 * (w y * scalarCutoffNorm V y β (determiningCutoff y) (F f)) := by ring
    _ ≤ spacing[y]^2 * ((S.L : ℝ)^(4 : ℝ) * (Bβ * (1 + Z)) * c * (spacing[y]^2)⁻¹ * M) :=
      mul_le_mul_of_nonneg_left hWeighted (sq_nonneg _)
    _ = C * M * (spacing[y]^2 * (spacing[y]^2)⁻¹) := by dsimp only [C, Z]; ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_pos hs 2).ne', mul_one]

end

end CoreLean.WalkLocal
