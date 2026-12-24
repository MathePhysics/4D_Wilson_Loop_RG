module

public import CoreLean.RetainedProjectionDifferenceChain
public import CoreLean.RetainedProjectionDifferenceMiddle

@[expose] public section

/-! The middle factor and the scalar difference rows of the projection products. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom WalkBridge SmallFieldBlocks SFBounds BlockCalc SequenceOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N} (hG : G.LieInput)
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Form" => Fine → Mat
local notation "Op" => Module.End ℂ Form
local notation "a" => SequenceAverages.a0 S
local notation "spacing[" y "]" => (a * aB S y)
local notation "gap" => ((S.L : ℝ)^S.mM / (S.L : ℝ)^3)
set_option quotPrecheck false in
local notation "blk[" p "]" => Blk S.toDomSeq (S.toDomSeq.sc (p : Bp S).1) p.1

/-- Inserting the two averages costs a factor of four and preserves
the row and column supports of the middle data operator. -/
theorem retained_projection_mixed_middle
    (U : Config N (SequenceAverages.N0 S)) (V : Op) (I J : Finset (Bp S))
    {B ρ : ℝ} (hB : 0 ≤ B)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      ∀ Z : Mat, ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hV : BB (fun y => spacing[y]) (dB S) V (nrmD S) (nrmD S) I J B (-4) ρ) :
    BB (fun y => spacing[y]) (dB S) (Qsd S U * V * Qd S U : Op)
      (nrmB S) (nrmB S) I J (4 * B) (-4) ρ := by
  let A (y : Bp S) := spacing[y]
  have hA (y : Bp S) : 0 < A y := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  have h := BB_diag_left (by norm_num : (0 : ℝ) ≤ 2) (Qsd_le S U hW)
    (BB_diag_right (fun y => S.dF_self y.1) (fun f y => nrmB_nonneg f y) (nrmD_nonneg S)
      (by norm_num : (0 : ℝ) ≤ 2) hV (Qd_le S U hW)
      (fun y _ => mul_nonneg hB (zpow_pos (hA y) _).le))
    (fun f y => nrmB_nonneg f y)
  rw [show 2 * (B * 2) = 4 * B by ring] at h
  exact fun f y => h f y

/-- A comparison on single source blocks extends to a row over the
prescribed support, using the existing block decomposition. -/
theorem retained_projection_supported_row
    (F : Op) (y : Bp S) (I : Finset (Bp S)) {B ρ : ℝ} {k : ℤ} (hB : 0 ≤ B)
    (hSingle : ∀ p ∈ I, ∀ (g : Form), (∀ z, g z ∈ G.lieC) →
      (∀ z ∉ blk[p], g z = 0) →
      nrmB S (F g) y ≤ B * spacing[y]^k * Real.exp (-(ρ * dB S y p)) * ‖g‖)
    (f : Form) (hf : ∀ z, f z ∈ G.lieC) (hs : ∀ p ∉ I, nrmB S f p = 0) :
    nrmB S (F f) y ≤ B * spacing[y]^k * ∑ p ∈ I, Real.exp (-(ρ * dB S y p)) * nrmB S f p := by
  classical
  let g (p : Bp S) := blkPart S.toDomSeq p.1 f
  have hNorm (p : Bp S) : ‖g p‖ ≤ nrmB S f p :=
    (pi_norm_le_iff_of_nonneg (nrmB_nonneg f p)).mpr fun z =>
      (norm_blkPart_le S p f z).trans (blkPart_nrmB_le S p f)
  have hSum : ∑ p ∈ I, g p = f := by
    rw [← sum_blkPart_Bp S f]
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    have h := (hNorm p).trans_eq (hs p hp)
    exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  have hLie (p : Bp S) (z : Fine) : g p z ∈ G.lieC := by
    unfold g blkPart
    split_ifs
    · exact hf z
    · exact GaugeGroup.lie_subset_lieC G.zero_mem_lie
  conv_lhs => rw [← hSum, map_sum]
  refine (nrmB_sum_le _ _ _).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp =>
    (hSingle p hp (g p) (hLie p) (blkPart_supp S.toDomSeq p.2 f)).trans ?_
  have ha : 0 < spacing[y] := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  exact (mul_le_mul_of_nonneg_left (hNorm p)
    (mul_nonneg (mul_nonneg hB (zpow_pos ha _).le) (Real.exp_pos _).le)).trans_eq (by ring)

omit [NeZero N] in
/-- Both signed scalar differences of the physical Green comparison
have the same single-block coefficient as the value comparison. -/
theorem retained_projection_defect_factors
    (U : Config N (SequenceAverages.N0 S)) (F Fl : Op)
    (j : ℕ) (c : Tor (ellT S.L S.mT)) {δ Kd : ℝ}
    (hKd : 0 ≤ Kd) (h : RetainedDomainDifferenceEstimates G U F Fl j c δ Kd)
    (y p : Bp S) (hy : y.1 ∈ tcube S j c 3) (hp : p.1 ∈ tcube S j c 1)
    (g : Form) (hg : ∀ z, g z ∈ G.lieC) (hs : ∀ z ∉ blk[p], g z = 0)
    (l : Option (Bool × Fin 4)) :
    let W := Kd * Real.exp (-(δ / 4 * gap)) * spacing[y]^(projectionSpacingPower l : ℤ) *
      Real.exp (-(δ / 8 * dB S y p)) * ‖g‖
    nrmB S ((projectionDifference S U l * (F - Fl)) g) y ≤ W ∧
    nrmB S (((F - Fl) * projectionDifference S U l) g) y ≤ W := by
  have hN : 0 ≤ Kd * Real.exp (-(δ / 4 * gap)) := mul_nonneg hKd (Real.exp_pos _).le
  have ha : 0 < spacing[y] := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  have hW : 0 ≤ Kd * Real.exp (-(δ / 4 * gap)) * spacing[y]^(projectionSpacingPower l : ℤ) *
      Real.exp (-(δ / 8 * dB S y p)) * ‖g‖ :=
    mul_nonneg (mul_nonneg (mul_nonneg hN (zpow_pos ha _).le) (Real.exp_pos _).le) (norm_nonneg _)
  constructor <;> refine nrmB_le_of hW fun x hx => ?_
  · cases l with
    | none =>
      simpa only [projectionDifference, one_mul, projectionSpacingPower, Nat.cast_ofNat, zpow_ofNat,
        LinearMap.sub_apply, Pi.sub_apply, mul_assoc, mul_left_comm, mul_comm] using
        (h y p hy hp x hx g hg hs).1
    | some l =>
      simpa only [projectionDifference, projectionSpacingPower, Nat.cast_one, zpow_one,
        mul_apply_eq_comp, LinearMap.sub_apply, mul_assoc, mul_left_comm, mul_comm] using
        (h y p hy hp x hx g hg hs).2.1 l.1 l.2
  · cases l with
    | none =>
      simpa only [projectionDifference, mul_one, projectionSpacingPower, Nat.cast_ofNat, zpow_ofNat,
        LinearMap.sub_apply, Pi.sub_apply, mul_assoc, mul_left_comm, mul_comm] using
        (h y p hy hp x hx g hg hs).1
    | some l =>
      simpa only [projectionDifference, projectionSpacingPower, Nat.cast_one, zpow_one,
        mul_apply_eq_comp, LinearMap.sub_apply, Pi.sub_apply, mul_assoc, mul_left_comm, mul_comm] using
        (h y p hy hp x hx g hg hs).2.2.1 l.1 l.2

include hG in
/-- A product of the two scalar factors and the averaged data
factor, with the distance gain of its intermediate blocks. -/
theorem retained_projection_product_term
    (U : Config N (SequenceAverages.N0 S)) (L V R : Op) (I J : Finset (Bp S))
    (y p : Bp S) (g : Form)
    {bL bV bR ρ cSum D : ℝ} {l r : ℤ}
    (hbL : 0 ≤ bL) (hbV : 0 ≤ bV) (hbR : 0 ≤ bR)
    (hρ : 0 ≤ ρ) (hr : r.natAbs ≤ 2)
    (hε : 6 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) ≤ ρ / 4)
    (hSum : ∀ z : Bp S, ∑ w : Bp S, Real.exp (-(ρ / 4 * dB S z w)) ≤ cSum)
    (hFar : ∀ u ∈ I, ∀ v ∈ J, D ≤ dB S y u + dB S u v + dB S v p)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y) y,
      Wf S U y x ∈ G.complexified ∧
      ∀ Z : Mat, ‖Ad (Wf S U y x) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (Wf S U y x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (hLie : ∀ f : Form, ∀ z, V f z ∈ G.lieC)
    (hV : BB (fun y => spacing[y]) (dB S) V (nrmD S) (nrmD S) I J bV (-4) ρ)
    (hL : ∀ u ∈ I, ∀ (f : Form), (∀ z, f z ∈ G.lieC) → (∀ z ∉ blk[u], f z = 0) →
      nrmB S (L f) y ≤ bL * spacing[y]^l * Real.exp (-(ρ * dB S y u)) * ‖f‖)
    (hR : ∀ v ∈ J, nrmB S (R g) v ≤ bR * spacing[v]^r * Real.exp (-(ρ * dB S v p)) * ‖g‖) :
    nrmB S ((L * (Qsd S U * V * Qd S U) * R) g) y ≤
      4 * cSum^2 * (S.L : ℝ)^6 * (bL * bV * bR) * Real.exp (-(ρ / 4 * D)) * spacing[y]^(l + (-4 + r)) *
        Real.exp (-(ρ / 4 * dB S y p)) * ‖g‖ := by
  let M : Op := Qsd S U * V * Qd S U
  have hM := retained_projection_mixed_middle U V I J hbV (fun u hu z hz => (hW u hu z hz).2) hV
  have hMlie (z : Fine) : M (R g) z ∈ G.lieC :=
    retained_projection_Qsd_lie hG U (fun u hu x hx => (hW u hu x hx).1)
      (V (Qd S U (R g))) (hLie _) z
  have hL' := retained_projection_supported_row L y I hbL hL _ hMlie fun u hu => (hM (R g) u).1 hu
  have h := retained_projection_three_factors y p I J L M R g hbL (by positivity : 0 ≤ 4 * bV) hbR hρ
    hr hε hSum hFar
    hL' (fun u hu => (hM (R g) u).2 hu) hR
  change nrmB S (L (M (R g))) y ≤ _
  exact h.trans_eq (by ring)

omit [NeZero N] in
/-- Bounded multipliers on the two sides of a data operator restrict
its two determining sets to their nonzero loci. -/
theorem retained_projection_cut_data
    (V : Op) (φ ψ : Fine → ℝ) (hφ : ∀ z, |φ z| ≤ 1) (hψ : ∀ z, |ψ z| ≤ 1)
    {B ρ : ℝ} (hB : 0 ≤ B)
    (hV : BB (fun y => spacing[y]) (dB S) V (nrmD S) (nrmD S) Finset.univ Finset.univ B (-4) ρ) :
    BB (fun y => spacing[y]) (dB S) (hmulL φ * V * hmulL ψ : Op) (nrmD S) (nrmD S)
      (Finset.univ.filter fun y : Bp S => φ y.1 ≠ 0)
      (Finset.univ.filter fun y : Bp S => ψ y.1 ≠ 0) B (-4) ρ := by
  classical
  intro f y
  refine ⟨fun hy => ?_, fun hy => ?_⟩
  · have hz : φ y.1 = 0 := by
      by_contra hz
      exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩)
    change nrmD S (hmul φ (V (hmul ψ f))) y = 0
    rw [nrmD_hmul, hz, abs_zero, zero_mul]
  · change nrmD S (hmul φ (V (hmul ψ f))) y ≤ _
    rw [nrmD_hmul]
    refine (mul_le_of_le_one_left (nrmD_nonneg _ _ _) (hφ y.1)).trans
      (((hV (hmul ψ f) y).2 (Finset.mem_univ _)).trans ?_)
    have ha : 0 < spacing[y] := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB (zpow_pos ha _).le)
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [nrmD_hmul]
    split_ifs with hz
    · exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (nrmD_nonneg S f z) (hψ z.1)) (Real.exp_pos _).le
    · simp only [not_ne_iff.mp hz, abs_zero, zero_mul, mul_zero, le_refl]

end

end CoreLean.WalkLocal
