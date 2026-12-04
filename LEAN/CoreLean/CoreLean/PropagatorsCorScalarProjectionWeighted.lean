import CoreLean.PropagatorsCorScalarValueHolder

/-! Weighted pointwise estimates for the supported determining-site projection. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceAverages SequenceOperators
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Form" => Fine → Mat
local notation "a₀" => SequenceAverages.a0 S
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)
local notation "spacing[" y "]" => (a₀ * aB S y)
local notation "weight[" ρ "," y "," p "]" => Real.exp (ρ * dB S y p)
set_option quotPrecheck false in
local notation "block[" y "]" => Blk S.toDomSeq (S.toDomSeq.sc (y : Bp S).1) y.1
local notation "PD[" hG "," V "," ΩD "]" =>
  PsD S hG (fun _ => True) (fun W => LogM (W : Mat)) V 1 (S.ef ⁻¹' ΩD)

set_option maxHeartbeats 1500000 in
-- The cardinality of the source block exactly removes its volume in the kernel.
/-- A physical scalar kernel bound summed over its source block. -/
theorem scalar_block_row_of_physical_entries {G : GaugeGroup N}
    (T : Module.End ℂ Form) (p : Bp S) (x : Fine) {C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A)
    (hEntry : ∀ z ∈ block[p], ∀ Z : Mat, Z ∈ G.lieC →
      ‖((a₀ ^ (-4 : ℤ) : ℝ) : ℂ) • T (Pi.single z Z) x‖ ≤
        C * spacing[p] ^ (-4 : ℤ) * ‖Z‖)
    (f : Form) (hf : ∀ z, f z ∈ G.lieC) (hSupp : ∀ z, z ∉ block[p] → f z = 0)
    (hValue : ∀ z, ‖f z‖ ≤ A) : ‖T f x‖ ≤ C * A := by
  classical
  have ha : 0 < a₀ := a0_pos S
  have hp : 0 < aB S p := aB_pos S p
  let w := (aB S p ^ 4)⁻¹
  have hw : 0 ≤ w := inv_nonneg.mpr (pow_nonneg hp.le _)
  have hsplit : f = ∑ z ∈ block[p], Pi.single z (f z) := by
    funext z
    rw [Finset.sum_apply]
    by_cases hz : z ∈ block[p]
    · rw [Finset.sum_eq_single_of_mem z hz]
      · simp
      · intro p' _ hp'
        simp [Pi.single_eq_of_ne (Ne.symm hp')]
    · rw [hSupp z hz]
      symm
      refine Finset.sum_eq_zero fun z' hz' => ?_
      have hn : z ≠ z' := by
        intro h
        subst z'
        exact hz hz'
      exact Pi.single_eq_of_ne hn _
  have hPoint (z : Fine) (hz : z ∈ block[p]) : ‖T (Pi.single z (f z)) x‖ ≤ C * w * A := by
    have h := hEntry z hz (f z) (hf z)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (zpow_pos ha _).le] at h
    have he : (a₀ ^ (-4 : ℤ)) * (w) = spacing[p] ^ (-4 : ℤ) := by
      rw [mul_zpow]
      have hwEq : aB S p ^ (-4 : ℤ) = w := by dsimp only [w]; norm_num [zpow_neg]
      rw [hwEq]
    rw [← he] at h
    refine le_of_mul_le_mul_left ?_ (zpow_pos ha (-4 : ℤ))
    calc
      _ ≤ C * (a₀ ^ (-4 : ℤ) * w) * ‖f z‖ := h
      _ ≤ C * (a₀ ^ (-4 : ℤ) * w) * A :=
        mul_le_mul_of_nonneg_left (hValue z) (by positivity)
      _ = _ := by ring
  have hCard : ((block[p]).card : ℝ) = aB S p ^ 4 := by
    rw [card_Blk S p.2, aB, ← pow_mul, Nat.mul_comm 4]
  calc
    ‖T f x‖ = ‖∑ z ∈ block[p], T (Pi.single z (f z)) x‖ := by
      conv_lhs => rw [hsplit, map_sum, Finset.sum_apply]
    _ ≤ ∑ z ∈ block[p], ‖T (Pi.single z (f z)) x‖ := norm_sum_le _ _
    _ ≤ ∑ _z ∈ block[p], C * w * A := Finset.sum_le_sum hPoint
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, hCard]
      dsimp only [w]
      field_simp [hp.ne']

set_option maxHeartbeats 1750000 in
-- Sum the value and its forward derivative with the same supported physical block volume.
/-- Weighted values and forward differences of the actual supported
projection. The value preserves the input order and the derivative
loses one order. -/
theorem retained_scalar_projection_weighted_pointwise {G : GaugeGroup N} (hG : G.LieInput)
    {ΩD : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)}
    {r ρ B₀ σ c M : ℝ} (hP : RetainedProjectionKernelClaims hG V ΩD r B₀)
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ (r / 2) / 8) (hScale : 4 * Real.log S.L ≤ ((r / 2) / 8) * RM)
    (hσ : |σ| ≤ 4) (hB₀ : 0 ≤ B₀) (y base : Bp S) (x : Fine) (hx : x ∈ block[y])
    (hSum : (∑ p : Bp S, Real.exp (-((r / 2 - 2 * ((r / 2) / 8)) * dB S y p))) ≤ c)
    (f : Form) (hM : 0 ≤ M) (hf : ∀ z, f z ∈ G.lieC)
    (hWeight : ∀ (p : Bp S) z, z ∈ block[p] →
      weight[ρ,p,base] * ‖f z‖ ≤ spacing[p] ^ σ * M) :
    weight[ρ,y,base] * ‖PD[hG,V,ΩD] f x‖ ≤ (S.L : ℝ) ^ (4 : ℝ) * B₀ * c * spacing[y] ^ σ * M ∧
    ∀ κ, weight[ρ,y,base] * ‖physicalScalarDifference S V true κ (PD[hG,V,ΩD] f) x‖ ≤
      (S.L : ℝ) ^ (4 : ℝ) * B₀ * c * spacing[y] ^ (σ - 1) * M := by
  have hZero : ∀ i : Fin 4, (0 : Mat) ∈ G.lieC := fun _ => (GaugeGroup.lieCSubmodule hG).zero_mem
  let P := PD[hG,V,ΩD]
  constructor
  · conv_rhs => rw [← add_zero σ]
    refine retained_pointwise_weighted_of_blocks hG (P ∘ₗ LinearMap.proj ()) y base x
      hρ hρr hScale hσ hSum hB₀ hM ?_ (fun (_ : Unit) => f) (fun _ => hf) (fun p _ => hWeight p)
    intro p F A hA hF hSupp hNorm
    rw [Real.rpow_zero, mul_one]
    refine scalar_block_row_of_physical_entries (G := G) P p x (by positivity) hA ?_
      (F ()) (hF ()) (hSupp ()) (hNorm ())
    intro z hz Z hZ
    have h := (hP.2 y p Z hZ (fun _ => 0) hZero x hx z hz).1
    refine h.trans_eq ?_
    ring
  · intro κ
    rw [sub_eq_add_neg]
    let T := physicalScalarDifference S V true κ ∘ₗ P
    refine retained_pointwise_weighted_of_blocks hG (T ∘ₗ LinearMap.proj ()) y base x
      hρ hρr hScale hσ hSum hB₀ hM ?_ (fun (_ : Unit) => f) (fun _ => hf) (fun p _ => hWeight p)
    intro p F A hA hF hSupp hNorm
    rw [Real.rpow_neg (mul_nonneg (a0_pos S).le (aB_pos S y).le), Real.rpow_one]
    refine scalar_block_row_of_physical_entries (G := G) T p x
      (mul_nonneg (mul_nonneg hB₀ (inv_nonneg.mpr (mul_nonneg (a0_pos S).le (aB_pos S y).le)))
        (Real.exp_pos _).le) hA ?_
      (F ()) (hF ()) (hSupp ()) (hNorm ())
    intro z hz Z hZ
    have h := (hP.2 y p Z hZ (fun _ => 0) hZero x hx z hz).2.1
    have hc := (norm_le_pi_norm _ κ).trans h
    change ‖((a₀ ^ (-4 : ℤ) : ℝ) : ℂ) • D0L (a₀ : ℂ) V (P (Pi.single z Z)) κ x‖ ≤ _ at hc
    have hEq : T (Pi.single z Z) x = D0L (a₀ : ℂ) V (P (Pi.single z Z)) κ x := by
      change physicalScalarDifference S V true κ (P (Pi.single z Z)) x = _
      rw [physicalScalarDifference_apply]
      rfl
    rw [hEq]
    refine hc.trans_eq ?_
    simp only [zpow_neg_one]
    ring

end

end CoreLean.WalkLocal
