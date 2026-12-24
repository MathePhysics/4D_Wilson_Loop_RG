module

public import CoreLean.WalkVectorDirichletHolderSourceCutoff

@[expose] public section

/-! The two cutoff terms for a signed source difference in the Hölder norm. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SmallFieldDecay VecUnits Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y
-- Move the physical input spacing into a diagonal multiplier.
/-- A Hölder block row acting on an weighted input profile of any physical spacing order. Inverse-square
inputs occur in the transposed projection terms. -/
theorem vector_weighted_holder_of_scaled_input
    (U : Config N (SequenceAverages.N0 S)) (Q : Op) (y p : Bp S) (i : Fin 4)
    (ζ : Fine → ℝ) (k : ℤ) {β ρ σ B c : ℝ} (hσ : 0 ≤ σ) (hB : 0 ≤ B)
    (hRate : σ ≤ (ρ - k.natAbs * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2)
    (hsum : ∑ z : Bp S,
      Real.exp (-((ρ - k.natAbs * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2 * dB S y z)) ≤ c)
    (hQ : ∀ (z : Bp S) (f : Forms) (m : ℝ), 0 ≤ m → (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) →
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Q f i x) ≤
        B * Real.exp (-(ρ * dB S y z)) * m)
    (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤
      (SequenceAverages.a0 S * (S.L : ℝ) ^ S.toDomSeq.sc x) ^ k *
        (m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))) :
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Q J i x) ≤
      (B * (S.L : ℝ) ^ k.natAbs * (SequenceAverages.a0 S * aB S y) ^ k) * c * Real.exp (-(σ * dB S y p)) * m := by
  let a := SequenceAverages.a0 S
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let r := ρ - k.natAbs * ε
  let L := (S.L : ℝ)
  let s (z : Bp S) := (a * aB S z) ^ k
  let bl (x : Fine) : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  let w (x : Fine) := s (bl x)
  let f := HL (fun x => (w x)⁻¹) J
  let R := Q * HL w
  have hL : 1 ≤ L := by dsimp only [L]; exact_mod_cast S.Lpos
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hε : 0 ≤ ε := div_nonneg (Real.log_nonneg hL) (by positivity)
  have ha := SequenceAverages.a0_pos S
  have hs (z : Bp S) : 0 < s z := zpow_pos (mul_pos ha (aB_pos S z)) _
  have hw (x : Fine) : 0 < w x := hs (bl x)
  have hc (x : Fine) : w x = (a * L ^ S.toDomSeq.sc x) ^ k := by
    dsimp only [w, s, bl, aB, L]
    rw [sc_bc]
  have hF (i : Fin 4) (x : Fine) : ‖f i x‖ ≤ m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
    change ‖(((w x)⁻¹ : ℝ) : ℂ) • J i x‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hw x).le)]
    have h := hJ i x
    change ‖J i x‖ ≤ (a * L ^ S.toDomSeq.sc x) ^ k * _ at h
    rw [← hc x] at h
    exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (hw x).le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ (hw x).ne', one_mul])
  have hInv : HL w f = J := by
    funext i x
    change (w x : ℂ) • (((w x)⁻¹ : ℝ) : ℂ) • J i x = J i x
    rw [Complex.ofReal_inv, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hw x).ne'), one_smul]
  have hR (z : Bp S) (u : Forms) (n : ℝ) (hn : 0 ≤ n) (hN : ∀ i x, ‖u i x‖ ≤ n)
      (hSup : ∀ i x, bc S.toDomSeq x ≠ z.1 → u i x = 0) :
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • R u i x) ≤
        (B * L ^ k.natAbs * s y) * Real.exp (-(r * dB S y z)) * n := by
    have hNu (i : Fin 4) (x : Fine) : ‖HL w u i x‖ ≤ s z * n := by
      by_cases hx : bc S.toDomSeq x = z.1
      · have he : bl x = z := Subtype.ext hx
        change ‖(w x : ℂ) • u i x‖ ≤ _
        rw [show w x = s z from congrArg s he, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hs z).le]
        exact mul_le_mul_of_nonneg_left (hN i x) (hs z).le
      · simp [HL_apply, hmul, hSup i x hx]
        exact mul_nonneg (hs z).le hn
    have hSu (i : Fin 4) (x : Fine) (hx : bc S.toDomSeq x ≠ z.1) : (HL w u) i x = 0 := by
      simp [HL_apply, hmul, hSup i x hx]
    have he := hQ z (HL w u) (s z * n) (mul_nonneg (hs z).le hn) hNu hSu
    have hSpacing : s z ≤ L ^ k.natAbs * s y * Real.exp (k.natAbs * ε * dB S y z) := by
      have h := BlockCalc.zpow_ratio_le (aB_pos S) (dB_nonneg S) hL hε (aB_up S) (aB_dn S) k y z
      dsimp only [s]
      rw [mul_zpow, mul_zpow]
      exact (mul_le_mul_of_nonneg_left h (zpow_pos ha _).le).trans_eq (by ring)
    refine he.trans ?_
    calc
      _ ≤ B * Real.exp (-(ρ * dB S y z)) * ((L ^ k.natAbs * s y * Real.exp (k.natAbs * ε * dB S y z)) * n) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSpacing hn) (by positivity)
      _ = B * L ^ k.natAbs * s y * (Real.exp (k.natAbs * ε * dB S y z) * Real.exp (-(ρ * dB S y z))) * n := by ring
      _ = _ := by
        rw [← Real.exp_add, show (k.natAbs : ℝ) * ε * dB S y z + -(ρ * dB S y z) = -(r * dB S y z) by dsimp only [r]; ring]
  have hB' : 0 ≤ B * L ^ k.natAbs * s y := mul_nonneg (mul_nonneg hB (pow_nonneg hL₀ _)) (hs y).le
  have hv := vector_weighted_holder_of_block_rows U R y p i ζ hσ hRate hB' hsum hR f hm hF
  change holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Q (HL w f) i x) ≤ _ at hv
  rwa [hInv] at hv


end WalkLocal
end CoreLean

