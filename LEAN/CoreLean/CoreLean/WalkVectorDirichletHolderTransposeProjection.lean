import CoreLean.WalkVectorDirichletHolderScaled
import CoreLean.WalkVectorDirichletScaledWeight
import CoreLean.WalkVectorDirichletProjectionCommTranspose

/-! The inverse-square input profiles of transposed projection terms. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks SmallFieldDecay VecUnits Transports SequenceOperators BlockCalc
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "block(" y ")" => Blk S.toDomSeq (S.toDomSeq.sc y) y

set_option maxHeartbeats 2400000 in
-- The value row cancels the inverse square of the physical spacing.
/-- A clipped Green value row applied to inverse-square weighted input
has order zero in the output Hölder norm. -/
theorem clipped_vector_holder_inverse_square_input
    (U : Config N (SequenceAverages.N0 S)) (P : Op)
    (hRM : 2 * (S.L : ℝ) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    {β ρ σ Bv Bg A Z₀ Zβ c : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 7 / 8 * dsf1 S N) (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg)
    (hA : 1 ≤ A) (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ)
    (hK : ClippedVectorKernel S U P Bv Bg)
    (hLink : ∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (y p : Bp S) (hTrans : VectorBlockTransports S U y A)
    (hσ : 0 ≤ σ) (hRate : σ ≤ (ρ - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) / 2)
    (hsum : ∑ z : Bp S, Real.exp (-((ρ - 2 * (Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ))) /
      2 * dB S y z)) ≤ c)
    (ζ : Fine → ℝ) (hζ : BlockHolderCutoff S y β ζ Z₀ Zβ)
    (i : Fin 4) (J : Forms) {m : ℝ} (hm : 0 ≤ m)
    (hJ : ∀ i x, ‖J i x‖ ≤ (vectorBlockSpacing S x) ^ (-2 : ℤ) *
      (m * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))) :
    let a := SequenceAverages.a0 S
    let s := a * aB S y
    let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
    let E := Real.exp (-(σ * S.dF y.1 p.1))
    let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
    let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
    let M := V * (S.L : ℝ) ^ 2 * Real.exp (2 * (ε * (8 * S.L)) + ρ * (8 * S.L))
    let C := A * (G * (2 * S.L) * Real.exp (ρ * (S.L + 2))) *
      S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L + 2))
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • P J i x) ≤
      (Z₀ * C + A * Zβ * M) * (S.L : ℝ) ^ 2 * c * E * m := by
  let a := SequenceAverages.a0 S
  let s := a * aB S y
  let ε := Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)
  let E := Real.exp (-(σ * S.dF y.1 p.1))
  let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
  let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
  let M := V * (S.L : ℝ) ^ 2 * Real.exp (2 * (ε * (8 * S.L)) + ρ * (8 * S.L))
  let C := A * (G * (2 * S.L) * Real.exp (ρ * (S.L + 2))) *
    S.L * Real.exp (ε * (8 * S.L) + ρ * (8 * S.L + 2))
  let K := (Z₀ * C + A * Zβ * M) * s ^ 2
  have hs : 0 < s := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  have hA₀ := zero_le_one.trans hA
  have hK₀ : 0 ≤ K := by dsimp only [K, C, M, V, G]; positivity
  have hRow (z : Bp S) (f : Forms) (n : ℝ) (hn : 0 ≤ n) (hf : ∀ i x, ‖f i x‖ ≤ n)
      (hSupp : ∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) :
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • P f i x) ≤
        K * Real.exp (-(ρ * dB S y z)) * n :=
    clipped_vector_value_cutoff_holder_row U P hRM hβ₀ hβ₁ hρ hρ' hBv hBg hA hZ₀ hZβ hK hLink
      y z hTrans ζ hζ i f hn hf
      (fun i x hx => hSupp i x (fun he => hx (by have hMem := mem_blk_bc S x; rwa [he] at hMem)))
  have he := vector_weighted_holder_of_scaled_input U P y p i ζ (-2) hσ hK₀
    (by simpa only [show (-2 : ℤ).natAbs = 2 by norm_num, Nat.cast_ofNat] using hRate)
    (by simpa only [show (-2 : ℤ).natAbs = 2 by norm_num, Nat.cast_ofNat] using hsum) hRow J hm hJ
  refine he.trans_eq ?_
  change K * (S.L : ℝ) ^ 2 * s ^ (-2 : ℤ) * c * E * m = _
  have hCancel : s ^ 2 * s ^ (-2 : ℤ) = 1 := by
    rw [zpow_neg, zpow_ofNat, mul_inv_cancel₀ (pow_ne_zero 2 hs.ne')]
  calc
    _ = (Z₀ * C + A * Zβ * M) * (S.L : ℝ) ^ 2 * (s ^ 2 * s ^ (-2 : ℤ)) * c * E * m := by
      dsimp only [K]
      ring
    _ = _ := by rw [hCancel, mul_one]

open scoped Classical
set_option maxHeartbeats 4400000 in
-- Retention removes the values of the commutator outside the source projection.
/-- The local projection commutator in the transposed vector factor.
The inverse-square input profile cancels against the clipped Green
value row in the cutoff Hölder estimate. -/
theorem clipped_vector_transposed_projection_commutator_holder (T : SeqDom)
    (U : Config N (SequenceAverages.N0 T)) (D : Set (Site (SequenceAverages.N0 T)))
    (F Q : Module.End ℂ (Form1 N (SequenceAverages.N0 T)))
    (h : Site (SequenceAverages.N0 T) → ℝ) (J : Form1 N (SequenceAverages.N0 T)) (p : Bp T)
    {Bv Bg b H K ρ γ c : ℝ}
    (hBv : 0 ≤ Bv) (hBg : 0 ≤ Bg) (hb : 0 ≤ b) (hH : 0 ≤ H) (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (hγ : 0 ≤ γ) (hγρ : γ ≤ ρ / 2) (hc : 0 ≤ c)
    (hρ' : ρ ≤ 7 / 8 * dsf1 T N) (hF : ClippedVectorKernel T U F Bv Bg)
    (hε : 2 * (Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)) ≤ ρ / 8)
    (hsum : ∀ y : Bp T, ∑ z : Bp T, Real.exp (-(ρ / 16 * dB T y z)) ≤ c)
    (hQ : BB (aB T) (dB T) Q (nrmB1 T) (nrmB1 T) Finset.univ Finset.univ b (-2) ρ)
    (hJ : nrmB1 T J p ≤ H) (hJ₀ : ∀ y : Bp T, y ≠ p → nrmB1 T J y = 0)
    (hvar : ∀ x ∈ D, ∀ z, |h z - h x| ≤ K * Real.exp (γ * T.dF x z))
    (hRead : ∀ f : Form1 N (SequenceAverages.N0 T),
      F (fun i => (bondsOf D i).indicator (f i)) = F f) :

    ∀ (y : Bp T) (i : Fin 4) (ζ : Site (SequenceAverages.N0 T) → ℝ)
      {β A Z₀ Zβ : ℝ}, 0 < β → β ≤ 1 → 1 ≤ A → 0 ≤ Z₀ → 0 ≤ Zβ →
      2 * (T.L : ℝ) ≤ ((T.R * T.L ^ T.mM : ℕ) : ℝ) →
      (∀ ν x Z, ‖Ad (U ν x)⁻¹ Z‖ ≤ 2 * ‖Z‖) →
      VectorBlockTransports T U y A → BlockHolderCutoff T y β ζ Z₀ Zβ →
      let ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
      let V := 2 * Real.sqrt N * Bv * Real.exp (2 * ρ)
      let G := 2 * Real.sqrt N * Bg * Real.exp (2 * ρ)
      let M := V * (T.L : ℝ) ^ 2 * Real.exp (2 * (ε * (8 * T.L)) + ρ * (8 * T.L))
      let C := A * (G * (2 * T.L) * Real.exp (ρ * (T.L + 2))) *
        T.L * Real.exp (ε * (8 * T.L) + ρ * (8 * T.L + 2))
      let W := HL h (Q J) - Q (HL h J)
      holderNorm T.L (T.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • F W i x) ≤
        (Z₀ * C + A * Zβ * M) * (T.L : ℝ) ^ 2 * c * Real.exp (-(ρ / 8 * dB T y p)) *
          (SequenceAverages.a0 T ^ 2 * c * (T.L : ℝ) ^ 4 * (b * K * Real.exp (4 * γ) * H)) := by
  classical
  let a := SequenceAverages.a0 T
  let ε := Real.log T.L / ((T.R * T.L ^ T.mM : ℕ) : ℝ)
  let L := (T.L : ℝ)
  let B := H * aB T p ^ (-2 : ℤ)
  let C := a ^ 2 * c * L ^ 4 * (b * K * Real.exp (4 * γ) * H)
  let W := HL h (Q J) - Q (HL h J)
  let W' : Form1 N (SequenceAverages.N0 T) := fun i => (bondsOf D i).indicator (W i)
  have hB : 0 ≤ B := mul_nonneg hH (zpow_pos (aB_pos T p) _).le
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hsum₈ (y : Bp T) : ∑ z : Bp T, Real.exp (-(ρ / 8 * dB T y z)) ≤ c := by
    refine (Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr ?_).trans (hsum y)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (dB_nonneg T y z))
  have hbJ (y : Bp T) :
      nrmB1 T J y ≤ B * aB T y ^ (2 : ℤ) * Real.exp (-(ρ * dB T y p)) := by
    by_cases hy : y = p
    · subst y
      have he : dB T p p = 0 := dF_self T p.1
      have hcanc : aB T p ^ (-2 : ℤ) * aB T p ^ (2 : ℤ) = 1 := by
        rw [← zpow_add₀ (aB_pos T p).ne', show (-2 + 2 : ℤ) = 0 by norm_num, zpow_zero]
      simpa only [B, he, mul_zero, neg_zero, Real.exp_zero, mul_one, mul_assoc H, hcanc] using hJ
    · rw [hJ₀ y hy]
      exact mul_nonneg (mul_nonneg hB (zpow_pos (aB_pos T y) _).le) (Real.exp_pos _).le
  have hW (i : Fin 4) (x : Site (SequenceAverages.N0 T)) :
      (a * L ^ T.toDomSeq.sc x) ^ 2 * ‖W' i x‖ ≤
        C * Real.exp (-(ρ / 8 * dB T ⟨bc T.toDomSeq x, bc_mem_detB T x⟩ p)) := by
    let y : Bp T := ⟨bc T.toDomSeq x, bc_mem_detB T x⟩
    by_cases hx : x ∈ bondsOf D i
    · have hv := vector_projection_cutoff_commutator_site T Q h J y p x (mem_blk_bc T x) i
        hb hB hK hρ hγ hγρ hε hsum₈ hQ hbJ (hvar x hx.1)
      have hn : ‖W i x‖ = ‖(Q (HL h J) - HL h (Q J)) i x‖ := by
        change ‖HL h (Q J) i x - Q (HL h J) i x‖ = ‖Q (HL h J) i x - HL h (Q J) i x‖
        exact norm_sub_rev _ _
      have hscale : L ^ T.toDomSeq.sc x = aB T y := by
        change _ = L ^ T.toDomSeq.sc (bc T.toDomSeq x)
        rw [sc_bc]
      have hrat : aB T y ^ 2 * aB T p ^ (-2 : ℤ) ≤ L ^ 2 * Real.exp (2 * ε * dB T y p) := by
        have hd : dB T p y = dB T y p := T.dF_comm _ _
        have hup := aB_up T p y
        rw [hd] at hup
        change aB T y ≤ L * aB T p * Real.exp (ε * dB T y p) at hup
        have hpow := pow_le_pow_left₀ (aB_pos T y).le hup 2
        have hh := mul_le_mul_of_nonneg_right hpow (zpow_pos (aB_pos T p) (-2 : ℤ)).le
        refine hh.trans_eq ?_
        rw [zpow_neg, zpow_ofNat, mul_pow, mul_pow, ← Real.exp_nat_mul]
        simp only [Nat.cast_ofNat]
        field_simp [(aB_pos T p).ne'] <;> ring
      have he : L ^ 2 * Real.exp (2 * ε * dB T y p) * Real.exp (-(ρ / 4 * dB T y p)) ≤
          L ^ 2 * Real.exp (-(ρ / 8 * dB T y p)) := by
        rw [mul_assoc, ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (sq_nonneg _)
        have hm := mul_le_mul_of_nonneg_right hε (dB_nonneg T y p)
        linarith only [hm]
      change _ * ‖(bondsOf D i).indicator (W i) x‖ ≤ _
      rw [Set.indicator_of_mem hx, hn, hscale]
      refine (mul_le_mul_of_nonneg_left hv (sq_nonneg _)).trans ?_
      let C' := a ^ 2 * c * L ^ 2 * (b * K * Real.exp (4 * γ) * H)
      have hC' : 0 ≤ C' := by dsimp only [C']; positivity
      calc
        _ = C' * ((aB T y ^ 2 * aB T p ^ (-2 : ℤ)) * Real.exp (-(ρ / 4 * dB T y p))) := by
          dsimp only [B, C', L]; ring
        _ ≤ C' * (L ^ 2 * Real.exp (-(ρ / 8 * dB T y p))) :=
          mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hrat (Real.exp_pos _).le).trans he) hC'
        _ = _ := by dsimp only [C', C]; ring
    · change _ * ‖(bondsOf D i).indicator (W i) x‖ ≤ _
      rw [Set.indicator_of_notMem hx, norm_zero, mul_zero]
      positivity

  intro y i ζ β A Z₀ Zβ hβ₀ hβ₁ hA hZ₀ hZβ hRM hLink hTrans hζ
  have hInput (j : Fin 4) (x : Site (SequenceAverages.N0 T)) :
      ‖W' j x‖ ≤ (vectorBlockSpacing T x) ^ (-2 : ℤ) *
        (C * Real.exp (-(ρ / 8 * T.dF (bc T.toDomSeq x) p.1))) := by
    have hs := vectorBlockSpacing_pos T x
    have h := hW j x
    change (vectorBlockSpacing T x) ^ 2 * ‖W' j x‖ ≤ C * Real.exp (-(ρ / 8 * T.dF (bc T.toDomSeq x) p.1)) at h
    calc
      _ ≤ (C * Real.exp (-(ρ / 8 * T.dF (bc T.toDomSeq x) p.1))) / (vectorBlockSpacing T x) ^ 2 :=
        (le_div_iff₀ (pow_pos hs _)).2 (by rwa [mul_comm])
      _ = _ := by rw [zpow_neg, zpow_ofNat, div_eq_mul_inv, mul_comm]
  have hRate : ρ / 8 ≤ (ρ - 2 * ε) / 2 := by
    linarith only [hρ, hε]
  have hsum' : ∑ z : Bp T, Real.exp (-((ρ - 2 * ε) / 2 * dB T y z)) ≤ c := by
    refine (Finset.sum_le_sum fun z _ => Real.exp_le_exp.mpr ?_).trans (hsum y)
    exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [hRate, hρ]) (dB_nonneg T y z))
  change holderNorm T.L (T.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • F W i x) ≤ _
  rw [← hRead W]
  exact clipped_vector_holder_inverse_square_input U F hRM hβ₀ hβ₁ hρ hρ' hBv hBg hA hZ₀ hZβ
    hF hLink y p hTrans (show 0 ≤ ρ / 8 by positivity) hRate hsum' ζ hζ i W' hC hInput

end WalkLocal
end CoreLean

