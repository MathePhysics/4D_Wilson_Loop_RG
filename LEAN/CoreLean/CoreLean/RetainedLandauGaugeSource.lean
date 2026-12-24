module

public import CoreLean.RetainedLandauGaugeApriori
public import CoreLean.RetainedLandauGaugeConstraintBound

@[expose] public section

/-! The combined source for the a priori Landau bound. -/

namespace CoreLean.RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators PairConcrete
open Blocks SFBounds WalkLocal
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

omit [NeZero N] in
private theorem scaled_norm_add_three_le {B C Q : Mat} {p b c q : ℝ}
    (hp : 0 ≤ p) (hB : p * ‖B‖ ≤ b) (hC : p * ‖C‖ ≤ c) (hQ : p * ‖Q‖ ≤ q) :
    p * ‖B + C + Q‖ ≤ b + c + q := by
  have hBC : ‖B + C‖ ≤ ‖B‖ + ‖C‖ := norm_add_le B C
  have hBCQ : ‖B + C + Q‖ ≤ ‖B + C‖ + ‖Q‖ := norm_add_le (B + C) Q
  have hTail : ‖B + C‖ + ‖Q‖ ≤ ‖B‖ + ‖C‖ + ‖Q‖ := add_le_add hBC le_rfl
  have hTriangle : ‖B + C + Q‖ ≤ ‖B‖ + ‖C‖ + ‖Q‖ := hBCQ.trans hTail
  calc
    _ ≤ p * (‖B‖ + ‖C‖ + ‖Q‖) := mul_le_mul_of_nonneg_left hTriangle hp
    _ = p * ‖B‖ + p * ‖C‖ + p * ‖Q‖ := by simp only [mul_add]
    _ ≤ _ := add_le_add (add_le_add hB hC) hQ

/-- The order-three source estimate from the two currents, the curvature,
and bounds on the relative average and its second-order remainder. -/
theorem gauge_apriori_source_from_stencil {G : GaugeGroup N} (hG : G.LieInput)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg) (A : Forms)
    {α₀ α₂ d C_Q q r : ℝ} (hα₀ : 0 ≤ α₀) (hα₂ : 0 ≤ α₂) (hd : 0 ≤ d)
    (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hGauge : InLandauGauge S hG ΩD U₀ A)
    (hLocal : RetainedAverageLocalBounds S U₀ C_Q)
    (hAverage : ∀ c : LBond S, c.ac * ‖relativeAverage S U₀ A c‖ ≤ q)
    (hRemainder : ∀ c : LBond S,
      ‖RemainderLink.Cseq S (fun _ => True) (fun W => LogM (W : Mat)) U₀ c A‖ ≤ r)
    (μ : Fin 4) (x : Fine)
    (hCurrent : ‖Ds2 (aC S) U₀ (D1 (aC S) U₀ A) μ x‖ ≤
      (2 * α₀ + 512 * N * (3 * α₂ * d + 3 * α₂ * α₀ + α₂ ^ 3)) /
        sp S.L S.k (S.toDomSeq.sc x - 1)^3)
    (hCurvature : ‖hessOp' (aC S) hG U₀ A μ x‖ ≤
      252 * ((N : ℝ) * Real.sqrt N) * α₀ * α₂ / sp S.L S.k (S.toDomSeq.sc x - 1)^3) :
    vectorBlockSpacing S x ^ 3 *
        ‖DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat))
          U₀ 1 (S.ef ⁻¹' ΩD) (aC_ne S) A μ x‖ ≤
      (S.L : ℝ) ^ 3 * (2 * α₀ + 512 * N * (3 * α₂ * d + 3 * α₂ * α₀ + α₂ ^ 3) +
        252 * ((N : ℝ) * Real.sqrt N) * α₀ * α₂ + 16 * N * C_Q * (q + r)) := by
  let j := S.toDomSeq.sc x
  let s := sp S.L S.k (j - 1)
  let a := vectorBlockSpacing S x
  have hs : 0 < s := Lattices.sp_pos S.Lpos _
  have hScale : a ≤ (S.L : ℝ) * s := by
    have h := S.sp_mono (show j ≤ (j - 1) + 1 by omega)
    rw [SeqDom.sp_succ] at h
    simpa only [a, s, vectorBlockSpacing, j, sp, mul_comm] using h
  have ha := (vectorBlockSpacing_pos S x).le
  have hWeighted (K : ℝ) (hK : 0 ≤ K) {Y : Mat} (hY : ‖Y‖ ≤ K / s ^ 3) :
      a ^ 3 * ‖Y‖ ≤ (S.L : ℝ) ^ 3 * K := by
    calc
      _ ≤ ((S.L : ℝ) * s) ^ 3 * (K / s ^ 3) :=
        mul_le_mul (pow_le_pow_left₀ ha hScale 3) hY (norm_nonneg _) (by positivity)
      _ = _ := by field_simp
  have hConstraint := constraintOp_order_three U₀ A hLocal (by exact_mod_cast hRM)
    (add_nonneg hq hr) (fun c => (linear_average_le_of_relative U₀ A c).trans
      (add_le_add (hAverage c) (hRemainder c))) μ x
  have hGauge' := hGauge
  unfold InLandauGauge at hGauge'
  simp only [DeltaAD, LinearMap.add_apply, LinearMap.comp_apply, Ds1L_apply, hGauge',
    map_zero, add_zero]
  let B := Ds2 (aC S) U₀ (D1 (aC S) U₀ A) μ x
  let C := hessOp' (aC S) hG U₀ A μ x
  let Q := constraintOp S (fun _ => True) (fun W => LogM (W : Mat)) U₀ 1 A μ x
  let Kc := 2 * α₀ + 512 * (N : ℝ) * (3 * α₂ * d + 3 * α₂ * α₀ + α₂ ^ 3)
  let Kh := 252 * ((N : ℝ) * Real.sqrt N) * α₀ * α₂
  let Kq := 16 * (N : ℝ) * C_Q * (S.L : ℝ) ^ 3 * (q + r)
  have hB : a ^ 3 * ‖B‖ ≤ (S.L : ℝ) ^ 3 * Kc :=
    hWeighted Kc (by dsimp only [Kc]; positivity) hCurrent
  have hC : a ^ 3 * ‖C‖ ≤ (S.L : ℝ) ^ 3 * Kh :=
    hWeighted Kh (by dsimp only [Kh]; positivity) hCurvature
  have hQ : a ^ 3 * ‖Q‖ ≤ Kq := hConstraint
  change a ^ 3 * ‖B + C + Q‖ ≤ _
  have h := scaled_norm_add_three_le (B := B) (C := C) (Q := Q) (pow_nonneg ha 3) hB hC hQ
  have hCoeff : (S.L : ℝ) ^ 3 * Kc + (S.L : ℝ) ^ 3 * Kh + Kq =
      (S.L : ℝ) ^ 3 * (Kc + Kh + 16 * N * C_Q * (q + r)) := by
    dsimp only [Kq]
    ring
  exact h.trans_eq hCoeff

/-- The same source estimate at each point of a whole-torus regular field. -/
theorem gauge_apriori_source_at {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (ΩD : Set (Tor (ellT S.L S.mT))) (U₀ : Cfg) (A : Forms)
    (hA : ∀ μ x, A μ x ∈ G.lieC)
    {α₀ α₂ d C_Q q r : ℝ} (hα₀ : 0 ≤ α₀) (hα₂ : 0 ≤ α₂) (hd : 0 ≤ d)
    (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hSmall₀ : α₀ ≤ 1 / (48 * Real.sqrt N))
    (hSmall₂ : α₂ ≤ 1 / (48 * Real.sqrt N))
    (hU₀ : RegularField S hG U₀ α₀)
    (hMoved : RegularField S hG (AverageHolo.moveC U₀ (aC S • A)) α₀)
    (hGauge : InLandauGauge S hG ΩD U₀ A)
    (hVal : ∀ j ≤ S.k, ∀ μ x, S.ef x ∈ S.Ω j → sp S.L S.k j * ‖A μ x‖ ≤ α₂)
    (hDiff : ∀ j ≤ S.k, ∀ κ μ x, S.ef x ∈ S.Ω j →
      sp S.L S.k j ^ 2 * ‖Dfw (aC S) U₀ κ (A μ) x‖ ≤ d)
    (hLocal : RetainedAverageLocalBounds S U₀ C_Q)
    (hAverage : ∀ c : LBond S, c.ac * ‖relativeAverage S U₀ A c‖ ≤ q)
    (hRemainder : ∀ c : LBond S,
      ‖RemainderLink.Cseq S (fun _ => True) (fun W => LogM (W : Mat)) U₀ c A‖ ≤ r)
    (μ : Fin 4) (x : Fine) :
    vectorBlockSpacing S x ^ 3 *
        ‖DeltaAD S hG (fun _ => True) (fun W => LogM (W : Mat))
          U₀ 1 (S.ef ⁻¹' ΩD) (aC_ne S) A μ x‖ ≤
      (S.L : ℝ) ^ 3 * (2 * α₀ + 512 * N * (3 * α₂ * d + 3 * α₂ * α₀ + α₂ ^ 3) +
        252 * ((N : ℝ) * Real.sqrt N) * α₀ * α₂ + 16 * N * C_Q * (q + r)) := by
  let j := S.toDomSeq.sc x
  let s := sp S.L S.k (j - 1)
  have hj : j ≤ S.k := S.toDomSeq.sc_le x
  have hx : S.ef x ∈ S.Ω j := S.ef_mem_sc x
  have hs : 0 < s := Lattices.sp_pos S.Lpos _
  have hPrev : j - 1 ≤ S.k := (Nat.sub_le j 1).trans hj
  have hVal' (κ : Fin 4) (y : Fine) (hy : S.ef y ∈ S.Ω (j - 1)) :
      ‖A κ y‖ ≤ α₂ / s := (le_div_iff₀ hs).2 (by rw [mul_comm]; exact hVal _ hPrev κ y hy)
  have hDiff' (κ ρ : Fin 4) (y : Fine) (hy : S.ef y ∈ S.Ω (j - 1)) :
      ‖Dfw (aC S) U₀ κ (A ρ) y‖ ≤ d / s^2 :=
    (le_div_iff₀ (pow_pos hs 2)).2 (by rw [mul_comm]; exact hDiff _ hPrev κ ρ y hy)
  exact gauge_apriori_source_from_stencil hG hRM ΩD U₀ A hα₀ hα₂ hd hq hr hGauge hLocal hAverage hRemainder μ x
    (current_second_difference_at hG hGc hconn hRM U₀ A hA
      hα₀ hα₂ hd hSmall₀ hSmall₂ hU₀ hMoved hj hx μ hVal' hDiff')
    (gauge_curvature_terms_at hG hRM U₀ A hα₀ hSmall₀ hU₀ hj hx μ hVal').1

end

end CoreLean.RetainedGauge
