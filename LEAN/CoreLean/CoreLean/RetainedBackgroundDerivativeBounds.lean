module

public import CoreLean.RetainedBackgroundHolder

@[expose] public section

/-! All three pointwise bounds of the single-bond derivative. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators SmallFieldBlocks
  RetainedGauge WalkLocal PairConcrete SFBounds LatticeKappa Transports BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- The physical weighted estimates give exactly the three response
bounds in the determining cube of the manuscript. -/
theorem retained_background_derivative_bounds (U : Cfg) (hU : IsGField G U) (c : LBond S)
    {δ βb P Q Z b B₆ B₆' : ℝ} (hb : 0 ≤ b) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hZ : 0 ≤ Z)
    (hB : max (2 * P) (Q + Z) ≤ B₆) (hB' : 2 * P ≤ B₆') (K : Forms)
    (hFirst : retainedTripleResponseNorm U (retainedBackgroundDerivativeWeight δ c) βb K ≤ P * b)
    (hSecond : landauValueNorm (retainedBackgroundDerivativeWeight δ c) (-3)
      (Ds2 (aC S) U (D1 (aC S) U K)) ≤ Q * b)
    (hLap : landauValueNorm (retainedBackgroundDerivativeWeight δ c) (-3)
      (fun i => Lap (aC S) U (K i)) ≤ Z * b) :
    RetainedBackgroundDerivativeBounds U c δ βb B₆ B₆' b K := by
  intro y a s e
  let w := retainedBackgroundDerivativeWeight δ c
  have hy : 0 < w y := Real.exp_pos _
  refine ⟨?_, ?_⟩
  · intro x hx
    have hFirst' := retained_background_response_first U c (mul_nonneg hP hb) K hFirst y x hx
    refine ⟨hFirst'.trans ?_, ?_⟩
    · calc
        _ = ((2 * P) * e) * b := by change (2 * (P * b)) * e = _; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hB) (Real.exp_pos _).le) hb
    have hW : landauSiteWeight w x = w y := congrArg w (Subtype.ext hx)
    have hScale : vectorBlockSpacing S x = s := by
      change a0 S * (S.L : ℝ)^S.toDomSeq.sc x = sp S.L S.k (S.toDomSeq.sc y.val)
      rw [← hx, sc_bc]
      unfold sp a0
      ring
    have hs : 0 < s := Lattices.sp_pos S.Lpos _
    have hSample (F : Forms) (q : ℝ) (hq : 0 ≤ q) (hF : landauValueNorm w (-3) F ≤ q * b) :
        s^3 * ‖fun i => F i x‖ ≤ q * b / w y := by
      have hProd : 0 < w y * s^3 := mul_pos hy (pow_pos hs 3)
      have hBound (i : Fin 4) : ‖F i x‖ ≤ q * b / (w y * s^3) := by
        apply (le_div_iff₀ hProd).2
        rw [mul_comm]
        simpa only [hW, hScale, neg_neg, Real.rpow_ofNat] using
          (landauValue_sample_le w (-3) F i x).trans hF
      have he := (pi_norm_le_iff_of_nonneg (div_nonneg (mul_nonneg hq hb) hProd.le)).2 hBound
      exact (mul_le_mul_of_nonneg_left he (pow_nonneg hs.le 3)).trans_eq (by field_simp [hy.ne', hs.ne'])
    have hsum := add_le_add (hSample _ Q hQ hSecond) (hSample _ Z hZ hLap)
    refine hsum.trans ?_
    have hE : e = (w y)⁻¹ := by
      change Real.exp (-δ * S.dF y.val (initialFine S c)) = (Real.exp (δ * S.dF y.val (initialFine S c)))⁻¹
      rw [neg_mul, Real.exp_neg]
    calc
      _ = ((Q + Z) * e) * b := by rw [hE]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hB) (Real.exp_pos _).le) hb
  · intro ζ hζ β hβ hβb
    have h := retained_background_response_holder U hU c (mul_nonneg hP hb) hβ hβb K hFirst y ζ hζ
    refine h.trans ?_
    let F := holderNorm S.L a (RelativeAverage.oneC : Cfg) β (fun (_ : Unit) x => (ζ x : ℂ) • (1 : Mat)) + ‖ζ‖
    have hF : 0 ≤ F := add_nonneg holderNorm_nonneg (norm_nonneg _)
    calc
      _ = ((2 * P) * F * e) * b := by change (2 * (P * b)) * F * e = _; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB' hF) (Real.exp_pos _).le) hb

end

end CoreLean.RetainedVariational
