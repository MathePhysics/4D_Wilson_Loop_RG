module

public import CoreLean.RetainedBackgroundResponse
public import CoreLean.RetainedGlobalHolder

@[expose] public section

/-! Localising the covariant Hölder part of the background response. -/
namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge WalkLocal
  LatticePaths LatticeKappa SmallFieldBlocks Transports RelativeAverage SFBounds PairConcrete BlockFormDirichlet BlockFormDirichlet.LayerBump
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- Multiplying the covariant gradient by a scalar cutoff in the
determining cube gives the global Hölder bound at each weaker exponent. -/
theorem retained_background_response_holder (U : Cfg) (hU : IsGField G U)
    (c : LBond S) {δ βb β P : ℝ} (hP : 0 ≤ P) (hβ : 0 ≤ β) (hβb : β ≤ βb) (K : Forms)
    (hK : retainedTripleResponseNorm U (retainedBackgroundDerivativeWeight δ c) βb K ≤ P)
    (y : Bp S) (ζ : Fine → ℝ)
    (hζ : ∀ x, S.L ^ S.toDomSeq.sc y.val ≤ Blocks.dinf y.val x → ζ x = 0) :
    let j := S.toDomSeq.sc y.val
    let a := sp S.L S.k j
    let Z := holderNorm S.L j (oneC : Cfg) β (fun (_ : Unit) x => (ζ x : ℂ) • (1 : Mat))
    a^(2 + β) * holderNorm S.L S.k U β
      (fun i x => (ζ x : ℂ) • retainedBackgroundGradient U K i x) ≤
      2 * P * (Z + ‖ζ‖) * Real.exp (-δ * S.dF y.val (initialFine S c)) := by
  intro j a Z
  let w := retainedBackgroundDerivativeWeight δ c
  let f := retainedBackgroundGradient U K
  let C (x : Fine) : Prop := Blocks.dinf x y.val < S.L^j
  have hw (q : Bp S) : 0 < w q := Real.exp_pos _
  have ha : 0 < a := Lattices.sp_pos S.Lpos _
  have hScale : a0 S * aB S y = a := by unfold a aB a0 sp; ring
  have hGrad : landauLocalHolderNorm U w βb (-2) f ≤ P := by
    let N₀ := landauFieldNorm U w K
    have h₀ : 0 ≤ N₀ := landauFieldNorm_nonneg U w (fun y => (hw y).le) K
    have h : N₀ + landauLocalHolderNorm U w βb (-2) f ≤ P := hK
    exact (le_add_of_nonneg_left h₀).trans h
  obtain ⟨A, H, hA, hH, hTotal, hPoint, hDiff⟩ := local_box_envelopes U w hw βb (-2) f y
  have hScaled : a^2 * (A + H) ≤ P / w y := by
    rw [hScale, Real.rpow_neg ha.le, Real.rpow_ofNat] at hTotal
    have h := hTotal.trans (mul_le_mul_of_nonneg_left hGrad (inv_nonneg.mpr (sq_nonneg a)))
    apply (le_div_iff₀ (hw y)).2
    have h' := (le_inv_mul_iff₀ (sq_pos_of_pos ha)).1 h
    convert h' using 1
    ring
  have hZ : 0 ≤ Z := holderNorm_nonneg
  have hζNorm (x : Fine) : |ζ x| ≤ ‖ζ‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg ζ)).1 le_rfl x
  have hζ0 (x : Fine) (hx : ¬ C x) : ζ x = 0 := by
    apply hζ
    rw [Blocks.dinf_comm]
    exact le_of_not_gt hx
  have hLr : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hTransport (γ : List (Bond (SequenceAverages.N0 S))) (A : Mat) : ‖Ad (U.hol γ) A‖ = ‖A‖ := by
    have hUγ := hol_isU hU.gauge γ
    unfold Ad
    exact opNorm_unitary_mul _ _ _ hUγ hUγ.inv
  have hAdZero (V : Matˣ) : Ad V (0 : Mat) = 0 := by simp [Ad]
  let Q := (Z + ‖ζ‖) * (2 * (A + H))
  let ratio := (S.L : ℝ)^S.k / (S.L : ℝ)^j
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hPair (i : Fin 4 × Fin 4) (x x' : Fine) (γ : List (Bond (SequenceAverages.N0 S)))
      (hne : x ≠ x') (hγ : IsShortest x x' γ) :
      ‖Ad (U.hol γ) ((ζ x' : ℂ) • f i x') - (ζ x : ℂ) • f i x‖ ≤
        ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j)^β * Q := by
    let d := (Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j
    have hd : 0 < d := by unfold d; have h₁ := d1_pos hne; positivity
    have hPow : 0 ≤ d^β := Real.rpow_nonneg hd.le _
    by_cases hNear : Blocks.d1 x x' ≤ S.L^j
    · have hd₁ : d ≤ 1 := by
        unfold d
        rw [div_le_one (pow_pos hLr _)]
        exact_mod_cast hNear
      have hζd : |ζ x' - ζ x| ≤ d^β * Z := by
        have h := norm_sub_le_holderNorm (j := j) (U := (oneC : Cfg)) (β := β)
          (f := fun (_ : Unit) x => (ζ x : ℂ) • (1 : Mat)) S.Lpos () hne hNear hγ
        simpa only [Z, d, Ad_smul_one, ← sub_smul, ← Complex.ofReal_sub, norm_smul,
          Complex.norm_real, Real.norm_eq_abs, norm_one, mul_one] using h
      by_cases hX : C x <;> by_cases hX' : C x'
      · have hA₀ := hPoint i x hX
        have hDiff₀ : ‖Ad (U.hol γ) (f i x') - f i x‖ ≤ d^β * H := by
          have h := hDiff i x x' γ hX hX' hne hNear hγ
          change ‖Ad (U.hol γ) (f i x') - f i x‖ ≤ d^βb * H at h
          exact h.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hd hd₁ hβb) hH)
        have he :
            Ad (U.hol γ) ((ζ x' : ℂ) • f i x') - (ζ x : ℂ) • f i x =
              (ζ x' : ℂ) • (Ad (U.hol γ) (f i x') - f i x) +
                ((ζ x' - ζ x : ℝ) : ℂ) • f i x := by
          rw [Ad_smul]
          push_cast
          module
        rw [he]
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have h₁ := mul_le_mul (hζNorm x') hDiff₀ (norm_nonneg _) (norm_nonneg _)
        have h₂ := mul_le_mul hζd hA₀ (norm_nonneg _) (mul_nonneg hPow hZ)
        refine (add_le_add h₁ h₂).trans ?_
        unfold Q
        nlinarith only [mul_nonneg hPow (mul_nonneg hZ hA), mul_nonneg hPow (mul_nonneg hZ hH),
          mul_nonneg hPow (mul_nonneg (norm_nonneg ζ) hA), mul_nonneg hPow (mul_nonneg (norm_nonneg ζ) hH)]
      · have hZero := hζ0 x' hX'
        rw [hZero, Complex.ofReal_zero, zero_smul, hAdZero, zero_sub, norm_neg,
          norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hζx : |ζ x| ≤ d^β * Z := by simpa only [hZero, zero_sub, abs_neg] using hζd
        refine (mul_le_mul hζx (hPoint i x hX) (norm_nonneg _) (mul_nonneg hPow hZ)).trans ?_
        unfold Q
        nlinarith only [mul_nonneg hPow (mul_nonneg hZ hA), mul_nonneg hPow (mul_nonneg hZ hH),
          mul_nonneg hPow (mul_nonneg (norm_nonneg ζ) hA), mul_nonneg hPow (mul_nonneg (norm_nonneg ζ) hH)]
      · have hZero := hζ0 x hX
        rw [hZero, Complex.ofReal_zero, zero_smul, sub_zero, hTransport, norm_smul, Complex.norm_real, Real.norm_eq_abs]
        have hζx : |ζ x'| ≤ d^β * Z := by simpa only [hZero, sub_zero] using hζd
        refine (mul_le_mul hζx (hPoint i x' hX') (norm_nonneg _) (mul_nonneg hPow hZ)).trans ?_
        unfold Q
        nlinarith only [mul_nonneg hPow (mul_nonneg hZ hA), mul_nonneg hPow (mul_nonneg hZ hH),
          mul_nonneg hPow (mul_nonneg (norm_nonneg ζ) hA), mul_nonneg hPow (mul_nonneg (norm_nonneg ζ) hH)]
      · simp only [hζ0 x hX, hζ0 x' hX', Complex.ofReal_zero, zero_smul, hAdZero, sub_self, norm_zero]
        exact mul_nonneg hPow hQ
    · have hd₁ : 1 ≤ d := by
        unfold d
        rw [le_div_iff₀ (pow_pos hLr _), one_mul]
        exact_mod_cast lt_of_not_ge hNear |>.le
      have hfin (z : Fine) : ‖(ζ z : ℂ) • f i z‖ ≤ ‖ζ‖ * A := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        by_cases hz : C z
        · exact mul_le_mul (hζNorm z) (hPoint i z hz) (norm_nonneg _) (norm_nonneg _)
        · rw [hζ0 z hz, abs_zero, zero_mul]
          exact mul_nonneg (norm_nonneg _) hA
      refine (norm_sub_le _ _).trans ?_
      rw [hTransport]
      refine (add_le_add (hfin x') (hfin x)).trans ?_
      refine le_trans ?_ (le_mul_of_one_le_left hQ (Real.one_le_rpow hd₁ hβ))
      unfold Q
      nlinarith only [mul_nonneg hZ hA, mul_nonneg hZ hH,
        mul_nonneg (norm_nonneg ζ) hA, mul_nonneg (norm_nonneg ζ) hH]
  have hHolder : holderNorm S.L S.k U β (fun i x => (ζ x : ℂ) • f i x) ≤ ratio^β * Q := by
    apply (holderNorm_le_iff (mul_nonneg (by unfold ratio; positivity) hQ)).2
    intro i x x' γ hne _ hγ
    apply (term_le_iff hne S.Lpos _ _).2
    have h := hPair i x x' γ hne hγ
    have he : ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^j)^β =
        ((Blocks.d1 x x' : ℝ) / (S.L : ℝ)^S.k)^β * ratio^β := by
      rw [← Real.mul_rpow (by positivity) (by unfold ratio; positivity)]
      congr 1
      unfold ratio
      field_simp
    rw [he] at h
    exact h.trans_eq (by ring)
  have haRatio : a * ratio = 1 := by
    unfold a sp eta ratio
    field_simp
  have haPow : a^β * ratio^β = 1 := by
    rw [← Real.mul_rpow ha.le (by unfold ratio; positivity), haRatio, Real.one_rpow]
  refine (mul_le_mul_of_nonneg_left hHolder (Real.rpow_nonneg ha.le _)).trans ?_
  change a^(2 + β) * (ratio^β * Q) ≤ 2 * P * (Z + ‖ζ‖) * Real.exp (-δ * S.dF y.val (initialFine S c))
  rw [Real.rpow_add ha, Real.rpow_ofNat, ← mul_assoc, mul_assoc (a^2), haPow, mul_one]
  rw [neg_mul, Real.exp_neg]
  change a^2 * ((Z + ‖ζ‖) * (2 * (A + H))) ≤ 2 * P * (Z + ‖ζ‖) * (w y)⁻¹
  calc
    _ = (Z + ‖ζ‖) * 2 * (a^2 * (A + H)) := by ring
    _ ≤ (Z + ‖ζ‖) * 2 * (P / w y) :=
      mul_le_mul_of_nonneg_left hScaled (by positivity)
    _ = _ := by rw [div_eq_mul_inv]; ring

end

end CoreLean.RetainedVariational