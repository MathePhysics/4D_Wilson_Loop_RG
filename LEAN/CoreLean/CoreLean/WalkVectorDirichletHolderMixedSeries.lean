module

public import CoreLean.WalkVectorDirichletHolderSourceLeft
public import CoreLean.WalkVectorDirichletHolderScaled
public import CoreLean.NeumannSeries

@[expose] public section

/-! Right Neumann summation in the mixed vector Hölder estimate. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SFBounds SmallFieldBlocks Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "CLM" => Forms →L[ℂ] Forms

/-- In the mixed estimate the first remainder has inverse-spacing
profile. Subsequent remainders preserve it and the output-gradient
Hölder row cancels it. -/
theorem vector_mixed_holder_right_neumann
    (U : Config N (SequenceAverages.N0 S)) (Q R : Op) (y p : Bp S) (i : Fin 4)
    (ζ : Fine → ℝ) {β ρ τ σ B b c cR m M₀ : ℝ}
    (hσ : 0 ≤ σ) (hB : 0 ≤ B) (hb : 0 ≤ b) (hc : 0 ≤ c) (hcR : 0 ≤ cR) (hm : 0 ≤ m) (hM₀ : 0 ≤ M₀)
    (hRate : σ ≤ (ρ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2)
    (hστ : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ τ / 2)
    (hsmall : b * (S.L : ℝ) * cR < 1) (hNorm : ‖LinearMap.toContinuousLinearMap R‖ < 1)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (hsum : ∑ z : Bp S,
      Real.exp (-((ρ - Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ)) / 2 * dB S y z)) ≤ c)
    (hRemainder : ∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m)
    (hRows : ∀ (z : Bp S) (f : Forms) (m : ℝ), 0 ≤ m → (∀ i x, ‖f i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) →
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Q f i x) ≤
        B * (SequenceAverages.a0 S * aB S y) * Real.exp (-(ρ * dB S y z)) * m)
    (f : Forms)
    (hf : ∀ k x, ‖R f k x‖ ≤ m * (vectorBlockSpacing S x) ^ (-1 : ℤ) *
      Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))
    (hLeading : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Q f i x) ≤ M₀) :
    let Rc := LinearMap.toContinuousLinearMap R
    let Z : CLM := ∑' n : ℕ, Rc ^ n
    Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • Q ((Rc ^ n) f) i x)) ∧
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • Q (Z f) i x) ≤
      M₀ + (B * S.L * c * Real.exp (-(σ * dB S y p)) * m) / (1 - b * S.L * cR) := by
  let Rc := LinearMap.toContinuousLinearMap R
  let Z : CLM := ∑' n : ℕ, Rc ^ n
  let s := SequenceAverages.a0 S * aB S y
  let r := b * (S.L : ℝ) * cR
  let K := B * S.L * c * Real.exp (-(σ * dB S y p)) * m
  have hs : 0 < s := mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)
  have hr₀ : 0 ≤ r := by dsimp only [r]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let v (n : ℕ) (x : Fine) := (ζ x : ℂ) • Q ((Rc ^ n) f) i x
  have hPow (n : ℕ) (k : Fin 4) (x : Fine) :
      ‖(Rc ^ n) (R f) k x‖ ≤ (r ^ n * m) * (vectorBlockSpacing S x) ^ (-1 : ℤ) *
        Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
    induction n generalizing k x with
    | zero => simpa only [pow_zero, one_apply_eq_self, one_mul] using hf k x
    | succ n ih =>
      have he := vector_operator_integer_spacing_profile S R (-1) hb hσ
        (by simpa only [show (-1 : ℤ).natAbs = 1 by norm_num, Nat.cast_one, one_mul] using hστ)
        hsumR hRemainder p ((Rc ^ n) (R f)) (mul_nonneg (pow_nonneg hr₀ _) hm) ih k x
      rw [pow_succ', mul_apply_eq_comp]
      refine he.trans_eq ?_
      simp only [show (-1 : ℤ).natAbs = 1 by norm_num, pow_one]
      dsimp only [r]
      ring
  let M : ℕ → ℝ
    | 0 => M₀
    | n + 1 => K * r ^ n
  have hM₁ : ∀ n, 0 ≤ M n := by intro n; cases n <;> dsimp only [M] <;> positivity
  have hTail : Summable (fun n : ℕ => M (n + 1)) :=
    (summable_geometric_of_lt_one hr₀ hsmall).mul_left K
  have hMaj : Summable M := (summable_nat_add_iff 1).1 hTail
  have hHolder (n : ℕ) : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => v n x) ≤ M n := by
    cases n with
    | zero => simpa only [v, M, pow_zero, one_apply_eq_self] using hLeading
    | succ n =>
      have he := vector_weighted_holder_of_scaled_input U Q y p i ζ (-1) hσ
        (show 0 ≤ B * s by positivity)
        (by simpa only [show (-1 : ℤ).natAbs = 1 by norm_num, Nat.cast_one, one_mul] using hRate)
        (by simpa only [show (-1 : ℤ).natAbs = 1 by norm_num, Nat.cast_one, one_mul] using hsum)
        hRows ((Rc ^ n) (R f)) (mul_nonneg (pow_nonneg hr₀ n) hm)
        (fun k x => (hPow n k x).trans_eq (by dsimp only [vectorBlockSpacing]; ring))
      dsimp only [v, M]
      rw [pow_succ, mul_apply_eq_comp]
      refine he.trans_eq ?_
      simp only [show (-1 : ℤ).natAbs = 1 by norm_num, pow_one, zpow_neg, zpow_one]
      calc
        _ = (s * s⁻¹) * (K * r ^ n) := by dsimp only [K]; ring
        _ = _ := by rw [mul_inv_cancel₀ hs.ne', one_mul]
  refine ⟨Summable.of_nonneg_of_le (fun _ => holderNorm_nonneg) hHolder hMaj, ?_⟩
  let E : Forms →L[ℂ] (Fine → Mat) := ContinuousLinearMap.pi fun x =>
    (ζ x : ℂ) • (ContinuousLinearMap.proj x : (Fine → Mat) →L[ℂ] Mat).comp
      (ContinuousLinearMap.proj i : Forms →L[ℂ] (Fine → Mat))
  let Qc := LinearMap.toContinuousLinearMap Q
  have hSum : HasSum v (fun x => (ζ x : ℂ) • Q (Z f) i x) :=
    NeumannSeries.hasSum_map hNorm ((E.comp Qc).comp (ContinuousLinearMap.apply ℂ Forms f))
  refine (holderNorm_hasSum_le_majorant U (S.toDomSeq.sc y.1) β v _ hSum M hMaj hM₁ hHolder).trans_eq ?_
  rw [hMaj.tsum_eq_zero_add]
  change M₀ + ∑' n : ℕ, K * r ^ n = _
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hsmall, div_eq_mul_inv]

end WalkLocal
end CoreLean
