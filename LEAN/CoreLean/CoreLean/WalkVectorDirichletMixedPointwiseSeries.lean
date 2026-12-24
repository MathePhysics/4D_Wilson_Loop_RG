module

public import CoreLean.WalkVectorDirichletHolderMixedSeries
public import CoreLean.NeumannSeries

@[expose] public section

/-! Pointwise convergence of the mixed right series. -/

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SmallFieldBlocks SFBounds SequenceOperators
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Op" => Module.End ℂ Forms
local notation "CLM" => Forms →L[ℂ] Forms

/-- The mixed Neumann series with an inverse-spacing first remainder
converges absolutely at each site. The final gradient row cancels
the inverse spacing. -/
theorem vector_mixed_pointwise_right_neumann
    (Q R : Op) (p : Bp S) (i : Fin 4) (x : Fine)
    {ρ τ σ B b c cR m M₀ : ℝ} (hσ : 0 ≤ σ) (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hcR : 0 ≤ cR) (hm : 0 ≤ m) (hM₀ : 0 ≤ M₀)
    (hRate : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ ρ / 2)
    (hστ : σ + Real.log S.L / ((S.R * S.L ^ S.mM : ℕ) : ℝ) ≤ τ / 2)
    (hsmall : b * (S.L : ℝ) * cR < 1) (hNorm : ‖LinearMap.toContinuousLinearMap R‖ < 1)
    (hsumR : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(τ / 2 * dB S y z)) ≤ cR)
    (hsum : ∀ y : Bp S, ∑ z : Bp S, Real.exp (-(ρ / 2 * dB S y z)) ≤ c)
    (hRemainder : ∀ (p : Bp S) (J : Forms) (m : ℝ), (∀ i x, ‖J i x‖ ≤ m) →
      (∀ i x, bc S.toDomSeq x ≠ p.1 → J i x = 0) →
      ∀ i x, ‖R J i x‖ ≤ b * Real.exp (-(τ * S.dF (bc S.toDomSeq x) p.1)) * m)
    (hQ : ∀ (z : Bp S) (f : Forms) (n : ℝ), (∀ i x, ‖f i x‖ ≤ n) →
      (∀ i x, bc S.toDomSeq x ≠ z.1 → f i x = 0) →
      ∀ i x, ‖Q f i x‖ ≤ vectorBlockSpacing S x * B * Real.exp (-(ρ * S.dF (bc S.toDomSeq x) z.1)) * n)
    (f : Forms)
    (hf : ∀ k x, ‖R f k x‖ ≤ m * (vectorBlockSpacing S x) ^ (-1 : ℤ) *
      Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))
    (hLeading : ‖Q f i x‖ ≤ M₀) :
    let Rc := LinearMap.toContinuousLinearMap R
    let Z : CLM := ∑' n : ℕ, Rc ^ n
    Summable (fun n : ℕ => ‖Q ((Rc ^ n) f) i x‖) ∧
      ‖Q (Z f) i x‖ ≤ M₀ + (B * S.L * c * Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) * m) /
        (1 - b * S.L * cR) := by
  let Rc := LinearMap.toContinuousLinearMap R
  let Z : CLM := ∑' n : ℕ, Rc ^ n
  let s := vectorBlockSpacing S
  let r := b * (S.L : ℝ) * cR
  let E := Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1))
  let K := B * S.L * c * E * m
  let W : Op := HL (fun t => (s t)⁻¹) * Q
  have hs (x : Fine) : 0 < s x := vectorBlockSpacing_pos S x
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hK : 0 ≤ K := by dsimp only [K, E]; positivity
  have hW (z : Bp S) (J : Forms) (n : ℝ) (hJ : ∀ i x, ‖J i x‖ ≤ n)
      (hSrc : ∀ i x, bc S.toDomSeq x ≠ z.1 → J i x = 0) (k : Fin 4) (t : Fine) :
      ‖W J k t‖ ≤ B * Real.exp (-(ρ * S.dF (bc S.toDomSeq t) z.1)) * n := by
    change ‖(((s t)⁻¹ : ℝ) : ℂ) • Q J k t‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hs t).le)]
    have he := mul_le_mul_of_nonneg_left (hQ z J n hJ hSrc k t) (inv_nonneg.mpr (hs t).le)
    change _ ≤ (s t)⁻¹ * (s t * B * Real.exp (-(ρ * S.dF (bc S.toDomSeq t) z.1)) * n) at he
    refine he.trans_eq ?_
    calc
      _ = ((s t)⁻¹ * s t) * (B * Real.exp (-(ρ * S.dF (bc S.toDomSeq t) z.1)) * n) := by ring
      _ = _ := by rw [inv_mul_cancel₀ (hs t).ne', one_mul]
  have hPow (n : ℕ) (k : Fin 4) (t : Fine) :
      ‖(Rc ^ n) (R f) k t‖ ≤ (r ^ n * m) * (s t) ^ (-1 : ℤ) *
        Real.exp (-(σ * S.dF (bc S.toDomSeq t) p.1)) := by
    induction n generalizing k t with
    | zero => simpa only [pow_zero, one_apply_eq_self, one_mul] using hf k t
    | succ n ih =>
      have he := vector_operator_integer_spacing_profile S R (-1) hb hσ
        (by simpa only [show (-1 : ℤ).natAbs = 1 by norm_num, Nat.cast_one, one_mul] using hστ)
        hsumR hRemainder p ((Rc ^ n) (R f)) (mul_nonneg (pow_nonneg hr _) hm) ih k t
      rw [pow_succ', mul_apply_eq_comp]
      refine he.trans_eq ?_
      simp only [show (-1 : ℤ).natAbs = 1 by norm_num, pow_one]
      dsimp only [r]
      ring
  let M : ℕ → ℝ
    | 0 => M₀
    | n + 1 => K * r ^ n
  have hM : ∀ n, 0 ≤ M n := by intro n; cases n <;> dsimp only [M] <;> positivity
  have hTail : Summable (fun n : ℕ => M (n + 1)) :=
    (summable_geometric_of_lt_one hr hsmall).mul_left K
  have hMaj : Summable M := (summable_nat_add_iff 1).1 hTail
  let v (n : ℕ) := Q ((Rc ^ n) f) i x
  have hTerm (n : ℕ) : ‖v n‖ ≤ M n := by
    cases n with
    | zero => simpa only [v, M, pow_zero, one_apply_eq_self] using hLeading
    | succ n =>
      have he := vector_operator_integer_spacing_profile S W (-1) hB hσ
        (by simpa only [show (-1 : ℤ).natAbs = 1 by norm_num, Nat.cast_one, one_mul] using hRate)
        hsum hW p ((Rc ^ n) (R f)) (mul_nonneg (pow_nonneg hr _) hm) (hPow n) i x
      change ‖(((s x)⁻¹ : ℝ) : ℂ) • Q ((Rc ^ n) (R f)) i x‖ ≤ _ at he
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (hs x).le)] at he
      have ht := mul_le_mul_of_nonneg_left he (hs x).le
      rw [← mul_assoc, mul_inv_cancel₀ (hs x).ne', one_mul] at ht
      dsimp only [v, M]
      rw [pow_succ, mul_apply_eq_comp]
      refine ht.trans_eq ?_
      change s x * ((B * (S.L : ℝ) ^ (-1 : ℤ).natAbs * c) * (r ^ n * m) * (s x) ^ (-1 : ℤ) * E) =
        K * r ^ n
      simp only [show (-1 : ℤ).natAbs = 1 by norm_num, pow_one, zpow_neg, zpow_one]
      calc
        _ = (s x * (s x)⁻¹) * (K * r ^ n) := by dsimp only [K]; ring
        _ = _ := by rw [mul_inv_cancel₀ (hs x).ne', one_mul]
  have hNS : Summable (fun n => ‖v n‖) := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hTerm hMaj
  refine ⟨hNS, ?_⟩
  let E₀ : Forms →L[ℂ] Mat := (ContinuousLinearMap.proj x : (Fine → Mat) →L[ℂ] Mat).comp
    (ContinuousLinearMap.proj i : Forms →L[ℂ] (Fine → Mat))
  let Qc := LinearMap.toContinuousLinearMap Q
  have hSum : HasSum v (Q (Z f) i x) :=
    NeumannSeries.hasSum_map hNorm ((E₀.comp Qc).comp (ContinuousLinearMap.apply ℂ Forms f))
  change ‖Q (Z f) i x‖ ≤ _
  rw [← hSum.tsum_eq]
  refine (norm_tsum_le_tsum_norm hNS).trans ((hNS.tsum_le_tsum hTerm hMaj).trans_eq ?_)
  rw [hMaj.tsum_eq_zero_add]
  change M₀ + ∑' n : ℕ, K * r ^ n = _
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr hsmall, div_eq_mul_inv]

end WalkLocal
end CoreLean
