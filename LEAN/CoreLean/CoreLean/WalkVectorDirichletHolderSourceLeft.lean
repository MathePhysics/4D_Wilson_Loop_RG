import CoreLean.WalkVectorDirichletHolderSourceOriginal
import CoreLean.WalkVectorDirichletScaledWeight

/-! Transposed Neumann summation in the source Hölder estimate. -/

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

set_option maxHeartbeats 2000000 in
-- For each normalized transported pair, pass the bounds of finite sums to the limit.
/-- A summable majorant for the transported seminorms bounds the
seminorm of the limit. -/
theorem holderNorm_hasSum_le_majorant
    (U : Config N (SequenceAverages.N0 S)) (j : ℕ) (β : ℝ)
    (v : ℕ → Fine → Mat) (f : Fine → Mat) (hSum : HasSum v f)
    (M : ℕ → ℝ) (hM : Summable M) (hM₀ : ∀ n, 0 ≤ M n)
    (hV : ∀ n, holderNorm S.L j U β (fun (_ : Unit) x => v n x) ≤ M n) :
    holderNorm S.L j U β (fun (_ : Unit) x => f x) ≤ ∑' n, M n := by
  refine (holderNorm_le_iff (tsum_nonneg hM₀)).2 ?_
  intro _ x x' γ hne hd hγ
  let w := ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ (-β)
  let E : (Fine → Mat) →L[ℂ] Mat := (RelativeAverage.AdL (U.hol γ)).comp
    (ContinuousLinearMap.proj x' : (Fine → Mat) →L[ℂ] Mat) - ContinuousLinearMap.proj x
  have hF (I : Finset ℕ) : w * ‖E (∑ n ∈ I, v n)‖ ≤ ∑' n, M n := by
    change w * ‖Ad (U.hol γ) ((∑ n ∈ I, v n) x') - (∑ n ∈ I, v n) x‖ ≤ _
    simp only [Finset.sum_apply]
    have ht := le_holderNorm (L := S.L) (j := j) (U := U) (β := β)
      (f := fun (_ : Unit) x => ∑ n ∈ I, v n x) () hne hd hγ
    exact ht.trans ((holderNorm_sum_le S I v).trans
      ((Finset.sum_le_sum fun n _ => hV n).trans (hM.sum_le_tsum _ (fun n _ => hM₀ n))))
  have hLim : Filter.Tendsto (fun I : Finset ℕ => w * ‖E (∑ n ∈ I, v n)‖)
      Filter.atTop (nhds (w * ‖E f‖)) :=
    ((continuous_const.mul E.continuous.norm).tendsto f).comp hSum
  exact le_of_tendsto hLim (Filter.Eventually.of_forall hF)

set_option maxHeartbeats 3600000 in
-- Propagate the leading source profile and sum the remainder terms in the Hölder seminorm.
/-- A transposed Neumann series with a leading order-one source profile.
The leading term has its own Hölder estimate. Every later term gains
the transposed Hölder block row and a geometric factor. -/
theorem vector_holder_left_neumann_of_rows
    (U : Config N (SequenceAverages.N0 S)) (R : Op) (y p : Bp S) (i : Fin 4)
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
      holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • R f i x) ≤
        B * Real.exp (-(ρ * dB S y z)) * m)
    (f : Forms)
    (hf : ∀ i x, ‖f i x‖ ≤ m * vectorBlockSpacing S x *
      Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)))
    (hLeading : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • f i x) ≤ M₀) :
    let Rc := LinearMap.toContinuousLinearMap R
    let Z : CLM := ∑' n : ℕ, Rc ^ n
    let s := SequenceAverages.a0 S * aB S y
    Summable (fun n : ℕ => holderNorm S.L (S.toDomSeq.sc y.1) U β
      (fun (_ : Unit) x => (ζ x : ℂ) • ((Rc ^ n) f) i x)) ∧
    holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => (ζ x : ℂ) • (Z f) i x) ≤
      M₀ + ((B * S.L * s) * c * Real.exp (-(σ * dB S y p)) * m) / (1 - b * S.L * cR) := by
  let Rc := LinearMap.toContinuousLinearMap R
  let Z : CLM := ∑' n : ℕ, Rc ^ n
  let s := SequenceAverages.a0 S * aB S y
  let r := b * (S.L : ℝ) * cR
  let K := (B * S.L * s) * c * Real.exp (-(σ * dB S y p)) * m
  have ha := SequenceAverages.a0_pos S
  have haY := aB_pos S y
  have hr₀ : 0 ≤ r := by dsimp only [r]; positivity
  have hK : 0 ≤ K := by dsimp only [K, s]; positivity
  let v (n : ℕ) (x : Fine) := (ζ x : ℂ) • ((Rc ^ n) f) i x
  have hPow (n : ℕ) (k : Fin 4) (x : Fine) :
      ‖(Rc ^ n) f k x‖ ≤ (r ^ n * m) * vectorBlockSpacing S x *
        Real.exp (-(σ * S.dF (bc S.toDomSeq x) p.1)) := by
    induction n generalizing k x with
    | zero => simpa only [pow_zero, one_apply_eq_self, one_mul] using hf k x
    | succ n ih =>
      have he := vector_operator_scaled_profile S R 1 hb hσ
        (by simpa only [Nat.cast_one, one_mul] using hστ) hsumR hRemainder
        p ((Rc ^ n) f) (mul_nonneg (pow_nonneg hr₀ _) hm)
        (by simpa only [pow_one] using ih) k x
      simp only [pow_one] at he
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact he.trans_eq (by dsimp only [r]; ring)
  let M : ℕ → ℝ
    | 0 => M₀
    | n + 1 => K * r ^ n
  have hM₁ : ∀ n, 0 ≤ M n := by intro n; cases n <;> dsimp only [M] <;> positivity
  have hTail : Summable (fun n : ℕ => M (n + 1)) :=
    (summable_geometric_of_lt_one hr₀ hsmall).mul_left K
  have hMaj : Summable M := (summable_nat_add_iff 1).1 hTail
  have hHolder (n : ℕ) : holderNorm S.L (S.toDomSeq.sc y.1) U β (fun (_ : Unit) x => v n x) ≤ M n := by
    cases n with
    | zero =>
      simpa only [v, M, pow_zero, one_apply_eq_self] using hLeading
    | succ n =>
      have hn := pow_nonneg hr₀ n
      have he := vector_weighted_holder_of_order_one_input U R y p i ζ hσ hB hRate hsum hRows
        ((Rc ^ n) f) (mul_nonneg hn hm) (fun k x => (hPow n k x).trans_eq (by
          dsimp only [vectorBlockSpacing]; ring))
      dsimp only [v, M]
      rw [pow_succ', ContinuousLinearMap.mul_apply]
      exact he.trans_eq (by dsimp only [K, s]; ring)
  refine ⟨Summable.of_nonneg_of_le (fun _ => holderNorm_nonneg) hHolder hMaj, ?_⟩
  let E : Forms →L[ℂ] (Fine → Mat) := ContinuousLinearMap.pi fun x =>
    (ζ x : ℂ) • (ContinuousLinearMap.proj x : (Fine → Mat) →L[ℂ] Mat).comp
      (ContinuousLinearMap.proj i : Forms →L[ℂ] (Fine → Mat))
  have hSum : HasSum v (fun x => (ζ x : ℂ) • (Z f) i x) :=
    (E.comp (ContinuousLinearMap.apply ℂ Forms f)).hasSum (summable_geometric_of_norm_lt_one hNorm).hasSum
  refine (holderNorm_hasSum_le_majorant U (S.toDomSeq.sc y.1) β v _ hSum M hMaj hM₁ hHolder).trans_eq ?_
  rw [hMaj.tsum_eq_zero_add]
  change M₀ + ∑' n : ℕ, K * r ^ n = _
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hsmall, div_eq_mul_inv]

end WalkLocal
end CoreLean

