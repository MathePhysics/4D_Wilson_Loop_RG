module

public import CoreLean.WalkVectorDirichletHolderCount

@[expose] public section

/-! Geometric summation in transported cutoff seminorms. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- A geometric majorant on the cutoff seminorms bounds the seminorm
of the operator sum and gives absolute summability. -/
theorem vector_cutoff_holder_of_geometric_series
    (U : Config N (SequenceAverages.N0 S)) (s : ℕ) (β : ℝ)
    (ζ : Fine → ℝ) (Q : Forms →ₗ[ℂ] (Fine → Mat))
    (Rc : Forms →L[ℂ] Forms) (J : Forms) {K θ : ℝ}
    (hNorm : ‖Rc‖ < 1) (hK : 0 ≤ K) (hθ₀ : 0 ≤ θ) (hsmall : θ ≤ 1 / 2)
    (hTerm : ∀ n : ℕ, holderNorm S.L s U β
      (fun (_ : Unit) x => (ζ x : ℂ) • Q ((Rc ^ n) J) x) ≤ K * θ ^ n) :
    Summable (fun n : ℕ => holderNorm S.L s U β
      (fun (_ : Unit) x => (ζ x : ℂ) • Q ((Rc ^ n) J) x)) ∧
    holderNorm S.L s U β
      (fun (_ : Unit) x => (ζ x : ℂ) • Q ((∑' n : ℕ, Rc ^ n) J) x) ≤ 2 * K := by
  let v (n : ℕ) (x : Fine) := (ζ x : ℂ) • Q ((Rc ^ n) J) x
  have hθ₁ : θ < 1 := hsmall.trans_lt (by norm_num)
  have hMajor := (summable_geometric_of_lt_one hθ₀ hθ₁).mul_left K
  refine ⟨Summable.of_nonneg_of_le (fun _ => holderNorm_nonneg) hTerm hMajor, ?_⟩
  refine (holderNorm_le_iff (mul_nonneg (by norm_num) hK)).2 fun _ x x' γ hne hd hγ => ?_
  let t := ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ s) ^ (-β)
  have ht : 0 ≤ t := by dsimp only [t]; positivity
  let Qc := LinearMap.toContinuousLinearMap Q
  let ev (z : Fine) : (Fine → Mat) →L[ℂ] Mat :=
    (ζ z : ℂ) • (ContinuousLinearMap.proj z : (Fine → Mat) →L[ℂ] Mat)
  let T : Forms →L[ℂ] Mat := (t : ℂ) •
    (((RelativeAverage.AdL (U.hol γ)).comp (ev x') - ev x).comp Qc)
  let Z : Forms →L[ℂ] Forms := ∑' n : ℕ, Rc ^ n
  have hT (f : Forms) : ‖T f‖ =
      t * ‖Ad (U.hol γ) ((ζ x' : ℂ) • Q f x') - (ζ x : ℂ) • Q f x‖ := by
    change ‖(t : ℂ) • (Ad (U.hol γ) ((ζ x' : ℂ) • Q f x') - (ζ x : ℂ) • Q f x)‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht]
  have hRow (n : ℕ) : ‖T ((Rc ^ n) J)‖ ≤ K * θ ^ n := by
    rw [hT]
    exact (le_holderNorm (L := S.L) (j := s) (U := U) (β := β)
      (f := fun (_ : Unit) x => v n x) () hne hd hγ).trans (hTerm n)
  have hS : Summable (fun n : ℕ => ‖T ((Rc ^ n) J)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hRow hMajor
  have hSum : HasSum (fun n : ℕ => T ((Rc ^ n) J)) (T (Z J)) :=
    (T.comp (ContinuousLinearMap.apply ℂ Forms J)).hasSum (summable_geometric_of_norm_lt_one hNorm).hasSum
  change t * ‖Ad (U.hol γ) ((ζ x' : ℂ) • Q (Z J) x') - (ζ x : ℂ) • Q (Z J) x‖ ≤ 2 * K
  rw [← hT, ← hSum.tsum_eq]
  calc
    _ ≤ ∑' n, ‖T ((Rc ^ n) J)‖ := norm_tsum_le_tsum_norm hS
    _ ≤ ∑' n : ℕ, K * θ ^ n := Summable.tsum_le_tsum hRow hS hMajor
    _ = K * (1 - θ)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one hθ₀ hθ₁]
    _ ≤ _ := by
      have h₂ : (1 - θ)⁻¹ ≤ 2 := by
        apply (inv_le_comm₀ (sub_pos.mpr hθ₁) (by norm_num)).2
        norm_num
        linarith only [hsmall]
      exact (mul_le_mul_of_nonneg_left h₂ hK).trans_eq (mul_comm _ _)

end CoreLean.WalkLocal
