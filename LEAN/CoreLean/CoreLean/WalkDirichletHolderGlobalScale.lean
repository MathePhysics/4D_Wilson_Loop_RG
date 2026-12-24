module

public import CoreLean.HolderNorm
public import CoreLean.DivergenceConversion

@[expose] public section

/-! Transfer a local background-field Hölder bound to the final scale. -/

namespace CoreLean
namespace Transports

open scoped Matrix.Norms.L2Operator

variable {N n : ℕ} [NeZero n]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- In a unitary background, the global Hölder seminorm is controlled
by the local seminorm and the uniform norm. The ratio of spacings
accounts for the different normalization of the two seminorms. -/
theorem holderNorm_unitary_scale_upper (U : Config N n)
    (hU : ∀ μ x, (U μ x : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ)
    {L j k : ℕ} (hL : 0 < L) {β F : ℝ} (hβ : 0 ≤ β) (hF₀ : 0 ≤ F)
    (f : Site n → Mat) (hF : ∀ x, ‖f x‖ ≤ F) :
    holderNorm L k U β (fun (_ : Unit) x => f x) ≤
      (((L : ℝ) ^ k) / (L : ℝ) ^ j) ^ β *
        (holderNorm L j U β (fun (_ : Unit) x => f x) + 2 * F) := by
  have hLp : 0 < (L : ℝ) := by exact_mod_cast hL
  let A := (L : ℝ) ^ j
  let T := (L : ℝ) ^ k
  have hA : 0 < A := pow_pos hLp _
  have hT : 0 < T := pow_pos hLp _
  have hQ : 0 ≤ (T / A) ^ β := Real.rpow_nonneg (div_nonneg hT.le hA.le) _
  have hn : 0 ≤ holderNorm L j U β (fun (_ : Unit) x => f x) + 2 * F :=
    add_nonneg holderNorm_nonneg (mul_nonneg (by norm_num) hF₀)
  refine (holderNorm_le_iff (mul_nonneg hQ hn)).2 ?_
  intro _ x x' γ hne hd hγ
  rw [term_le_iff hne hL]
  let t := (Blocks.d1 x x' : ℝ) / A
  let u := (Blocks.d1 x x' : ℝ) / T
  have hu : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hT.le
  have htu : u * (T / A) = t := by
    dsimp only [u, t]
    field_simp [hT.ne']
  have he : u ^ β * ((T / A) ^ β *
      (holderNorm L j U β (fun (_ : Unit) x => f x) + 2 * F)) =
      t ^ β * (holderNorm L j U β (fun (_ : Unit) x => f x) + 2 * F) := by
    rw [← mul_assoc, ← Real.mul_rpow hu (div_nonneg hT.le hA.le), htu]
  change ‖Ad (U.hol γ) (f x') - f x‖ ≤
    u ^ β * ((T / A) ^ β * (holderNorm L j U β (fun (_ : Unit) x => f x) + 2 * F))
  rw [he]
  by_cases hNear : Blocks.d1 x x' ≤ L ^ j
  · exact (norm_sub_le_holderNorm (f := fun (_ : Unit) x => f x)
      (U := U) (β := β) hL () hne hNear hγ).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg (by norm_num) hF₀))
          (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) hA.le) _))
  have ht : 1 ≤ t := (one_le_div hA).2 (by dsimp only [A]; exact_mod_cast (le_of_lt (lt_of_not_ge hNear)))
  have htβ : 1 ≤ t ^ β := Real.one_le_rpow ht hβ
  have hAd := SupportCont.opNorm_Ad_unitary (hol_unitary U hU γ) (f x')
  calc
    _ ≤ ‖Ad (U.hol γ) (f x')‖ + ‖f x‖ := norm_sub_le _ _
    _ ≤ 2 * F := by rw [hAd]; linarith only [hF x, hF x']
    _ ≤ _ := (le_add_of_nonneg_left holderNorm_nonneg).trans (le_mul_of_one_le_left hn htβ)

end Transports
end CoreLean
