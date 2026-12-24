module

public import CoreLean.WalkVectorDirichletHolderValue
public import CoreLean.WalkUnitsH

@[expose] public section

/-! The first cutoff derivative in the transported Hölder norm. -/

namespace CoreLean
namespace WalkLocal

open Lattices SFBounds SmallFieldBlocks VecUnits Transports
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom}
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)

/-- The two test functions needed for the physical signed gradient of a
cutoff product. The second test function includes the inverse fine spacing. -/
theorem vector_cutoff_signed_gradient_holder_leibniz
    (U : Config N (SequenceAverages.N0 S)) (e : Bool) (ν i : Fin 4) (v : Forms)
    (h ζ : Fine → ℝ) (j : ℕ) (β : ℝ) :
    let a := SequenceAverages.a0 S
    let h₁ (x : Fine) := ζ x * h (x + sh e ν)
    let h₂ (x : Fine) := ζ x * (h (x + sh e ν) - h x) / a
    holderNorm S.L j U β (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff e (a : ℂ) U ν (HL h v) i x) ≤
      holderNorm S.L j U β (fun (_ : Unit) x => (h₁ x : ℂ) • vectorSignedDiff e (a : ℂ) U ν v i x) +
      holderNorm S.L j U β (fun (_ : Unit) x => (h₂ x : ℂ) • v i x) := by
  dsimp only
  let a := SequenceAverages.a0 S
  let f (x : Fine) := ((ζ x * h (x + sh e ν) : ℝ) : ℂ) • vectorSignedDiff e (a : ℂ) U ν v i x
  let g (x : Fine) := ((ζ x * (h (x + sh e ν) - h x) / a : ℝ) : ℂ) • v i x
  have he : (fun (_ : Unit) x => (ζ x : ℂ) • vectorSignedDiff e (a : ℂ) U ν (HL h v) i x) =
      fun (_ : Unit) x => f x + g x := by
    funext _ x
    simp only [f, g, vectorSignedDiff_scale, Pi.smul_apply, D1L_apply]
    change (ζ x : ℂ) • ((a : ℂ)⁻¹ • Dd e U ν (hmul h (v i)) x) = _
    rw [Dd_hmul]
    push_cast
    rw [div_eq_mul_inv]
    module
  rw [he]
  exact holderNorm_add_le' f g


/-- Multiply a scalar test cutoff by a bounded function with a lattice
Lipschitz bound. This applies to the shifted cutoff and its bond slope. -/
theorem holder_test_mul_of_lipschitz_on_support (ζ w : Fine → ℝ) (j : ℕ)
    {β Z₀ Zβ M m : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hζ₀ : ∀ z, |ζ z| ≤ Z₀) (hW₀ : ∀ z, |w z| ≤ M)
    (hζβ : ∀ x x', Blocks.d1 x x' ≤ S.L ^ j →
      |ζ x' - ζ x| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β)
    (hWlip : ∀ x x', Blocks.d1 x x' ≤ S.L ^ j → (ζ x ≠ 0 ∨ ζ x' ≠ 0) →
      |w x' - w x| ≤ m * (Blocks.d1 x x' : ℝ)) :
    (∀ z, |ζ z * w z| ≤ Z₀ * M) ∧
    ∀ x x', Blocks.d1 x x' ≤ S.L ^ j →
      |ζ x' * w x' - ζ x * w x| ≤ (Zβ * M + Z₀ * m * (S.L : ℝ) ^ j) *
        ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β := by
  constructor
  · intro z
    rw [abs_mul]
    exact mul_le_mul (hζ₀ z) (hW₀ z) (abs_nonneg _) hZ₀
  intro x x' hd
  by_cases hNZ : ζ x ≠ 0 ∨ ζ x' ≠ 0
  swap
  · have hx : ζ x = 0 := by by_contra hn; exact hNZ (Or.inl hn)
    have hx' : ζ x' = 0 := by by_contra hn; exact hNZ (Or.inr hn)
    rw [hx, hx', zero_mul, zero_mul, sub_zero, abs_zero]
    positivity
  let a := (S.L : ℝ) ^ j
  let r := ((Blocks.d1 x x' : ℝ) / a) ^ β
  have ha : 0 < a := pow_pos (by exact_mod_cast S.Lpos) _
  have hdr : (Blocks.d1 x x' : ℝ) ≤ a := by dsimp only [a]; exact_mod_cast hd
  have hr : 0 ≤ r := by dsimp only [r]; positivity
  have hPow : (Blocks.d1 x x' : ℝ) ≤ a * r :=
    le_mul_rpow_div (by positivity) ha hdr hβ₀ hβ₁
  have he : ζ x' * w x' - ζ x * w x =
      (ζ x' - ζ x) * w x' + ζ x * (w x' - w x) := by ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul (hζβ x x' hd) (hW₀ x') (abs_nonneg _) (mul_nonneg hZβ hr)
  have h₂ := mul_le_mul (hζ₀ x) ((hWlip x x' hd hNZ).trans (mul_le_mul_of_nonneg_left hPow hm))
    (abs_nonneg _) hZ₀
  exact (add_le_add h₁ h₂).trans_eq (by change Zβ * r * M + Z₀ * (m * (a * r)) = _; ring)

/-- Multiply a scalar test cutoff by a uniformly Lipschitz function. -/
theorem holder_test_mul_of_lipschitz (ζ w : Fine → ℝ) (j : ℕ)
    {β Z₀ Zβ M m : ℝ} (hβ₀ : 0 < β) (hβ₁ : β ≤ 1)
    (hZ₀ : 0 ≤ Z₀) (hZβ : 0 ≤ Zβ) (hM : 0 ≤ M) (hm : 0 ≤ m)
    (hζ₀ : ∀ z, |ζ z| ≤ Z₀) (hW₀ : ∀ z, |w z| ≤ M)
    (hζβ : ∀ x x', Blocks.d1 x x' ≤ S.L ^ j →
      |ζ x' - ζ x| ≤ Zβ * ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β)
    (hWlip : ∀ x x', Blocks.d1 x x' ≤ S.L ^ j →
      |w x' - w x| ≤ m * (Blocks.d1 x x' : ℝ)) :
    (∀ z, |ζ z * w z| ≤ Z₀ * M) ∧
    ∀ x x', Blocks.d1 x x' ≤ S.L ^ j →
      |ζ x' * w x' - ζ x * w x| ≤ (Zβ * M + Z₀ * m * (S.L : ℝ) ^ j) *
        ((Blocks.d1 x x' : ℝ) / (S.L : ℝ) ^ j) ^ β := by
  exact holder_test_mul_of_lipschitz_on_support ζ w j hβ₀ hβ₁ hZ₀ hZβ hM hm hζ₀ hW₀ hζβ
    (fun x x' hd _ => hWlip x x' hd)


end WalkLocal
end CoreLean

