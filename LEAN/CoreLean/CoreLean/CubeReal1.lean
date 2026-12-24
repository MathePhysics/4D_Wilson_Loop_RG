module

public import CoreLean.CubeTerms6

@[expose] public section

/-! # `lem:cube-terms`(ii): the configuration at a bond

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-terms`(ii): "For a bond `b` of `Z`, since `𝐔^Θ = e^{ia₀𝔥}`,
`Θ(b₋)e^{ia₀(t + τζ_□(b₋))𝓗(b)}𝐔(b)Θ(b₊)^{−1} = e^{ia₀(𝐀'_t + τδ𝐀)(b)}e^{ia₀𝔥(b)}`."

`cube_real_bond`: at a bond of `□^{∼4}` at which `𝐔^Θ = e^{ia₀𝔥}`, and where `a₀‖𝐀‖ + a₀‖𝔥‖ < log 2` for
`𝐀 = t𝐀' + τδ𝐀`, the transform by `Θ` of `e^{ia₀(t + τζ)𝓗}𝐔` is the moved configuration `e^{ia₀A(𝐀)}` of the data
`B^Z` (`A(𝐀) = a₀^{−1}Ψ(a₀𝐀, a₀𝔥)`, `e^{iΨ(X, Y)} = e^{iX}e^{iY}`): the conjugation of `e^{ia₀s𝓗}` by `Θ(b₋)` is
`e^{ia₀sAd_Θ𝓗}`, and `Ad_Θ((t + τζ)𝓗) = t𝐀' + τδ𝐀` at the bonds of `□^{∼4}`.
* `Ad_add_smul`, `cube_real_bond`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- `Ad_W(sX + rY) = sAd_WX + rAd_WY`. -/
lemma Ad_add_smul (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (s r : ℂ) (X Y : Mat) :
    Ad W (s • X + r • Y) = s • Ad W X + r • Ad W Y := by
  simp only [Ad, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul]

/-- **The configuration at a bond of `□^{∼4}`** (see the module documentation). -/
theorem cube_real_bond (S : SeqDom) (n : ℕ) (k : Fin 4 → Fin (stepQ S n))
    (Θ : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (ζ : Site (SequenceAverages.N0 S) → ℝ)
    (U : Config N (SequenceAverages.N0 S)) (h H : Form1 N (SequenceAverages.N0 S)) (t τ : ℝ) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (hx : x ∈ bondsOf (fineSet S (cube4 S n k)) μ)
    (hU : U.gauge Θ μ x = expU ((Complex.I * aC S) • h μ x))
    (hsm : ‖aC S • ((t : ℂ) • cubeAp S n k Θ H + (τ : ℂ) • cubeFieldA S Θ ζ H) μ x‖ + ‖aC S • h μ x‖ <
      Real.log 2) :
    (expMul (aC S) (fun ν y => ((t + τ * ζ y : ℝ) : ℂ) • H ν y) U).gauge Θ μ x =
      AverageHolo.moveC (fun _ _ => 1)
        (aC S • nearA h ((t : ℂ) • cubeAp S n k Θ H + (τ : ℂ) • cubeFieldA S Θ ζ H)) μ x := by
  classical
  set A := (t : ℂ) • cubeAp S n k Θ H + (τ : ℂ) • cubeFieldA S Θ ζ H with hAdef
  -- the field at the bond
  have hA : A μ x = Ad (Θ x) (((t + τ * ζ x : ℝ) : ℂ) • H μ x) := by
    have e1 : cubeAp S n k Θ H μ x = Ad (Θ x) (H μ x) := by
      unfold cubeAp; rw [if_pos hx]
    have e2 : cubeFieldA S Θ ζ H μ x = Ad (Θ x) (((ζ x : ℝ) : ℂ) • H μ x) := rfl
    show (t : ℂ) • cubeAp S n k Θ H μ x + (τ : ℂ) • cubeFieldA S Θ ζ H μ x = _
    rw [e1, e2]
    have e3 : (((t + τ * ζ x : ℝ) : ℂ) • H μ x) = (t : ℂ) • H μ x + (τ : ℂ) • (((ζ x : ℝ) : ℂ) • H μ x) := by
      rw [smul_smul, ← add_smul]; push_cast; ring_nf
    rw [e3, Ad_add_smul]
  -- the left side
  have hL : (expMul (aC S) (fun ν y => ((t + τ * ζ y : ℝ) : ℂ) • H ν y) U).gauge Θ μ x =
      expU ((Complex.I * aC S) • A μ x) * expU ((Complex.I * aC S) • h μ x) := by
    rw [← hU, hA]
    have e : Ad (Θ x) ((Complex.I * aC S) • (((t + τ * ζ x : ℝ) : ℂ) • H μ x)) =
        (Complex.I * aC S) • Ad (Θ x) (((t + τ * ζ x : ℝ) : ℂ) • H μ x) := by
      simp only [Ad, Matrix.mul_smul, Matrix.smul_mul]
    rw [← e, ← expU_conj]
    show Θ x * (expU ((Complex.I * aC S) • (((t + τ * ζ x : ℝ) : ℂ) • H μ x)) * U μ x) *
        (Θ (x + unit (SequenceAverages.N0 S) μ))⁻¹ =
      Θ x * expU ((Complex.I * aC S) • (((t + τ * ζ x : ℝ) : ℂ) • H μ x)) * (Θ x)⁻¹ *
        (Θ x * U μ x * (Θ (x + unit (SequenceAverages.N0 S) μ))⁻¹)
    group
  -- the right side
  rw [hL]
  ext1
  show NormedSpace.exp ((Complex.I * aC S) • A μ x) * NormedSpace.exp ((Complex.I * aC S) • h μ x) =
    ((expU (Complex.I • (aC S • nearA h A μ x)) * (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ) :
      (Matrix (Fin N) (Fin N) ℂ)ˣ) : Mat)
  have hne : aC S ≠ 0 := aC_ne S
  rw [mul_one, expU_val, nearA_eq_psi, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one,
    exp_I_psi hsm, smul_smul, smul_smul]

end RetainedSmallField
end CoreLean

end
