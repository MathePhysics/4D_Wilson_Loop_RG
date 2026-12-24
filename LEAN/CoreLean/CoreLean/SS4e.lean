module

public import CoreLean.SS4d
public import CoreLean.CurrentRemainder
public import CoreLean.CubicGradient
public import CoreLean.Hessian

@[expose] public section

/-! # `prop:space-stability`, SS4e: the tools for the form `p'`

Proof of `prop:space-stability`(i), "The second entry": "forms of the second entry of the moved pair are `K + K'`,
`ψ + ψ'`, and [...] `p' ≔ p + (D^*_𝐔 − D^*_U)K' + (D_𝐔 − D_U)ψ' + 𝐅(𝐔, 𝐀)` [...] In `p'`, the second term is a sum of
three terms of the kind `eq:difference-of-differences` and is at most `24‖𝔷‖_∞‖K'‖_∞`, the third is at most
`8‖𝔷‖_∞‖ψ'‖_∞`." The remainder `𝐅(𝐔, 𝐀)` of `eq:current-expansion` (`Fcur`) and the moved second entry
`eq:moved-pair` (`movedSecond`); `Ad_{𝐔(b)}^{−1}` changes the norm by at most `2` (`Ad_moved_inv_le`);
`‖(D^*_{𝐔,ν} − D^*_{U,ν})f‖ ≤ 8‖𝔷‖‖f‖` (`dbw_moved_le`); the suprema and the Hölder numbers are subadditive
(`supOn_add_le`, `holderNormOn_add_le`); `D_U` is additive (`D0_add`).
* `Fcur`, `movedSecond`, `Ad_moved_inv_le`, `dbw_moved_le`, `supOn_add_le`, `holderNormOn_add_le`, `D0_add`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators RetainedGauge RetainedVariational PairConcrete LatticePaths
  SpaceStability

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

variable (S : SeqDom)

/-- The remainder `𝐅(𝐔, 𝐀)` of `eq:current-expansion`. -/
def Fcur (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) :
    Form1 N (SequenceAverages.N0 S) :=
  fun μ x => current (aC S) hG (expMul (aC S) A U) μ x - current (aC S) hG U μ x - Ds2 (aC S) U (D1 (aC S) U A) μ x

/-- The second entry `eq:moved-pair` of the moved pair: `𝐉' = 𝐉 + D^*_𝐔(D_𝐔𝐀) + D_𝐔ψ' + 𝐅(𝐔, 𝐀)`. -/
def movedSecond (hG : G.LieInput) (U : Config N (SequenceAverages.N0 S)) (J A : Form1 N (SequenceAverages.N0 S))
    (ψ' : Form0 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  fun μ x => J μ x + Ds2 (aC S) U (D1 (aC S) U A) μ x + D0 (aC S) U ψ' μ x + Fcur S hG U A μ x

omit [NeZero N] in
theorem D0_add (U : Config N (SequenceAverages.N0 S)) (ψ ψ' : Form0 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) : D0 (aC S) U (ψ + ψ') μ x = D0 (aC S) U ψ μ x + D0 (aC S) U ψ' μ x := by
  simp only [D0, Dfw, Pi.add_apply, Ad_add]
  rw [← smul_add]
  congr 1
  abel

/-- `Ad_{(e^{ia₀𝔷}u)^{-1}}` changes the operator norm by a factor of at most `2`. -/
theorem Ad_moved_inv_le {a₀ : ℝ} (ha : 0 < a₀) {z : Mat} (hz : a₀ * ‖z‖ ≤ 1 / 32) {u : GLN} (hu : u ∈ G.carrier)
    (W : Mat) : ‖Ad ((expU ((Complex.I * (a₀ : ℂ)) • z) * u)⁻¹) W‖ ≤ 2 * ‖W‖ := by
  rw [mul_inv_rev, Ad_mul, GaugeGroup.opNorm_Ad (G.carrier.inv_mem hu), expU_inv, ← smul_neg]
  have hz' : a₀ * ‖-z‖ ≤ 1 / 32 := by rwa [norm_neg]
  have h := Ad_moved_le ha hz' (G.carrier.one_mem) W
  rwa [mul_one] at h

/-- **`eq:difference-of-differences` for `D^*`**: `‖(D^*_{𝐔,ν}f)(x) − (D^*_{U,ν}f)(x)‖ ≤ 8‖𝔷‖‖f(x − a₀e_ν)‖` with
`𝐔(x − a₀e_ν, x) = e^{ia₀𝔷}U(x − a₀e_ν, x)`. -/
theorem dbw_moved_le {a₀ : ℝ} (ha : 0 < a₀) {z : Mat} (hz : a₀ * ‖z‖ ≤ 1 / 32) {u : GLN} (hu : u ∈ G.carrier)
    (f₂ f₁ : Mat) :
    ‖(a₀ : ℂ)⁻¹ • (Ad ((expU ((Complex.I * (a₀ : ℂ)) • z) * u)⁻¹) f₂ - f₁) - (a₀ : ℂ)⁻¹ • (Ad u⁻¹ f₂ - f₁)‖ ≤
      8 * ‖z‖ * ‖f₂‖ := by
  rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have e : Ad ((expU ((Complex.I * (a₀ : ℂ)) • z) * u)⁻¹) f₂ - Ad u⁻¹ f₂ =
      Ad u⁻¹ (Ad (expU (Complex.I • (a₀ • -z))) f₂ - f₂) := by
    rw [mul_inv_rev, Ad_mul, Ad_sub, expU_inv, smul_I_aC, smul_neg, smul_neg]
  rw [e, GaugeGroup.opNorm_Ad (G.carrier.inv_mem hu)]
  have hz' : a₀ * ‖-z‖ ≤ 1 / 32 := by rwa [norm_neg]
  have h := SpaceStability.difference_of_differences ha hz' f₂
  rwa [norm_neg] at h

omit [NeZero N] in
theorem supOn_add_le {α : Type*} [Finite α] {P : α → Prop} (f g : α → Mat) :
    supOn P (fun a => ‖f a + g a‖) ≤ supOn P (fun a => ‖f a‖) + supOn P (fun a => ‖g a‖) :=
  (supOn_le_iff (add_nonneg (supOn_nonneg fun _ => norm_nonneg _) (supOn_nonneg fun _ => norm_nonneg _))).2
    fun a ha => (norm_add_le _ _).trans (add_le_add (le_supOn (f := fun a => ‖f a‖) ha) (le_supOn (f := fun a => ‖g a‖) ha))

/-- **The Hölder numbers are subadditive.** -/
theorem holderNormOn_add_le {n : ℕ} [NeZero n] {ι : Type*} [Finite ι] {L j : ℕ} {U : Config N n} {β : ℝ}
    {f g : ι → Site n → Mat} {P : ι → Site n → Site n → Prop} :
    holderNormOn L j U β (fun i y => f i y + g i y) P ≤ holderNormOn L j U β f P + holderNormOn L j U β g P := by
  refine (holderNormOn_le_iff (add_nonneg holderNormOn_nonneg holderNormOn_nonneg)).2
    fun i x x' γ hP hne hd hγ => ?_
  have hf := Transports.holderTerms_finite.subset (holderTermsOn_subset L j U β f P)
  have hg := Transports.holderTerms_finite.subset (holderTermsOn_subset L j U β g P)
  have t1 := le_csSup hf.bddAbove ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
  have t2 := le_csSup hg.bddAbove ⟨i, x, x', γ, hP, hne, hd, hγ, rfl⟩
  have hF0 : 0 ≤ ((Blocks.d1 x x' : ℝ) / (L : ℝ) ^ j) ^ (-β) := Real.rpow_nonneg (by positivity) _
  have e : Ad (U.hol γ) (f i x' + g i x') - (f i x + g i x) =
      (Ad (U.hol γ) (f i x') - f i x) + (Ad (U.hol γ) (g i x') - g i x) := by rw [Ad_add]; abel
  rw [e]
  have m := mul_le_mul_of_nonneg_left (norm_add_le (Ad (U.hol γ) (f i x') - f i x)
    (Ad (U.hol γ) (g i x') - g i x)) hF0
  rw [mul_add] at m
  exact m.trans (add_le_add t1 t2)

end RetainedSmallField
end CoreLean

end
