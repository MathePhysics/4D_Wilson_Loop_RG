module

public import CoreLean.SS4c
public import CoreLean.WilsonLoop.Core.SecondCovariantDifferences

/-!
# The second covariant differences at a base

The sources in the proof of Core, `lem:collar-response` are formed with the configuration `V = e^{ia₀𝐒}U` of a base,
while the affine field is bounded with the gauge field `U`. This file bounds the change of the first and the second
covariant differences from `U` to `V`, by the numbers of `𝐒` and its differences.

## Main statements

* `CoreLean.WilsonLoop.norm_Dfw_base_sub_le`: the first differences.
* `CoreLean.WilsonLoop.norm_Dfw_Dfw_base_le`: the second differences.

## References

* Core, `lem:collar-response`, `eq:base`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SpaceStability

variable {N n : ℕ} [NeZero N] [NeZero n] {G : GaugeGroup N} {U V : Config N n} {S : Form1 N n} {a₀ : ℝ}

/-- A covariant difference at `V = e^{ia₀𝐒}U`. -/
theorem Dfw_base_eq (ha : 0 < a₀) {ν : Fin 4} {z : Site n}
    (hV : V ν z = expU ((Complex.I * (a₀ : ℂ)) • S ν z) * U ν z) (f : Form0 N n) :
    Dfw (a₀ : ℂ) V ν f z = Dfw (a₀ : ℂ) U ν f z + efun a₀ (S ν z) (Ad (U ν z) (f (z + unit n ν))) := by
  unfold Dfw
  rw [hV]
  exact RetainedSmallField.Dfw_moved a₀ ha (S ν z) (U ν z) (f (z + unit n ν)) (f z)

/-- **The change of a first difference** from `U` to `V`. -/
theorem norm_Dfw_base_sub_le (hU : LatticeKappa.IsGField G U) (ha : 0 < a₀) {ν : Fin 4} {z : Site n} {s₀ : ℝ}
    (hs : a₀ * s₀ ≤ 1 / 32) (hS : ‖S ν z‖ ≤ s₀)
    (hV : V ν z = expU ((Complex.I * (a₀ : ℂ)) • S ν z) * U ν z) (f : Form0 N n) :
    ‖Dfw (a₀ : ℂ) V ν f z - Dfw (a₀ : ℂ) U ν f z‖ ≤ 8 * s₀ * ‖f (z + unit n ν)‖ := by
  rw [Dfw_base_eq ha hV f, add_sub_cancel_left]
  have h := efun_bound ha ((mul_le_mul_of_nonneg_left hS ha.le).trans hs) (Ad (U ν z) (f (z + unit n ν)))
  rw [G.opNorm_Ad (hU ν z)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS (by norm_num)) (norm_nonneg _))

/-- **The second differences at `V = e^{ia₀𝐒}U`**, on the two bonds in the direction `ν` and `κ` at `z` and the
bond in the direction `κ` at `z + e_ν`: if `‖𝐒‖ ≤ s₀` and `‖D_{U,ν}𝐒_κ‖ ≤ s₁`, if `m₀` bounds the values of `f`, and
`m₁`, `m₂` its first and second differences with `U`. -/
theorem norm_Dfw_Dfw_base_le (hU : LatticeKappa.IsGField G U) (ha : 0 < a₀) {ν κ : Fin 4} {z : Site n}
    {s₀ s₁ m₀ m₁ m₂ : ℝ} (hs : a₀ * s₀ ≤ 1 / 32) (hS : ‖S ν z‖ ≤ s₀) (hS₁ : ‖S κ z‖ ≤ s₀)
    (hS₂ : ‖S κ (z + unit n ν)‖ ≤ s₀) (hdS : ‖Dfw (a₀ : ℂ) U ν (S κ) z‖ ≤ s₁)
    (hV : V ν z = expU ((Complex.I * (a₀ : ℂ)) • S ν z) * U ν z)
    (hV₁ : V κ z = expU ((Complex.I * (a₀ : ℂ)) • S κ z) * U κ z)
    (hV₂ : V κ (z + unit n ν) = expU ((Complex.I * (a₀ : ℂ)) • S κ (z + unit n ν)) * U κ (z + unit n ν))
    {f : Form0 N n} (hf : ∀ w, ‖f w‖ ≤ m₀) (hdf : ∀ i w, ‖Dfw (a₀ : ℂ) U i f w‖ ≤ m₁)
    (hddf : ‖Dfw (a₀ : ℂ) U ν (Dfw (a₀ : ℂ) U κ f) z‖ ≤ m₂) :
    ‖Dfw (a₀ : ℂ) V ν (Dfw (a₀ : ℂ) V κ f) z‖ ≤ m₂ + 80 * (s₀ * m₁ + (s₁ + s₀ ^ 2) * m₀) := by
  have hs₀ : 0 ≤ s₀ := (norm_nonneg _).trans hS
  have hs₁ : 0 ≤ s₁ := (norm_nonneg _).trans hdS
  have hm₀ : 0 ≤ m₀ := (norm_nonneg _).trans (hf z)
  have hm₁ : 0 ≤ m₁ := (norm_nonneg _).trans (hdf 0 z)
  have ha' : ‖((a₀ : ℂ))⁻¹‖ = a₀⁻¹ := by rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
  have hAd : ∀ (i : Fin 4) (w : Site n) (Z : Matrix (Fin N) (Fin N) ℂ), ‖Ad (U i w) Z‖ ≤ ‖Z‖ := fun i w Z ↦
    (G.opNorm_Ad (hU i w) Z).le
  -- the transported values `Y(w) = Ad f(w + e_κ)`
  obtain ⟨Y, hY⟩ : ∃ Y : Form0 N n, ∀ w, Y w = Ad (U κ w) (f (w + unit n κ)) := ⟨fun w ↦ _, fun _ ↦ rfl⟩
  have hYn : ∀ w, ‖Y w‖ ≤ m₀ := fun w ↦ by rw [hY]; exact (hAd κ w _).trans (hf _)
  have hYeq : ∀ w, Y w = f w + (a₀ : ℂ) • Dfw (a₀ : ℂ) U κ f w := fun w ↦ by
    unfold Dfw
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne'), one_smul, hY]
    abel
  have hYd : ‖Dfw (a₀ : ℂ) U ν Y z‖ ≤ 3 * m₁ := by
    have h₁ : Dfw (a₀ : ℂ) U ν Y z = Dfw (a₀ : ℂ) U ν f z +
        (Ad (U ν z) (Dfw (a₀ : ℂ) U κ f (z + unit n ν)) - Dfw (a₀ : ℂ) U κ f z) := by
      have h₂ : ∀ g : Form0 N n, Dfw (a₀ : ℂ) U ν g z = (a₀ : ℂ)⁻¹ • (Ad (U ν z) (g (z + unit n ν)) - g z) :=
        fun _ ↦ rfl
      rw [h₂ Y, h₂ f, hYeq, hYeq, Ad_add, Ad_smul]
      have h₃ : Ad (U ν z) (f (z + unit n ν)) +
            (a₀ : ℂ) • Ad (U ν z) (Dfw (a₀ : ℂ) U κ f (z + unit n ν)) -
            (f z + (a₀ : ℂ) • Dfw (a₀ : ℂ) U κ f z) =
          (Ad (U ν z) (f (z + unit n ν)) - f z) +
            (a₀ : ℂ) • (Ad (U ν z) (Dfw (a₀ : ℂ) U κ f (z + unit n ν)) - Dfw (a₀ : ℂ) U κ f z) := by
        rw [smul_sub]; abel
      rw [h₃, smul_add, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne'), one_smul]
    rw [h₁]
    refine (norm_add_le _ _).trans ?_
    have h₄ := (norm_sub_le (Ad (U ν z) (Dfw (a₀ : ℂ) U κ f (z + unit n ν))) (Dfw (a₀ : ℂ) U κ f z)).trans
      (add_le_add ((hAd ν z _).trans (hdf κ _)) (hdf κ z))
    linarith only [hdf ν z, h₄]
  -- the first difference with `V` in the direction `κ`
  obtain ⟨h, hh⟩ : ∃ h : Form0 N n, ∀ w, h w = efun a₀ (S κ w) (Y w) := ⟨fun w ↦ _, fun _ ↦ rfl⟩
  have hVf : ∀ w, V κ w = expU ((Complex.I * (a₀ : ℂ)) • S κ w) * U κ w →
      Dfw (a₀ : ℂ) V κ f w = Dfw (a₀ : ℂ) U κ f w + h w := fun w hw ↦ by
    rw [Dfw_base_eq ha hw f, hh, hY]
  have hh₂ : ‖h (z + unit n ν)‖ ≤ 8 * s₀ * m₀ := by
    rw [hh]
    exact (efun_bound ha ((mul_le_mul_of_nonneg_left hS₂ ha.le).trans hs) _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hS₂ (by norm_num)) (hYn _) (norm_nonneg _) (by positivity))
  -- the difference of the increment
  have hdh : ‖Dfw (a₀ : ℂ) U ν h z‖ ≤ 8 * s₁ * m₀ + 24 * s₀ * m₁ := by
    have h₁ : Ad (U ν z) (h (z + unit n ν)) =
        efun a₀ (Ad (U ν z) (S κ (z + unit n ν))) (Ad (U ν z) (Y (z + unit n ν))) := by
      rw [hh]; exact RetainedSmallField.efun_Ad (U ν z) a₀ _ _
    have hS₂' : ‖Ad (U ν z) (S κ (z + unit n ν))‖ ≤ s₀ := (hAd ν z _).trans hS₂
    have h₂ := efun_lipschitz ha ((mul_le_mul_of_nonneg_left hS₁ ha.le).trans hs)
      ((mul_le_mul_of_nonneg_left hS₂' ha.le).trans hs) (Y z) (Ad (U ν z) (Y (z + unit n ν)))
    have hback : ∀ g : Form0 N n, ‖Ad (U ν z) (g (z + unit n ν)) - g z‖ = a₀ * ‖Dfw (a₀ : ℂ) U ν g z‖ :=
      fun g ↦ by
        unfold Dfw
        rw [norm_smul, ha', ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
    rw [hback (S κ), hback Y] at h₂
    have h₃ : ‖Dfw (a₀ : ℂ) U ν h z‖ = a₀⁻¹ * ‖Ad (U ν z) (h (z + unit n ν)) - h z‖ := by
      rw [hback h, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
    rw [h₃, h₁, hh z, inv_mul_le_iff₀ ha]
    refine h₂.trans ?_
    have h₄ : 8 * ‖Ad (U ν z) (S κ (z + unit n ν))‖ * (a₀ * ‖Dfw (a₀ : ℂ) U ν Y z‖) ≤
        8 * s₀ * (a₀ * (3 * m₁)) := by gcongr
    have h₅ : 8 * (a₀ * ‖Dfw (a₀ : ℂ) U ν (S κ) z‖) * ‖Y z‖ ≤ 8 * (a₀ * s₁) * m₀ := by
      gcongr
      exact hYn z
    linarith only [h₄, h₅]
  -- the sum
  have hsplit : Dfw (a₀ : ℂ) V ν (Dfw (a₀ : ℂ) V κ f) z =
      Dfw (a₀ : ℂ) U ν (Dfw (a₀ : ℂ) U κ f) z + Dfw (a₀ : ℂ) U ν h z +
        efun a₀ (S ν z) (Ad (U ν z) (Dfw (a₀ : ℂ) V κ f (z + unit n ν))) := by
    rw [Dfw_base_eq ha hV]
    congr 1
    have h₂ : ∀ g : Form0 N n, Dfw (a₀ : ℂ) U ν g z = (a₀ : ℂ)⁻¹ • (Ad (U ν z) (g (z + unit n ν)) - g z) :=
      fun _ ↦ rfl
    rw [h₂, h₂, h₂, hVf z hV₁, hVf _ hV₂, Ad_add, ← smul_add]
    congr 1
    abel
  have hVn : ‖Dfw (a₀ : ℂ) V κ f (z + unit n ν)‖ ≤ m₁ + 8 * s₀ * m₀ := by
    rw [hVf _ hV₂]
    exact (norm_add_le _ _).trans (add_le_add (hdf κ _) hh₂)
  have hlast : ‖efun a₀ (S ν z) (Ad (U ν z) (Dfw (a₀ : ℂ) V κ f (z + unit n ν)))‖ ≤
      8 * s₀ * (m₁ + 8 * s₀ * m₀) :=
    (efun_bound ha ((mul_le_mul_of_nonneg_left hS ha.le).trans hs) _).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left hS (by norm_num)) ((hAd ν z _).trans hVn) (norm_nonneg _)
        (by positivity))
  rw [hsplit]
  refine norm_add₃_le.trans ((add_le_add (add_le_add hddf hdh) hlast).trans ?_)
  have h₁ : 0 ≤ s₀ * m₁ := mul_nonneg hs₀ hm₁
  have h₂ : 0 ≤ s₁ * m₀ := mul_nonneg hs₁ hm₀
  have h₃ : 0 ≤ s₀ ^ 2 * m₀ := mul_nonneg (sq_nonneg _) hm₀
  linarith only [h₁, h₂, h₃]

end CoreLean.WilsonLoop
