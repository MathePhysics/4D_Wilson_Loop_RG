/-
`thm:walks`(iv) of BALABAN_CORE.tex for the walk terms with differences on both sides, a functional of the first factor
(the Hölder norm of `ζ𝒟F_{□₀}w`), in the abstract form of `WalksG`: `walk_bound_phi` for the weighted norm
`e^{-εd(y, ·)}[·]`, with the last factor bounded at the single points of its cube as in `walk_bound_last1`.

* `walk_bound_phi_last1`.
-/
module

public import CoreLean.WalksGL1
public import CoreLean.WalksGH

@[expose] public section

open Finset

noncomputable section

namespace CoreLean
namespace WalksG

section BoundsPhiLast1

variable {β : Type*} [Fintype β] [DecidableEq β] {D V : Type*} {nrm : V → β → ℝ} {pts : D → Finset β}
  {d : β → β → ℝ} {δ : ℝ}

/-- **`walk_bound_phi` with the last factor bounded at single points.** -/
theorem walk_bound_phi_last1 (hn : ∀ v y, 0 ≤ nrm v y) (hd : ∀ y y', 0 ≤ d y y') (hd0 : ∀ y, d y y = 0)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (hd_symm : ∀ x y, d x y = d y x) {ε : ℝ} (hε : 0 ≤ ε)
    (hδε : 0 < δ - ε) (Φ : V → ℝ) (F E : D → V → V) {bF b c : ℝ} (hbF : 0 ≤ bF) (hb : 0 ≤ b) (q₀ : D) (y : β)
    (hF : ∀ w, Φ (F q₀ w) ≤ bF * ∑ z ∈ pts q₀, Real.exp (-(δ * d y z)) * nrm w z)
    (hE : ∀ q, FBound nrm d δ (E q) (pts q) fun _ => b)
    (hsum : ∀ x, ∑ z, Real.exp (-((δ - ε) / 2 * d x z)) ≤ c) (l : List D) (qn : D) (μ : V) (y' : β)
    {A Φ0 : ℝ} (hA : 0 ≤ A) (hΦ : 0 ≤ Φ0) (hμ0 : ∀ z, z ∉ pts qn → nrm μ z = 0)
    (hμ : ∀ z ∈ pts qn, nrm μ z ≤ A * Real.exp (ε * d y z) * Real.exp (-(δ * d y' z)) * Φ0)
    (Dω : ℝ) (hD : IsLow pts d (l ++ [qn]) y y' Dω) :
    Φ (F q₀ (applyE E l μ)) ≤ bF * (b * c) ^ l.length * (c * A * Φ0) * Real.exp (-((δ - ε) / 2 * Dω)) := by
  classical
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum y)
  set nrm' : V → β → ℝ := fun v z => Real.exp (-(ε * d y z)) * nrm v z with hnrm'
  have hn' : ∀ v z, 0 ≤ nrm' v z := fun v z => mul_nonneg (Real.exp_pos _).le (hn v z)
  have hE' : ∀ q, FBound nrm' d (δ - ε) (E q) (pts q) fun _ => b := fun q =>
    FBound_weight hd_tri hε y hn (fun _ => hb) (hE q)
  have hF' : ∀ w, Φ (F q₀ w) ≤ bF * ∑ z ∈ pts q₀, Real.exp (-((δ - ε) * d y z)) * nrm' w z := fun w => by
    refine (hF w).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hbF)
    simp only [hnrm']
    rw [← mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (hn _ _)
    nlinarith
  set Dω' : β → ℝ := fun z => if z ∈ pts qn then Dω - d z y' else 0 with hDω'
  have hD' : ∀ z ∈ pts (lastCube q₀ l), IsLow pts d l y z (Dω' z) := fun z _ => by
    by_cases hz : z ∈ pts qn
    · simp only [hDω', if_pos hz]; exact IsLow_append pts d l qn y y' Dω hD z hz
    · simp only [hDω', if_neg hz]; exact IsLow_nonpos pts d hd l y z le_rfl
  have hw := walk_bound_phi (nrm := nrm') (pts := pts) (d := d) hn' hd hδε Φ F E hbF hb q₀ y hF' hE' hsum l μ
    Dω' hD'
  refine hw.trans ?_
  have hterm : ∀ z ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * Dω' z)) * nrm' μ z ≤
      A * Φ0 * Real.exp (-((δ - ε) / 2 * Dω)) * Real.exp (-((δ - ε) / 2 * d y' z)) := fun z _ => by
    by_cases hz : z ∈ pts qn
    · simp only [hDω', if_pos hz, hnrm']
      have h1 := hμ z hz
      have hdz := hd_symm z y'
      have hdz0 := hd y' z
      calc Real.exp (-((δ - ε) / 2 * (Dω - d z y'))) * (Real.exp (-(ε * d y z)) * nrm μ z)
          ≤ Real.exp (-((δ - ε) / 2 * (Dω - d z y'))) * (Real.exp (-(ε * d y z)) *
            (A * Real.exp (ε * d y z) * Real.exp (-(δ * d y' z)) * Φ0)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = A * Φ0 * (Real.exp (-((δ - ε) / 2 * Dω)) * Real.exp ((δ - ε) / 2 * d y' z - δ * d y' z)) := by
            rw [hdz]
            have e1 : Real.exp (-(ε * d y z)) * Real.exp (ε * d y z) = 1 := by
              rw [← Real.exp_add]; simp
            have e2 : Real.exp (-((δ - ε) / 2 * (Dω - d y' z))) =
                Real.exp (-((δ - ε) / 2 * Dω)) * Real.exp ((δ - ε) / 2 * d y' z) := by
              rw [← Real.exp_add]; ring_nf
            have e3 : Real.exp ((δ - ε) / 2 * d y' z - δ * d y' z) =
                Real.exp ((δ - ε) / 2 * d y' z) * Real.exp (-(δ * d y' z)) := by
              rw [← Real.exp_add]; ring_nf
            rw [e2, e3]
            calc _ = A * Φ0 * (Real.exp (-((δ - ε) / 2 * Dω)) * Real.exp ((δ - ε) / 2 * d y' z) *
                Real.exp (-(δ * d y' z))) * (Real.exp (-(ε * d y z)) * Real.exp (ε * d y z)) := by ring
              _ = _ := by rw [e1]; ring
        _ ≤ A * Φ0 * Real.exp (-((δ - ε) / 2 * Dω)) * Real.exp (-((δ - ε) / 2 * d y' z)) := by
            rw [mul_assoc (A * Φ0)]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
              (Real.exp_pos _).le) (mul_nonneg hA hΦ)
            nlinarith
    · simp only [hnrm', hμ0 z hz, mul_zero]
      positivity
  have hsum' : ∑ z ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * d y' z)) ≤ c :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le).trans (hsum y')
  have hbc : 0 ≤ bF * (b * c) ^ l.length := mul_nonneg hbF (pow_nonneg (mul_nonneg hb hc) _)
  calc bF * (b * c) ^ l.length * ∑ z ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * Dω' z)) * nrm' μ z
      ≤ bF * (b * c) ^ l.length * ∑ z ∈ pts (lastCube q₀ l),
          A * Φ0 * Real.exp (-((δ - ε) / 2 * Dω)) * Real.exp (-((δ - ε) / 2 * d y' z)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hbc
    _ = bF * (b * c) ^ l.length * (A * Φ0 * Real.exp (-((δ - ε) / 2 * Dω)) *
          ∑ z ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * d y' z))) := by simp only [Finset.mul_sum]
    _ ≤ bF * (b * c) ^ l.length * (A * Φ0 * Real.exp (-((δ - ε) / 2 * Dω)) * c) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum' (by positivity)) hbc
    _ = _ := by ring

end BoundsPhiLast1

end WalksG
end CoreLean

end
