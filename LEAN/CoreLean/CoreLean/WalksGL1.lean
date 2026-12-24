/-
`thm:walks`(iv) of BALABAN_CORE.tex for the walk terms with differences on both sides, in the abstract form of `WalksG`:
the last factor applied to the argument is bounded at the single points `z` of its cube, by
`Ae^{εd(y, z)}e^{-δd(y', z)}Φ` with the first point `y` of the walk and the point `y'` of the argument (the factor
`e^{εd(y, z)}` is the ratio of the scales at `y` and `z`).

* `FBound_weight`: the block bounds of the factors persist, at the rate `δ - ε`, for the norm weighted by
  `e^{-εd(y₀, ·)}` (triangle inequality);
* `IsLow_mono`, `IsLow_nonpos`, `IsLow_append`: the lower bounds of the walk distance;
* `walk_bound_last1`: `walk_bound` for the weighted norm, the last points summed with `eq:summation`.
-/
module

public import CoreLean.WalksG

@[expose] public section

open Finset

noncomputable section

namespace CoreLean
namespace WalksG

section BoundsLast1

variable {β : Type*} [Fintype β] [DecidableEq β] {D V : Type*} {nrm : V → β → ℝ} {pts : D → Finset β}
  {d : β → β → ℝ} {δ : ℝ}

/-- **The block bounds for the weighted norm** `e^{-εd(y₀, ·)}[·]`, at the rate `δ - ε`. -/
lemma FBound_weight (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {ε : ℝ} (hε : 0 ≤ ε) (y₀ : β)
    (hn : ∀ v y, 0 ≤ nrm v y) {T : V → V} {X : Finset β} {b : β → ℝ} (hb : ∀ y, 0 ≤ b y)
    (h : FBound nrm d δ T X b) :
    FBound (fun v z => Real.exp (-(ε * d y₀ z)) * nrm v z) d (δ - ε) T X b := by
  intro μ y
  refine ⟨fun hy => by simp only [(h μ y).1 hy, mul_zero], fun hy => ?_⟩
  have h1 := (h μ y).2 hy
  calc Real.exp (-(ε * d y₀ y)) * nrm (T μ) y
      ≤ Real.exp (-(ε * d y₀ y)) * (b y * ∑ z ∈ X, Real.exp (-(δ * d y z)) * nrm μ z) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = b y * ∑ z ∈ X, (Real.exp (-(ε * d y₀ y)) * Real.exp (-(δ * d y z))) * nrm μ z := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring
    _ ≤ b y * ∑ z ∈ X, Real.exp (-((δ - ε) * d y z)) * (Real.exp (-(ε * d y₀ z)) * nrm μ z) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) (hb y)
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (hn _ _)
        rw [← Real.exp_add, ← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_left (hd_tri y₀ y z) hε
        nlinarith

variable (pts d)

/-- The lower bounds are monotone. -/
lemma IsLow_mono : ∀ (l : List D) (x y' : β) {D₀ D₁ : ℝ}, D₁ ≤ D₀ → IsLow pts d l x y' D₀ → IsLow pts d l x y' D₁
  | [], x, y', D₀, D₁, h, hl => le_trans h hl
  | q :: l, x, y', D₀, D₁, h, hl => fun z hz => IsLow_mono l z y' (by linarith) (hl z hz)

/-- A nonpositive number is a lower bound. -/
lemma IsLow_nonpos (hd : ∀ y y', 0 ≤ d y y') : ∀ (l : List D) (x y' : β) {D₀ : ℝ}, D₀ ≤ 0 → IsLow pts d l x y' D₀
  | [], x, y', D₀, h => le_trans h (hd x y')
  | q :: l, x, y', D₀, h => fun z _ => IsLow_nonpos hd l z y' (by linarith [hd x z])

/-- **A lower bound for the walk with an appended cube** gives lower bounds for the walk up to its points. -/
lemma IsLow_append : ∀ (l : List D) (q : D) (x y' : β) (D₀ : ℝ), IsLow pts d (l ++ [q]) x y' D₀ →
    ∀ z ∈ pts q, IsLow pts d l x z (D₀ - d z y')
  | [], q, x, y', D₀, h, z, hz => by
      have := h z hz
      show D₀ - d z y' ≤ d x z
      change D₀ - d x z ≤ d z y' at this
      linarith
  | q₁ :: l, q, x, y', D₀, h, z, hz => fun w hw => by
      have := IsLow_append l q w y' (D₀ - d x w) (h w hw) z hz
      exact IsLow_mono pts d l w z (le_of_eq (by ring)) this

variable {pts d}

/-- **`walk_bound` with the last factor bounded at single points**: for `μ` vanishing outside the points of the
cube `q_n`, with `[μ]_z ≤ Ae^{εd(y, z)}e^{-δd(y', z)}Φ` there, and a lower bound `D_ω` of the walk distance of
`(q₀, l, q_n)` from `y` to `y'`, `[F_{q₀}E_{q₁}⋯E_{q_{n-1}}μ]_y ≤ b_F(y)(bc)^{|l|}cAΦe^{-((δ - ε)/2)D_ω}`. -/
theorem walk_bound_last1 (hn : ∀ v y, 0 ≤ nrm v y) (hd : ∀ y y', 0 ≤ d y y') (hd0 : ∀ y, d y y = 0)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (hd_symm : ∀ x y, d x y = d y x) {ε : ℝ} (hε : 0 ≤ ε)
    (hδε : 0 < δ - ε) (F E : D → V → V) {bF : β → ℝ} (hbF : ∀ y, 0 ≤ bF y) {b c : ℝ} (hb : 0 ≤ b)
    (hF : ∀ q, FBound nrm d δ (F q) (pts q) bF) (hE : ∀ q, FBound nrm d δ (E q) (pts q) fun _ => b)
    (hsum : ∀ x, ∑ z, Real.exp (-((δ - ε) / 2 * d x z)) ≤ c) (q₀ : D) (l : List D) (qn : D) (μ : V) (y y' : β)
    {A Φ : ℝ} (hA : 0 ≤ A) (hΦ : 0 ≤ Φ) (hμ0 : ∀ z, z ∉ pts qn → nrm μ z = 0)
    (hμ : ∀ z ∈ pts qn, nrm μ z ≤ A * Real.exp (ε * d y z) * Real.exp (-(δ * d y' z)) * Φ)
    (Dω : ℝ) (hD : IsLow pts d (l ++ [qn]) y y' Dω) :
    nrm (F q₀ (applyE E l μ)) y ≤ bF y * (b * c) ^ l.length * (c * A * Φ) * Real.exp (-((δ - ε) / 2 * Dω)) := by
  classical
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum y)
  set nrm' : V → β → ℝ := fun v z => Real.exp (-(ε * d y z)) * nrm v z with hnrm'
  have hn' : ∀ v z, 0 ≤ nrm' v z := fun v z => mul_nonneg (Real.exp_pos _).le (hn v z)
  have hF' : ∀ q, FBound nrm' d (δ - ε) (F q) (pts q) bF := fun q => FBound_weight hd_tri hε y hn hbF (hF q)
  have hE' : ∀ q, FBound nrm' d (δ - ε) (E q) (pts q) fun _ => b := fun q =>
    FBound_weight hd_tri hε y hn (fun _ => hb) (hE q)
  set Dω' : β → ℝ := fun z => if z ∈ pts qn then Dω - d z y' else 0 with hDω'
  have hD' : ∀ z ∈ pts (lastCube q₀ l), IsLow pts d l y z (Dω' z) := fun z _ => by
    by_cases hz : z ∈ pts qn
    · simp only [hDω', if_pos hz]; exact IsLow_append pts d l qn y y' Dω hD z hz
    · simp only [hDω', if_neg hz]; exact IsLow_nonpos pts d hd l y z le_rfl
  have hw := walk_bound (nrm := nrm') (pts := pts) (d := d) hn' hd hδε F E hbF hb hF' hE' hsum q₀ l μ y Dω' hD'
  have hl : nrm' (F q₀ (applyE E l μ)) y = nrm (F q₀ (applyE E l μ)) y := by
    simp only [hnrm', hd0, mul_zero, neg_zero, Real.exp_zero, one_mul]
  rw [hl] at hw
  refine hw.trans ?_
  -- the last points
  have hterm : ∀ z ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * Dω' z)) * nrm' μ z ≤
      A * Φ * Real.exp (-((δ - ε) / 2 * Dω)) * Real.exp (-((δ - ε) / 2 * d y' z)) := fun z _ => by
    by_cases hz : z ∈ pts qn
    · simp only [hDω', if_pos hz, hnrm']
      have h1 := hμ z hz
      have hdz := hd_symm z y'
      have hdyz := hd y z
      have hdz0 := hd y' z
      calc Real.exp (-((δ - ε) / 2 * (Dω - d z y'))) * (Real.exp (-(ε * d y z)) * nrm μ z)
          ≤ Real.exp (-((δ - ε) / 2 * (Dω - d z y'))) * (Real.exp (-(ε * d y z)) *
            (A * Real.exp (ε * d y z) * Real.exp (-(δ * d y' z)) * Φ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = A * Φ * (Real.exp (-((δ - ε) / 2 * Dω)) * Real.exp ((δ - ε) / 2 * d y' z - δ * d y' z)) := by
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
            calc _ = A * Φ * (Real.exp (-((δ - ε) / 2 * Dω)) * Real.exp ((δ - ε) / 2 * d y' z) *
                Real.exp (-(δ * d y' z))) * (Real.exp (-(ε * d y z)) * Real.exp (ε * d y z)) := by ring
              _ = _ := by rw [e1]; ring
        _ ≤ A * Φ * Real.exp (-((δ - ε) / 2 * Dω)) * Real.exp (-((δ - ε) / 2 * d y' z)) := by
            rw [mul_assoc (A * Φ)]
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
              (Real.exp_pos _).le) (mul_nonneg hA hΦ)
            nlinarith
    · simp only [hnrm', hμ0 z hz, mul_zero]
      positivity
  have hsum' : ∑ z ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * d y' z)) ≤ c :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => (Real.exp_pos _).le).trans (hsum y')
  have hbc : 0 ≤ bF y * (b * c) ^ l.length := mul_nonneg (hbF y) (pow_nonneg (mul_nonneg hb hc) _)
  calc bF y * (b * c) ^ l.length * ∑ z ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * Dω' z)) * nrm' μ z
      ≤ bF y * (b * c) ^ l.length * ∑ z ∈ pts (lastCube q₀ l),
          A * Φ * Real.exp (-((δ - ε) / 2 * Dω)) * Real.exp (-((δ - ε) / 2 * d y' z)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hbc
    _ = bF y * (b * c) ^ l.length * (A * Φ * Real.exp (-((δ - ε) / 2 * Dω)) *
          ∑ z ∈ pts (lastCube q₀ l), Real.exp (-((δ - ε) / 2 * d y' z))) := by simp only [Finset.mul_sum]
    _ ≤ bF y * (b * c) ^ l.length * (A * Φ * Real.exp (-((δ - ε) / 2 * Dω)) * c) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum' (by positivity)) hbc
    _ = _ := by ring

end BoundsLast1

end WalksG
end CoreLean

end
