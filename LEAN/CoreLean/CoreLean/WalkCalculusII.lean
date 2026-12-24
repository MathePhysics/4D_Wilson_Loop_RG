module

public import CoreLean.WalkProduct

@[expose] public section

/-! # `lem:walk-calculus`(ii), (W1) in abstract form

BALABAN_CORE.tex, l. 9833–9849 (statement) and l. 9848–9853 (proof). The product
`1_{Y_0}K^{(1)}1_{Y_1}⋯K^{(n)}1_{Y_n}` is bounded by adding the factors on the left, one at a time, to the product of
the later ones (`prepend_boundW`): a factor with `(b, p, δ)` and a product with `(c, s, δ')`, `|s| ≤ S`, give
`(c₁L^Sbc, p + s, δ')`. The spacing of the product at its first point is moved to that of the new first point at the
cost `L^{|s|}e^{δd/4}` (`lem:distance`(ii)); the sum over the intermediate point uses another `e^{-δd/4}`
(`eq:summation`); the rest of `e^{-δd_ω}` gives `e^{-δ'd_ω}`, and the walk distances add up (`dw_comp`). The partial
sums `s` are those of the exponents from the right, as in the core.

For the separation `D` of the core, the bound carries a weight `e^{-κw(y)}` at the first point (`BoundW`), with
`w(x) ≤ w(y) + d(x, y)`: with `w` the distance to the points of `Y_k`, the weight is `1` where the outputs of
`1_{Y_k}⋯` live (`BoundW.of_bound`), it is carried through the factors `k, …, i + 1` with `κ = δ' = δ/4`
(`prepend_boundW`, since `δ' + κ ≤ δ/2`), and on `Y_i` it is at most `e^{-δD/4}` (`BoundW.drop_weight`). The
restrictions do not increase the block norms and kill those off their sets (`BoundW.restrict_left`,
`BoundW.restrict_right`). -/

open Finset

noncomputable section

namespace CoreLean
namespace WalkProduct

open _root_.CoreLean.Composition

variable {β Ω : Type*} [Fintype β] [DecidableEq β] (B : Setting β) (W : Walks β Ω)

/-- The inequalities of (W1) with a weight `e^{-κw(y)}` at the first point. -/
def BoundW {V V' : Type*} (nrm : V → β → ℝ) (nrm' : V' → β → ℝ) (K : V → V') (ω : Ω) (b : ℝ)
    (p : ℤ) (δ κ : ℝ) (w : β → ℝ) : Prop :=
  ∀ f, (∀ y ∉ W.first ω, nrm' (K f) y = 0) ∧
    ∀ y ∈ W.first ω, nrm' (K f) y ≤ b * B.a (B.j y) ^ p * Real.exp (-(κ * w y)) *
      ∑ y' ∈ W.last ω, Real.exp (-(δ * W.dw ω y y')) * nrm f y'

variable {B W}

omit [Fintype β] [DecidableEq β] in
/-- The weight `0` is the bound (W1). -/
lemma boundW_zero_iff {V V' : Type*} {nrm : V → β → ℝ} {nrm' : V' → β → ℝ} {K : V → V'} {ω : Ω} {b : ℝ}
    {p : ℤ} {δ : ℝ} (w : β → ℝ) : BoundW B W nrm nrm' K ω b p δ 0 w ↔ Bound B W nrm nrm' K ω b p δ 0 := by
  simp only [BoundW, Bound, zero_mul, neg_zero, Real.exp_zero, mul_one, add_zero]

/-- A smaller rate. -/
lemma BoundW.rate_mono {V V' : Type*} {nrm : V → β → ℝ} {nrm' : V' → β → ℝ} (hn : ∀ f y, 0 ≤ nrm f y)
    (hd : ∀ ω y y', B.d y y' ≤ W.dw ω y y') {K : V → V'} {ω : Ω} {b : ℝ} (hb : 0 ≤ b) {p : ℤ}
    {δ₁ δ₂ κ : ℝ} {w : β → ℝ} (h12 : δ₂ ≤ δ₁) (hK : BoundW B W nrm nrm' K ω b p δ₁ κ w) :
    BoundW B W nrm nrm' K ω b p δ₂ κ w := by
  intro f
  refine ⟨(hK f).1, fun y hy => ((hK f).2 y hy).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ => ?_)
    (mul_nonneg (mul_nonneg hb (zpow_pos (B.a_pos _) _).le) (Real.exp_pos _).le)
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hn f y')
  have := (B.d_nonneg y y').trans (hd ω y y')
  nlinarith

/-- **The weight at the separation `D`**: if `w ≥ D` at the points where the outputs do not vanish, the weight
`e^{-κw}` gives the factor `e^{-κD}`. -/
lemma BoundW.drop_weight {V V' : Type*} {nrm : V → β → ℝ} {nrm' : V' → β → ℝ} (hn : ∀ f y, 0 ≤ nrm f y)
    {K : V → V'} {ω : Ω} {b : ℝ} (hb : 0 ≤ b) {p : ℤ} {δ κ D : ℝ} (hκ : 0 ≤ κ) {w : β → ℝ}
    (hwD : ∀ f y, y ∈ W.first ω → nrm' (K f) y ≠ 0 → D ≤ w y) (hK : BoundW B W nrm nrm' K ω b p δ κ w) :
    Bound B W nrm nrm' K ω (Real.exp (-(κ * D)) * b) p δ 0 := by
  intro f
  refine ⟨(hK f).1, fun y hy => ?_⟩
  simp only [zero_mul, add_zero]
  by_cases h0 : nrm' (K f) y = 0
  · rw [h0]
    exact mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le hb) (zpow_pos (B.a_pos _) _).le)
      (Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hn f y'))
  · have h1 : Real.exp (-(κ * w y)) ≤ Real.exp (-(κ * D)) :=
      Real.exp_le_exp.mpr (by nlinarith [hwD f y hy h0])
    refine ((hK f).2 y hy).trans ?_
    have hS : 0 ≤ ∑ y' ∈ W.last ω, Real.exp (-(δ * W.dw ω y y')) * nrm f y' :=
      Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hn f y')
    have hba : 0 ≤ b * B.a (B.j y) ^ p := mul_nonneg hb (zpow_pos (B.a_pos _) _).le
    calc b * B.a (B.j y) ^ p * Real.exp (-(κ * w y)) * ∑ y' ∈ W.last ω, Real.exp (-(δ * W.dw ω y y')) * nrm f y'
        ≤ b * B.a (B.j y) ^ p * Real.exp (-(κ * D)) *
            ∑ y' ∈ W.last ω, Real.exp (-(δ * W.dw ω y y')) * nrm f y' :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hba) hS
      _ = _ := by ring

/-- **The weight where it vanishes**: if the outputs vanish off a set on which `w ≤ 0`, the bound (W1) holds with
the weight `e^{-κw}`, `κ ≥ 0`. -/
lemma BoundW.of_bound {V V' : Type*} {nrm : V → β → ℝ} {nrm' : V' → β → ℝ} {K : V → V'} {ω : Ω} {b : ℝ}
    (hb : 0 ≤ b) {p : ℤ} {δ κ : ℝ} (hκ : 0 ≤ κ) {w : β → ℝ} (hn : ∀ f y, 0 ≤ nrm f y)
    (hw0 : ∀ f y, nrm' (K f) y ≠ 0 → w y ≤ 0) (hK : Bound B W nrm nrm' K ω b p δ 0) :
    BoundW B W nrm nrm' K ω b p δ κ w := by
  intro f
  refine ⟨(hK f).1, fun y hy => ?_⟩
  have hS : 0 ≤ ∑ y' ∈ W.last ω, Real.exp (-(δ * W.dw ω y y')) * nrm f y' :=
    Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hn f y')
  by_cases h0 : nrm' (K f) y = 0
  · rw [h0]
    exact mul_nonneg (mul_nonneg (mul_nonneg hb (zpow_pos (B.a_pos _) _).le) (Real.exp_pos _).le) hS
  · have h1 : 1 ≤ Real.exp (-(κ * w y)) := Real.one_le_exp (by nlinarith [hw0 f y h0])
    have h2 := (hK f).2 y hy
    simp only [zero_mul, add_zero] at h2
    have hba : 0 ≤ b * B.a (B.j y) ^ p := mul_nonneg hb (zpow_pos (B.a_pos _) _).le
    calc nrm' (K f) y ≤ b * B.a (B.j y) ^ p * ∑ y' ∈ W.last ω, Real.exp (-(δ * W.dw ω y y')) * nrm f y' := h2
      _ ≤ b * B.a (B.j y) ^ p * Real.exp (-(κ * w y)) *
            ∑ y' ∈ W.last ω, Real.exp (-(δ * W.dw ω y y')) * nrm f y' :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hba h1) hS

omit [Fintype β] [DecidableEq β] in
/-- **A restriction on the left** (`1_Y` on the outputs): it does not increase the block norms. -/
lemma BoundW.restrict_left {V V' : Type*} {nrm : V → β → ℝ} {nrm' : V' → β → ℝ} {K : V → V'} {R : V' → V'}
    (hR : ∀ g y, nrm' (R g) y ≤ nrm' g y) (hR0 : ∀ g y, 0 ≤ nrm' (R g) y) {ω : Ω} {b : ℝ} {p : ℤ} {δ κ : ℝ}
    {w : β → ℝ} (hK : BoundW B W nrm nrm' K ω b p δ κ w) : BoundW B W nrm nrm' (R ∘ K) ω b p δ κ w := by
  intro f
  refine ⟨fun y hy => le_antisymm ((hR (K f) y).trans (le_of_eq ((hK f).1 y hy))) (hR0 _ _), fun y hy => ?_⟩
  exact (hR (K f) y).trans ((hK f).2 y hy)

/-- **A restriction on the right** (`1_Y` on the inputs): it does not increase the block norms. -/
lemma BoundW.restrict_right {V V' : Type*} {nrm : V → β → ℝ} {nrm' : V' → β → ℝ} {K : V → V'} {R : V → V}
    (hR : ∀ f y, nrm (R f) y ≤ nrm f y) {ω : Ω} {b : ℝ} (hb : 0 ≤ b) {p : ℤ} {δ κ : ℝ} {w : β → ℝ}
    (hK : BoundW B W nrm nrm' K ω b p δ κ w) : BoundW B W nrm nrm' (K ∘ R) ω b p δ κ w := by
  intro f
  refine ⟨(hK (R f)).1, fun y hy => ((hK (R f)).2 y hy).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ =>
    mul_le_mul_of_nonneg_left (hR f y') (Real.exp_pos _).le)
    (mul_nonneg (mul_nonneg hb (zpow_pos (B.a_pos _) _).le) (Real.exp_pos _).le)

/-- **`lem:walk-calculus`(ii), one factor more on the left, with a weight**: `K` with `(b, p, δ)` and `P` with
`(c, s, δ')` and the weight `e^{-κw}`, where `w(x) ≤ w(y) + d(x, y)`, `δ' + κ ≤ δ/2`, `4|s| log L ≤ δRM`, and
`eq:summation` at the rate `δ/4` with the constant `c₁`, give `K ∘ P` with the walk `ωΩ₀`, the number `c₁L^{|s|}bc`,
the exponent `p + s`, the rate `δ'`, and the same weight. -/
theorem prepend_boundW {V₁ V₂ V₃ : Type*} {n₁ : V₁ → β → ℝ} {n₂ : V₂ → β → ℝ} {n₃ : V₃ → β → ℝ}
    (hn₃ : ∀ f y, 0 ≤ n₃ f y) (hd : ∀ ω y y', B.d y y' ≤ W.dw ω y y')
    {δ δ' κ c₁ : ℝ} (hδ : 0 < δ) (hδ' : 0 ≤ δ') (hκ : 0 ≤ κ) (hδκ : δ' + κ ≤ δ / 2)
    (hsum : ∀ y, ∑ y'', Real.exp (-(δ / 4 * B.d y y'')) ≤ c₁) {w : β → ℝ}
    (hw : ∀ x y, w x ≤ w y + B.d x y)
    {K : V₂ → V₁} {P : V₃ → V₂} {ω Ω₀ : Ω} {b c : ℝ} {p s : ℤ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : 4 * |(s : ℝ)| * Real.log B.L ≤ δ * B.RM)
    (hK : Bound B W n₂ n₁ K ω b p δ 0) (hP : BoundW B W n₃ n₂ P Ω₀ c s δ' κ w) :
    BoundW B W n₃ n₁ (K ∘ P) (W.comp ω Ω₀) (c₁ * B.L ^ |(s : ℝ)| * b * c) (p + s) δ' κ w := by
  intro f
  refine ⟨fun y hy => (hK (P f)).1 y (by rwa [W.first_comp] at hy), fun x hx => ?_⟩
  rw [W.first_comp] at hx
  rw [W.last_comp]
  simp only [Function.comp]
  set S := |(s : ℝ)|
  set T := ∑ y' ∈ W.last Ω₀, Real.exp (-(δ' * W.dw (W.comp ω Ω₀) x y')) * n₃ f y'
  have hT : 0 ≤ T := Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hn₃ f y')
  have hL0 : 0 < B.L := lt_of_lt_of_le zero_lt_one B.one_le_L
  have hax := B.a_pos (B.j x)
  -- the quotient of the spacings (`lem:distance`(ii))
  have hzp : ∀ y, B.a (B.j y) ^ s ≤ B.L ^ S * Real.exp (δ / 4 * B.d x y) * B.a (B.j x) ^ s := by
    intro y
    have h := B.zpow_a_le (α := 1 / 2) (δ := δ) (S := S) (abs_nonneg _) (by linarith) x y (s := s) le_rfl
    rwa [show 1 / 2 * δ / 2 = δ / 4 by ring] at h
  -- the bound of `Pf` at every point
  have h2 : ∀ y, n₂ (P f) y ≤ c * B.a (B.j y) ^ s * Real.exp (-(κ * w y)) *
      ∑ y' ∈ W.last Ω₀, Real.exp (-(δ' * W.dw Ω₀ y y')) * n₃ f y' := by
    intro y
    by_cases hy : y ∈ W.first Ω₀
    · exact (hP f).2 y hy
    · rw [(hP f).1 y hy]
      exact mul_nonneg (mul_nonneg (mul_nonneg hc (zpow_pos (B.a_pos _) _).le) (Real.exp_pos _).le)
        (Finset.sum_nonneg fun y' _ => mul_nonneg (Real.exp_pos _).le (hn₃ f y'))
  -- the exponents: `δd_ω ≥ δ'd_ω + (κ + δ/2)d`, `w(x) ≤ w(y) + d(x, y)`, `d_{ωΩ₀} ≤ d_ω + d_{Ω₀}`
  have hexp : ∀ y y', Real.exp (-(δ * W.dw ω x y)) * Real.exp (δ / 4 * B.d x y) * Real.exp (-(κ * w y)) *
      Real.exp (-(δ' * W.dw Ω₀ y y')) ≤
        Real.exp (-(δ / 4 * B.d x y)) * (Real.exp (-(κ * w x)) * Real.exp (-(δ' * W.dw (W.comp ω Ω₀) x y'))) := by
    intro y y'
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := mul_le_mul_of_nonneg_left (W.dw_comp ω Ω₀ x y y') hδ'
    have h2 := mul_le_mul_of_nonneg_left (hw x y) hκ
    have hdd := hd ω x y
    have hd0 := B.d_nonneg x y
    have h3 : (δ' + (κ + δ / 2)) * B.d x y ≤ δ' * W.dw ω x y + (κ + δ / 2) * B.d x y := by nlinarith
    have h4 : δ' * W.dw ω x y + (κ + δ / 2) * B.d x y ≤ δ * W.dw ω x y := by nlinarith
    nlinarith
  -- the term of an intermediate point `y`
  have hy' : ∀ y, Real.exp (-(δ * W.dw ω x y)) * n₂ (P f) y ≤
      c * B.L ^ S * B.a (B.j x) ^ s * Real.exp (-(κ * w x)) * T * Real.exp (-(δ / 4 * B.d x y)) := by
    intro y
    have hE := (Real.exp_pos (-(δ * W.dw ω x y))).le
    calc Real.exp (-(δ * W.dw ω x y)) * n₂ (P f) y
        ≤ Real.exp (-(δ * W.dw ω x y)) * (c * B.a (B.j y) ^ s * Real.exp (-(κ * w y)) *
            ∑ y' ∈ W.last Ω₀, Real.exp (-(δ' * W.dw Ω₀ y y')) * n₃ f y') :=
          mul_le_mul_of_nonneg_left (h2 y) hE
      _ = c * ∑ y' ∈ W.last Ω₀, (Real.exp (-(δ * W.dw ω x y)) * B.a (B.j y) ^ s * Real.exp (-(κ * w y)) *
            Real.exp (-(δ' * W.dw Ω₀ y y'))) * n₃ f y' := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y' _ => by ring
      _ ≤ c * ∑ y' ∈ W.last Ω₀, (B.L ^ S * B.a (B.j x) ^ s * (Real.exp (-(δ / 4 * B.d x y)) *
            (Real.exp (-(κ * w x)) * Real.exp (-(δ' * W.dw (W.comp ω Ω₀) x y'))))) * n₃ f y' := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ =>
            mul_le_mul_of_nonneg_right ?_ (hn₃ f y')) hc
          calc Real.exp (-(δ * W.dw ω x y)) * B.a (B.j y) ^ s * Real.exp (-(κ * w y)) *
                Real.exp (-(δ' * W.dw Ω₀ y y'))
              ≤ Real.exp (-(δ * W.dw ω x y)) * (B.L ^ S * Real.exp (δ / 4 * B.d x y) * B.a (B.j x) ^ s) *
                  Real.exp (-(κ * w y)) * Real.exp (-(δ' * W.dw Ω₀ y y')) := by
                gcongr
                exact hzp y
            _ = B.L ^ S * B.a (B.j x) ^ s * (Real.exp (-(δ * W.dw ω x y)) * Real.exp (δ / 4 * B.d x y) *
                  Real.exp (-(κ * w y)) * Real.exp (-(δ' * W.dw Ω₀ y y'))) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (hexp y y')
                  (mul_nonneg (Real.rpow_nonneg hL0.le _) (zpow_pos hax _).le)
      _ = c * B.L ^ S * B.a (B.j x) ^ s * Real.exp (-(κ * w x)) * T * Real.exp (-(δ / 4 * B.d x y)) := by
          simp only [T, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun y' _ => by ring
  have hC : 0 ≤ c * B.L ^ S * B.a (B.j x) ^ s * Real.exp (-(κ * w x)) * T :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg hL0.le _)) (zpow_pos hax _).le)
      (Real.exp_pos _).le) hT
  calc n₁ (K (P f)) x
      ≤ b * B.a (B.j x) ^ p * ∑ y ∈ W.last ω, Real.exp (-(δ * W.dw ω x y)) * n₂ (P f) y :=
        by simpa only [zero_mul, add_zero] using (hK (P f)).2 x hx
    _ ≤ b * B.a (B.j x) ^ p * ∑ y ∈ W.last ω,
          c * B.L ^ S * B.a (B.j x) ^ s * Real.exp (-(κ * w x)) * T * Real.exp (-(δ / 4 * B.d x y)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hy' y) (mul_nonneg hb (zpow_pos hax _).le)
    _ = b * B.a (B.j x) ^ p * (c * B.L ^ S * B.a (B.j x) ^ s * Real.exp (-(κ * w x)) * T *
          ∑ y ∈ W.last ω, Real.exp (-(δ / 4 * B.d x y))) := by
        simp only [Finset.mul_sum]
    _ ≤ b * B.a (B.j x) ^ p * (c * B.L ^ S * B.a (B.j x) ^ s * Real.exp (-(κ * w x)) * T * c₁) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hC) (mul_nonneg hb (zpow_pos hax _).le)
        exact (Finset.sum_le_univ_sum_of_nonneg fun y => (Real.exp_pos _).le).trans (hsum x)
    _ = c₁ * B.L ^ S * b * c * B.a (B.j x) ^ (p + s) * Real.exp (-(κ * w x)) * T := by
        rw [zpow_add₀ hax.ne']; ring

end WalkProduct
end CoreLean
