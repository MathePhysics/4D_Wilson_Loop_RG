module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Dynamics.BirkhoffSum.Average
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Repeated means of a function along translations

For an additive commutative group `V`, a list `l` of elements of `V` and `m : ℕ`, the function
`translationMean m l f` is the mean of `f : V → ℝ` over the translations by the sums `∑ jₑ • e`,
`jₑ < m`, over the entries `e` of `l`: the Birkhoff averages of `f` along `x ↦ x + e`, one after the
other.  A mean along `e` gains the factor `1 / m` in a difference in the direction `e`, since the
sum telescopes.  So a function with values in `[0, 1]` has a mean along the coordinate directions
of a lattice, each taken twice, whose differences are at most `1 / m` and whose second differences
are at most `2 / m²`: the lattice analogue of the mollification of an indicator function.

## Main definitions

* `translationMean m l f`: the mean of `f` along the entries of `l`.

## Main statements

* `translationMean_perm`: the order of the entries does not matter.
* `translationMean_mem_Icc`, `translationMean_eq_of_forall`: the mean at `x` reads the values of `f`
  at the points `x + v` with `v ∈ translationShifts m l`.
* `abs_translationMean_add_sub_le`: the bound of the differences.
* `abs_translationMean_second_diff_le`: the bound of the second differences.
-/

@[expose] public section

open Function Finset

noncomputable section

variable {V : Type*} [AddCommGroup V] {m : ℕ} {l l' : List V} {f g : V → ℝ}

/-- **The mean of `f` along the entries of `l`**, over `m` translations for each. -/
def translationMean (m : ℕ) : List V → (V → ℝ) → V → ℝ
  | [], f => f
  | e :: l, f => birkhoffAverage ℝ (· + e) (translationMean m l f) m

/-- **The translations of `translationMean m l`**: the sums `∑ jₑ • e` over the entries of `l`, with
`jₑ < m`. -/
def translationShifts (m : ℕ) : List V → Set V
  | [] => {0}
  | e :: l => {v | ∃ j < m, ∃ w ∈ translationShifts m l, v = j • e + w}

@[simp]
theorem translationMean_nil : translationMean m [] f = f := rfl

theorem translationMean_cons (e : V) (x : V) :
    translationMean m (e :: l) f x =
      (m : ℝ)⁻¹ * ∑ j ∈ range m, translationMean m l f (x + j • e) := by
  simp [translationMean, birkhoffAverage, birkhoffSum]

/-- The mean of a translate is the translate of the mean. -/
theorem translationMean_comp_add (v : V) (x : V) :
    translationMean m l (fun y ↦ f (y + v)) x = translationMean m l f (x + v) := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih => simp only [translationMean_cons, ih, add_right_comm]

/-- The mean is additive. -/
theorem translationMean_sub (x : V) :
    translationMean m l (fun y ↦ f y - g y) x =
      translationMean m l f x - translationMean m l g x := by
  induction l generalizing x with
  | nil => rfl
  | cons e l ih => simp only [translationMean_cons, ih, sum_sub_distrib, mul_sub]

/-- **The order of the directions does not matter.** -/
theorem translationMean_perm (h : l.Perm l') : translationMean m l f = translationMean m l' f := by
  induction h with
  | nil => rfl
  | cons e _ ih => simp only [translationMean, ih]
  | swap e e' l =>
    funext x
    simp only [translationMean_cons, mul_sum]
    rw [sum_comm]
    simp only [add_right_comm]
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

/-- **The mean reads the values at the translations of `translationShifts`**, and lies in every
interval which contains them. -/
theorem translationMean_mem_Icc (hm : m ≠ 0) {a b : ℝ} {x : V}
    (h : ∀ v ∈ translationShifts m l, f (x + v) ∈ Set.Icc a b) :
    translationMean m l f x ∈ Set.Icc a b := by
  induction l generalizing x with
  | nil => simpa [translationShifts] using h
  | cons e l ih =>
    have hm' : (0 : ℝ) < m := by positivity
    have key : ∀ j ∈ range m, translationMean m l f (x + j • e) ∈ Set.Icc a b := fun j hj ↦
      ih fun v hv ↦ by
        simpa only [add_assoc] using h (j • e + v) ⟨j, mem_range.1 hj, v, hv, rfl⟩
    rw [translationMean_cons, inv_mul_eq_div, Set.mem_Icc, le_div_iff₀ hm', div_le_iff₀ hm']
    constructor
    · simpa [mul_comm] using card_nsmul_le_sum _ _ _ fun j hj ↦ (key j hj).1
    · simpa [mul_comm] using sum_le_card_nsmul _ _ _ fun j hj ↦ (key j hj).2

/-- The mean at a point where `f` is constant at the translations is this constant. -/
theorem translationMean_eq_of_forall (hm : m ≠ 0) {a : ℝ} {x : V}
    (h : ∀ v ∈ translationShifts m l, f (x + v) = a) : translationMean m l f x = a := by
  simpa using translationMean_mem_Icc (a := a) (b := a) hm fun v hv ↦ by simp [h v hv]

theorem abs_translationMean_le (hm : m ≠ 0) {C : ℝ} (h : ∀ x, |f x| ≤ C) (x : V) :
    |translationMean m l f x| ≤ C :=
  abs_le.2 (translationMean_mem_Icc hm fun _ _ ↦ abs_le.1 (h _))

/-- **A difference in a direction of the mean telescopes.** -/
theorem translationMean_cons_add_sub (e x : V) :
    translationMean m (e :: l) f (x + e) - translationMean m (e :: l) f x =
      (m : ℝ)⁻¹ * (translationMean m l f (x + m • e) - translationMean m l f x) := by
  have h := birkhoffAverage_apply_sub_birkhoffAverage (R := ℝ) (· + e) (translationMean m l f) m x
  rwa [add_right_iterate, smul_eq_mul] at h

/-- **The differences of a mean**: at most `C / m` in a direction `e` of the mean, up to its sign,
for a function whose values differ by at most `C`. -/
theorem abs_translationMean_add_sub_le (hm : m ≠ 0) {C : ℝ} (hf : ∀ x y, |f x - f y| ≤ C) {e : V}
    (he : e ∈ l ∨ -e ∈ l) (x : V) :
    |translationMean m l f (x + e) - translationMean m l f x| ≤ (m : ℝ)⁻¹ * C := by
  classical
  have key : ∀ e ∈ l, ∀ x, |translationMean m l f (x + e) - translationMean m l f x| ≤
      (m : ℝ)⁻¹ * C := fun e he x ↦ by
    rw [translationMean_perm (List.perm_cons_erase he), translationMean_cons_add_sub, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹), ← translationMean_comp_add,
      ← translationMean_sub]
    exact mul_le_mul_of_nonneg_left (abs_translationMean_le hm (fun y ↦ hf _ _) x) (by positivity)
  rcases he with he | he
  · exact key e he x
  · simpa [abs_sub_comm] using key _ he (x + e)

/-- **The second differences of a mean**: at most `2C / m²` in two directions `e`, `e'` of the mean,
up to their signs and at two entries of the list, for a function whose values differ by at most
`C`. -/
theorem abs_translationMean_second_diff_le (hm : m ≠ 0) {C : ℝ} (hf : ∀ x y, |f x - f y| ≤ C)
    {e e' s : V} (hs : s = e ∨ s = -e) (hl : l.Perm (s :: l')) (he' : e' ∈ l' ∨ -e' ∈ l') (x : V) :
    |(translationMean m l f (x + e + e') - translationMean m l f (x + e)) -
        (translationMean m l f (x + e') - translationMean m l f x)| ≤
      (m : ℝ)⁻¹ * (2 * ((m : ℝ)⁻¹ * C)) := by
  have key : ∀ x, |(translationMean m l f (x + s + e') - translationMean m l f (x + s)) -
      (translationMean m l f (x + e') - translationMean m l f x)| ≤
        (m : ℝ)⁻¹ * (2 * ((m : ℝ)⁻¹ * C)) := fun x ↦ by
    have h₁ := translationMean_cons_add_sub (m := m) (l := l') (f := f) s (x + e')
    have h₂ := translationMean_cons_add_sub (m := m) (l := l') (f := f) s x
    have h₃ := abs_translationMean_add_sub_le (l := l') hm hf he' (x + m • s)
    have h₄ := abs_translationMean_add_sub_le (l := l') hm hf he' x
    rw [translationMean_perm hl]
    rw [add_right_comm x e' s] at h₁
    rw [add_right_comm x e' (m • s)] at h₁
    rw [sub_sub_sub_comm, h₁, h₂, ← mul_sub, sub_sub_sub_comm, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (by linarith)) (by positivity)
  rcases hs with rfl | rfl
  · exact key x
  · have h := key (x + e)
    rwa [abs_sub_comm, add_neg_cancel_right] at h

end
