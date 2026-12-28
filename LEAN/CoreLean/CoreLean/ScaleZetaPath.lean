module

public import CoreLean.ScaleCubes
public import CoreLean.ScaleZetaProd

@[expose] public section

/-! # `lem:scale-partition`(iv): paths parallel to the axes

BALABAN_CORE.tex (`959793639893`), proof of `lem:scale-partition`(iv): "The first bound of `eq:partition-lipschitz`
follows by integrating the gradient along a path of the length `|y' − y|₁` parallel to the axes … and the third
follows from the bound of the second derivatives in the same way."

On the torus `(ℝ/pℤ)⁴` the displacement from `y` to `y'` is made of the four steps `δ_ν = rep(y'_ν − y_ν)` in the
coordinates, `|δ_ν| = ‖y'_ν − y_ν‖`, and `|y' − y|₁ = Σ_ν‖y'_ν − y_ν‖` (`l1T`). The points `z_i` of the path have the
first `i` coordinates of `y'` and the others of `y` (`pathPt`).

* `path_step`: a function with `|F(y + ue_ν) − F(y)| ⩽ A|u|` has `|F(y') − F(y)| ⩽ A|y' − y|₁`;
* `path_d2`: a function whose mixed differences of an `ε`-step in `μ` and a `δ`-step in `ν` are at most `B|ε||δ|`
  has `|F(y' + εe_μ) − F(y') − F(y + εe_μ) + F(y)| ⩽ B|ε||y' − y|₁`;
* `factors_bound`: for a product of factors with values in `[0, 1]` and the bounds of `path_step` and `path_d2` with
  the numbers `A_i`, `B_i`, the product has them with `Σ_iA_i` and `Σ_iB_i + (Σ_iA_i)²` (`prod_step`, `prod_d2`). -/

open scoped BigOperators

noncomputable section

namespace CoreLean
namespace StepCubes

variable {p : ℝ} [Fact (0 < p)]

/-- The step `u` in the coordinate `ν`, on the torus `(ℝ/pℤ)⁴`. -/
def shiftG (y : Fin 4 → AddCircle p) (ν : Fin 4) (u : ℝ) : Fin 4 → AddCircle p :=
  Function.update y ν (y ν + (u : AddCircle p))

/-- `|d|₁ = Σ_ν‖d_ν‖`. -/
def l1T (d : Fin 4 → AddCircle p) : ℝ := ∑ ν, ‖d ν‖

omit [Fact (0 < p)] in
lemma l1T_nonneg (d : Fin 4 → AddCircle p) : 0 ≤ l1T d := Finset.sum_nonneg fun _ _ => norm_nonneg _

/-- The points of the path from `y` to `y'`. -/
def pathPt (y y' : Fin 4 → AddCircle p) (i : ℕ) : Fin 4 → AddCircle p := fun ν => if (ν : ℕ) < i then y' ν else y ν

omit [Fact (0 < p)] in
lemma pathPt_zero (y y' : Fin 4 → AddCircle p) : pathPt y y' 0 = y := by funext ν; simp [pathPt]

omit [Fact (0 < p)] in
lemma pathPt_four (y y' : Fin 4 → AddCircle p) : pathPt y y' 4 = y' := by
  funext ν; simp [pathPt, ν.2]

lemma pathPt_succ (y y' : Fin 4 → AddCircle p) (i : Fin 4) :
    pathPt y y' ((i : ℕ) + 1) = shiftG (pathPt y y' i) i (rep p (y' i - y i)) := by
  funext ν
  unfold shiftG pathPt
  by_cases h : ν = i
  · subst h
    simp only [Function.update_self, lt_irrefl, ↓reduceIte, lt_add_one, coe_rep]
    abel
  · rw [Function.update_of_ne h]
    have : (ν : ℕ) ≠ i := fun e => h (Fin.ext e)
    by_cases h2 : (ν : ℕ) < i
    · simp [h2, show (ν : ℕ) < i + 1 by omega]
    · simp [h2, show ¬ (ν : ℕ) < i + 1 by omega]

/-- **The path for the steps.** -/
theorem path_step (F : (Fin 4 → AddCircle p) → ℝ) {A : ℝ}
    (hF : ∀ y ν u, |F (shiftG y ν u) - F y| ≤ A * |u|) (y y' : Fin 4 → AddCircle p) :
    |F y' - F y| ≤ A * l1T (y' - y) := by
  have hsum : F y' - F y = ∑ i : Fin 4, (F (pathPt y y' ((i : ℕ) + 1)) - F (pathPt y y' i)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => F (pathPt y y' (i + 1)) - F (pathPt y y' i)) 4,
      Finset.sum_range_sub (fun i => F (pathPt y y' i)) 4, pathPt_four, pathPt_zero]
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold l1T
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pathPt_succ]
  refine (hF _ _ _).trans (le_of_eq ?_)
  rw [Pi.sub_apply, RetainedSmallField.norm_eq_abs_rep]

/-- **The path for the mixed differences.** -/
theorem path_d2 (F : (Fin 4 → AddCircle p) → ℝ) {B : ℝ} (μ : Fin 4) (ε : ℝ)
    (hF : ∀ y ν δ, |F (shiftG (shiftG y ν δ) μ ε) - F (shiftG y ν δ) - (F (shiftG y μ ε) - F y)| ≤ B * |ε| * |δ|)
    (y y' : Fin 4 → AddCircle p) :
    |F (shiftG y' μ ε) - F y' - (F (shiftG y μ ε) - F y)| ≤ B * |ε| * l1T (y' - y) := by
  set G : (Fin 4 → AddCircle p) → ℝ := fun w => F (shiftG w μ ε) - F w with hG
  have hsum : G y' - G y = ∑ i : Fin 4, (G (pathPt y y' ((i : ℕ) + 1)) - G (pathPt y y' i)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => G (pathPt y y' (i + 1)) - G (pathPt y y' i)) 4,
      Finset.sum_range_sub (fun i => G (pathPt y y' i)) 4, pathPt_four, pathPt_zero]
  show |G y' - G y| ≤ _
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold l1T
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [pathPt_succ]
  refine (hF _ _ _).trans (le_of_eq ?_)
  rw [Pi.sub_apply, RetainedSmallField.norm_eq_abs_rep]

omit [Fact (0 < p)] in
/-- The displacement between the shifted points is the displacement between the points. -/
lemma shiftG_sub (y y' : Fin 4 → AddCircle p) (μ : Fin 4) (ε : ℝ) : shiftG y' μ ε - shiftG y μ ε = y' - y := by
  funext ν
  unfold shiftG
  by_cases h : ν = μ
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- **The bounds of a product of factors** (see the module documentation). -/
theorem factors_bound {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → (Fin 4 → AddCircle p) → ℝ)
    (A B : ι → ℝ)
    (h01 : ∀ i ∈ s, ∀ y, 0 ≤ f i y ∧ f i y ≤ 1)
    (hstep : ∀ i ∈ s, ∀ y ν u, |f i (shiftG y ν u) - f i y| ≤ A i * |u|)
    (μ : Fin 4) (ε : ℝ)
    (hd2 : ∀ i ∈ s, ∀ y ν δ, |f i (shiftG (shiftG y ν δ) μ ε) - f i (shiftG y ν δ) - (f i (shiftG y μ ε) - f i y)| ≤
      B i * |ε| * |δ|) (y y' : Fin 4 → AddCircle p) :
    |∏ i ∈ s, f i y' - ∏ i ∈ s, f i y| ≤ (∑ i ∈ s, A i) * l1T (y' - y) ∧
    |∏ i ∈ s, f i (shiftG y' μ ε) - ∏ i ∈ s, f i y' - (∏ i ∈ s, f i (shiftG y μ ε) - ∏ i ∈ s, f i y)| ≤
      (∑ i ∈ s, B i + (∑ i ∈ s, A i) ^ 2) * |ε| * l1T (y' - y) := by
  have hl := l1T_nonneg (y' - y)
  have hP1 : ∀ i ∈ s, ∀ z z' : Fin 4 → AddCircle p, |f i z' - f i z| ≤ A i * l1T (z' - z) := fun i hi z z' =>
    path_step (f i) (hstep i hi) z z'
  refine ⟨(prod_step s (fun i => f i y') (fun i => f i y) (fun i hi => (h01 i hi y').1) (fun i hi => (h01 i hi y').2)
    (fun i hi => (h01 i hi y).1) (fun i hi => (h01 i hi y).2)).trans ?_, ?_⟩
  · rw [Finset.sum_mul]; exact Finset.sum_le_sum fun i hi => hP1 i hi y y'
  · have h := prod_d2 s (fun i => f i (shiftG y' μ ε)) (fun i => f i y') (fun i => f i (shiftG y μ ε)) (fun i => f i y)
      (fun i => A i * l1T (y' - y)) (fun i => A i * |ε|) (fun i => B i * |ε| * l1T (y' - y))
      (fun i hi => ⟨(h01 i hi _).1, (h01 i hi _).1, (h01 i hi _).1, (h01 i hi _).1⟩)
      (fun i hi => ⟨(h01 i hi _).2, (h01 i hi _).2, (h01 i hi _).2, (h01 i hi _).2⟩)
      (fun i hi => ⟨hP1 i hi y y', by
        have := hP1 i hi (shiftG y μ ε) (shiftG y' μ ε); rwa [shiftG_sub] at this⟩)
      (fun i hi => ⟨hstep i hi y μ ε, hstep i hi y' μ ε⟩)
      (fun i hi => path_d2 (f i) μ ε (hd2 i hi) y y')
    refine h.trans (le_of_eq ?_)
    have e1 : ∑ i ∈ s, B i * |ε| * l1T (y' - y) = (∑ i ∈ s, B i) * |ε| * l1T (y' - y) := by
      rw [Finset.sum_mul, Finset.sum_mul]
    have e2 : ∑ i ∈ s, A i * l1T (y' - y) = (∑ i ∈ s, A i) * l1T (y' - y) := by rw [Finset.sum_mul]
    have e3 : ∑ i ∈ s, A i * |ε| = (∑ i ∈ s, A i) * |ε| := by rw [Finset.sum_mul]
    rw [e1, e2, e3]; ring

end StepCubes
end CoreLean

end
