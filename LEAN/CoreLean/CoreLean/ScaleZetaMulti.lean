module

public import CoreLean.ScaleZetaCircle

@[expose] public section

/-! # `lem:scale-partition`(iv): the functions `Σ_k w_kΠ_νψ_{k_ν}(y_ν)` on the torus

BALABAN_CORE.tex (`959793639893`), proof of `lem:scale-partition`(iv): "the derivatives of the first and of the second
order of `b_l` are at most `80/(Ma_{l−1})` and `400/(Ma_{l−1})²`". Here for the functions
`F_w(y) = Σ_k w_kΠ_νψ_{k_ν}(y_ν)` with weights `w_k ∈ [0, 1]`, which are `ζ^{(m)}_□` (one weight `1`) and `1 − b`
(the weights of the good cubes), in differences: a step `u` in the coordinate `ν` and the mixed second difference
of steps `ε` in `μ` and `δ` in `ν`. Each changes the factors of one or two coordinates; the sum over `k` of the
product of the moduli of the changes and of the other factors is the product of the sums over the coordinates
(`Fintype.prod_sum`), and `Σ_jψ_j = 1` (`psiF_sum`).

* `Fw`, `shiftC`; `Fw_step`: `|F_w(y + ue_ν) − F_w(y)| ⩽ Σ_j|ψ_j(y_ν + u) − ψ_j(y_ν)|`;
* `Fw_d2_same`, `Fw_d2_diff`: the mixed second differences in one coordinate and in two. -/

open scoped BigOperators

noncomputable section

namespace CoreLean
namespace StepCubes

variable {q : ℕ} {s : ℝ} [Fact (0 < (q : ℝ) * s)]

local notation "P" => ((q : ℝ) * s)

/-- `F_w(y) = Σ_k w_kΠ_νψ_{k_ν}(y_ν)`. -/
def Fw (w : (Fin 4 → Fin q) → ℝ) (y : Fin 4 → AddCircle ((q : ℝ) * s)) : ℝ :=
  ∑ k, w k * ∏ ν, psiF ((q : ℝ) * s) s (k ν) (y ν)

/-- The step `u` in the coordinate `ν`. -/
def shiftC (y : Fin 4 → AddCircle ((q : ℝ) * s)) (ν : Fin 4) (u : ℝ) : Fin 4 → AddCircle ((q : ℝ) * s) :=
  Function.update y ν (y ν + (u : AddCircle ((q : ℝ) * s)))

omit [Fact (0 < (q : ℝ) * s)] in
lemma shiftC_self (y : Fin 4 → AddCircle ((q : ℝ) * s)) (ν : Fin 4) (u : ℝ) :
    shiftC y ν u ν = y ν + (u : AddCircle ((q : ℝ) * s)) := by simp [shiftC]

omit [Fact (0 < (q : ℝ) * s)] in
lemma shiftC_ne (y : Fin 4 → AddCircle ((q : ℝ) * s)) {ν ν' : Fin 4} (h : ν' ≠ ν) (u : ℝ) :
    shiftC y ν u ν' = y ν' := by simp [shiftC, h]

/-- The product with the factor of one coordinate split off. -/
lemma prod_split (g : Fin 4 → ℝ) (ν : Fin 4) : ∏ ν', g ν' = g ν * ∏ ν' ∈ Finset.univ.erase ν, g ν' :=
  (Finset.mul_prod_erase _ g (Finset.mem_univ ν)).symm

/-- The product with the factors of two coordinates split off. -/
lemma prod_split2 (g : Fin 4 → ℝ) {μ ν : Fin 4} (h : μ ≠ ν) :
    ∏ ν', g ν' = g μ * g ν * ∏ ν' ∈ (Finset.univ.erase μ).erase ν, g ν' := by
  rw [prod_split g μ, ← Finset.mul_prod_erase _ g (Finset.mem_erase.2 ⟨h.symm, Finset.mem_univ ν⟩)]
  ring

/-- **The factorisation**: `Σ_kΠ_νh_ν(k_ν) = Π_νΣ_jh_ν(j)`. -/
lemma sum_prod_factor (h : Fin 4 → Fin q → ℝ) : ∑ k : Fin 4 → Fin q, ∏ ν, h ν (k ν) = ∏ ν, ∑ j, h ν j :=
  (Fintype.prod_sum h).symm

/-- **The step in one coordinate.** -/
theorem Fw_step (hq : 2 ≤ q) (hs : 0 < s) (w : (Fin 4 → Fin q) → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k ≤ 1)
    (y : Fin 4 → AddCircle ((q : ℝ) * s)) (ν : Fin 4) (u : ℝ) :
    |Fw w (shiftC y ν u) - Fw w y| ≤
      ∑ j : Fin q, |psiF ((q : ℝ) * s) s j (y ν + (u : AddCircle ((q : ℝ) * s))) - psiF ((q : ℝ) * s) s j (y ν)| := by
  set R : (Fin 4 → Fin q) → ℝ := fun k => ∏ ν' ∈ Finset.univ.erase ν, psiF ((q : ℝ) * s) s (k ν') (y ν') with hR
  have hR0 : ∀ k, 0 ≤ R k := fun k => Finset.prod_nonneg fun _ _ => psiF_nonneg _ _ _ _
  have hdiff : ∀ k, ∏ ν', psiF ((q : ℝ) * s) s (k ν') (shiftC y ν u ν') - ∏ ν', psiF ((q : ℝ) * s) s (k ν') (y ν') =
      (psiF ((q : ℝ) * s) s (k ν) (y ν + (u : AddCircle ((q : ℝ) * s))) - psiF ((q : ℝ) * s) s (k ν) (y ν)) * R k :=
    fun k => by
      rw [prod_split _ ν, prod_split _ ν, shiftC_self]
      have e : ∏ ν' ∈ Finset.univ.erase ν, psiF ((q : ℝ) * s) s (k ν') (shiftC y ν u ν') = R k :=
        Finset.prod_congr rfl fun ν' hν' => by rw [shiftC_ne y (Finset.ne_of_mem_erase hν') u]
      rw [e]; ring
  set h : Fin 4 → Fin q → ℝ := fun ν' j => if ν' = ν then
    |psiF ((q : ℝ) * s) s j (y ν + (u : AddCircle ((q : ℝ) * s))) - psiF ((q : ℝ) * s) s j (y ν)|
    else psiF ((q : ℝ) * s) s j (y ν') with hh
  have hterm : ∀ k, |psiF ((q : ℝ) * s) s (k ν) (y ν + (u : AddCircle ((q : ℝ) * s))) -
      psiF ((q : ℝ) * s) s (k ν) (y ν)| * R k = ∏ ν', h ν' (k ν') := fun k => by
    rw [prod_split (fun ν' => h ν' (k ν')) ν]
    simp only [hh, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    congr 1
    exact Finset.prod_congr rfl fun ν' hν' => by rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hν'))]
  have hfac : ∑ k : Fin 4 → Fin q, ∏ ν', h ν' (k ν') =
      ∑ j : Fin q, |psiF ((q : ℝ) * s) s j (y ν + (u : AddCircle ((q : ℝ) * s))) - psiF ((q : ℝ) * s) s j (y ν)| := by
    rw [sum_prod_factor, prod_split _ ν]
    have e1 : ∏ ν' ∈ Finset.univ.erase ν, ∑ j, h ν' j = 1 := Finset.prod_eq_one fun ν' hν' => by
      simp only [hh, ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hν'))]
      exact psiF_sum hq hs _
    rw [e1, mul_one]
    simp only [hh, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  unfold Fw
  rw [← Finset.sum_sub_distrib]
  calc |∑ k, (w k * ∏ ν', psiF ((q : ℝ) * s) s (k ν') (shiftC y ν u ν') -
        w k * ∏ ν', psiF ((q : ℝ) * s) s (k ν') (y ν'))|
      ≤ ∑ k, |w k * ∏ ν', psiF ((q : ℝ) * s) s (k ν') (shiftC y ν u ν') -
        w k * ∏ ν', psiF ((q : ℝ) * s) s (k ν') (y ν')| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k, ∏ ν', h ν' (k ν') := Finset.sum_le_sum fun k _ => by
        rw [← mul_sub, hdiff k, ← hterm k, abs_mul, abs_mul, abs_of_nonneg (hR0 k), abs_of_nonneg (hw0 k)]
        have : 0 ≤ |psiF ((q : ℝ) * s) s (k ν) (y ν + (u : AddCircle ((q : ℝ) * s))) -
            psiF ((q : ℝ) * s) s (k ν) (y ν)| * R k := mul_nonneg (abs_nonneg _) (hR0 k)
        nlinarith [hw1 k]
    _ = _ := hfac

/-- **The mixed second difference in one coordinate.** -/
theorem Fw_d2_same (hq : 2 ≤ q) (hs : 0 < s) (w : (Fin 4 → Fin q) → ℝ) (hw0 : ∀ k, 0 ≤ w k)
    (hw1 : ∀ k, w k ≤ 1) (y : Fin 4 → AddCircle ((q : ℝ) * s)) (ν : Fin 4) (δ ε : ℝ) :
    |Fw w (shiftC (shiftC y ν δ) ν ε) - Fw w (shiftC y ν δ) - (Fw w (shiftC y ν ε) - Fw w y)| ≤
      ∑ j : Fin q, |psiF ((q : ℝ) * s) s j (y ν + (δ : AddCircle ((q : ℝ) * s)) + (ε : AddCircle ((q : ℝ) * s))) -
        psiF ((q : ℝ) * s) s j (y ν + (δ : AddCircle ((q : ℝ) * s))) -
        (psiF ((q : ℝ) * s) s j (y ν + (ε : AddCircle ((q : ℝ) * s))) - psiF ((q : ℝ) * s) s j (y ν))| := by
  set R : (Fin 4 → Fin q) → ℝ := fun k => ∏ ν' ∈ Finset.univ.erase ν, psiF P s (k ν') (y ν') with hR
  have hR0 : ∀ k, 0 ≤ R k := fun k => Finset.prod_nonneg fun _ _ => psiF_nonneg _ _ _ _
  -- the values of the products at the four points
  have hval : ∀ (z : Fin 4 → AddCircle P), (∀ ν' ≠ ν, z ν' = y ν') →
      ∀ k, ∏ ν', psiF P s (k ν') (z ν') = psiF P s (k ν) (z ν) * R k := fun z hz k => by
    rw [prod_split _ ν]
    congr 1
    exact Finset.prod_congr rfl fun ν' hν' => by rw [hz ν' (Finset.ne_of_mem_erase hν')]
  have h1 : ∀ ν' ≠ ν, shiftC (shiftC y ν δ) ν ε ν' = y ν' := fun ν' h => by
    rw [shiftC_ne _ h, shiftC_ne _ h]
  have h2 : ∀ ν' ≠ ν, shiftC y ν δ ν' = y ν' := fun ν' h => shiftC_ne _ h _
  have h3 : ∀ ν' ≠ ν, shiftC y ν ε ν' = y ν' := fun ν' h => shiftC_ne _ h _
  have h4 : ∀ ν' ≠ ν, y ν' = y ν' := fun _ _ => rfl
  set D : Fin q → ℝ := fun j => psiF P s j (y ν + (δ : AddCircle P) + (ε : AddCircle P)) -
    psiF P s j (y ν + (δ : AddCircle P)) - (psiF P s j (y ν + (ε : AddCircle P)) - psiF P s j (y ν)) with hD
  have hk : ∀ k, w k * ∏ ν', psiF P s (k ν') (shiftC (shiftC y ν δ) ν ε ν') -
      w k * ∏ ν', psiF P s (k ν') (shiftC y ν δ ν') -
      (w k * ∏ ν', psiF P s (k ν') (shiftC y ν ε ν') - w k * ∏ ν', psiF P s (k ν') (y ν')) =
      w k * D (k ν) * R k := fun k => by
    rw [hval _ h1, hval _ h2, hval _ h3, hval _ h4, shiftC_self, shiftC_self, shiftC_self]
    simp only [hD]; ring
  set h : Fin 4 → Fin q → ℝ := fun ν' j => if ν' = ν then |D j| else psiF P s j (y ν') with hh
  have hterm : ∀ k, |D (k ν)| * R k = ∏ ν', h ν' (k ν') := fun k => by
    rw [prod_split (fun ν' => h ν' (k ν')) ν]
    simp only [hh, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    congr 1
    exact Finset.prod_congr rfl fun ν' hν' => by rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hν'))]
  have hfac : ∑ k : Fin 4 → Fin q, ∏ ν', h ν' (k ν') = ∑ j, |D j| := by
    rw [sum_prod_factor, prod_split _ ν]
    have e1 : ∏ ν' ∈ Finset.univ.erase ν, ∑ j, h ν' j = 1 := Finset.prod_eq_one fun ν' hν' => by
      simp only [hh, ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hν'))]
      exact psiF_sum hq hs _
    rw [e1, mul_one]
    simp only [hh, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  unfold Fw
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp only [hk]
  calc |∑ k, w k * D (k ν) * R k| ≤ ∑ k, |w k * D (k ν) * R k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 4 → Fin q, ∏ ν', h ν' (k ν') := Finset.sum_le_sum fun k _ => by
        rw [← hterm k, abs_mul, abs_mul, abs_of_nonneg (hR0 k), abs_of_nonneg (hw0 k)]
        have : 0 ≤ |D (k ν)| * R k := mul_nonneg (abs_nonneg _) (hR0 k)
        nlinarith [hw1 k]
    _ = _ := hfac

/-- **The mixed second difference in two coordinates** `μ ≠ ν`. -/
theorem Fw_d2_diff (hq : 2 ≤ q) (hs : 0 < s) (w : (Fin 4 → Fin q) → ℝ) (hw0 : ∀ k, 0 ≤ w k)
    (hw1 : ∀ k, w k ≤ 1) (y : Fin 4 → AddCircle ((q : ℝ) * s)) {μ ν : Fin 4} (hμν : μ ≠ ν) (δ ε : ℝ) :
    |Fw w (shiftC (shiftC y ν δ) μ ε) - Fw w (shiftC y ν δ) - (Fw w (shiftC y μ ε) - Fw w y)| ≤
      (∑ j : Fin q, |psiF ((q : ℝ) * s) s j (y μ + (ε : AddCircle ((q : ℝ) * s))) - psiF ((q : ℝ) * s) s j (y μ)|) *
      ∑ j : Fin q, |psiF ((q : ℝ) * s) s j (y ν + (δ : AddCircle ((q : ℝ) * s))) - psiF ((q : ℝ) * s) s j (y ν)| := by
  set R : (Fin 4 → Fin q) → ℝ := fun k => ∏ ν' ∈ (Finset.univ.erase μ).erase ν, psiF P s (k ν') (y ν') with hR
  have hR0 : ∀ k, 0 ≤ R k := fun k => Finset.prod_nonneg fun _ _ => psiF_nonneg _ _ _ _
  have hval : ∀ (z : Fin 4 → AddCircle P), (∀ ν', ν' ≠ μ → ν' ≠ ν → z ν' = y ν') →
      ∀ k, ∏ ν', psiF P s (k ν') (z ν') = psiF P s (k μ) (z μ) * psiF P s (k ν) (z ν) * R k := fun z hz k => by
    rw [prod_split2 _ hμν]
    congr 1
    exact Finset.prod_congr rfl fun ν' hν' => by
      have h1 := Finset.ne_of_mem_erase hν'
      have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hν')
      rw [hz ν' h2 h1]
  have hνμ : ν ≠ μ := hμν.symm
  have p1 : ∀ ν', ν' ≠ μ → ν' ≠ ν → shiftC (shiftC y ν δ) μ ε ν' = y ν' := fun ν' a b => by
    rw [shiftC_ne _ a, shiftC_ne _ b]
  have p2 : ∀ ν', ν' ≠ μ → ν' ≠ ν → shiftC y ν δ ν' = y ν' := fun ν' _ b => shiftC_ne _ b _
  have p3 : ∀ ν', ν' ≠ μ → ν' ≠ ν → shiftC y μ ε ν' = y ν' := fun ν' a _ => shiftC_ne _ a _
  have p4 : ∀ ν', ν' ≠ μ → ν' ≠ ν → y ν' = y ν' := fun _ _ _ => rfl
  set a : Fin q → ℝ := fun j => psiF P s j (y μ + (ε : AddCircle P)) - psiF P s j (y μ) with ha
  set b : Fin q → ℝ := fun j => psiF P s j (y ν + (δ : AddCircle P)) - psiF P s j (y ν) with hb
  have hk : ∀ k, w k * ∏ ν', psiF P s (k ν') (shiftC (shiftC y ν δ) μ ε ν') -
      w k * ∏ ν', psiF P s (k ν') (shiftC y ν δ ν') -
      (w k * ∏ ν', psiF P s (k ν') (shiftC y μ ε ν') - w k * ∏ ν', psiF P s (k ν') (y ν')) =
      w k * a (k μ) * b (k ν) * R k := fun k => by
    rw [hval _ p1, hval _ p2, hval _ p3, hval _ p4]
    rw [shiftC_self, shiftC_ne _ hνμ, shiftC_self, shiftC_ne _ hμν, shiftC_self, shiftC_ne _ hνμ]
    simp only [ha, hb]; ring
  set h : Fin 4 → Fin q → ℝ := fun ν' j => if ν' = μ then |a j| else if ν' = ν then |b j|
    else psiF P s j (y ν') with hh
  have hterm : ∀ k, |a (k μ)| * |b (k ν)| * R k = ∏ ν', h ν' (k ν') := fun k => by
    rw [prod_split2 (fun ν' => h ν' (k ν')) hμν]
    simp only [hh, ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false hνμ), ↓reduceIte]
    congr 1
    exact Finset.prod_congr rfl fun ν' hν' => by
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hν'))), ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hν'))]
  have hfac : ∑ k : Fin 4 → Fin q, ∏ ν', h ν' (k ν') = (∑ j, |a j|) * ∑ j, |b j| := by
    rw [sum_prod_factor, prod_split2 _ hμν]
    have e1 : ∏ ν' ∈ (Finset.univ.erase μ).erase ν, ∑ j, h ν' j = 1 := Finset.prod_eq_one fun ν' hν' => by
      simp only [hh, ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hν'))),
        ite_eq_right_of_eq_false _ _ (eq_false (Finset.ne_of_mem_erase hν'))]
      exact psiF_sum hq hs _
    rw [e1, mul_one]
    simp only [hh, ite_eq_left_of_eq_true _ _ (eq_true rfl), ite_eq_right_of_eq_false _ _ (eq_false hνμ), ↓reduceIte]
  unfold Fw
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  simp only [hk]
  calc |∑ k, w k * a (k μ) * b (k ν) * R k| ≤ ∑ k, |w k * a (k μ) * b (k ν) * R k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k : Fin 4 → Fin q, ∏ ν', h ν' (k ν') := Finset.sum_le_sum fun k _ => by
        rw [← hterm k, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hR0 k), abs_of_nonneg (hw0 k)]
        have : 0 ≤ |a (k μ)| * |b (k ν)| * R k := by have := hR0 k; positivity
        nlinarith [hw1 k]
    _ = _ := hfac

end StepCubes
end CoreLean

end
