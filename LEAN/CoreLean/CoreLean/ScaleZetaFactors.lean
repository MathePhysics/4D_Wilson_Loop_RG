module

public import CoreLean.ScaleZetaMulti
public import CoreLean.ScaleZetaPath

@[expose] public section

/-! # `lem:scale-partition`(iv): the factors of `ζ_□` and the scales

BALABAN_CORE.tex (`959793639893`), proof of `lem:scale-partition`(iv): "With `a_{l'−1} = L^{l'−l}a_{l−1}` and `L ⩾ 3`,
the derivatives of the first order of `ζ_□` are at most `5/s + Σ_{l' > l}80/(L^{l'−l}s) ⩽ …`".

* `FwP`, `FwP_bounds`: the functions `Σ_kw_kΠ_νψ_{k_ν}(y_ν)` on the torus `(ℝ/pℤ)⁴`, `p = qs`, have the steps
  `A₀|u|/s` and the mixed differences `B₀|ε||δ|/s²` for `|ε| ⩽ s/6`, with `A₀ = 2K₁ + 6` and
  `B₀ = max{2K₂ + 24K₁ + 72, A₀²}`;
* `scaleZeta_eq`, `badFn_eq'`: `ζ^{(m)}_□` and `1 − b_{m+1}` are such functions on the torus of `S`;
* `stepSide_add`, `geom_tail`, `side_sums`, `side_sums_zero`: `s_{m+t} = L^ts_m`, and the sums of `1/s_{m'}` and of
  `1/s_{m'}²` over the scales `m < m' ⩽ n` are at most `1/(2s_m)` and `1/(8s_m²)`, over `0 ⩽ m' ⩽ n` at most
  `3/(2s_0)` and `9/(8s_0²)`. -/

open scoped BigOperators

noncomputable section

namespace CoreLean
namespace StepCubes

/-- `Σ_kw_kΠ_νψ_{k_ν}(y_ν)` on the torus `(ℝ/pℤ)⁴`. -/
def FwP (p s : ℝ) [Fact (0 < p)] {q : ℕ} (w : (Fin 4 → Fin q) → ℝ) (y : Fin 4 → AddCircle p) : ℝ :=
  ∑ k, w k * ∏ ν, psiF p s (k ν) (y ν)

/-- **The steps and the mixed differences of `F_w`** (see the module documentation). -/
theorem FwP_bounds {p : ℝ} [Fact (0 < p)] {q : ℕ} (hq : 2 ≤ q) {s : ℝ} (hs : 0 < s) (hp : p = q * s)
    {K₁ K₂ : ℝ} (hK₁0 : 0 ≤ K₁) (hK₂0 : 0 ≤ K₂) (hK₁ : ∀ a b : ℝ, |zeta0 a - zeta0 b| ≤ K₁ * |a - b|)
    (hK₂ : ∀ a b e : ℝ, |zeta0 (a + e) - zeta0 a - (zeta0 (b + e) - zeta0 b)| ≤ K₂ * |e| * |a - b|)
    (w : (Fin 4 → Fin q) → ℝ) (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∀ k, w k ≤ 1) :
    (∀ y ν u, |FwP p s w (shiftG y ν u) - FwP p s w y| ≤ (2 * K₁ + 6) / s * |u|) ∧
    ∀ μ ε, |ε| ≤ s / 6 → ∀ y ν δ,
      |FwP p s w (shiftG (shiftG y ν δ) μ ε) - FwP p s w (shiftG y ν δ) - (FwP p s w (shiftG y μ ε) - FwP p s w y)| ≤
        max (2 * K₂ + 24 * K₁ + 72) ((2 * K₁ + 6) ^ 2) / s ^ 2 * |ε| * |δ| := by
  subst hp
  have hstep : ∀ y ν u, |FwP ((q : ℝ) * s) s w (shiftG y ν u) - FwP ((q : ℝ) * s) s w y| ≤ (2 * K₁ + 6) / s * |u| :=
    fun y ν u => by
      have h1 := Fw_step hq hs w hw0 hw1 y ν u
      have h2 := psi_sum_step hq hs hK₁0 hK₁ (y ν) u
      refine (h1.trans h2).trans (le_of_eq ?_)
      ring
  refine ⟨hstep, fun μ ε hε y ν δ => ?_⟩
  have hw : 0 ≤ |ε| * |δ| / s ^ 2 := by positivity
  by_cases hμν : μ = ν
  · subst hμν
    have h1 := Fw_d2_same hq hs w hw0 hw1 y μ δ ε
    have h2 := psi_sum_d2 hq hs hK₁0 hK₂0 hK₁ hK₂ (y μ) δ ε hε
    refine (h1.trans h2).trans ?_
    rw [show (2 * K₂ + 24 * K₁ + 72) * |ε| * |δ| / s ^ 2 = (2 * K₂ + 24 * K₁ + 72) * (|ε| * |δ| / s ^ 2) by ring,
      show max (2 * K₂ + 24 * K₁ + 72) ((2 * K₁ + 6) ^ 2) / s ^ 2 * |ε| * |δ| =
        max (2 * K₂ + 24 * K₁ + 72) ((2 * K₁ + 6) ^ 2) * (|ε| * |δ| / s ^ 2) by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hw
  · have h1 := Fw_d2_diff hq hs w hw0 hw1 y hμν δ ε
    have a := psi_sum_step hq hs hK₁0 hK₁ (y μ) ε
    have b := psi_sum_step hq hs hK₁0 hK₁ (y ν) δ
    refine h1.trans ?_
    have hA0 : 0 ≤ 2 * K₁ + 6 := by linarith
    calc (∑ j : Fin q, |psiF ((q : ℝ) * s) s j (y μ + (ε : AddCircle ((q : ℝ) * s))) - psiF ((q : ℝ) * s) s j (y μ)|) *
          ∑ j : Fin q, |psiF ((q : ℝ) * s) s j (y ν + (δ : AddCircle ((q : ℝ) * s))) - psiF ((q : ℝ) * s) s j (y ν)|
        ≤ ((2 * K₁ + 6) * |ε| / s) * ((2 * K₁ + 6) * |δ| / s) :=
          mul_le_mul a b (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = (2 * K₁ + 6) ^ 2 * (|ε| * |δ| / s ^ 2) := by field_simp
      _ ≤ max (2 * K₂ + 24 * K₁ + 72) ((2 * K₁ + 6) ^ 2) * (|ε| * |δ| / s ^ 2) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hw
      _ = _ := by ring

/-- `r + r² + ⋯ + r^N ⩽ r/(1 − r)` for `0 ⩽ r < 1`. -/
lemma geom_tail {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) : ∑ t ∈ Finset.range N, r ^ (t + 1) ≤ r / (1 - r) := by
  have e : ∑ t ∈ Finset.range N, r ^ (t + 1) = r * ∑ t ∈ Finset.range N, r ^ t := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  rw [e, geom_sum_eq hr1.ne, le_div_iff₀ (by linarith)]
  have h1 : 0 ≤ r ^ N := pow_nonneg hr0 N
  have e2 : r * ((r ^ N - 1) / (r - 1)) * (1 - r) = r * (1 - r ^ N) := by
    field_simp [show r - 1 ≠ 0 by linarith]; ring
  rw [e2]; nlinarith

end StepCubes

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex StepCubes

variable {S : SeqDom}

/-- `ζ^{(m)}_□` is `F_w` for the weight of the one cube. -/
lemma scaleZeta_eq (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) (y : Tor (ellT S.L S.mT)) :
    scaleZeta S m k y = FwP (ellT S.L S.mT) (stepSide S m) (fun k' => if k' = k then 1 else 0) y := by
  unfold FwP scaleZeta cubeZeta
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

open Classical in
/-- `1 − b_{m+1}` is `F_w` for the weights of the good cubes. -/
lemma badFn_eq' (m : ℕ) (y : Tor (ellT S.L S.mT)) :
    badFn S m y = 1 - FwP (ellT S.L S.mT) (stepSide S m) (fun k => if IsGood S m k then 1 else 0) y := by
  unfold badFn FwP
  congr 1
  exact Finset.sum_congr rfl fun k _ => by
    by_cases h : IsGood S m k
    · simp only [h, ↓reduceIte, one_mul]; rfl
    · simp only [h, ↓reduceIte, zero_mul]

lemma stepSide_add (m t : ℕ) : stepSide S (m + t) = (S.L : ℝ) ^ t * stepSide S m := by
  unfold stepSide
  rw [WalkFamilies.sp_eq_a0, WalkFamilies.sp_eq_a0, pow_add]; ring

lemma inv_L_le : (1 : ℝ) / S.L ≤ 1 / 3 := by
  have : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  exact one_div_le_one_div_of_le (by norm_num) this

/-- **The sums over the scales above `m`.** -/
lemma side_sums (m n : ℕ) :
    ∑ m' ∈ Finset.Ioc m n, 1 / stepSide S m' ≤ 1 / 2 * (1 / stepSide S m) ∧
      ∑ m' ∈ Finset.Ioc m n, 1 / stepSide S m' ^ 2 ≤ 1 / 8 * (1 / stepSide S m ^ 2) := by
  have hs := stepSide_pos S m
  have hL : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  set r : ℝ := 1 / S.L with hr
  have hr0 : 0 ≤ r := by positivity
  have hr3 : r ≤ 1 / 3 := inv_L_le
  have hIoc : Finset.Ioc m n = Finset.Ico (m + 1) (n + 1) := by
    ext x; simp only [Finset.mem_Ioc, Finset.mem_Ico]; omega
  have hterm : ∀ t : ℕ, 1 / stepSide S (m + 1 + t) = r ^ (t + 1) * (1 / stepSide S m) := fun t => by
    rw [hr, one_div_pow, show m + 1 + t = m + (t + 1) by ring, stepSide_add]; field_simp
  have hterm2 : ∀ t : ℕ, 1 / stepSide S (m + 1 + t) ^ 2 = (r ^ 2) ^ (t + 1) * (1 / stepSide S m ^ 2) := fun t => by
    rw [hr, one_div_pow, one_div_pow, ← pow_mul, show m + 1 + t = m + (t + 1) by ring, stepSide_add]
    field_simp; ring
  rw [hIoc, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  simp only [hterm, hterm2, ← Finset.sum_mul]
  have g1 := geom_tail hr0 (by linarith) (n + 1 - (m + 1))
  have g2 := geom_tail (r := r ^ 2) (by positivity) (by nlinarith) (n + 1 - (m + 1))
  have i1 : r / (1 - r) ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have i2 : r ^ 2 / (1 - r ^ 2) ≤ 1 / 8 := by
    have : r ^ 2 ≤ 1 / 9 := by nlinarith
    rw [div_le_iff₀ (by nlinarith)]; nlinarith
  exact ⟨mul_le_mul_of_nonneg_right (g1.trans i1) (by positivity),
    mul_le_mul_of_nonneg_right (g2.trans i2) (by positivity)⟩

/-- **The sums over all the scales.** -/
lemma side_sums_zero (n : ℕ) :
    ∑ m' ∈ Finset.range (n + 1), 1 / stepSide S m' ≤ 3 / 2 * (1 / stepSide S 0) ∧
      ∑ m' ∈ Finset.range (n + 1), 1 / stepSide S m' ^ 2 ≤ 9 / 8 * (1 / stepSide S 0 ^ 2) := by
  obtain ⟨a1, a2⟩ := side_sums (S := S) 0 n
  have e : Finset.range (n + 1) = insert 0 (Finset.Ioc 0 n) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [e, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  constructor <;> linarith

end RetainedSmallField
end CoreLean

end
