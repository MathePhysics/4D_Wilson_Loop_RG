/-
Block bounds composed with pointwise bounds (BALABAN_CORE.tex, `lem:composition` for factors such as `Q'`, `Q'^*`, and
`π_𝔤`, whose block bounds are pointwise: `[Tf]_y ≤ b[f]_y`), without a loss in the rate: a pointwise factor on the left or
on the right multiplies the constant of a block bound.

* `BB_diag_left`, `BB_diag_right`, `BB_smul`;
* `BB_rate_mono`, `BBon_rate_mono`: a smaller rate; `BB_out_univ`: the outputs anywhere; `BB_add`: a sum;
  `BB_sum_count`: a sum of block bounds from sets `pts q`, each point in at most `K` of them.
-/
module

public import CoreLean.BlockCalc

@[expose] public section

open Finset

noncomputable section

namespace CoreLean
namespace BlockCalc

variable {β : Type*} [Fintype β] [DecidableEq β] {V₁ V₂ V₃ : Type*}

/-- **A pointwise factor on the left.** -/
theorem BB_diag_left {a : β → ℝ} {d : β → β → ℝ} {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ} {nrm₃ : V₃ → β → ℝ}
    {T₁ : V₂ → V₃} {T₂ : V₁ → V₂} {Xo Xi : Finset β} {b₁ b₂ δ : ℝ} {p : ℤ} (hb₁ : 0 ≤ b₁)
    (h₁ : ∀ v y, nrm₃ (T₁ v) y ≤ b₁ * nrm₂ v y) (h₂ : BB a d T₂ nrm₁ nrm₂ Xo Xi b₂ p δ)
    (hn₃ : ∀ v y, 0 ≤ nrm₃ v y) :
    BB a d (T₁ ∘ T₂) nrm₁ nrm₃ Xo Xi (b₁ * b₂) p δ := by
  intro f y
  refine ⟨fun hy => le_antisymm ((h₁ (T₂ f) y).trans (by rw [(h₂ f y).1 hy, mul_zero])) (hn₃ _ _), fun hy => ?_⟩
  refine (h₁ (T₂ f) y).trans ((mul_le_mul_of_nonneg_left ((h₂ f y).2 hy) hb₁).trans (le_of_eq ?_))
  ring

/-- **A pointwise factor on the right.** -/
theorem BB_diag_right {a : β → ℝ} {d : β → β → ℝ} (hd0 : ∀ y, d y y = 0) {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ}
    {nrm₃ : V₃ → β → ℝ} (hn₁ : ∀ v y, 0 ≤ nrm₁ v y) (hn₂ : ∀ v y, 0 ≤ nrm₂ v y)
    {T₁ : V₂ → V₃} {T₂ : V₁ → V₂} {Xo Xi : Finset β} {b₁ b₂ δ : ℝ} {p : ℤ} (hb₂ : 0 ≤ b₂)
    (h₁ : BB a d T₁ nrm₂ nrm₃ Xo Xi b₁ p δ) (h₂ : ∀ v y, nrm₂ (T₂ v) y ≤ b₂ * nrm₁ v y)
    (hb₁a : ∀ y ∈ Xo, 0 ≤ b₁ * a y ^ p) :
    BB a d (T₁ ∘ T₂) nrm₁ nrm₃ Xo Xi (b₁ * b₂) p δ := by
  intro f y
  refine ⟨fun hy => (h₁ (T₂ f) y).1 hy, fun hy => ?_⟩
  refine ((h₁ (T₂ f) y).2 hy).trans ?_
  have hs : ∑ y' ∈ Xi, Real.exp (-(δ * d y y')) * nrm₂ (T₂ f) y' ≤
      ∑ y' ∈ Xi, Real.exp (-(δ * d y y')) * (b₂ * nrm₁ f y') :=
    Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left (h₂ f y') (Real.exp_pos _).le
  calc b₁ * a y ^ p * ∑ y' ∈ Xi, Real.exp (-(δ * d y y')) * nrm₂ (T₂ f) y'
      ≤ b₁ * a y ^ p * ∑ y' ∈ Xi, Real.exp (-(δ * d y y')) * (b₂ * nrm₁ f y') :=
        mul_le_mul_of_nonneg_left hs (hb₁a y hy)
    _ = b₁ * b₂ * a y ^ p * ∑ y' ∈ Xi, Real.exp (-(δ * d y y')) * nrm₁ f y' := by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y' _ => by ring

/-- **A larger constant.** -/
theorem BB_mono {a : β → ℝ} {d : β → β → ℝ} {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ} (hn₁ : ∀ v y, 0 ≤ nrm₁ v y)
    (ha : ∀ y, 0 < a y) {T : V₁ → V₂} {Xo Xi : Finset β} {b b' δ : ℝ} {p : ℤ} (hbb : b ≤ b')
    (h : BB a d T nrm₁ nrm₂ Xo Xi b p δ) : BB a d T nrm₁ nrm₂ Xo Xi b' p δ := by
  intro f y
  refine ⟨(h f y).1, fun hy => ((h f y).2 hy).trans ?_⟩
  have hS : 0 ≤ ∑ y' ∈ Xi, Real.exp (-(δ * d y y')) * nrm₁ f y' :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn₁ _ _)
  have hap : 0 ≤ a y ^ p := (zpow_pos (ha y) _).le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hbb hap) hS

/-- **`lem:composition` with a distance between the two factors**: if the outputs of the right factor lie at a distance at
least `D` from those of the left, the composition gains `e^{-(αδ/4)D}`, with the summation at the rate `αδ/4`. -/
theorem BB_comp_far {a : β → ℝ} {d : β → β → ℝ} (ha : ∀ y, 0 < a y) (hd : ∀ y z, 0 ≤ d y z)
    (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 ≤ ε)
    (hup : ∀ y z, a z ≤ L * a y * Real.exp (ε * d y z))
    (hdn : ∀ y z, (a z)⁻¹ ≤ L * (a y)⁻¹ * Real.exp (ε * d y z))
    {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ} {nrm₃ : V₃ → β → ℝ} (hn₁ : ∀ v y, 0 ≤ nrm₁ v y)
    (hn₂ : ∀ v y, 0 ≤ nrm₂ v y)
    {T₁ : V₂ → V₃} {T₂ : V₁ → V₂} {X₁ Y₁ X₂ Y₂ : Finset β} {b₁ b₂ δ α c D : ℝ} {p₁ p₂ : ℤ} (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hεp : p₂.natAbs * ε ≤ α * δ / 2)
    (hsum : ∀ y, ∑ z, Real.exp (-(α * δ / 4 * d y z)) ≤ c)
    (hfar : ∀ y ∈ X₁, ∀ z ∈ X₂, D ≤ d y z)
    (h₁ : BB a d T₁ nrm₂ nrm₃ X₁ Y₁ b₁ p₁ δ) (h₂ : BB a d T₂ nrm₁ nrm₂ X₂ Y₂ b₂ p₂ δ) :
    BB a d (T₁ ∘ T₂) nrm₁ nrm₃ X₁ Y₂ (c * L ^ p₂.natAbs * (b₁ * b₂) * Real.exp (-(α * δ / 4 * D))) (p₁ + p₂)
      ((1 - α) * δ) := by
  intro f y
  refine ⟨fun hy => (h₁ (T₂ f) y).1 hy, fun hy => ?_⟩
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum y)
  set S := ∑ y' ∈ Y₂, Real.exp (-((1 - α) * δ * d y y')) * nrm₁ f y' with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn₁ _ _)
  set E := Real.exp (-(α * δ / 4 * D)) with hEd
  refine ((h₁ (T₂ f) y).2 hy).trans ?_
  have hz : ∀ z ∈ Y₁, Real.exp (-(δ * d y z)) * nrm₂ (T₂ f) z ≤
      b₂ * (L ^ p₂.natAbs * a y ^ p₂) * E * Real.exp (-(α * δ / 4 * d y z)) * S := by
    intro z _
    by_cases hz2 : z ∈ X₂
    · have h2 := (h₂ f z).2 hz2
      have hr := zpow_ratio_le ha hd hL hε hup hdn p₂ y z
      have hay : 0 < a y ^ p₂ := zpow_pos (ha y) _
      have hD := hfar y hy z hz2
      calc Real.exp (-(δ * d y z)) * nrm₂ (T₂ f) z
          ≤ Real.exp (-(δ * d y z)) * (b₂ * a z ^ p₂ *
            ∑ y' ∈ Y₂, Real.exp (-(δ * d z y')) * nrm₁ f y') :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ ≤ Real.exp (-(δ * d y z)) * (b₂ * (L ^ p₂.natAbs * a y ^ p₂ * Real.exp (p₂.natAbs * ε * d y z)) *
            ∑ y' ∈ Y₂, Real.exp (-(δ * d z y')) * nrm₁ f y') := by
            gcongr
            exact Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn₁ _ _)
        _ = b₂ * (L ^ p₂.natAbs * a y ^ p₂) * ∑ y' ∈ Y₂,
            (Real.exp (-(δ * d y z)) * Real.exp (p₂.natAbs * ε * d y z) * Real.exp (-(δ * d z y'))) * nrm₁ f y' := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y' _ => by ring
        _ ≤ b₂ * (L ^ p₂.natAbs * a y ^ p₂) * ∑ y' ∈ Y₂,
            (E * Real.exp (-(α * δ / 4 * d y z)) * Real.exp (-((1 - α) * δ * d y y'))) * nrm₁ f y' := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ => ?_) (by positivity)
            refine mul_le_mul_of_nonneg_right ?_ (hn₁ _ _)
            simp only [hEd]
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
            refine Real.exp_le_exp.2 ?_
            have t := hd_tri y z y'
            have h1 := hd y z
            have h2 := hd z y'
            have e1 : p₂.natAbs * ε * d y z ≤ α * δ / 2 * d y z := mul_le_mul_of_nonneg_right hεp h1
            have e2 : (1 - α) * δ * d y y' ≤ (1 - α) * δ * (d y z + d z y') :=
              mul_le_mul_of_nonneg_left t (by nlinarith)
            have e3 : α * δ / 4 * D ≤ α * δ / 4 * d y z := mul_le_mul_of_nonneg_left hD (by positivity)
            have h3 : 0 ≤ α * δ * d z y' := by positivity
            linarith
        _ = _ := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun y' _ => by ring
    · rw [(h₂ f z).1 hz2, mul_zero]
      have : 0 ≤ a y ^ p₂ := (zpow_pos (ha y) _).le
      positivity
  have hay1 : 0 < a y ^ p₁ := zpow_pos (ha y) _
  calc b₁ * a y ^ p₁ * ∑ z ∈ Y₁, Real.exp (-(δ * d y z)) * nrm₂ (T₂ f) z
      ≤ b₁ * a y ^ p₁ * ∑ z ∈ Y₁, b₂ * (L ^ p₂.natAbs * a y ^ p₂) * E * Real.exp (-(α * δ / 4 * d y z)) * S :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hz) (by positivity)
    _ = b₁ * a y ^ p₁ * (b₂ * (L ^ p₂.natAbs * a y ^ p₂) * E * S) *
          ∑ z ∈ Y₁, Real.exp (-(α * δ / 4 * d y z)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => by ring
    _ ≤ b₁ * a y ^ p₁ * (b₂ * (L ^ p₂.natAbs * a y ^ p₂) * E * S) * c := by
        refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          fun _ _ _ => (Real.exp_pos _).le).trans (hsum y)) ?_
        have : 0 ≤ a y ^ p₂ := (zpow_pos (ha y) _).le
        positivity
    _ = c * L ^ p₂.natAbs * (b₁ * b₂) * E * a y ^ (p₁ + p₂) * S := by
        rw [zpow_add₀ (ha y).ne']; ring

/-- **A block bound holds with a smaller rate.** -/
theorem BB_rate_mono {a : β → ℝ} {d : β → β → ℝ} (hd : ∀ y z, 0 ≤ d y z) {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ}
    (hn₁ : ∀ v y, 0 ≤ nrm₁ v y) {T : V₁ → V₂} {Xo Xi : Finset β} {b δ δ' : ℝ} {p : ℤ}
    (hba : ∀ y ∈ Xo, 0 ≤ b * a y ^ p) (hδ : δ' ≤ δ) (h : BB a d T nrm₁ nrm₂ Xo Xi b p δ) :
    BB a d T nrm₁ nrm₂ Xo Xi b p δ' := by
  intro f y
  refine ⟨(h f y).1, fun hy => ((h f y).2 hy).trans (mul_le_mul_of_nonneg_left ?_ (hba y hy))⟩
  refine Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_right ?_ (hn₁ _ _)
  exact Real.exp_le_exp.2 (by nlinarith [hd y y'])

omit [Fintype β] [DecidableEq β] in
/-- **A block bound on the inputs supported in `Ys` holds with a smaller rate.** -/
theorem BBon_rate_mono {a : β → ℝ} {d : β → β → ℝ} (hd : ∀ y z, 0 ≤ d y z) {nrm₁ : V₁ → β → ℝ}
    {nrm₂ : V₂ → β → ℝ} (hn₁ : ∀ v y, 0 ≤ nrm₁ v y) {T : V₁ → V₂} {Xo Xi Ys : Finset β} {b δ δ' : ℝ} {p : ℤ}
    (hba : ∀ y ∈ Xo, 0 ≤ b * a y ^ p) (hδ : δ' ≤ δ) (h : BBon a d T nrm₁ nrm₂ Xo Xi Ys b p δ) :
    BBon a d T nrm₁ nrm₂ Xo Xi Ys b p δ' := by
  intro f hf y
  refine ⟨(h f hf y).1, fun hy => ((h f hf y).2 hy).trans (mul_le_mul_of_nonneg_left ?_ (hba y hy))⟩
  refine Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_right ?_ (hn₁ _ _)
  exact Real.exp_le_exp.2 (by nlinarith [hd y y'])

omit [Fintype β] [DecidableEq β] in
/-- **A block bound with the outputs in `Xo` is one with the outputs anywhere.** -/
theorem BB_out_univ [Fintype β] {a : β → ℝ} {d : β → β → ℝ} {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ}
    (hn₁ : ∀ v y, 0 ≤ nrm₁ v y) {T : V₁ → V₂} {Xo Xi : Finset β} {b δ : ℝ} {p : ℤ} (hba : ∀ y, 0 ≤ b * a y ^ p)
    (h : BB a d T nrm₁ nrm₂ Xo Xi b p δ) : BB a d T nrm₁ nrm₂ Finset.univ Xi b p δ := by
  classical
  intro f y
  refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
  by_cases hy : y ∈ Xo
  · exact (h f y).2 hy
  · rw [(h f y).1 hy]
    exact mul_nonneg (hba y) (Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn₁ _ _))

omit [Fintype β] [DecidableEq β] in
/-- **Block bounds add.** -/
theorem BB_add [Add V₂] {a : β → ℝ} {d : β → β → ℝ} {nrm₁ : V₁ → β → ℝ} {nrm₂ : V₂ → β → ℝ}
    (hsub : ∀ u v y, nrm₂ (u + v) y ≤ nrm₂ u y + nrm₂ v y) (hn₂ : ∀ v y, 0 ≤ nrm₂ v y) {T₁ T₂ : V₁ → V₂}
    {Xo Xi : Finset β} {b₁ b₂ δ : ℝ} {p : ℤ} (h₁ : BB a d T₁ nrm₁ nrm₂ Xo Xi b₁ p δ)
    (h₂ : BB a d T₂ nrm₁ nrm₂ Xo Xi b₂ p δ) :
    BB a d (fun f => T₁ f + T₂ f) nrm₁ nrm₂ Xo Xi (b₁ + b₂) p δ := by
  intro f y
  refine ⟨fun hy => le_antisymm ((hsub _ _ y).trans (by rw [(h₁ f y).1 hy, (h₂ f y).1 hy, add_zero]))
    (hn₂ _ _), fun hy => ?_⟩
  exact (hsub _ _ y).trans ((add_le_add ((h₁ f y).2 hy) ((h₂ f y).2 hy)).trans (le_of_eq (by ring)))

/-- **A sum of block bounds from the sets `pts q`, each point in at most `K` of them.** -/
theorem BB_sum_count {D : Type*} [Fintype D] {a : β → ℝ} {d : β → β → ℝ} {nrm₁ : V₁ → β → ℝ}
    {nrm₂ : V₂ → β → ℝ} [AddCommMonoid V₂] (hn₁ : ∀ v y, 0 ≤ nrm₁ v y) {T : D → V₁ → V₂} {pts : D → Finset β}
    {K : ℕ} {b δ : ℝ} {p : ℤ} (hba : ∀ y, 0 ≤ b * a y ^ p)
    (hsub : ∀ f y, nrm₂ (∑ q, T q f) y ≤ ∑ q, nrm₂ (T q f) y)
    (hT : ∀ q, BB a d (T q) nrm₁ nrm₂ Finset.univ (pts q) b p δ)
    (hcount : ∀ y', (Finset.univ.filter fun q => y' ∈ pts q).card ≤ K) :
    BB a d (fun f => ∑ q, T q f) nrm₁ nrm₂ Finset.univ Finset.univ (K * b) p δ := by
  classical
  intro f y
  refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
  set F : β → ℝ := fun y' => Real.exp (-(δ * d y y')) * nrm₁ f y' with hF
  have hF0 : ∀ y', 0 ≤ F y' := fun y' => mul_nonneg (Real.exp_pos _).le (hn₁ _ _)
  have hx : ∀ q, ∑ y' ∈ pts q, F y' = ∑ y', if y' ∈ pts q then F y' else 0 := fun q => by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  have hc : ∀ y', ∑ q, (if y' ∈ pts q then F y' else 0) =
      ((Finset.univ.filter fun q => y' ∈ pts q).card : ℝ) * F y' := fun y' => by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  refine (hsub f y).trans ?_
  calc ∑ q, nrm₂ (T q f) y ≤ ∑ q, b * a y ^ p * ∑ y' ∈ pts q, F y' :=
        Finset.sum_le_sum fun q _ => (hT q f y).2 (Finset.mem_univ _)
    _ = b * a y ^ p * ∑ y', ((Finset.univ.filter fun q => y' ∈ pts q).card : ℝ) * F y' := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [hx]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y' _ => hc y'
    _ ≤ b * a y ^ p * ∑ y', (K : ℝ) * F y' := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y' _ => ?_) (hba y)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount y') (hF0 y')
    _ = K * b * a y ^ p * ∑ y', F y' := by rw [← Finset.mul_sum]; ring

end BlockCalc
end CoreLean

end
