module

public import CoreLean.NC6g
public import CoreLean.NearBilinear

@[expose] public section

/-! # `lem:near-cancellation`, Step 7 (part 1): summation by parts for the trace pairing

Proof of `lem:near-cancellation`, Step 7: "For `F(z) ≔ Σ_y tr(δB_μ(y)B_ν(y + z))`, a function with finite support,
`Σ_z(∂_κf)(z)F(z) = Σ_zf(z)(F(z) − F(z + e_κ))`, and `F(z) − F(z + e_κ)` equals both
`Σ_y tr((∂_κδB_μ)(y)B_ν(y + z))` and `−Σ_y tr(δB_μ(y)(∂⁺_κB_ν)(y + z))`".

The scalar lemmata of `NearBilinear` (`move_left`, `move_right`, `move_four`, `bilinear_bound`) for the matrix-valued
functions `f, g` on `ℤ⁴` and the pairing `P_{f,g}(z) = Σ_y tr(f(y)g(y + z))` with the normalised trace, and complex
kernels: the proofs are those of `NearBilinear` with the product replaced by the pairing, which is bilinear, and the
bound by `|tr(XY)| ≤ ‖X‖‖Y‖` (`norm_ntr_mul_op`), so that no constant depends on the size of the matrices.
* `fdM`, `PM`, `FSM`, `FSC`, `ntr_zero_mul'`, `ntr_sub_eq`, `FSM.summable_ntr`, `FSM.dk`, `FSM.fdM`, `FSM.PM`, `FSC.summable`, `FSC.shift`, `PM_dk`, `PM_fd`,
  `sum_dk_mulC`, `move_leftM`, `move_rightM`, `move_fourM`, `bilinear_boundM`. -/

open Metric Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedNear

open NearCancellationR VanishingMoments

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The forward difference `∂⁺_κg(w) = g(w + e_κ) − g(w)`. -/
def fdM (κ : Fin 4) (g : Z4 → Mat) (w : Z4) : Mat := g (w + ek κ) - g w

/-- `P_{f,g}(z) = Σ_y tr(f(y)g(y + z))`. -/
def PM (f g : Z4 → Mat) (z : Z4) : ℂ := ∑' y, ntr (f y * g (y + z))

/-- Finite support of a matrix-valued function. -/
abbrev FSM (f : Z4 → Mat) : Prop := (Function.support f).Finite

/-- Finite support of a complex function. -/
abbrev FSC (P : Z4 → ℂ) : Prop := (Function.support P).Finite

lemma ntr_zero_mul' (Y : Mat) : ntr ((0 : Mat) * Y) = 0 := by simp [ntr]

lemma FSC.summable {P : Z4 → ℂ} (hP : FSC P) : Summable P :=
  summable_of_ne_finset_zero (s := hP.toFinset) fun b hb => by
    rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hb; exact hb

lemma FSC.shift {P : Z4 → ℂ} (hP : FSC P) (w : Z4) : FSC fun z => P (z + w) :=
  (hP.image fun z => z - w).subset fun z hz => ⟨z + w, hz, by simp⟩

lemma FSC.mul_left {P : Z4 → ℂ} (hP : FSC P) (k : Z4 → ℂ) : Summable fun z => k z * P z :=
  FSC.summable (hP.subset fun z hz => by
    rw [Function.mem_support] at hz ⊢; intro h0; exact hz (by rw [h0, mul_zero]))

lemma FSM.summable_ntr {f : Z4 → Mat} (hf : FSM f) (h : Z4 → Mat) : Summable fun y => ntr (f y * h y) :=
  FSC.summable (hf.subset fun y hy => by
    rw [Function.mem_support] at hy ⊢; intro h0; exact hy (by rw [h0, ntr_zero_mul']))

lemma FSM.dk {f : Z4 → Mat} (hf : FSM f) (κ : Fin 4) : FSM (dk κ f) := by
  refine (hf.union (hf.image fun y => y + ek κ)).subset fun z hz => ?_
  rw [Function.mem_support] at hz
  by_cases h : f z = 0
  · right
    refine ⟨z - ek κ, ?_, sub_add_cancel z (ek κ)⟩
    rw [Function.mem_support]; intro h'; apply hz; unfold VanishingMoments.dk; rw [h, h', sub_zero]
  · left; exact h

lemma FSM.fdM {g : Z4 → Mat} (hg : FSM g) (κ : Fin 4) : FSM (fdM κ g) := by
  refine (hg.union (hg.image fun y => y - ek κ)).subset fun z hz => ?_
  rw [Function.mem_support] at hz
  by_cases h : g z = 0
  · right
    refine ⟨z + ek κ, ?_, add_sub_cancel_right z (ek κ)⟩
    rw [Function.mem_support]; intro h'; apply hz; unfold RetainedNear.fdM; rw [h, h', sub_zero]
  · left; exact h

lemma FSM.PM {f g : Z4 → Mat} (hf : FSM f) (hg : FSM g) : FSC (PM f g) := by
  have hfin : ((hg.toFinset ×ˢ hf.toFinset).image fun p => p.1 - p.2 : Set Z4).Finite := Finset.finite_toSet _
  refine hfin.subset fun z hz => ?_
  rw [Function.mem_support] at hz
  by_contra hzn
  apply hz
  have h0 : ∀ y, ntr (f y * g (y + z)) = 0 := by
    intro y; by_contra h; apply hzn
    have h1 : f y ≠ 0 := fun h1 => h (by rw [h1, ntr_zero_mul'])
    have h2 : g (y + z) ≠ 0 := fun h2 => h (by rw [h2, mul_zero]; simp [ntr])
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product]
    exact ⟨(y + z, y), ⟨(hg.mem_toFinset).2 h2, (hf.mem_toFinset).2 h1⟩, by simp⟩
  simp only [RetainedNear.PM, h0, tsum_zero]

lemma FSM.shift {f : Z4 → Mat} (hf : FSM f) (w : Z4) : FSM fun z => f (z + w) :=
  (hf.image fun z => z - w).subset fun z hz => ⟨z + w, hz, by simp⟩

lemma ntr_sub_eq (X Y : Mat) : ntr X - ntr Y = ntr (X - Y) := by simp [ntr, Matrix.trace_sub, mul_sub]

/-- `P_{f,g}(z) − P_{f,g}(z + e_κ) = P_{∂_κf, g}(z)`. -/
lemma PM_dk {f g : Z4 → Mat} (hf : FSM f) (κ : Fin 4) (z : Z4) :
    PM f g z - PM f g (z + ek κ) = PM (dk κ f) g z := by
  unfold PM VanishingMoments.dk
  have h1 : ∑' y, ntr (f y * g (y + (z + ek κ))) = ∑' y, ntr (f (y - ek κ) * g (y + z)) := by
    rw [← (Equiv.addRight (ek κ)).tsum_eq (fun y => ntr (f (y - ek κ) * g (y + z)))]
    refine tsum_congr fun y => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    congr 3; abel
  have hs2 : Summable fun y => ntr (f (y - ek κ) * g (y + z)) :=
    ((hf.shift (-ek κ)).summable_ntr fun y => g (y + z)).congr fun y => by rw [sub_eq_add_neg]
  rw [h1, ← (hf.summable_ntr _).tsum_sub hs2]
  exact tsum_congr fun y => by rw [ntr_sub_eq, sub_mul]

/-- `P_{f,g}(z + e_κ) − P_{f,g}(z) = P_{f, ∂⁺_κg}(z)`. -/
lemma PM_fd {f g : Z4 → Mat} (hf : FSM f) (κ : Fin 4) (z : Z4) :
    PM f g (z + ek κ) - PM f g z = PM f (fdM κ g) z := by
  unfold PM fdM
  rw [← (hf.summable_ntr _).tsum_sub (hf.summable_ntr _)]
  refine tsum_congr fun y => ?_
  rw [show y + (z + ek κ) = y + z + ek κ by abel, ntr_sub_eq, mul_sub]

/-- `Σ_z(∂_κk)(z)P(z) = Σ_zk(z)(P(z) − P(z + e_κ))`. -/
lemma sum_dk_mulC {P : Z4 → ℂ} (hP : FSC P) (k : Z4 → ℂ) (κ : Fin 4) :
    ∑' z, dk κ k z * P z = ∑' z, k z * (P z - P (z + ek κ)) := by
  have h1 : ∑' z, k (z - ek κ) * P z = ∑' z, k z * P (z + ek κ) := by
    rw [← (Equiv.addRight (ek κ)).tsum_eq (fun z => k (z - ek κ) * P z)]
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  have e1 : ∑' z, dk κ k z * P z = ∑' z, k z * P z - ∑' z, k (z - ek κ) * P z := by
    rw [← (hP.mul_left _).tsum_sub (hP.mul_left _)]
    exact tsum_congr fun z => by unfold VanishingMoments.dk; ring
  rw [e1, h1, ← (hP.mul_left _).tsum_sub ((hP.shift (ek κ)).mul_left _)]
  exact tsum_congr fun z => by ring

/-- **A difference moved to the left factor.** -/
theorem move_leftM {f g : Z4 → Mat} (hf : FSM f) (hg : FSM g) (k : Z4 → ℂ) (κ : Fin 4) :
    ∑' z, dk κ k z * PM f g z = ∑' z, k z * PM (dk κ f) g z := by
  rw [sum_dk_mulC (hf.PM hg)]
  exact tsum_congr fun z => by rw [PM_dk hf]

/-- **A difference moved to the right factor**, with the sign `−1`. -/
theorem move_rightM {f g : Z4 → Mat} (hf : FSM f) (hg : FSM g) (k : Z4 → ℂ) (κ : Fin 4) :
    ∑' z, dk κ k z * PM f g z = -∑' z, k z * PM f (fdM κ g) z := by
  rw [sum_dk_mulC (hf.PM hg), ← tsum_neg]
  exact tsum_congr fun z => by rw [← PM_fd hf]; ring

/-- **Four differences**, two moved to each factor. -/
theorem move_fourM {f g : Z4 → Mat} (hf : FSM f) (hg : FSM g) (F : Z4 → ℂ) (κ₀ κ₁ κ₂ κ₃ : Fin 4) :
    ∑' z, dk κ₀ (dk κ₁ (dk κ₂ (dk κ₃ F))) z * PM f g z =
      ∑' z, F z * PM (dk κ₁ (dk κ₀ f)) (fdM κ₃ (fdM κ₂ g)) z := by
  rw [move_leftM hf hg, move_leftM (hf.dk κ₀) hg, move_rightM ((hf.dk κ₀).dk κ₁) hg,
    move_rightM ((hf.dk κ₀).dk κ₁) (hg.fdM κ₂), neg_neg]

/-- **The bound of the bilinear term.** -/
theorem bilinear_boundM {f g : Z4 → Mat} {F : Z4 → ℂ} (S : Finset Z4) (hfS : ∀ y ∉ S, f y = 0)
    {δ CK a b₁ b₂ R : ℝ} (hδ : 0 < δ) (ha : ∀ y, ‖f y‖ ≤ a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (hF : ∀ z, ‖F z‖ ≤ CK * Real.exp (-δ * n1 z))
    (hg : ∀ y ∈ S, ∀ z, ‖g (y + z)‖ ≤ b₁ + b₂ * (if R ≤ n1 z then 1 else 0)) (hP : FSC (PM f g)) :
    ‖∑' z, F z * PM f g z‖ ≤
      CK * S.card * a * ∑' z, Real.exp (-δ * n1 z) * (b₁ + b₂ * (if R ≤ n1 z then 1 else 0)) := by
  have hCK : 0 ≤ CK := Decay.nonneg (f := F) (δ := δ) hF
  have ha0 : 0 ≤ a := (norm_nonneg _).trans (ha 0)
  have hw0 : ∀ z, 0 ≤ Real.exp (-δ * n1 z) * (b₁ + b₂ * (if R ≤ n1 z then 1 else 0)) := fun z =>
    mul_nonneg (Real.exp_pos _).le (by split_ifs <;> positivity)
  have hP_le : ∀ z, ‖PM f g z‖ ≤ S.card * a * (b₁ + b₂ * (if R ≤ n1 z then 1 else 0)) := by
    intro z
    unfold PM
    rw [tsum_eq_sum (s := S) fun y hy => by rw [hfS y hy, ntr_zero_mul']]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ y ∈ S, ‖ntr (f y * g (y + z))‖ ≤ ∑ y ∈ S, a * (b₁ + b₂ * (if R ≤ n1 z then 1 else 0)) := by
          refine Finset.sum_le_sum fun y hy => (norm_ntr_mul_op _ _).trans ?_
          exact mul_le_mul (ha y) (hg y hy z) (norm_nonneg _) ha0
      _ = S.card * a * (b₁ + b₂ * (if R ≤ n1 z then 1 else 0)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hsw : Summable fun z => Real.exp (-δ * n1 z) * (b₁ + b₂ * (if R ≤ n1 z then 1 else 0)) := by
    have hd : Decay δ 1 (fun z => Real.exp (-δ * n1 z)) := fun z => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), one_mul]
    have hs := summable_of_decay (E := ℝ) hd hδ
    refine (hs.mul_right (b₁ + b₂)).of_nonneg_of_le hw0 fun z => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    split_ifs <;> linarith
  have hterm : ∀ z, ‖F z * PM f g z‖ ≤
      CK * S.card * a * (Real.exp (-δ * n1 z) * (b₁ + b₂ * (if R ≤ n1 z then 1 else 0))) := fun z => by
    rw [norm_mul]
    calc ‖F z‖ * ‖PM f g z‖ ≤ CK * Real.exp (-δ * n1 z) *
          (S.card * a * (b₁ + b₂ * (if R ≤ n1 z then 1 else 0))) :=
          mul_le_mul (hF z) (hP_le z) (norm_nonneg _) (mul_nonneg hCK (Real.exp_pos _).le)
      _ = _ := by ring
  have hfa : (Function.support fun z => ‖F z * PM f g z‖).Finite := hP.subset fun z hz => by
    rw [Function.mem_support] at hz ⊢; intro h0; exact hz (by rw [h0, mul_zero, norm_zero])
  have hsum : Summable fun z => ‖F z * PM f g z‖ :=
    summable_of_ne_finset_zero (s := hfa.toFinset) fun b hb => by
      rw [Set.Finite.mem_toFinset, Function.mem_support, not_not] at hb; exact hb
  calc ‖∑' z, F z * PM f g z‖ ≤ ∑' z, ‖F z * PM f g z‖ := norm_tsum_le_tsum_norm hsum
    _ ≤ ∑' z, CK * S.card * a * (Real.exp (-δ * n1 z) * (b₁ + b₂ * (if R ≤ n1 z then 1 else 0))) :=
        Summable.tsum_le_tsum hterm hsum (hsw.mul_left _)
    _ = _ := tsum_mul_left

end RetainedNear
end CoreLean

end
