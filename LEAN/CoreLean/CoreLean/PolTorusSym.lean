module

public import CoreLean.PolTorusWard
public import CoreLean.PolarisationSym

@[expose] public section

/-! # `prop:polarisation`(iv) on the torus: the moments under the signed permutations

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(iv), "The symmetries": "We substitute `y = rx + s`, a
bijection of `T^{(j)}`. Where `|n(y)|_∞ < ½N − 2`, `n(x) = r^{−1}(n(y) − s/a_j)` … the other `y` contribute an `ε`."

On the torus the isometry `x ↦ rx + s` is `rT` (an equivalence of `(ℤ/n)⁴`), the reduction of the map `rmap` of `ℤ⁴`. A
kernel with `K_{μν}(x) = ε_με_νK_{πμ,πν}(rx + s)` satisfies
`Σ_xK_{μν}(x)g(n(x)) = ε_με_νΣ_yK_{πμ,πν}(y)g(n(r^{−1}(y − s)))` (`sum_rT`), and `n(r^{−1}(y − s)) = rmap^{−1}(n(y))`
at the interior points `y`, `2|n(y)|_∞ + 4 ⩽ n` (`nc_rT_symm`). So the moments transform as on `ℤ⁴` (`m1_sym`, `m2_sym`)
up to the sum over the other points (`m1_sym_torus`, `m2_sym_torus`), bounded by the boundary mass
`bmass K μ ν = Σ_{y not interior}|K_{μν}(y)|` times `2(n + 1)²`.
* `rT`, `rT_symm_apply`, `Interior`, `bmass`, `nc_rT_symm`, `sum_rT`, `sym_torus`, `m1_sym_torus`, `m2_sym_torus`. -/

open Finset

noncomputable section

namespace CoreLean
namespace Polarisation

variable {n : ℕ} [NeZero n]

/-- The isometry `x ↦ rx + s` of the torus, `(rx)_{πκ} = ε_κx_κ`. -/
def rT (ε : Fin 4 → ℤ) (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) :
    (Fin 4 → ZMod n) ≃ (Fin 4 → ZMod n) where
  toFun x := fun i => (ε (π.symm i) : ZMod n) * x (π.symm i) + (s i : ZMod n)
  invFun y := fun κ => (ε κ : ZMod n) * (y (π κ) - (s (π κ) : ZMod n))
  left_inv x := by
    funext κ
    simp only [Equiv.symm_apply_apply, add_sub_cancel_right, ← mul_assoc]
    have : ((ε κ : ZMod n)) * (ε κ : ZMod n) = 1 := by rw [← Int.cast_mul, sign_sq hε, Int.cast_one]
    rw [this, one_mul]
  right_inv y := by
    funext i
    simp only [Equiv.apply_symm_apply, ← mul_assoc]
    have : ((ε (π.symm i) : ZMod n)) * (ε (π.symm i) : ZMod n) = 1 := by
      rw [← Int.cast_mul, sign_sq hε, Int.cast_one]
    rw [this, one_mul, sub_add_cancel]

omit [NeZero n] in
lemma rT_symm_apply {ε : Fin 4 → ℤ} (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ)
    (y : Fin 4 → ZMod n) (κ : Fin 4) :
    (rT ε hε π s).symm y κ = (ε κ : ZMod n) * (y (π κ) - (s (π κ) : ZMod n)) := rfl

/-- The interior points: `2|n(y)|_∞ + 4 ⩽ n`. -/
def Interior (y : Fin 4 → ZMod n) : Prop := ∀ i, 2 * |nc y i| + 4 ≤ (n : ℤ)

open Classical in
/-- The boundary mass of a kernel. -/
def bmass (K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → ℝ) (μ ν : Fin 4) : ℝ :=
  ∑ y, if Interior y then 0 else |K μ ν y|

/-- **At the interior points the representative of `r^{−1}(y − s)` is `rmap^{−1}(n(y))`.** -/
lemma nc_rT_symm {ε : Fin 4 → ℤ} (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) {s : Fin 4 → ℤ} (hs : ∀ i, |s i| ≤ 1)
    {y : Fin 4 → ZMod n} (hy : Interior y) : nc ((rT ε hε π s).symm y) = (rmap ε hε π s).symm (nc y) := by
  funext κ
  have hw : |(rmap ε hε π s).symm (nc y) κ| ≤ |nc y (π κ)| + 1 := by
    simp only [rmap, Equiv.coe_fn_symm_mk]
    rw [abs_mul]
    rcases hε κ with h | h <;> rw [h] <;> simp only [abs_one, abs_neg, one_mul] <;>
      linarith [abs_sub (nc y (π κ)) (s (π κ)), hs (π κ)]
  have hyi := hy (π κ)
  refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ⟨?_, ?_⟩⟩
  · rw [rT_symm_apply]
    simp only [rmap, Equiv.coe_fn_symm_mk]
    push_cast
    rw [show ((nc y (π κ) : ℤ) : ZMod n) = y (π κ) from ZMod.coe_valMinAbs _]
  · have := neg_abs_le ((rmap ε hε π s).symm (nc y) κ); linarith
  · have := le_abs_self ((rmap ε hε π s).symm (nc y) κ); linarith

variable (K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → ℝ)

/-- **The substitution `y = rx + s`** in a sum over the torus. -/
lemma sum_rT {ε : Fin 4 → ℤ} (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) (s : Fin 4 → ℤ) (μ ν : Fin 4)
    (hsym : ∀ x, K μ ν x = ε μ * ε ν * K (π μ) (π ν) (rT ε hε π s x)) (g : (Fin 4 → ZMod n) → ℝ) :
    ∑ x, K μ ν x * g x = ε μ * ε ν * ∑ y, K (π μ) (π ν) y * g ((rT ε hε π s).symm y) := by
  rw [Finset.mul_sum]
  rw [← (rT ε hε π s).sum_comp (fun y => (ε μ : ℝ) * ε ν * (K (π μ) (π ν) y * g ((rT ε hε π s).symm y)))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Equiv.symm_apply_apply, hsym x]; ring

/-- **The substitution up to the boundary.** -/
theorem sym_torus {ε : Fin 4 → ℤ} (hε : IsSign ε) (π : Equiv.Perm (Fin 4)) {s : Fin 4 → ℤ} (hs : ∀ i, |s i| ≤ 1)
    (μ ν : Fin 4) (hsym : ∀ x, K μ ν x = ε μ * ε ν * K (π μ) (π ν) (rT ε hε π s x))
    (g : (Fin 4 → ℤ) → ℝ) {c : ℝ}
    (hg : ∀ y : Fin 4 → ZMod n, ¬ Interior y → |g (nc ((rT ε hε π s).symm y)) - g ((rmap ε hε π s).symm (nc y))| ≤ c) :
    |∑ x, K μ ν x * g (nc x) - ε μ * ε ν * ∑ y, K (π μ) (π ν) y * g ((rmap ε hε π s).symm (nc y))| ≤
      c * bmass K (π μ) (π ν) := by
  classical
  rw [sum_rT K hε π s μ ν hsym (fun x => g (nc x)), ← mul_sub, ← Finset.sum_sub_distrib, abs_mul]
  have hεε : |((ε μ : ℝ) * ε ν)| = 1 := by
    rw [abs_mul]
    rcases hε μ with h | h <;> rcases hε ν with h' | h' <;> rw [h, h'] <;> norm_num
  rw [hεε, one_mul, bmass, Finset.mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
  rw [← mul_sub, abs_mul]
  by_cases hy : Interior y
  · simp only [nc_rT_symm hε π hs hy, sub_self, abs_zero, mul_zero, hy, ↓reduceIte, le_refl]
  · simp only [hy, ↓reduceIte]
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hg y hy) (abs_nonneg _)

end Polarisation
end CoreLean

end
