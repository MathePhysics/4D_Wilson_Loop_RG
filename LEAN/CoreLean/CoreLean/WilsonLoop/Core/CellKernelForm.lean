module

public import CoreLean.WilsonLoop.Core.PartialPolarisation
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The form of the kernel of a cell at an affine field — Core `lem:cell-energy`

The algebra of the step "The data of the affine field" of the proof of Core `lem:cell-energy`
(`Continuum Limit Drafts/BALABAN_CORE.tex`).  The kernel `K` of a cell (`IsCellKernel`) gives the
quadratic form `∑ ⟨B_μ(x), B_ν(y)⟩ K_{μν}(x, y)` of the fields on the bonds.  At a field which is
affine near the centre of the cell only the moments `∑ n_κ(x) n_λ(y) K_{μν}(x, y)` remain, up to
exponentially small errors: the terms with the constant part have a zeroth moment as a factor, and
the bonds far from the centre are suppressed by the decay.

## Main definitions

* `innerKernelForm K B B'`: the bilinear form of a two-point kernel, with the inner product of the
  values (upstream's `kernelForm` takes a bilinear form `b` and a kernel with values in `ℂ`).

## Main statements

* `IsCellKernel.norm_innerKernelForm_self_le`: the bound of the form at a field which is affine near
  the centre.
* `sum_sum_mul_trace_zoneField_eq`: for coefficients `T` on the bonds of `T^{(j)}` the form
  `∑_{b,b'} T(b, b') Tr B(b) B'(b')` at real fields is `N` times the form of the kernel
  `partialKernel T p` at the fields read about `p`.

## References

* Core `lem:cell-energy`, the proof, "The data of the affine field".
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Polarisation

variable {n : ℕ} [NeZero n] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **The bilinear form of a two-point kernel** at the fields `B`, `B'` on the positive bonds of
the torus with values in a Euclidean space: `∑ ⟨B_μ(x), B'_ν(y)⟩ K_{μν}(x, y)`. -/
def innerKernelForm (K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → V)
    (B B' : Fin 4 → (Fin 4 → ZMod n) → W) : V :=
  ∑ μ, ∑ ν, ∑ x, ∑ y, ⟪B μ x, B' ν y⟫ • K μ ν x y

variable {K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → V}

/-- The kernel form in Core `lem:cell-energy` is additive in the left field. -/
theorem innerKernelForm_add_left (B₁ B₂ B' : Fin 4 → (Fin 4 → ZMod n) → W) :
    innerKernelForm K (B₁ + B₂) B' = innerKernelForm K B₁ B' + innerKernelForm K B₂ B' := by
  simp only [innerKernelForm, Pi.add_apply, inner_add_left, add_smul, sum_add_distrib]

/-- The kernel form in Core `lem:cell-energy` is additive in the right field. -/
theorem innerKernelForm_add_right (B B₁ B₂ : Fin 4 → (Fin 4 → ZMod n) → W) :
    innerKernelForm K B (B₁ + B₂) = innerKernelForm K B B₁ + innerKernelForm K B B₂ := by
  simp only [innerKernelForm, Pi.add_apply, inner_add_right, add_smul, sum_add_distrib]

/-- The form is at most `16 n⁸ b b' e` if `‖B‖ ≤ b`, `‖B'‖ ≤ b'`, and `‖K‖ ≤ e` where `B` and `B'`
do not vanish. -/
theorem norm_innerKernelForm_le {B B' : Fin 4 → (Fin 4 → ZMod n) → W} {b b' e : ℝ} (he : 0 ≤ e)
    (hB : ∀ μ x, ‖B μ x‖ ≤ b) (hB' : ∀ μ x, ‖B' μ x‖ ≤ b')
    (hK : ∀ μ ν x y, B μ x ≠ 0 → B' ν y ≠ 0 → ‖K μ ν x y‖ ≤ e) :
    ‖innerKernelForm K B B'‖ ≤ 16 * (n : ℝ) ^ 8 * (b * b' * e) := by
  have hb := (norm_nonneg _).trans (hB 0 0)
  have hb' := (norm_nonneg _).trans (hB' 0 0)
  have h : ∀ μ ν x y, ‖⟪B μ x, B' ν y⟫ • K μ ν x y‖ ≤ b * b' * e := fun μ ν x y ↦ by
    by_cases h₀ : B μ x = 0
    · rw [h₀, inner_zero_left, zero_smul, norm_zero]; positivity
    by_cases h₁ : B' ν y = 0
    · rw [h₁, inner_zero_right, zero_smul, norm_zero]; positivity
    rw [norm_smul]
    exact mul_le_mul ((norm_inner_le_norm _ _).trans (mul_le_mul (hB _ _) (hB' _ _)
      (norm_nonneg _) hb)) (hK μ ν x y h₀ h₁) (norm_nonneg _) (by positivity)
  refine (norm_sum_le_of_le _ fun μ _ ↦ norm_sum_le_of_le _ fun ν _ ↦ norm_sum_le_of_le _
    fun x _ ↦ norm_sum_le_of_le _ fun y _ ↦ h μ ν x y).trans (le_of_eq ?_)
  simp only [sum_const, card_univ, Fintype.card_fin, Fintype.card_pi, ZMod.card, prod_const,
    nsmul_eq_mul]
  push_cast
  ring

namespace IsCellKernel

variable {C δ : ℝ}

/-- **The zeroth moments of the kernel of a cell vanish** up to an exponentially small error, for a
kernel with values in a normed space. -/
theorem norm_sum_left_le (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ) (μ ν : Fin 4)
    (y : Fin 4 → ZMod n) : ‖∑ x, K μ ν x y‖ ≤
      8 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2)))) := by
  obtain ⟨φ, hφ, hφT⟩ := exists_dual_vector'' ℝ (∑ x, K μ ν x y)
  have hT := (h.comp hφ).abs_sum_le hn hδ μ ν y
  rw [← map_sum, hφT] at hT
  simpa using hT

/-- **The form of the kernel of a cell at an affine field** (Core `lem:cell-energy`, the proof, "The
data of the affine field"): at `B_μ(x) = g_μ + ∑_κ n_κ(x) F_{κμ}` only the moments
`∑ n_κ(x) n_λ(y) K_{μν}(x, y)` remain, the terms with `g` have a zeroth moment as a factor. -/
theorem norm_innerKernelForm_affine_le (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ) {τ : ℝ}
    (hτ : ∀ μ κ ν l, ‖pairMoment K μ κ ν l‖ ≤ τ) {g : Fin 4 → W} {F : Fin 4 → Fin 4 → W} {b : ℝ}
    (hg : ∀ μ, ‖g μ‖ ≤ n * b) (hF : ∀ κ μ, ‖F κ μ‖ ≤ b) :
    ‖innerKernelForm K (fun μ x ↦ g μ + ∑ κ, (nc x κ : ℝ) • F κ μ)
        fun μ x ↦ g μ + ∑ κ, (nc x κ : ℝ) • F κ μ‖ ≤
      b ^ 2 * (256 * τ + 1152 * ((n : ℝ) + 2) ^ 14 *
        (C * Real.exp (-δ * ((n : ℝ) / 2 - 2)))) := by
  have hb : 0 ≤ b := (norm_nonneg _).trans (hF 0 0)
  have hτ₀ : 0 ≤ τ := (norm_nonneg _).trans (hτ 0 0 0 0)
  have hC := h.nonneg
  set D := C * Real.exp (-δ * ((n : ℝ) / 2 - 2))
  have hD : 0 ≤ D := by positivity
  set e₀ := 8 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 * D)
  have he₀ : 0 ≤ e₀ := by positivity
  have hz : ∀ μ ν y, ‖∑ x, K μ ν x y‖ ≤ e₀ := h.norm_sum_left_le hn hδ
  have he : e₀ = 8 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 * D) := rfl
  clear_value e₀
  have hnc : ∀ (x : Fin 4 → ZMod n) κ, |(nc x κ : ℝ)| ≤ n := fun x κ ↦
    (Polarisation.abs_nc_le x κ).trans (half_le_self n.cast_nonneg)
  -- the four kinds of terms
  have hinner : ∀ (v w : W) (s t : ℝ), ‖v‖ ≤ s → ‖w‖ ≤ t → |⟪v, w⟫| ≤ s * t := fun v w s t hv hw ↦
    (abs_real_inner_le_norm v w).trans (mul_le_mul hv hw (norm_nonneg _) ((norm_nonneg _).trans hv))
  have h₀ : ∀ μ ν, ∀ w : (Fin 4 → ZMod n) → ℝ, (∀ y, |w y| ≤ n) →
      ‖∑ x, ∑ y, w y • K μ ν x y‖ ≤ (n : ℝ) ^ 4 * (n * e₀) := fun μ ν w hw ↦ by
    rw [sum_comm]
    simp only [← smul_sum]
    refine (norm_sum_le_of_le _ fun y _ ↦ (norm_smul_le _ _).trans
      (mul_le_mul (hw y) (hz μ ν y) (norm_nonneg _) n.cast_nonneg)).trans
      (le_of_eq ?_)
    simp [ZMod.card]
  have h₀' : ∀ μ ν, ∀ w : (Fin 4 → ZMod n) → ℝ, (∀ y, |w y| ≤ n) →
      ‖∑ x, ∑ y, w x • K μ ν x y‖ ≤ (n : ℝ) ^ 4 * (n * e₀) := fun μ ν w hw ↦ by
    rw [sum_comm]
    simp only [h.symm μ ν]
    exact h₀ ν μ w hw
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 (NeZero.pos n)
  have key : ∀ μ ν, ‖∑ x, ∑ y, ⟪g μ + ∑ κ, (nc x κ : ℝ) • F κ μ,
      g ν + ∑ κ, (nc y κ : ℝ) • F κ ν⟫ • K μ ν x y‖ ≤
        b ^ 2 * (16 * τ + 9 * ((n : ℝ) ^ 7 * e₀)) := fun μ ν ↦ by
    have e : ∑ x, ∑ y, ⟪g μ + ∑ κ, (nc x κ : ℝ) • F κ μ,
        g ν + ∑ κ, (nc y κ : ℝ) • F κ ν⟫ • K μ ν x y =
        ⟪g μ, g ν⟫ • ∑ x, ∑ y, (1 : ℝ) • K μ ν x y +
        ∑ l, ⟪g μ, F l ν⟫ • ∑ x, ∑ y, (nc y l : ℝ) • K μ ν x y +
        ∑ κ, ⟪F κ μ, g ν⟫ • ∑ x, ∑ y, (nc x κ : ℝ) • K μ ν x y +
        ∑ κ, ∑ l, ⟪F κ μ, F l ν⟫ • pairMoment K μ κ ν l := by
      have swap : ∀ f : Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → V,
          ∑ l, ∑ x, ∑ y, f l x y = ∑ x, ∑ y, ∑ l, f l x y := fun f ↦ by
        rw [sum_comm]
        exact sum_congr rfl fun x _ ↦ sum_comm
      simp only [pairMoment, smul_sum, swap]
      simp only [← sum_add_distrib]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
      have : ⟪g μ + ∑ κ, (nc x κ : ℝ) • F κ μ, g ν + ∑ κ, (nc y κ : ℝ) • F κ ν⟫ =
          ⟪g μ, g ν⟫ * 1 + ∑ l, ⟪g μ, F l ν⟫ * (nc y l : ℝ) + ∑ κ, ⟪F κ μ, g ν⟫ * (nc x κ : ℝ) +
            ∑ κ, ∑ l, ⟪F κ μ, F l ν⟫ * ((nc x κ : ℝ) * (nc y l : ℝ)) := by
        rw [inner_add_left, inner_add_right, inner_add_right, ← add_assoc]
        simp only [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
        congr 1
        · congr 1
          · rw [mul_one]
            exact congrArg _ (sum_congr rfl fun _ _ ↦ mul_comm _ _)
          · exact sum_congr rfl fun _ _ ↦ mul_comm _ _
        · rw [sum_comm]
          exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
      rw [this]
      simp only [add_smul, sum_smul, mul_smul]
    have t₀ : ‖⟪g μ, g ν⟫ • ∑ x, ∑ y, (1 : ℝ) • K μ ν x y‖ ≤
        n * b * (n * b) * ((n : ℝ) ^ 4 * (n * e₀)) := (norm_smul_le _ _).trans
      (mul_le_mul (hinner _ _ _ _ (hg μ) (hg ν)) (h₀ μ ν (fun _ ↦ 1) (by simpa using hn1))
        (norm_nonneg _) (by positivity))
    have t₁ : ‖∑ l, ⟪g μ, F l ν⟫ • ∑ x, ∑ y, (nc y l : ℝ) • K μ ν x y‖ ≤
        4 * (n * b * b * ((n : ℝ) ^ 4 * (n * e₀))) :=
      (norm_sum_le_of_le _ fun l _ ↦ (norm_smul_le _ _).trans (mul_le_mul
        (hinner _ _ _ _ (hg μ) (hF l ν)) (h₀ μ ν (fun y ↦ nc y l) fun y ↦ hnc y l)
        (norm_nonneg _) (by positivity))).trans (by simp)
    have t₂ : ‖∑ κ, ⟪F κ μ, g ν⟫ • ∑ x, ∑ y, (nc x κ : ℝ) • K μ ν x y‖ ≤
        4 * (b * (n * b) * ((n : ℝ) ^ 4 * (n * e₀))) :=
      (norm_sum_le_of_le _ fun κ _ ↦ (norm_smul_le _ _).trans (mul_le_mul
        (hinner _ _ _ _ (hF κ μ) (hg ν)) (h₀' μ ν (fun x ↦ nc x κ) fun x ↦ hnc x κ)
        (norm_nonneg _) (by positivity))).trans (by simp)
    have t₃ : ‖∑ κ, ∑ l, ⟪F κ μ, F l ν⟫ • pairMoment K μ κ ν l‖ ≤ 4 * (4 * (b * b * τ)) :=
      (norm_sum_le_of_le _ fun κ _ ↦ norm_sum_le_of_le _ fun l _ ↦ (norm_smul_le _ _).trans
        (mul_le_mul (hinner _ _ _ _ (hF κ μ) (hF l ν)) (hτ μ κ ν l) (norm_nonneg _)
          (by positivity))).trans (by simp)
    rw [e]
    refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add t₀ t₁)) t₂)) t₃)).trans ?_
    have : 0 ≤ b ^ 2 * (n : ℝ) ^ 6 * e₀ * (n - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.2 hn1)
    linear_combination 8 * this
  refine (norm_sum_le_of_le _ fun μ _ ↦ norm_sum_le_of_le _ fun ν _ ↦ key μ ν).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, he]
  have h₇ : ((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 11 ≤ ((n : ℝ) + 2) ^ 14 := by
    rw [show 14 = 3 + 11 from rfl, pow_add _ 3 11]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ n.cast_nonneg (by linarith) _) (by positivity)
  have := mul_le_mul_of_nonneg_left h₇ (show 0 ≤ 1152 * b ^ 2 * D by positivity)
  push_cast
  linear_combination this

/-- **The form of the kernel of a cell at a field which is affine near the centre** (Core
`lem:cell-energy`, the proof, "The data of the affine field"): the bonds with a coordinate beyond
`s` contribute a factor `e^{−δ s}`, by (Dec). -/
theorem norm_innerKernelForm_self_le (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ) {τ : ℝ}
    (hτ : ∀ μ κ ν l, ‖pairMoment K μ κ ν l‖ ≤ τ) {B : Fin 4 → (Fin 4 → ZMod n) → W}
    {g : Fin 4 → W} {F : Fin 4 → Fin 4 → W} {b s : ℝ} (hB : ∀ μ x, ‖B μ x‖ ≤ n * b)
    (hg : ∀ μ, ‖g μ‖ ≤ n * b) (hF : ∀ κ μ, ‖F κ μ‖ ≤ b)
    (hs : ∀ μ x, (∀ i, |(nc x i : ℝ)| ≤ s) → B μ x = g μ + ∑ κ, (nc x κ : ℝ) • F κ μ) :
    ‖innerKernelForm K B B‖ ≤ b ^ 2 * (256 * τ + 1152 * ((n : ℝ) + 2) ^ 14 *
      (C * Real.exp (-δ * ((n : ℝ) / 2 - 2))) + 576 * (n : ℝ) ^ 10 * (C * Real.exp (-δ * s))) := by
  have hb : 0 ≤ b := (norm_nonneg _).trans (hF 0 0)
  have hC := h.nonneg
  set A : Fin 4 → (Fin 4 → ZMod n) → W := fun μ x ↦ g μ + ∑ κ, (nc x κ : ℝ) • F κ μ
  have hA : ∀ μ x, ‖A μ x‖ ≤ n * (5 * b) := fun μ x ↦ by
    refine (norm_add_le_of_le (hg μ) (norm_sum_le_of_le _ fun κ _ ↦ (norm_smul_le _ _).trans
      (mul_le_mul ((Polarisation.abs_nc_le x κ).trans (half_le_self n.cast_nonneg)) (hF κ μ)
        (norm_nonneg _) n.cast_nonneg))).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  have hD : ∀ μ x, ‖(B - A) μ x‖ ≤ n * (6 * b) := fun μ x ↦
    ((norm_sub_le _ _).trans (add_le_add (hB μ x) (hA μ x))).trans_eq (by ring)
  -- the kernel where the difference does not vanish
  have hfar : ∀ μ x, (B - A) μ x ≠ 0 → ∃ i, s < |(nc x i : ℝ)| := fun μ x hx ↦ by
    by_contra! H
    exact hx (sub_eq_zero.2 (hs μ x H))
  have hK : ∀ μ ν x y, (B - A) μ x ≠ 0 → ‖K μ ν x y‖ ≤ C * Real.exp (-δ * s) := fun μ ν x y hx ↦ by
    obtain ⟨i, hi⟩ := hfar μ x hx
    refine (h.norm_le μ ν x y i 0).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
    exact mul_le_mul_of_nonpos_left (hi.le.trans (le_add_of_nonneg_right (abs_nonneg _)))
      (neg_nonpos.2 hδ)
  have he : 0 ≤ C * Real.exp (-δ * s) := by positivity
  have h₁ := norm_innerKernelForm_le he hD hB fun μ ν x y hx _ ↦ hK μ ν x y hx
  have h₂ := norm_innerKernelForm_le (K := K) he hA hD fun μ ν x y _ hy ↦ by
    rw [h.symm]
    exact hK ν μ y x hy
  have h₃ := h.norm_innerKernelForm_affine_le hn hδ hτ hg hF
  have e : innerKernelForm K B B =
      innerKernelForm K A A + innerKernelForm K A (B - A) + innerKernelForm K (B - A) B := by
    rw [← innerKernelForm_add_right, add_sub_cancel, ← innerKernelForm_add_left, add_sub_cancel]
  rw [e]
  refine (norm_add_le_of_le (norm_add_le_of_le h₃ h₂) h₁).trans (le_of_eq ?_)
  ring

end IsCellKernel

/-! ### The coefficients on the bonds of `T^{(j)}` -/

section Chart

open RetainedSmallField Lattices SequenceIndex SequenceAverages MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : SeqDom} {hG : G.LieInput}
  {Q : PairSetting hG S} {j : ℕ} {hj : j ≤ S.k}

/-- **The form of the coefficients on the bonds of `T^{(j)}` at real fields** is `N` times the form
of the kernel about `p` (Core `def:polarisation`(ii), `Tr XY = N ⟨X, Y⟩`). -/
theorem sum_sum_mul_trace_zoneField_eq
    (T : LBond (zoneT S Q Set.univ j hj) → LBond (zoneT S Q Set.univ j hj) → ℂ)
    (p : Site (nn (hS S) S.mT S.k j))
    (B B' : Fin 4 × Site (nn (hS S) S.mT S.k j) → GaugeGroup.LieSpace hG) :
    ∑ b, ∑ b', T b b' * Matrix.trace
        ((zoneField S Q hj rfl B b : Matrix (Fin N) (Fin N) ℂ) *
          (zoneField S Q hj rfl B' b' : Matrix (Fin N) (Fin N) ℂ)) =
      N * innerKernelForm (partialKernel T p) (fun μ x ↦ B (μ, x + p)) fun μ x ↦ B' (μ, x + p) := by
  have key (f : LBond (zoneT S Q Set.univ j hj) → ℂ) :
      ∑ b, f b = ∑ μ, ∑ x, f (zoneBond S Q hj (x + p) μ) := by
    rw [← (zoneBondEquiv S Q hj).sum_comp, Fintype.sum_prod_type]
    exact sum_congr rfl fun μ _ ↦ (Fintype.sum_equiv (Equiv.addRight p) _ _ fun _ ↦ rfl).symm
  rw [key]
  simp only [key fun b' ↦ T _ b' * _, zoneField_zoneBond, GaugeGroup.LieSpace.coe_toLieC,
    GaugeGroup.LieSpace.trace_val_mul_val, innerKernelForm, mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun ν _ ↦ sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
  simp only [partialKernel, Complex.real_smul]
  push_cast
  ring_nf
  rfl

end Chart

end WilsonLoop

end CoreLean
