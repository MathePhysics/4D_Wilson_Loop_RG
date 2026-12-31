module

public import CoreLean.PolTorusMoments
public import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# The moments of a two-point kernel with a Ward identity — Core `lem:cell-energy`, "The moments"

The second derivative at the trivial data of the terms of one cell, less the counterterm, has a
kernel `K_{μν}(x, y)` on the pairs of bonds `⟨x, x + e_μ⟩`, `⟨y, y + e_ν⟩` of the lattice
`T^{(j)} = (ℤ/n)⁴`.  It is not invariant under the translations: it decays from the centre `0` of
the cell.  The proof of Core `lem:cell-energy` (`Continuum Limit Drafts/BALABAN_CORE.tex`) shows
that its moments

`T_{μκ,νλ} = ∑_{x,y} n_κ(x) n_λ(y) K_{μν}(x, y)`

vanish up to an exponentially small error, `n(x) ∈ (−n/2, n/2]⁴` the representative of `x`.  This is
the step "The moments" of that proof, for a kernel with values in a normed space.

## Main definitions

* `IsCellKernel K C δ`: the properties (W), (S), (Perm), (Dec) of the kernel of a cell: the Ward
  identity, the symmetry, the invariance under the permutations of the coordinates and the decay
  `‖K_{μν}(x, y)‖ ≤ C e^{−δ(|n(x)|_∞ + |n(y)|_∞)}`.
* `pairMoment K μ κ ν l`: the moment `T_{μκ,νλ}`.

## Main statements

* `IsCellKernel.norm_pairMoment_le`: if the second moments in the difference,
  `∑_{x,y} n_κ(y − x) n_λ(y − x) K_{μν}(x, y)`, are at most `η`, the moments `T` are at most
  `η + 10 (n + 2)¹³ C e^{−δ(n/2 − 2)}`.  In the Core `η` comes from (P), the sum over the
  translations of the grid, and the coefficient `β_j`.

## Implementation notes

* The Ward identities cut at the seam of the torus are those of upstream's `prop:polarisation`(iv)
  (`Polarisation.seam_bound`, `ward_lin`, `ward_quad`), for the kernel in the first argument at a
  fixed second argument.
* **The algebra.**  `T` is antisymmetric in `(μ, κ)` and in `(ν, λ)`, and
  `T_{μκ,νλ} + T_{μλ,νκ} = 0`, up to errors.  The Core concludes `T = c_T ε_{μκνλ}` and removes
  `c_T` by a transposition.  Here a component with four different indices is removed directly by the
  transposition of `μ` and `κ`, and one with a repeated index by the antisymmetries.

## References

* Core `lem:cell-energy` and its proof, `prop:polarisation`(iii), (iv).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Polarisation

variable {n : ℕ} [NeZero n] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The properties of the kernel of a cell** (Core `lem:cell-energy`, the proof, "The kernel of
the cell"): for a kernel `K_{μν}(x, y)` on the pairs of positive bonds `⟨x, x + e_μ⟩`,
`⟨y, y + e_ν⟩` of `(ℤ/n)⁴`, with the centre of the cell at `0`, the constant `C` and the rate
`δ`. -/
structure IsCellKernel (K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → V)
    (C δ : ℝ) : Prop where
  /-- (W) `∑_c K(c, c') (dλ)(c) = 0` for every real function `λ` of the sites. -/
  ward : ∀ ν y (lam : (Fin 4 → ZMod n) → ℝ),
    ∑ x, ∑ μ, (lam (x + Pi.single μ 1) - lam x) • K μ ν x y = 0
  /-- (S) The kernel is symmetric. -/
  symm : ∀ μ ν x y, K μ ν x y = K ν μ y x
  /-- (Perm) The kernel is invariant under the permutations of the coordinates. -/
  perm : ∀ (σ : Equiv.Perm (Fin 4)) μ ν x y,
    K (σ μ) (σ ν) (x ∘ σ.symm) (y ∘ σ.symm) = K μ ν x y
  /-- (Dec) The kernel decays from the centre in both arguments. -/
  norm_le : ∀ μ ν x y i k,
    ‖K μ ν x y‖ ≤ C * Real.exp (-δ * (|(nc x i : ℝ)| + |(nc y k : ℝ)|))

/-- **The moments `T_{μκ,νλ} = ∑_{x,y} n_κ(x) n_λ(y) K_{μν}(x, y)`** of a two-point kernel (Core
`lem:cell-energy`, the proof, "The moments"). -/
def pairMoment (K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → V) (μ κ ν l : Fin 4) :
    V :=
  ∑ x, ∑ y, ((nc x κ : ℝ) * (nc y l : ℝ)) • K μ ν x y

namespace IsCellKernel

variable {K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → V} {C δ : ℝ}

/-- The constant of a decaying kernel is nonnegative. -/
theorem nonneg (h : IsCellKernel K C δ) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h.norm_le 0 0 0 0 0 0)) (Real.exp_pos _)

/-- A functional of norm at most one of the kernel of a cell is a real kernel of a cell. -/
theorem comp (h : IsCellKernel K C δ) {φ : V →L[ℝ] ℝ} (hφ : ‖φ‖ ≤ 1) :
    IsCellKernel (fun μ ν x y ↦ φ (K μ ν x y)) C δ where
  ward ν y lam := by simpa using congrArg φ (h.ward ν y lam)
  symm μ ν x y := by rw [h.symm]
  perm σ μ ν x y := by rw [h.perm]
  norm_le μ ν x y i k :=
    (φ.le_of_opNorm_le hφ _).trans (by rw [one_mul]; exact h.norm_le μ ν x y i k)

/-- A multiple of the kernel of a cell is the kernel of a cell. -/
theorem smul (h : IsCellKernel K C δ) (r : ℝ) :
    IsCellKernel (fun μ ν x y ↦ r • K μ ν x y) (‖r‖ * C) δ where
  ward ν y lam := by
    simp_rw [smul_comm _ r, ← Finset.smul_sum, h.ward ν y lam, smul_zero]
  symm μ ν x y := by rw [h.symm]
  perm σ μ ν x y := by rw [h.perm]
  norm_le μ ν x y i k := by
    rw [norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.norm_le μ ν x y i k) (norm_nonneg r)

/-- The kernel of a cell with a constant `C` and a rate `δ` is one with a larger constant and a
smaller rate. -/
theorem mono (h : IsCellKernel K C δ) {C' δ' : ℝ} (hC : C ≤ C') (hδ : δ' ≤ δ) :
    IsCellKernel K C' δ' where
  __ := h
  norm_le μ ν x y i k := by
    refine (h.norm_le μ ν x y i k).trans (mul_le_mul hC (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le (h.nonneg.trans hC))
    have : 0 ≤ |(nc x i : ℝ)| + |(nc y k : ℝ)| := by positivity
    nlinarith

/-- `T` is symmetric under the exchange of its pairs of indices, by (S). -/
theorem pairMoment_swap (h : IsCellKernel K C δ) (μ κ ν l : Fin 4) :
    pairMoment K ν l μ κ = pairMoment K μ κ ν l := by
  simp only [pairMoment]
  rw [sum_comm]
  exact sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ by rw [h.symm μ ν x y, mul_comm]

/-- `T` is invariant under the permutations of the coordinates, by (Perm). -/
theorem pairMoment_perm (h : IsCellKernel K C δ) (σ : Equiv.Perm (Fin 4)) (μ κ ν l : Fin 4) :
    pairMoment K (σ μ) (σ κ) (σ ν) (σ l) = pairMoment K μ κ ν l := by
  simp only [pairMoment]
  refine (Fintype.sum_equiv (σ.arrowCongr (.refl _)) _ _ fun x ↦ ?_).symm
  refine Fintype.sum_equiv (σ.arrowCongr (.refl _)) _ _ fun y ↦ ?_
  have e : ∀ z : Fin 4 → ZMod n, σ.arrowCongr (.refl _) z = z ∘ σ.symm := fun z ↦ rfl
  rw [e, e, h.perm]
  simp [nc]

/-! ### The moments in the first argument -/

section Real

variable {K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → (Fin 4 → ZMod n) → ℝ}

/-- The boundary mass in the first argument. -/
theorem bmass_le (h : IsCellKernel K C δ) (hδ : 0 ≤ δ) (ν : Fin 4) (y : Fin 4 → ZMod n)
    (μ ρ : Fin 4) :
    bmass (fun _ ρ x ↦ K ρ ν x y) μ ρ ≤ (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2))) := by
  refine bmass_le_decay _ hδ (fun _ ρ x i ↦ (h.norm_le ρ ν x y i 0).trans ?_) μ ρ
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) h.nonneg
  nlinarith [abs_nonneg (nc y 0 : ℝ)]

/-- **The Ward sum of a monomial of degree at most two in the first argument is a seam error.** -/
theorem abs_ward_le (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ) (ν : Fin 4)
    (y : Fin 4 → ZMod n) {p : (Fin 4 → ℤ) → ℝ}
    (hp : ∀ m : Fin 4 → ℤ, (∀ i, |((m i : ℤ) : ℝ)| ≤ (n : ℝ) / 2 + 1) →
      |p m| ≤ ((n : ℝ) + 2) ^ 3) (μ : Fin 4) :
    |Polarisation.ward (boxS n) (toZ fun _ ρ x ↦ K ρ ν x y) μ p| ≤
      8 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2)))) := by
  refine (seam_bound _ hn μ (fun lam ↦ ?_) p (c := 2 * ((n : ℝ) + 2) ^ 3) (by positivity)
    fun x ρ _ ↦ ?_).trans ?_
  · simpa only [smul_eq_mul, mul_comm] using h.ward ν y lam
  · refine (abs_sub _ _).trans ?_
    have h₁ := hp _ fun i ↦ coord_add_single_le x ρ i
    have h₂ := hp _ fun i ↦ (abs_nc_le (x + Pi.single ρ 1) i).trans (by linarith)
    linarith
  · refine (mul_le_mul_of_nonneg_left (sum_le_sum fun ρ _ ↦ h.bmass_le hδ ν y μ ρ)
      (by positivity)).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring

/-- **The zeroth moments in the first argument are seam errors** (Core `lem:cell-energy`: (W) with
`λ = n_μ`). -/
theorem abs_sum_le (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ) (μ ν : Fin 4)
    (y : Fin 4 → ZMod n) : |∑ x, K μ ν x y| ≤
      8 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2)))) := by
  have h₀ := h.abs_ward_le hn hδ ν y (p := fun x ↦ (x μ : ℝ)) (fun m hm ↦
    (prod_le_u n n.cast_nonneg (hm μ) (hm μ) (hm μ)).1) 0
  rwa [ward_lin, m0_eq] at h₀

/-- **The first moments in the first argument are antisymmetric up to seam errors** (Core
`lem:cell-energy`: (W) with `λ = n_μ n_κ`). -/
theorem abs_sum_mul_add_le (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ) (μ κ ν : Fin 4)
    (y : Fin 4 → ZMod n) :
    |∑ x, K μ ν x y * (nc x κ : ℝ) + ∑ x, K κ ν x y * (nc x μ : ℝ)| ≤
      16 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2)))) := by
  have h₀ := h.abs_ward_le hn hδ ν y (p := fun x ↦ (x μ : ℝ) * (x κ : ℝ)) (fun m hm ↦
    (prod_le_u n n.cast_nonneg (hm μ) (hm κ) (hm κ)).2.1) 0
  rw [ward_quad, m1_eq, m1_eq, m0_eq] at h₀
  have h₁ := h.abs_sum_le hn hδ μ ν y
  rw [abs_le] at h₀ h₁ ⊢
  split_ifs at h₀ <;> constructor <;> linarith [h₀.1, h₀.2, h₁.1, h₁.2]

/-! ### The antisymmetries of the moments of the pair -/

/-- A sum over the sites with a factor of size at most `B` in front of terms of size at most `e`. -/
private theorem abs_sum_mul_le {f g : (Fin 4 → ZMod n) → ℝ} {B e : ℝ} (hB : 0 ≤ B)
    (hf : ∀ y, |f y| ≤ B) (hg : ∀ y, |g y| ≤ e) : |∑ y, f y * g y| ≤ (n : ℝ) ^ 4 * (B * e) := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B * e) fun y _ ↦ ?_).trans
    (le_of_eq ?_))
  · rw [abs_mul]
    exact mul_le_mul (hf y) (hg y) (abs_nonneg _) hB
  · simp [ZMod.card]

/-- **`T` is antisymmetric in its first pair of indices** up to seam errors. -/
theorem abs_pairMoment_add_le (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ)
    (μ κ ν l : Fin 4) : |pairMoment K μ κ ν l + pairMoment K κ μ ν l| ≤ (n : ℝ) ^ 4 * (n / 2 *
      (16 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2)))))) := by
  have e : pairMoment K μ κ ν l + pairMoment K κ μ ν l = ∑ y, (nc y l : ℝ) *
      (∑ x, K μ ν x y * (nc x κ : ℝ) + ∑ x, K κ ν x y * (nc x μ : ℝ)) := by
    simp only [pairMoment, smul_eq_mul]
    rw [sum_comm, sum_comm (f := fun x y ↦ (nc x μ : ℝ) * (nc y l : ℝ) * K κ ν x y),
      ← sum_add_distrib]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [mul_add, mul_sum, mul_sum]
    congr 1 <;> exact sum_congr rfl fun x _ ↦ by ring
  rw [e]
  exact abs_sum_mul_le (by positivity) (fun y ↦ abs_nc_le y l)
    fun y ↦ h.abs_sum_mul_add_le hn hδ μ κ ν y

/-- The representative of a difference is the difference of the representatives when the latter is
shorter than half the side. -/
private theorem nc_sub_eq {x y : Fin 4 → ZMod n} {i : Fin 4}
    (h : |(nc x i : ℝ)| + |(nc y i : ℝ)| < n / 2) : nc (y - x) i = nc y i - nc x i := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨by simp [nc], ?_⟩
  have h₁ := abs_le.1 (abs_sub (nc y i : ℝ) (nc x i))
  constructor
  · have : -(n : ℝ) < ((nc y i - nc x i : ℤ) : ℝ) * 2 := by push_cast; linarith
    exact_mod_cast this
  · have : ((nc y i - nc x i : ℤ) : ℝ) * 2 ≤ n := by push_cast; linarith
    exact_mod_cast this

/-- **The second moments in the difference of the arguments, with the difference of the
representatives in place of the representative of the difference**: the two differ only where one of
the arguments is at least `n/4` from the centre in a coordinate, and there the kernel is small. -/
theorem abs_sum_sub_le (h : IsCellKernel K C δ) (hδ : 0 ≤ δ) (μ ν κ l : Fin 4) :
    |∑ x, ∑ y, (nc (y - x) κ : ℝ) * (nc (y - x) l : ℝ) * K μ ν x y -
      ∑ x, ∑ y, ((nc y κ : ℝ) - nc x κ) * ((nc y l : ℝ) - nc x l) * K μ ν x y| ≤
      2 * (n : ℝ) ^ 10 * (C * Real.exp (-δ * ((n : ℝ) / 2))) := by
  have hC := h.nonneg
  have key : ∀ x y, |(nc (y - x) κ : ℝ) * (nc (y - x) l : ℝ) * K μ ν x y -
      ((nc y κ : ℝ) - nc x κ) * ((nc y l : ℝ) - nc x l) * K μ ν x y| ≤
      2 * (n : ℝ) ^ 2 * (C * Real.exp (-δ * ((n : ℝ) / 2))) := by
    intro x y
    by_cases hκl : ∀ i, i = κ ∨ i = l → |(nc x i : ℝ)| + |(nc y i : ℝ)| < n / 2
    · rw [nc_sub_eq (hκl κ (.inl rfl)), nc_sub_eq (hκl l (.inr rfl))]
      push_cast
      rw [sub_self, abs_zero]
      positivity
    · push Not at hκl
      obtain ⟨i, -, hi⟩ := hκl
      have hK : |K μ ν x y| ≤ C * Real.exp (-δ * ((n : ℝ) / 2)) := (h.norm_le μ ν x y i i).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC)
      have hsub : ∀ i, |(nc y i : ℝ) - nc x i| ≤ n := fun i ↦ by
        linarith [abs_sub (nc y i : ℝ) (nc x i), abs_nc_le x i, abs_nc_le y i]
      rw [← sub_mul, abs_mul]
      refine mul_le_mul ((abs_sub _ _).trans ?_) hK (abs_nonneg _) (by positivity)
      rw [abs_mul, abs_mul]
      have h₁ := mul_le_mul (abs_nc_le (y - x) κ) (abs_nc_le (y - x) l) (abs_nonneg _)
        (by positivity)
      have h₂ := mul_le_mul (hsub κ) (hsub l) (abs_nonneg _) (by positivity)
      nlinarith [sq_nonneg (n : ℝ)]
  rw [← sum_sub_distrib]
  simp only [← sum_sub_distrib]
  have hcard : ((univ : Finset (Fin 4 → ZMod n)).card : ℝ) = (n : ℝ) ^ 4 := by simp [ZMod.card]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ ↦
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ ↦ key x y)).trans (le_of_eq ?_))
  rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard]
  ring

/-- **`T_{μκ,νλ} + T_{μλ,νκ}` is the second moment in the difference up to errors** (Core
`lem:cell-energy`: the expansion of `n(y − x) = n(y) − n(x)`, where the terms with both coordinates
of one argument are zeroth moments in the other). -/
theorem abs_pairMoment_add_exchange_le (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ)
    {η : ℝ} (μ κ ν l : Fin 4)
    (hη : |∑ x, ∑ y, (nc (y - x) κ : ℝ) * (nc (y - x) l : ℝ) * K μ ν x y| ≤ η) :
    |pairMoment K μ κ ν l + pairMoment K μ l ν κ| ≤
      η + 2 * (n : ℝ) ^ 10 * (C * Real.exp (-δ * ((n : ℝ) / 2))) + 2 * ((n : ℝ) ^ 4 *
        ((n / 2 * (n / 2)) * (8 * (((n : ℝ) + 2) ^ 3 * (n : ℝ) ^ 4 *
          (C * Real.exp (-δ * ((n : ℝ) / 2 - 2))))))) := by
  have hB : ∀ y : Fin 4 → ZMod n, |(nc y κ : ℝ) * nc y l| ≤ n / 2 * (n / 2) := fun y ↦ by
    rw [abs_mul]
    exact mul_le_mul (abs_nc_le y κ) (abs_nc_le y l) (abs_nonneg _) (by positivity)
  have hY := abs_sum_mul_le (by positivity) hB fun y ↦ h.abs_sum_le hn hδ μ ν y
  have hX := abs_sum_mul_le (by positivity) hB fun x ↦ h.abs_sum_le hn hδ ν μ x
  have hD := h.abs_sum_sub_le hδ μ ν κ l
  have e : ∑ x, ∑ y, ((nc y κ : ℝ) - nc x κ) * ((nc y l : ℝ) - nc x l) * K μ ν x y =
      ∑ y, (nc y κ : ℝ) * nc y l * ∑ x, K μ ν x y + ∑ x, (nc x κ : ℝ) * nc x l * ∑ y, K ν μ y x -
        (pairMoment K μ κ ν l + pairMoment K μ l ν κ) := by
    simp only [pairMoment, smul_eq_mul, mul_sum]
    rw [sum_comm (f := fun y x ↦ (nc y κ : ℝ) * nc y l * K μ ν x y)]
    simp only [← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun y _ ↦ ?_
    rw [h.symm ν μ y x]
    ring
  rw [e] at hD
  rw [abs_le] at hη hY hX hD ⊢
  constructor <;> linarith [hη.1, hη.2, hY.1, hY.2, hX.1, hX.2, hD.1, hD.2]

/-! ### The moments of the pair -/

/-- **The algebra of the moments**: a function `T` of four indices which is antisymmetric in
`(μ, κ)` and in `(ν, λ)` up to `e₁`, invariant under the permutations of the indices, and with
`T_{μκ,νλ} + T_{μλ,νκ} = 0` up to `e₂` is at most `(5/2) e₁ + e₂`. -/
private theorem abs_le_of_antisymm {T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} {e₁ e₂ : ℝ}
    (h₁ : ∀ μ κ ν l, |T μ κ ν l + T κ μ ν l| ≤ e₁) (h₂ : ∀ μ κ ν l, |T μ κ ν l + T μ κ l ν| ≤ e₁)
    (h₃ : ∀ μ κ ν l, |T μ κ ν l + T μ l ν κ| ≤ e₂)
    (hσ : ∀ (σ : Equiv.Perm (Fin 4)) μ κ ν l, T (σ μ) (σ κ) (σ ν) (σ l) = T μ κ ν l)
    (μ κ ν l : Fin 4) : |T μ κ ν l| ≤ 5 / 2 * e₁ + e₂ := by
  have he₁ := (abs_nonneg _).trans (h₁ 0 0 0 0)
  have he₂ := (abs_nonneg _).trans (h₃ 0 0 0 0)
  -- two equal indices in a pair
  have a₁ : ∀ μ ν l, |T μ μ ν l| ≤ e₁ / 2 := fun μ ν l ↦ by
    have := h₁ μ μ ν l
    rw [abs_le] at this ⊢
    constructor <;> linarith [this.1, this.2]
  -- the first indices of the pairs are equal
  have a₂ : ∀ μ κ l, |T μ κ μ l| ≤ 3 / 2 * e₁ + e₂ := fun μ κ l ↦ by
    have b₁ := h₁ μ κ μ l
    have b₂ := h₃ κ μ μ l
    have b₃ : |T κ l μ μ| ≤ e₁ / 2 := by
      have := h₂ κ l μ μ
      rw [abs_le] at this ⊢
      constructor <;> linarith [this.1, this.2]
    rw [abs_le] at b₁ b₂ b₃ ⊢
    constructor <;> linarith [b₁.1, b₁.2, b₂.1, b₂.2, b₃.1, b₃.2]
  by_cases hμκ : μ = κ
  · subst hμκ
    linarith [a₁ μ ν l]
  by_cases hμν : μ = ν
  · subst hμν
    linarith [a₂ μ κ l]
  by_cases hμl : μ = l
  · subst hμl
    have b := h₂ μ κ ν μ
    have b' := a₂ μ κ ν
    rw [abs_le] at b b' ⊢
    constructor <;> linarith [b.1, b.2, b'.1, b'.2]
  by_cases hκν : κ = ν
  · subst hκν
    have b := h₁ μ κ κ l
    have b' := a₂ κ μ l
    rw [abs_le] at b b' ⊢
    constructor <;> linarith [b.1, b.2, b'.1, b'.2]
  by_cases hκl : κ = l
  · subst hκl
    have b := h₃ μ κ ν κ
    rw [abs_le] at b ⊢
    constructor <;> linarith [b.1, b.2]
  -- `μ`, `κ` differ from `ν`, `l`
  have b := h₁ μ κ ν l
  have b' := hσ (.swap μ κ) μ κ ν l
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hμν) (Ne.symm hκν),
    Equiv.swap_apply_of_ne_of_ne (Ne.symm hμl) (Ne.symm hκl)] at b'
  rw [b', abs_le] at b
  rw [abs_le]
  constructor <;> linarith [b.1, b.2]

/-- `norm_pairMoment_le` for a real kernel. -/
private theorem abs_pairMoment_le (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ) {η : ℝ}
    (hη : ∀ μ ν κ l, |∑ x, ∑ y, (nc (y - x) κ : ℝ) * (nc (y - x) l : ℝ) * K μ ν x y| ≤ η)
    (μ κ ν l : Fin 4) : |pairMoment K μ κ ν l| ≤
      η + 10 * ((n : ℝ) + 2) ^ 13 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2))) := by
  have h₂ : ∀ μ κ ν l, _ := fun μ κ ν l ↦ h.abs_pairMoment_add_le hn hδ ν l μ κ
  simp only [h.pairMoment_swap] at h₂
  refine (abs_le_of_antisymm (h.abs_pairMoment_add_le hn hδ) h₂
    (fun μ κ ν l ↦ h.abs_pairMoment_add_exchange_le hn hδ μ κ ν l (hη μ ν κ l))
    h.pairMoment_perm μ κ ν l).trans ?_
  have hC := h.nonneg
  have hexp : C * Real.exp (-δ * ((n : ℝ) / 2)) ≤ C * Real.exp (-δ * ((n : ℝ) / 2 - 2)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hC
  have hn₂ : (2 : ℝ) ≤ n := by
    obtain ⟨m, hm⟩ := hn
    have := NeZero.pos n
    exact_mod_cast (by omega : 2 ≤ n)
  set D := C * Real.exp (-δ * ((n : ℝ) / 2 - 2))
  have hD : 0 ≤ D := by positivity
  set u : ℝ := (n : ℝ)
  have key : 5 / 2 * (u ^ 4 * (u / 2 * (16 * ((u + 2) ^ 3 * u ^ 4)))) + 2 * u ^ 10 +
      2 * (u ^ 4 * ((u / 2 * (u / 2)) * (8 * ((u + 2) ^ 3 * u ^ 4)))) ≤ 10 * (u + 2) ^ 13 := by
    have p₉ : u ^ 9 * 4 ≤ (u + 2) ^ 10 := by
      calc u ^ 9 * 4 ≤ (u + 2) ^ 9 * (u + 2) := by gcongr <;> linarith
        _ = _ := by ring
    have p₁₀ : u ^ 10 ≤ (u + 2) ^ 10 := by gcongr; linarith
    have p₃ : 2 ≤ (u + 2) ^ 3 := by
      nlinarith [pow_le_pow_left₀ zero_le_two (by linarith : 2 ≤ u + 2) 3]
    have q := mul_le_mul_of_nonneg_right p₉ (by positivity : 0 ≤ (u + 2) ^ 3)
    have q' := mul_le_mul_of_nonneg_right p₁₀ (by positivity : 0 ≤ (u + 2) ^ 3)
    have r := mul_le_mul_of_nonneg_left p₃ (by positivity : 0 ≤ (u + 2) ^ 10)
    linear_combination 5 * q + 4 * q' + r + 2 * p₁₀
  have := mul_le_mul_of_nonneg_right key hD
  have := mul_le_mul_of_nonneg_left hexp (show 0 ≤ 2 * u ^ 10 by positivity)
  linarith

end Real

/-- **The moments of the kernel of a cell vanish up to an exponentially small error** (Core
`lem:cell-energy`, the proof, "The moments"): on a torus of even side `n`, if the second moments in
the difference of the arguments are at most `η`, then

`‖∑_{x,y} n_κ(x) n_λ(y) K_{μν}(x, y)‖ ≤ η + 10 (n + 2)¹³ C e^{−δ(n/2 − 2)}`. -/
theorem norm_pairMoment_le (h : IsCellKernel K C δ) (hn : Even n) (hδ : 0 ≤ δ) {η : ℝ}
    (hη : ∀ μ ν κ l,
      ‖∑ x, ∑ y, ((nc (y - x) κ : ℝ) * (nc (y - x) l : ℝ)) • K μ ν x y‖ ≤ η)
    (μ κ ν l : Fin 4) : ‖pairMoment K μ κ ν l‖ ≤
      η + 10 * ((n : ℝ) + 2) ^ 13 * (C * Real.exp (-δ * ((n : ℝ) / 2 - 2))) := by
  obtain ⟨φ, hφ, hφT⟩ := exists_dual_vector'' ℝ (pairMoment K μ κ ν l)
  have hT := (h.comp hφ).abs_pairMoment_le hn hδ (η := η) (fun μ ν κ l ↦ by
    have := (φ.le_of_opNorm_le hφ _).trans ((one_mul _).trans_le (hη μ ν κ l))
    simpa [map_sum] using this) μ κ ν l
  have e : pairMoment (fun μ ν x y ↦ φ (K μ ν x y)) μ κ ν l = φ (pairMoment K μ κ ν l) := by
    simp [pairMoment, map_sum]
  rw [e, hφT] at hT
  simpa using hT

end IsCellKernel

end WilsonLoop

end CoreLean
