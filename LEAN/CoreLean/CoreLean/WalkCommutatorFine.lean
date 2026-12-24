/-
`lem:walk-factor`(i) of BALABAN_CORE.tex on the fine model (`a₀ = 1`, `𝖺 = 1`): the commutator
`K'(h) = hΔ'_𝖺 - Δ'_𝖺h` of `Δ'_𝖺 = D^*_𝐔D_𝐔 + 𝒩` with a real function `h` (`eq:commutator-scalar`).

* `Lap_comm`: `h(x)(Δ_𝐔u)(x) - (Δ_𝐔(hu))(x) = Σ_μ((∂_μh)(x)(D_{𝐔,μ}u)(x) + (∂^*_μh)(x)(D^*_{𝐔,μ}u)(x)
  + (h(x + e_μ) + h(x - e_μ) - 2h(x))u(x))`;
* `Ncon_comm`: `h(x)(𝒩u)(x) - (𝒩(hu))(x) = c_x Ad_{W(y, x)}⁻¹(|Δ|⁻¹Σ_{x'}(h(x) - h(x'))Ad_{W(y, x')}u(x'))`,
  `y = y(x)`, the sum over the block of `y`;
* `DeltaS_comm`: the sum of the two.
-/
module

public import CoreLean.WalkCubeOps

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SmallFieldBlocks SmallFieldDecay SFBounds SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {n : ℕ} [NeZero n]

/-- The multiplication of a `0`-form by a real function. -/
def hmul (h : Site n → ℝ) (u : Site n → Mat) : Site n → Mat := fun y => ((h y : ℝ) : ℂ) • u y

lemma Ad_real_smul (W : GLN) (c : ℝ) (X : Mat) : Ad W ((c : ℂ) • X) = (c : ℂ) • Ad W X := Ad_smul W c X

/-- **The commutator of the covariant Laplacian with a real function** at a site. -/
theorem Lap_comm (U : Config N n) (h : Site n → ℝ) (u : Site n → Mat) (x : Site n) :
    ((h x : ℝ) : ℂ) • Lap 1 U u x - Lap 1 U (hmul h u) x =
      ∑ μ, ((((h (x + unit n μ) - h x : ℝ)) : ℂ) • Dfw 1 U μ u x +
        (((h (x - unit n μ) - h x : ℝ)) : ℂ) • Dbw 1 U μ u x +
        (((h (x + unit n μ) + h (x - unit n μ) - 2 * h x : ℝ)) : ℂ) • u x) := by
  simp only [Lap, Dbw, Dfw, hmul, inv_one, one_smul, Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hinv : U.val ⟨x, μ, false⟩ = (U μ (x - unit n μ))⁻¹ := rfl
  rw [hinv, sub_add_cancel]
  simp only [Ad_sub, Ad_smul, Ad_inv_Ad]
  push_cast
  module

/-- **The commutator of `𝒩` with a real function** at a site. -/
theorem Ncon_comm (S : Blocks.DomSeq n) (W : Site n → Site n → GLN) (h : Site n → ℝ) (u : Site n → Mat)
    (x : Site n) :
    ((h x : ℝ) : ℂ) • Ncon S W u x - Ncon S W (hmul h u) x =
      ((aseq 1 S.L (S.sc x) * ((S.L : ℝ) ^ (2 * S.sc x))⁻¹ : ℝ) : ℂ) • Ad (W (bc S x) x)⁻¹
        ((((DiscretePoincare.box 4 (S.L ^ S.sc (bc S x))).card : ℝ) : ℂ)⁻¹ •
          ∑ o ∈ DiscretePoincare.box 4 (S.L ^ S.sc (bc S x)),
            (((h x - h (phi S (S.sc (bc S x)) (bc S x) o) : ℝ)) : ℂ) •
              Ad (W (bc S x) (phi S (S.sc (bc S x)) (bc S x) o)) (u (phi S (S.sc (bc S x)) (bc S x) o))) := by
  set y := bc S x
  set j := S.sc y
  set X : (Fin 4 → ℕ) → Mat := fun o => Ad (W y (phi S j y o)) (u (phi S j y o))
  have key : ((h x : ℝ) : ℂ) • ((((DiscretePoincare.box 4 (S.L ^ j)).card : ℝ) : ℂ)⁻¹ •
        ∑ o ∈ DiscretePoincare.box 4 (S.L ^ j), X o) -
      (((DiscretePoincare.box 4 (S.L ^ j)).card : ℝ) : ℂ)⁻¹ •
        ∑ o ∈ DiscretePoincare.box 4 (S.L ^ j), Ad (W y (phi S j y o)) (((h (phi S j y o) : ℝ) : ℂ) • u (phi S j y o)) =
      (((DiscretePoincare.box 4 (S.L ^ j)).card : ℝ) : ℂ)⁻¹ •
        ∑ o ∈ DiscretePoincare.box 4 (S.L ^ j), (((h x - h (phi S j y o) : ℝ)) : ℂ) • X o := by
    rw [smul_comm, ← smul_sub, Finset.smul_sum, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun o _ => ?_
    simp only [X, Ad_smul]
    push_cast
    rw [sub_smul]
  simp only [Ncon, avgW, hmul]
  rw [smul_comm ((h x : ℝ) : ℂ), ← Ad_smul, ← smul_sub, ← Ad_sub, key]

/-- **`eq:commutator-scalar`**: `K'(h)u = h Δ'_𝖺u - Δ'_𝖺(hu)` at a site is the sum of the two commutators. -/
theorem DeltaS_comm (S : Blocks.DomSeq n) (U : Config N n) (W : Site n → Site n → GLN) (h : Site n → ℝ)
    (u : Site n → Mat) (x : Site n) :
    ((h x : ℝ) : ℂ) • DeltaS S U W u x - DeltaS S U W (hmul h u) x =
      (((h x : ℝ) : ℂ) • Lap 1 U u x - Lap 1 U (hmul h u) x) +
        (((h x : ℝ) : ℂ) • Ncon S W u x - Ncon S W (hmul h u) x) := by
  have e1 := congrFun (DeltaS_eq S U W u) x
  have e2 := congrFun (DeltaS_eq S U W (hmul h u)) x
  have l1 : (Ds1L a1 U (D0L a1 U u)) x = Lap 1 U u x := by
    simp only [Ds1L_apply, D0L_apply, Lap, Ds1, D0, a1, Complex.ofReal_one]
  have l2 : (Ds1L a1 U (D0L a1 U (hmul h u))) x = Lap 1 U (hmul h u) x := by
    simp only [Ds1L_apply, D0L_apply, Lap, Ds1, D0, a1, Complex.ofReal_one]
  rw [e1, e2, Pi.add_apply, Pi.add_apply, l1, l2, smul_add]
  abel

/-- An average of matrices bounded by `B` is bounded by `B`. -/
lemma norm_avg_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (f : ι → Mat) {B : ℝ} (hB : ∀ i ∈ s, ‖f i‖ ≤ B) :
    ‖(((s.card : ℝ) : ℂ))⁻¹ • ∑ i ∈ s, f i‖ ≤ B := by
  have hc : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc.le]
  calc (s.card : ℝ)⁻¹ * ‖∑ i ∈ s, f i‖ ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖f i‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, B := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hB) (by positivity)
    _ = B := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp

/-- **The bound of `K'(h)u` at a site** (`eq:commutator-scalar-bound` in the abstract form): from bounds of the first
and second differences of `h` at `x`, of the differences of `u` at `x`, of `u(x)`, of the differences of `h` in the
block of `x`, of the transported values of `u` in the block, and of the coefficient of `𝒩`. -/
theorem DeltaS_comm_bound (S : Blocks.DomSeq n) (U : Config N n) (W : Site n → Site n → GLN) (h : Site n → ℝ)
    (u : Site n → Mat) (x : Site n) {m1 m2 m3 g v w c : ℝ} (hm1p : 0 ≤ m1) (hm3p : 0 ≤ m3) (hcp : 0 ≤ c)
    (hm1 : ∀ μ, |h (x + unit n μ) - h x| ≤ m1 ∧ |h (x - unit n μ) - h x| ≤ m1)
    (hm2 : ∀ μ, |h (x + unit n μ) + h (x - unit n μ) - 2 * h x| ≤ m2)
    (hg : ∀ μ, ‖Dfw 1 U μ u x‖ ≤ g ∧ ‖Dbw 1 U μ u x‖ ≤ g) (hv : ‖u x‖ ≤ v)
    (hm3 : ∀ o ∈ DiscretePoincare.box 4 (S.L ^ S.sc (bc S x)), |h x - h (phi S (S.sc (bc S x)) (bc S x) o)| ≤ m3)
    (hw : ∀ o ∈ DiscretePoincare.box 4 (S.L ^ S.sc (bc S x)),
      ‖Ad (W (bc S x) x)⁻¹ (Ad (W (bc S x) (phi S (S.sc (bc S x)) (bc S x) o)) (u (phi S (S.sc (bc S x)) (bc S x) o)))‖ ≤ w)
    (hc : |aseq 1 S.L (S.sc x) * ((S.L : ℝ) ^ (2 * S.sc x))⁻¹| ≤ c) :
    ‖((h x : ℝ) : ℂ) • DeltaS S U W u x - DeltaS S U W (hmul h u) x‖ ≤ 4 * (2 * m1 * g + m2 * v) + c * (m3 * w) := by
  rw [DeltaS_comm, Lap_comm, Ncon_comm]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hg0 : 0 ≤ g := (norm_nonneg _).trans (hg 0).1
    have hv0 : 0 ≤ v := (norm_nonneg _).trans hv
    have hterm : ∀ μ : Fin 4, ‖(((h (x + unit n μ) - h x : ℝ)) : ℂ) • Dfw 1 U μ u x +
        (((h (x - unit n μ) - h x : ℝ)) : ℂ) • Dbw 1 U μ u x +
        (((h (x + unit n μ) + h (x - unit n μ) - 2 * h x : ℝ)) : ℂ) • u x‖ ≤ 2 * m1 * g + m2 * v := by
      intro μ
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      simp only [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := mul_le_mul (hm1 μ).1 (hg μ).1 (norm_nonneg _) hm1p
      have h2 := mul_le_mul (hm1 μ).2 (hg μ).2 (norm_nonneg _) hm1p
      have h3 := mul_le_mul (hm2 μ) hv (norm_nonneg _) ((abs_nonneg _).trans (hm2 μ))
      linarith
    refine (norm_sum_le _ _).trans ?_
    calc ∑ μ : Fin 4, ‖_‖ ≤ ∑ μ : Fin 4, (2 * m1 * g + m2 * v) := Finset.sum_le_sum fun μ _ => hterm μ
      _ = 4 * (2 * m1 * g + m2 * v) := by simp; ring
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    refine mul_le_mul hc ?_ (norm_nonneg _) hcp
    have hne : (DiscretePoincare.box 4 (S.L ^ S.sc (bc S x))).Nonempty := by
      rw [← Finset.card_pos, DiscretePoincare.card_box]
      exact pow_pos (pow_pos (by have := S.three_le_L; omega) _) _
    rw [Ad_smul, Ad_sum]
    refine norm_avg_le _ hne _ fun o ho => ?_
    rw [Ad_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hm3 o ho) (hw o ho) (norm_nonneg _) hm3p

end WalkLocal
end CoreLean

end
