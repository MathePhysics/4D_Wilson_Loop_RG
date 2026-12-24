/-
The test of Schur for a quadratic form, over a partition of the sites into cells, used in the bound of
Poincaré of the proof of `thm:unit-lattice`(i) (`eq:unit-poincare`).

Let `T` be symmetric with respect to `Σ_x Σ_i ntr(f_i(x)φ_i(x))`, and let the sites be partitioned into
cells `cell p`. If `‖Tf‖_{∞, cell p} ≤ k(p, q) w(p)² ‖f‖_∞` for the forms `f` supported in `cell q`, and
the rows and the columns of `k` sum to at most `c`, then
`|Σ_x Σ_i ntr(A_i(x)(TA)_i(x))| ≤ N² c Σ_p w(p)² Σ_{x ∈ cell p} Σ_i hs2(A_i(x))`.

The proof: `A = Σ_q 1_{cell q}A`; the term of the pair `(p, q)` is bounded by the inequality of
Cauchy–Schwarz and by `lem:block-interpolation` (`BlockInterp.block_interpolation`) for the blocks
`cell p` and `cell q`, the transpose of `T` being `T`; the bound `N³k(p,q)k(q,p)` of its square is at most
`N⁴m(p,q)²` with `m(p,q) = (k(p,q) + k(q,p))/2`, and the sum over the pairs is bounded by the rows and
the columns of `k`.
-/
module

public import CoreLean.WalkBlockInterp

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace UnitSchur

set_option linter.unusedSectionVars false
set_option linter.deprecated false

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {X κ : Type*} [Fintype X] [DecidableEq X] [Fintype κ] [DecidableEq κ]

/-- The restriction of a form to a set of sites. -/
def rest (s : Finset X) (A : Fin 4 → X → Mat) : Fin 4 → X → Mat :=
  fun i z => if z ∈ s then A i z else 0

lemma rest_of_mem {s : Finset X} (A : Fin 4 → X → Mat) {z : X} (hz : z ∈ s) (i : Fin 4) :
    rest s A i z = A i z := if_pos hz

lemma rest_of_not_mem {s : Finset X} (A : Fin 4 → X → Mat) {z : X} (hz : z ∉ s) (i : Fin 4) :
    rest s A i z = 0 := if_neg hz

/-- A form is the sum of its restrictions to the cells of a partition. -/
lemma sum_rest (cell : κ → Finset X) (hcell : ∀ x, ∃! p, x ∈ cell p) (A : Fin 4 → X → Mat) :
    ∑ q, rest (cell q) A = A := by
  funext i z
  obtain ⟨p, hp, hu⟩ := hcell z
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_eq_single p]
  · exact rest_of_mem A hp i
  · intro q _ hq
    exact rest_of_not_mem A (fun h => hq (hu q h)) i
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- A sum over the sites is the sum over the cells of the sums over the cells. -/
lemma sum_cells {M : Type*} [AddCommMonoid M] (cell : κ → Finset X) (hcell : ∀ x, ∃! p, x ∈ cell p)
    (F : X → M) : ∑ x, F x = ∑ p, ∑ x ∈ cell p, F x := by
  have h (p : κ) : ∑ x ∈ cell p, F x = ∑ x, if x ∈ cell p then F x else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  obtain ⟨p, hp, hu⟩ := hcell x
  rw [Finset.sum_eq_single p]
  · exact (if_pos hp).symm
  · intro q _ hq
    exact if_neg (fun h => hq (hu q h))
  · intro h
    exact absurd (Finset.mem_univ p) h

/-- The `L²` sum of a restriction. -/
lemma sum_hs2_rest (s : Finset X) (A : Fin 4 → X → Mat) :
    ∑ x, (1 : ℝ) * ∑ i, hs2 (rest s A i x) = ∑ x ∈ s, ∑ i, hs2 (A i x) := by
  rw [show (∑ x ∈ s, ∑ i, hs2 (A i x)) = ∑ x, if x ∈ s then ∑ i, hs2 (A i x) else 0 by
    rw [Finset.sum_ite_mem, Finset.univ_inter]]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ s
  · simp only [one_mul, if_pos hx, rest_of_mem A hx]
  · simp only [one_mul, if_neg hx, rest_of_not_mem A hx]
    simp [hs2, ntr]

/-- **The test of Schur over cells.** -/
theorem cell_quadratic_le (T : (Fin 4 → X → Mat) →ₗ[ℂ] (Fin 4 → X → Mat))
    (hsym : ∀ f φ, ∑ x, ∑ i, ntr (T f i x * φ i x) = ∑ x, ∑ i, ntr (f i x * T φ i x))
    (cell : κ → Finset X) (hcell : ∀ x, ∃! p, x ∈ cell p)
    (w : κ → ℝ) (k : κ → κ → ℝ) (hk : ∀ p q, 0 ≤ k p q)
    (hT : ∀ p q (f : Fin 4 → X → Mat) (M : ℝ), (∀ i z, ‖f i z‖ ≤ M) →
      (∀ i z, z ∉ cell q → f i z = 0) → ∀ x ∈ cell p, ∀ i, ‖T f i x‖ ≤ k p q * w p ^ 2 * M)
    {c : ℝ} (hrow : ∀ p, ∑ q, k p q ≤ c) (hcol : ∀ q, ∑ p, k p q ≤ c)
    (A : Fin 4 → X → Mat) :
    ‖∑ x, ∑ i, ntr (A i x * T A i x)‖ ≤
      (N : ℝ) ^ 2 * c * ∑ p, w p ^ 2 * ∑ x ∈ cell p, ∑ i, hs2 (A i x) := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  -- the cells' `L²` sums and their weighted forms
  set g : κ → ℝ := fun p => ∑ x ∈ cell p, ∑ i, hs2 (A i x) with hg
  set Gw : κ → ℝ := fun p => w p ^ 2 * g p with hGw
  have hg0 (p : κ) : 0 ≤ g p := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hs2_nonneg _
  have hGw0 (p : κ) : 0 ≤ Gw p := mul_nonneg (sq_nonneg _) (hg0 p)
  -- the decomposition into the pairs of cells
  set Ap : κ → (Fin 4 → X → Mat) := fun q => rest (cell q) A with hAp
  have hTA : T A = ∑ q, T (Ap q) := by
    rw [← map_sum]
    exact congrArg T (sum_rest cell hcell A).symm
  set S : κ → κ → ℝ := fun p q => ∑ x ∈ cell p, ∑ i, hs (A i x) * hs (T (Ap q) i x) with hS
  have hsplit : ∑ x, ∑ i, ntr (A i x * T A i x) =
      ∑ p, ∑ q, ∑ x ∈ cell p, ∑ i, ntr (A i x * T (Ap q) i x) := by
    have hpt (x : X) (i : Fin 4) : ntr (A i x * T A i x) = ∑ q, ntr (A i x * T (Ap q) i x) := by
      rw [hTA, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
      simp only [ntr, Matrix.trace_sum, Finset.mul_sum]
    rw [sum_cells cell hcell (fun x => ∑ i, ntr (A i x * T A i x))]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [hpt]
    calc ∑ x ∈ cell p, ∑ i, ∑ q, ntr (A i x * T (Ap q) i x)
        = ∑ x ∈ cell p, ∑ q, ∑ i, ntr (A i x * T (Ap q) i x) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  -- the term of a pair
  have hpair (p q : κ) : ‖∑ x ∈ cell p, ∑ i, ntr (A i x * T (Ap q) i x)‖ ≤ S p q := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_ntr_mul_le _ _)
  have hS0 (p q : κ) : 0 ≤ S p q :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hs_nonneg _) (hs_nonneg _)
  -- Cauchy–Schwarz
  set β : κ → κ → ℝ := fun p q => ∑ x ∈ cell p, ∑ i, hs2 (T (Ap q) i x) with hβ
  have hCS (p q : κ) : S p q ^ 2 ≤ g p * β p q := by
    have e1 : S p q = ∑ z ∈ cell p ×ˢ (Finset.univ : Finset (Fin 4)), hs (A z.2 z.1) * hs (T (Ap q) z.2 z.1) := by
      rw [Finset.sum_product]
    have e2 : g p = ∑ z ∈ cell p ×ˢ (Finset.univ : Finset (Fin 4)), hs (A z.2 z.1) ^ 2 := by
      rw [Finset.sum_product]
      simp only [hs_sq]
      rfl
    have e3 : β p q = ∑ z ∈ cell p ×ˢ (Finset.univ : Finset (Fin 4)), hs (T (Ap q) z.2 z.1) ^ 2 := by
      rw [Finset.sum_product]
      simp only [hs_sq]
      rfl
    rw [e1, e2, e3]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  -- the block interpolation for the pair
  have hBI (p q : κ) : β p q ≤ (N : ℝ) ^ 3 * (k p q * w p ^ 2) * (k q p * w q ^ 2) * g q := by
    have hsupp : ∀ i z, z ∉ cell q → Ap q i z = 0 := fun i z hz => rest_of_not_mem A hz i
    have h := BlockInterp.block_interpolation (N := N) 1 zero_le_one T T hsym (cell p) (cell q)
      (mul_nonneg (hk p q) (sq_nonneg _)) (mul_nonneg (hk q p) (sq_nonneg _))
      (fun f M hf hfs x hx i => hT p q f M hf hfs x hx i)
      (fun φ M hφ hφs x hx i => hT q p φ M hφ hφs x hx i) (Ap q) hsupp
    have hl : ∑ x ∈ cell p, (1 : ℝ) * ∑ i, hs2 (T (Ap q) i x) = β p q := by
      simp only [one_mul]
      rfl
    rw [hl, sum_hs2_rest] at h
    exact h
  -- the bound of a pair by the weighted sums
  have hterm (p q : κ) : S p q ≤ (N : ℝ) ^ 2 * ((k p q + k q p) / 2) * ((Gw p + Gw q) / 2) := by
    have hm : k p q * k q p ≤ ((k p q + k q p) / 2) ^ 2 := by nlinarith [sq_nonneg (k p q - k q p)]
    have hxy : Gw p * Gw q ≤ ((Gw p + Gw q) / 2) ^ 2 := by nlinarith [sq_nonneg (Gw p - Gw q)]
    have hN3 : (N : ℝ) ^ 3 ≤ (N : ℝ) ^ 4 := pow_le_pow_right₀ hN1 (by norm_num)
    have hsq : S p q ^ 2 ≤ ((N : ℝ) ^ 2 * ((k p q + k q p) / 2) * ((Gw p + Gw q) / 2)) ^ 2 := by
      calc S p q ^ 2 ≤ g p * β p q := hCS p q
        _ ≤ g p * ((N : ℝ) ^ 3 * (k p q * w p ^ 2) * (k q p * w q ^ 2) * g q) :=
          mul_le_mul_of_nonneg_left (hBI p q) (hg0 p)
        _ = (N : ℝ) ^ 3 * (k p q * k q p) * (Gw p * Gw q) := by simp only [hGw]; ring
        _ ≤ (N : ℝ) ^ 4 * ((k p q + k q p) / 2) ^ 2 * (((Gw p + Gw q) / 2) ^ 2) := by
          have h0 : 0 ≤ k p q * k q p := mul_nonneg (hk p q) (hk q p)
          have h1 : 0 ≤ Gw p * Gw q := mul_nonneg (hGw0 p) (hGw0 q)
          calc (N : ℝ) ^ 3 * (k p q * k q p) * (Gw p * Gw q)
              ≤ (N : ℝ) ^ 4 * (k p q * k q p) * (Gw p * Gw q) := by gcongr
            _ ≤ (N : ℝ) ^ 4 * ((k p q + k q p) / 2) ^ 2 * (Gw p * Gw q) := by gcongr
            _ ≤ _ := by gcongr
        _ = _ := by ring
    have hR0 : 0 ≤ (N : ℝ) ^ 2 * ((k p q + k q p) / 2) * ((Gw p + Gw q) / 2) := by
      have := hk p q; have := hk q p; have := hGw0 p; have := hGw0 q; positivity
    exact (pow_le_pow_iff_left₀ (hS0 p q) hR0 (by norm_num : (2 : ℕ) ≠ 0)).1 hsq
  -- the sum over the pairs
  have hsum : ∑ p, ∑ q, (k p q + k q p) * (Gw p + Gw q) ≤ 4 * c * ∑ p, Gw p := by
    have e : ∑ p, ∑ q, (k p q + k q p) * (Gw p + Gw q) =
        ∑ p, Gw p * (∑ q, k p q) + ∑ q, Gw q * (∑ p, k p q) +
          ∑ p, Gw p * (∑ q, k q p) + ∑ q, Gw q * (∑ p, k q p) := by
      have h1 : ∑ p, ∑ q, k p q * Gw q = ∑ q, Gw q * ∑ p, k p q := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have h2 : ∑ p, ∑ q, k q p * Gw q = ∑ q, Gw q * ∑ p, k q p := by
        rw [Finset.sum_comm]; simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have h3 : ∑ p, ∑ q, k p q * Gw p = ∑ p, Gw p * ∑ q, k p q := by
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have h4 : ∑ p, ∑ q, k q p * Gw p = ∑ p, Gw p * ∑ q, k q p := by
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ =>
          Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hexp : ∑ p, ∑ q, (k p q + k q p) * (Gw p + Gw q) =
          ∑ p, ∑ q, k p q * Gw p + ∑ p, ∑ q, k p q * Gw q + ∑ p, ∑ q, k q p * Gw p +
            ∑ p, ∑ q, k q p * Gw q := by
        simp only [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hexp, h1, h2, h3, h4]
    rw [e]
    have b1 : ∑ p, Gw p * (∑ q, k p q) ≤ ∑ p, Gw p * c :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hrow p) (hGw0 p)
    have b2 : ∑ q, Gw q * (∑ p, k p q) ≤ ∑ q, Gw q * c :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hcol q) (hGw0 q)
    have b3 : ∑ p, Gw p * (∑ q, k q p) ≤ ∑ p, Gw p * c :=
      Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (hcol p) (hGw0 p)
    have b4 : ∑ q, Gw q * (∑ p, k q p) ≤ ∑ q, Gw q * c :=
      Finset.sum_le_sum fun q _ => mul_le_mul_of_nonneg_left (hrow q) (hGw0 q)
    have e2 : ∑ p, Gw p * c = c * ∑ p, Gw p := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e2] at b1 b2 b3 b4
    linarith
  rw [hsplit]
  calc ‖∑ p, ∑ q, ∑ x ∈ cell p, ∑ i, ntr (A i x * T (Ap q) i x)‖
      ≤ ∑ p, ∑ q, S p q :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => hpair p q))
    _ ≤ ∑ p, ∑ q, (N : ℝ) ^ 2 * ((k p q + k q p) / 2) * ((Gw p + Gw q) / 2) :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm p q
    _ = (N : ℝ) ^ 2 / 4 * ∑ p, ∑ q, (k p q + k q p) * (Gw p + Gw q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring
    _ ≤ (N : ℝ) ^ 2 / 4 * (4 * c * ∑ p, Gw p) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (N : ℝ) ^ 2 * c * ∑ p, w p ^ 2 * ∑ x ∈ cell p, ∑ i, hs2 (A i x) := by
        simp only [hGw, hg]; ring

end UnitSchur
end CoreLean
