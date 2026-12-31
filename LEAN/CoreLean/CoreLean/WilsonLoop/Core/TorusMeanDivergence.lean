module

public import CoreLean.BlockPartition
import CoreLean.RegularAverages
import CoreLean.WilsonLoop.Core.LinfDist
import CoreLean.WilsonLoop.Core.MeanDivergence
import CoreLean.WilsonLoop.ForMathlib.Data.ZMod.ValMinAbs

/-!
# Equal-mass rows on a periodic box differ by a bounded divergence

## Main statements

* `exists_torus_divergence_of_sum_eq`: two real functions of equal sum on the box of radius `R`
  around a site of the torus differ by the backward divergence of a vector field, supported in
  the same box and bounded by the total variation.

## Implementation notes

The box may wrap around the torus. The coordinate paths therefore run in the rectangle of the
signed representatives of the box, `[-min R ⌊(n-1)/2⌋, min R ⌊n/2⌋]⁴`, on which the projection to
the torus is injective. For even `n` it is not symmetric: a symmetric box contains both
representatives of the half period.

## References

Supplement `lem:two-lattice-products` (the two means, the differences).
-/

public section

open Finset

namespace CoreLean.WilsonLoop

open LatticePaths Blocks

variable {n : ℕ}

/-- The signed representatives of the box of radius `R` in `(ℤ/n)⁴`. -/
private abbrev repBox (n R : ℕ) : Finset (Fin 4 → ℤ) :=
  Icc (fun _ ↦ max (-(R : ℤ)) (-((n - 1) / 2 : ℕ))) (fun _ ↦ min (R : ℤ) (n / 2 : ℕ))

private theorem ofs_piValMinAbs_sub (o y : Site n) : ofs o (ZMod.piValMinAbs (y - o)) = y := by
  rw [ofs, ZMod.intCast_piValMinAbs, add_sub_cancel]

variable [NeZero n]

private theorem piValMinAbs_sub_mem_repBox {o y : Site n} {R : ℕ} :
    ZMod.piValMinAbs (y - o) ∈ repBox n R ↔ dinf y o ≤ R := by
  have hn := NeZero.pos n
  simp only [mem_Icc, Pi.le_def, ← forall_and, dinf, Finset.sup_le_iff, mem_univ, true_imp_iff]
  refine forall_congr' fun i ↦ ?_
  have h := ZMod.valMinAbs_mem_Ioc (y i - o i)
  rw [Set.mem_Ioc] at h
  rw [ZMod.piValMinAbs_apply, Pi.sub_apply, cd]
  omega

private theorem piValMinAbs_ofs_sub {o : Site n} {R : ℕ} {v : Fin 4 → ℤ} (hv : v ∈ repBox n R) :
    ZMod.piValMinAbs (ofs o v - o) = v := by
  have hn := NeZero.pos n
  simp only [mem_Icc, Pi.le_def, ← forall_and] at hv
  funext i
  specialize hv i
  rw [ofs, add_sub_cancel_left]
  exact valMinAbs_intCast (by omega) (by omega)

/-- The projection of a function supported on the representatives has one term at each site. -/
private theorem sum_repBox_mul_ite {o : Site n} {R : ℕ} {m : (Fin 4 → ℤ) → ℝ}
    (hm : ∀ z, m z ≠ 0 → z ∈ repBox n R) (y : Site n) :
    ∑ z ∈ repBox n R, m z * (if ofs o z = y then 1 else 0) = m (ZMod.piValMinAbs (y - o)) := by
  rw [sum_eq_single (ZMod.piValMinAbs (y - o)), ite_eq_left (ofs_piValMinAbs_sub o y), mul_one]
  · intro z hz hne
    rw [ite_eq_right, mul_zero]
    rintro rfl
    exact hne (piValMinAbs_ofs_sub hz).symm
  · intro h
    rw [not_imp_comm.1 (hm _) h, zero_mul]

/-- **Two rows of equal mass on a periodic box differ by a bounded divergence**
(Supplement `lem:two-lattice-products`, the two means). The rows need not be positive, the box may
wrap around the torus, and the bound is the total variation, independently of `R` and `n`. -/
theorem exists_torus_divergence_of_sum_eq (o : Site n) (R : ℕ) (p q : Site n → ℝ)
    (hpq : ∀ y, p y ≠ 0 ∨ q y ≠ 0 → dinf y o ≤ R) (hsum : ∑ y, p y = ∑ y, q y) :
    ∃ a : Fin 4 → Site n → ℝ,
      (∀ ρ y, |a ρ y| ≤ (∑ x, |p x|) + ∑ x, |q x|) ∧
      (∀ ρ y, a ρ y ≠ 0 → dinf y o ≤ R) ∧
      ∀ y, p y - q y = ∑ ρ, (a ρ (y - unit n ρ) - a ρ y) := by
  classical
  -- Lift the rows to the signed representatives of `y - o`.
  let rep : Site n ↪ (Fin 4 → ℤ) :=
    ⟨fun y ↦ ZMod.piValMinAbs (y - o), ZMod.piValMinAbs_injective.comp sub_left_injective⟩
  let lift (f : Site n → ℝ) : (Fin 4 → ℤ) →₀ ℝ := (Finsupp.equivFunOnFinite.symm f).embDomain rep
  have lift_sum (f : Site n → ℝ) (g : (Fin 4 → ℤ) → ℝ → ℝ) (hg : ∀ z, g z 0 = 0) :
      (lift f).sum g = ∑ y, g (rep y) (f y) := by
    rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ fun _ ↦ hg _]
    rfl
  have lift_support (f : Site n → ℝ) (hf : ∀ y, f y ≠ 0 → dinf y o ≤ R) :
      (lift f).support ⊆ repBox n R := by
    rw [Finsupp.support_embDomain]
    intro z hz
    obtain ⟨y, hy, rfl⟩ := mem_map.1 hz
    exact piValMinAbs_sub_mem_repBox.2 (hf y (Finsupp.mem_support_iff.1 hy))
  obtain ⟨m, hm, hb, h⟩ := exists_sum_smul_sub_sum_smul_eq_sum_Icc ℝ (lift p) (lift q)
    (lift_support p fun y hy ↦ hpq y (.inl hy)) (lift_support q fun y hy ↦ hpq y (.inr hy))
    (by simpa only [lift_sum _ (fun _ r ↦ r) fun _ ↦ rfl] using hsum)
  refine ⟨fun ρ y ↦ m (rep y) ρ, fun ρ y ↦ ?_,
    fun ρ y hy ↦ piValMinAbs_sub_mem_repBox.1 (hm _ ρ hy), fun y ↦ ?_⟩
  · simpa only [lift_sum _ (fun _ r ↦ |r|) fun _ ↦ abs_zero] using hb (rep y) ρ
  -- Test the pairing identity against the indicator of the site `y`.
  have test (f : Site n → ℝ) :
      ((lift f).sum fun z r ↦ r • if ofs o z = y then (1 : ℝ) else 0) = f y := by
    rw [lift_sum f (fun z r ↦ r • if ofs o z = y then (1 : ℝ) else 0) fun _ ↦ zero_smul ℝ _]
    simp [rep, ofs_piValMinAbs_sub]
  have e := h fun z ↦ if ofs o z = y then 1 else 0
  rw [test, test, sum_comm] at e
  rw [e]
  refine sum_congr rfl fun ρ _ ↦ ?_
  simp only [smul_eq_mul, mul_sub, sum_sub_distrib, RegularAverages.ofs1, ← eq_sub_iff_add_eq]
  rw [sum_repBox_mul_ite (hm · ρ), sum_repBox_mul_ite (hm · ρ)]
  rfl

end CoreLean.WilsonLoop
