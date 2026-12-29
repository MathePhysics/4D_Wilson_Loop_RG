module

public import CoreLean.WilsonLoop.Core.BondCurvature
public import CoreLean.WilsonLoop.Core.FibreMinimiser

/-!
# Uniqueness of the minimiser on one fibre, up to gradients

The energy `F(a) = ½ Σ_l Σ_{μν} |∂_μ(l) a_ν(l) - ∂_ν(l) a_μ(l)|²` of a family of amplitudes on a
fibre (upstream's `MomentumMinimal.Fq`) does not see the multiples of the symbols `∂(l)`.  Its
minimiser under a prescribed average (`MomentumMinimal.isLeast_Fq`) is unique up to these.

## Main statements

* `MomentumMinimal.exists_eq_add_smul_of_isMinOn`: two minimisers differ by a family `t(l) ∂(l)`.

## References

* Supplement `S-lem:alias-summability`(i); Core `prop:momentum-space`(iv).
-/

@[expose] public section

open Finset

namespace CoreLean.MomentumMinimal

variable {ι : Type*} [Fintype ι] {D w B C : ι → Fin 4 → ℂ} {z : Fin 4 → ℂ}

/-- **The minimiser on a fibre is unique up to gradients** (Supplement
`S-lem:alias-summability`(i)): if `B` minimises the energy under the average `z` and the energy of
`C`, with the same average, is not larger, then `B(l) = C(l) + t(l) ∂(l)`.  By the parallelogram
identity at the midpoint the difference has the energy zero, so its wedge with `∂(l)` vanishes.
It is the fibre counterpart of `Scales.exists_eq_add_bondGradient_of_isMinOn`. -/
theorem exists_eq_add_smul_of_isMinOn (hD : ∀ i, 0 < nsq (D i)) (hB : Adm w z B) (hC : Adm w z C)
    (hm : IsMinOn (Fq D) {Y | Adm w z Y} B) (hle : Fq D C ≤ Fq D B) :
    ∃ t : ι → ℂ, ∀ i, B i = C i + t i • D i := by
  have hmid : Adm w z (fun i μ ↦ (B i μ + C i μ) / 2) := by
    intro μ
    simp only [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib, hB μ, hC μ]
    ring
  have he : 4 * Fq D (fun i μ ↦ (B i μ + C i μ) / 2) + Fq D (B - C) =
      2 * (Fq D B + Fq D C) := by
    unfold Fq
    rw [mul_left_comm, ← mul_add, ← mul_add, mul_left_comm (2 : ℝ)]
    congr 1
    simp only [mul_sum, ← sum_add_distrib, Pi.sub_apply]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    set x := D i μ * B i ν - D i ν * B i μ
    set y := D i μ * C i ν - D i ν * C i μ
    rw [show D i μ * ((B i ν + C i ν) / 2) - D i ν * ((B i μ + C i μ) / 2) =
      (x + y) / 2 by dsimp [x, y]; ring,
      show D i μ * (B i ν - C i ν) - D i ν * (B i μ - C i μ) =
        x - y by dsimp [x, y]; ring, norm_div, Complex.norm_ofNat]
    nlinarith [parallelogram_law_with_norm ℝ x y]
  have he0 : Fq D (B - C) ≤ 0 := by
    have hm' : Fq D B ≤ Fq D (fun i μ ↦ (B i μ + C i μ) / 2) := hm hmid
    linarith
  rw [Fq_eq_sum_wedgeNormSq] at he0
  refine ⟨fun i ↦ ip (D i) ((B - C) i) / nsq (D i), fun i ↦ ?_⟩
  have hw := wedgeNormSq_eq_zero_iff.mp (le_antisymm
    ((single_le_sum (fun j _ ↦ wedgeNormSq_nonneg (D j) ((B - C) j)) (mem_univ i)).trans he0)
    (wedgeNormSq_nonneg _ _))
  rw [← eq_smul_of_forall_mul_eq (hD i) hw, Pi.sub_apply, add_sub_cancel]

end CoreLean.MomentumMinimal
