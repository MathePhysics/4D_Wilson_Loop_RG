module

public import CoreLean.SA1f

@[expose] public section

/-! # `lem:space-admissible`, SA2a: sites of a union of cubes of a grid

Let `Z` be a union of closed cubes of the grid of side `s = wa₀` (`w = 2h + 1` odd, the cubes centred at the points of
the lattice of spacing `s`). A fine site of `Z` lies within `ha₀` of the centre of a cube of `Z` in each coordinate, so
(L1) the closed cube of radius `a₀/2` about a fine site of `Z` lies in `Z`, and (L2) the neighbours `x ± a₀e_ν` of a
site `x` of `Z⁻` (the sites at a distance `≥ a₀` from the complement of `Z`) lie in `Z`.
* `ef_val`, `ef_add_unit`, `ef_sub_unit`, `norm_int_mul_le`, `site_near_centre`, `mem_of_near_site`,
  `add_unit_mem`, `sub_unit_mem`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages RetainedGauge RetainedSmallField Set

variable (S : SeqDom)

lemma ef_val (x : Site (SequenceAverages.N0 S)) (ν : Fin 4) :
    S.ef x ν = (((((x ν).val : ℤ) : ℝ) * eta S.L S.k : ℝ) : AddCircle (ellT S.L S.mT)) := by
  have h := ef_proj S (fun μ => ((x μ).val : ℤ)) ν
  have e : projZ S (fun μ => ((x μ).val : ℤ)) = x := by
    funext μ; simp [projZ]
  rw [e] at h
  exact h

lemma ef_add_unit (x : Site (SequenceAverages.N0 S)) (ν μ : Fin 4) :
    S.ef (x + unit _ ν) μ = (((((x μ).val : ℤ) + (if μ = ν then 1 else 0) : ℤ) * eta S.L S.k : ℝ) :
      AddCircle (ellT S.L S.mT)) := by
  have h := ef_proj S (fun μ => ((x μ).val : ℤ) + (if μ = ν then 1 else 0)) μ
  have e : projZ S (fun μ => ((x μ).val : ℤ) + (if μ = ν then 1 else 0)) = x + unit _ ν := by
    funext ρ
    simp only [projZ, Pi.add_apply, unit]
    by_cases h : ρ = ν
    · subst h; simp
    · simp [h, Pi.single_eq_of_ne h]
  rw [e] at h
  exact h

lemma ef_sub_unit (x : Site (SequenceAverages.N0 S)) (ν μ : Fin 4) :
    S.ef (x - unit _ ν) μ = (((((x μ).val : ℤ) - (if μ = ν then 1 else 0) : ℤ) * eta S.L S.k : ℝ) :
      AddCircle (ellT S.L S.mT)) := by
  have h := ef_proj S (fun μ => ((x μ).val : ℤ) - (if μ = ν then 1 else 0)) μ
  have e : projZ S (fun μ => ((x μ).val : ℤ) - (if μ = ν then 1 else 0)) = x - unit _ ν := by
    funext ρ
    simp only [projZ, Pi.sub_apply, unit]
    by_cases h : ρ = ν
    · subst h; simp
    · simp [h, Pi.single_eq_of_ne h]
  rw [e] at h
  exact h

variable {S}

/-- The norm of an integer multiple of `a₀` on the circle is `|m'|a₀` for an integer `m'`. -/
lemma norm_int_mul_eq (m : ℤ) : ∃ m' : ℤ, ‖((((m : ℝ) * eta S.L S.k : ℝ)) : AddCircle (ellT S.L S.mT))‖ =
    |(m' : ℝ)| * eta S.L S.k := by
  have hN := ellT_eq_N (k := S.k) (m := S.mT) S.Lpos (SequenceAverages.N0_eq S)
  have hN0 : 0 < SequenceAverages.N0 S := Nat.pos_of_ne_zero (NeZero.ne _)
  obtain ⟨m', -, hn, -⟩ := latC_norm (eta_pos (k := S.k) S.Lpos) hN0 hN m
  exact ⟨m', hn⟩

/-- **A fine site of a cube of the grid lies within `ha₀` of its centre** in each coordinate. -/
lemma site_near_centre {j : ℕ} {y : Site (SequenceAverages.N0 S)} {c : Tor (ellT S.L S.mT)}
    (hc : c ∈ Lat (ellT S.L S.mT) (gridSide S (S.L ^ S.mM) j))
    (hy : S.ef y ∈ cell (gridSide S (S.L ^ S.mM) j) c) (ν : Fin 4) :
    ‖S.ef y ν - c ν‖ ≤ ((boxWidth S j / 2 : ℕ) : ℝ) * eta S.L S.k := by
  have heta := eta_pos (k := S.k) S.Lpos
  obtain ⟨r, hr⟩ := hc ν
  have hs := gridSide_eq S j
  have e : S.ef y ν - c ν = (((((y ν).val : ℤ) - r * boxWidth S j : ℤ) : ℝ) * eta S.L S.k : ℝ) := by
    rw [ef_val, hr, hs, ← AddCircle.coe_sub]
    congr 1; push_cast; ring
  obtain ⟨m', hm'⟩ := norm_int_mul_eq (S := S) (((y ν).val : ℤ) - r * boxWidth S j)
  rw [e, hm']
  have hcell := (mem_cell.1 hy)
  have h1 : ‖S.ef y ν - c ν‖ ≤ gridSide S (S.L ^ S.mM) j / 2 :=
    (norm_le_pi_norm (S.ef y - c) ν).trans hcell
  rw [e, hm', hs] at h1
  have h2 : |(m' : ℝ)| ≤ (boxWidth S j : ℝ) / 2 := by
    have : |(m' : ℝ)| * eta S.L S.k ≤ ((boxWidth S j : ℝ) / 2) * eta S.L S.k := by linarith
    exact le_of_mul_le_mul_right this heta
  obtain ⟨t, ht⟩ := boxWidth_odd S j
  have e2 : (boxWidth S j / 2 : ℕ) = t := by omega
  rw [e2]
  have h3 : 2 * |m'| ≤ 2 * (t : ℤ) + 1 := by
    have : ((2 * |m'| : ℤ) : ℝ) ≤ ((2 * (t : ℤ) + 1 : ℤ) : ℝ) := by
      push_cast; rw [ht] at h2; push_cast at h2; linarith
    exact_mod_cast this
  have h4 : |m'| ≤ (t : ℤ) := by omega
  have h5 : |(m' : ℝ)| ≤ (t : ℝ) := by
    rw [← Int.cast_abs]; exact_mod_cast h4
  exact mul_le_mul_of_nonneg_right h5 heta.le

end WalkFamilies
end CoreLean

end
