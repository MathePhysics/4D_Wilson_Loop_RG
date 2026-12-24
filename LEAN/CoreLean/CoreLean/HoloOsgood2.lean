module

public import CoreLean.HoloOsgood1
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.Normed.Ring.InfiniteSum

@[expose] public section

/-! # Holomorphic maps of several variables are analytic, II: the multiple geometric series

For `a ∈ ℂⁿ` with `|a_i| < 1`, `Σ_{α ∈ ℕⁿ} Π_i a_i^{α_i} = Π_i (1 − a_i)⁻¹`, absolutely (`hasSum_geom_multi`), by
induction on `n`: `Fin.consEquiv` splits off the first index, and the product of the geometric series of the first
variable with the multiple series of the others is the series of the products
(`summable_mul_of_summable_norm`, `tsum_mul_tsum_of_summable_norm`).

So the Cauchy kernel expands on the torus (`kernel_expansion`): for `|ζ_i − c_i| = R_i` and `|z_i − c_i| < R_i`,
`Π_i (ζ_i − z_i)⁻¹ = Σ_α Π_i (z_i − c_i)^{α_i} (ζ_i − c_i)^{−(α_i + 1)}`, absolutely.
* `hasSum_geom_multi`, `kernel_expansion`. -/

open Complex Set MeasureTheory Metric
open scoped Real

noncomputable section

namespace CoreLean
namespace HoloOsgood

/-- **The multiple geometric series** (see the module documentation). -/
theorem hasSum_geom_multi (n : ℕ) : ∀ (a : Fin n → ℂ), (∀ i, ‖a i‖ < 1) →
    Summable (fun α : Fin n → ℕ => ‖∏ i, a i ^ α i‖) ∧
      HasSum (fun α : Fin n → ℕ => ∏ i, a i ^ α i) (∏ i, (1 - a i)⁻¹) := by
  induction n with
  | zero =>
    intro a _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, norm_one]
    refine ⟨Summable.of_finite, ?_⟩
    simpa using hasSum_fintype (fun _ : Fin 0 → ℕ => (1 : ℂ))
  | succ n ih =>
    intro a ha
    obtain ⟨hs, hh⟩ := ih (a ∘ Fin.succ) fun j => ha j.succ
    have h0 : ‖a 0‖ < 1 := ha 0
    have hg : HasSum (fun k : ℕ => a 0 ^ k) (1 - a 0)⁻¹ := hasSum_geometric_of_norm_lt_one h0
    have hgn : Summable (fun k : ℕ => ‖a 0 ^ k‖) := by
      simp only [norm_pow]; exact summable_geometric_of_lt_one (norm_nonneg _) h0
    have hcomp : ∀ p : ℕ × (Fin n → ℕ), (∏ i, a i ^ (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ) p) i) =
        a 0 ^ p.1 * ∏ j, (a ∘ Fin.succ) j ^ p.2 j := fun p => by
      rw [Fin.consEquiv_apply, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
    have hprodN : Summable (fun p : ℕ × (Fin n → ℕ) => ‖a 0 ^ p.1 * ∏ j, (a ∘ Fin.succ) j ^ p.2 j‖) :=
      Summable.mul_norm (f := fun k : ℕ => a 0 ^ k) (g := fun β : Fin n → ℕ => ∏ j, (a ∘ Fin.succ) j ^ β j) hgn hs
    have hsum : HasSum (fun p : ℕ × (Fin n → ℕ) => a 0 ^ p.1 * ∏ j, (a ∘ Fin.succ) j ^ p.2 j)
        ((1 - a 0)⁻¹ * ∏ j, (1 - (a ∘ Fin.succ) j)⁻¹) := by
      have hS := summable_mul_of_summable_norm (f := fun k : ℕ => a 0 ^ k)
        (g := fun β : Fin n → ℕ => ∏ j, (a ∘ Fin.succ) j ^ β j) hgn hs
      have ht := tsum_mul_tsum_of_summable_norm (f := fun k : ℕ => a 0 ^ k)
        (g := fun β : Fin n → ℕ => ∏ j, (a ∘ Fin.succ) j ^ β j) hgn hs
      rw [hg.tsum_eq, hh.tsum_eq] at ht
      rw [ht]
      exact hS.hasSum
    refine ⟨?_, ?_⟩
    · rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).summable_iff]
      refine hprodN.congr fun p => ?_
      simp only [Function.comp_apply, hcomp]
    · rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => ℕ)).hasSum_iff, Fin.prod_univ_succ]
      refine hsum.congr_fun fun p => ?_
      simp only [Function.comp_apply, hcomp]

/-- **The expansion of the Cauchy kernel on the torus** (see the module documentation). -/
theorem kernel_expansion {n : ℕ} {c z ζ : Fin n → ℂ} (hζ : ∀ i, ζ i - c i ≠ 0)
    (hz : ∀ i, ‖z i - c i‖ < ‖ζ i - c i‖) :
    Summable (fun α : Fin n → ℕ => ‖∏ i, (z i - c i) ^ α i * (ζ i - c i)⁻¹ ^ (α i + 1)‖) ∧
      HasSum (fun α : Fin n → ℕ => ∏ i, (z i - c i) ^ α i * (ζ i - c i)⁻¹ ^ (α i + 1)) (∏ i, (ζ i - z i)⁻¹) := by
  set a : Fin n → ℂ := fun i => (z i - c i) / (ζ i - c i) with hadef
  have ha : ∀ i, ‖a i‖ < 1 := fun i => by
    rw [hadef, norm_div, div_lt_one (norm_pos_iff.2 (hζ i))]; exact hz i
  obtain ⟨hs, hh⟩ := hasSum_geom_multi n a ha
  have hterm : ∀ α : Fin n → ℕ, (∏ i, (z i - c i) ^ α i * (ζ i - c i)⁻¹ ^ (α i + 1)) =
      (∏ i, (ζ i - c i)⁻¹) * ∏ i, a i ^ α i := fun α => by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [hadef]
    rw [div_pow, pow_succ, div_eq_mul_inv, inv_pow]
    ring
  have hval : (∏ i, (ζ i - z i)⁻¹) = (∏ i, (ζ i - c i)⁻¹) * ∏ i, (1 - a i)⁻¹ := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h1 : ζ i - z i ≠ 0 := by
      intro h
      have := hz i
      rw [show z i - c i = ζ i - c i by rw [sub_eq_zero.1 h]] at this
      exact lt_irrefl _ this
    have e1 : (1 : ℂ) - (z i - c i) / (ζ i - c i) = (ζ i - z i) / (ζ i - c i) := by
      rw [one_sub_div (hζ i)]; congr 1; ring
    simp only [hadef]
    rw [e1, inv_div, mul_div_assoc', inv_mul_cancel₀ (hζ i), one_div]
  refine ⟨?_, ?_⟩
  · refine (hs.mul_left ‖∏ i, (ζ i - c i)⁻¹‖).congr fun α => ?_
    rw [hterm, norm_mul]
  · rw [hval]
    refine (hh.mul_left (∏ i, (ζ i - c i)⁻¹)).congr_fun fun α => ?_
    rw [hterm]

end HoloOsgood
end CoreLean
