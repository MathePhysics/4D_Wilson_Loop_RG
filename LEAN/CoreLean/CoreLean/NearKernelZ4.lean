import CoreLean.NearMomentCorrection
import CoreLean.PolTorusWard

/-! # The kernel on `ℤ⁴`

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the kernel on `ℤ⁴`": "Let `K̃(n) ≔ K_𝕋(x)` for
`n = n(x)` and `K̃(n) ≔ 0` for the other `n ∈ ℤ⁴`, let `μ_γ ≔ Σ_nn^γK̃(n)` for `|γ| ⩽ 3`, … Then `K ≔ K̃ − Σ_γμ_γφ_γ` has
vanishing moments of the orders at most three and `‖K(n)‖ ⩽ CM^{10}K₀²E₀e^{−δ|n|₁}`, the correction being supported in
`|n|₁ ⩽ 12` and at most `Cη_m`."

For a function `K_𝕋` on `(ℤ/ℓ)⁴` the function `K̃` on `ℤ⁴` is `K_𝕋` at the representatives `nc x` and `0` elsewhere
(`ktilde`); `nc` is injective (`nc_injective`), so `K̃(nc x) = K_𝕋(x)` (`ktilde_nc`), the moments of `K̃` are the sums
`Σ_xnc(x)^αK_𝕋(x)` (`mom_ktilde`), and a decay of `K_𝕋` in `|nc x|₁` is one of `K̃` (`ktilde_decay`). With
`moment_correction`: `kernel_Z4`.
* `nc_injective`, `ktilde`, `ktilde_nc`, `ktilde_summable`, `mom_ktilde`, `ktilde_decay`, `kernel_Z4`. -/

open Finset

noncomputable section

namespace CoreLean
namespace VanishingMoments

open Polarisation

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma nc_injective : Function.Injective (nc : (Fin 4 → ZMod n) → Z4) := fun x y h => by
  funext i
  have := congrArg (fun m : ℤ => (m : ZMod n)) (congrFun h i)
  simpa [nc, ZMod.coe_valMinAbs] using this

/-- `K̃`: `K_𝕋` at the representatives, `0` elsewhere. -/
def ktilde (KT : (Fin 4 → ZMod n) → ℂ) (z : Z4) : ℂ := ∑ x, if nc x = z then KT x else 0

lemma ktilde_nc (KT : (Fin 4 → ZMod n) → ℂ) (x : Fin 4 → ZMod n) : ktilde KT (nc x) = KT x := by
  unfold ktilde
  rw [Finset.sum_eq_single x (fun y _ hy => by simp only [ite_eq_right_iff]; exact fun h => absurd (nc_injective h) hy)
    (by simp)]
  simp

lemma ktilde_summable (KT : (Fin 4 → ZMod n) → ℂ) (α : Fin 4 → ℕ) :
    Summable fun z => mono α z • ktilde KT z := by
  classical
  refine summable_of_ne_finset_zero (s := Finset.univ.image (nc : (Fin 4 → ZMod n) → Z4)) fun z hz => ?_
  have h : ∀ x : Fin 4 → ZMod n, nc x ≠ z := fun x he => hz (Finset.mem_image.2 ⟨x, Finset.mem_univ _, he⟩)
  simp [ktilde, h]

/-- **The moments of `K̃`.** -/
lemma mom_ktilde (KT : (Fin 4 → ZMod n) → ℂ) (α : Fin 4 → ℕ) :
    Mom (ktilde KT) α = ∑ x, mono α (nc x) • KT x := by
  classical
  unfold Mom ktilde
  have hs : ∀ x : Fin 4 → ZMod n, Summable fun z : Z4 => mono α z • (if nc x = z then KT x else 0) := fun x => by
    refine summable_of_ne_finset_zero (s := {nc x}) fun z hz => ?_
    rw [Finset.mem_singleton] at hz
    simp [Ne.symm hz]
  simp_rw [Finset.smul_sum]
  rw [Summable.tsum_finsetSum fun x _ => hs x]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [tsum_eq_single (nc x) fun z hz => by simp [Ne.symm hz]]
  simp

/-- **A decay of `K_𝕋` in the representatives is a decay of `K̃`.** -/
lemma ktilde_decay (KT : (Fin 4 → ZMod n) → ℂ) {δ C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, ‖KT x‖ ≤ C * Real.exp (-δ * n1 (nc x))) : Decay δ C (ktilde KT) := by
  classical
  intro z
  by_cases hz : ∃ x : Fin 4 → ZMod n, nc x = z
  · obtain ⟨x, rfl⟩ := hz
    rw [ktilde_nc]; exact h x
  · push Not at hz
    have : ktilde KT z = 0 := by simp [ktilde, hz]
    rw [this, norm_zero]; positivity

/-- **The kernel on `ℤ⁴`** (see the module documentation): if `K_𝕋` decays in the representatives and its moments of
the orders at most three are at most `η`, the corrected kernel has vanishing moments of these orders, it is `K_𝕋` at the
representatives up to `2^{16}·81·ηe^{12δ}e^{−δ|z|₁}`, and it decays. -/
theorem kernel_Z4 (KT : (Fin 4 → ZMod n) → ℂ) {δ C η : ℝ} (hδ : 0 ≤ δ) (hC : 0 ≤ C) (hη : 0 ≤ η)
    (hdec : ∀ x, ‖KT x‖ ≤ C * Real.exp (-δ * n1 (nc x)))
    (hmom : ∀ α : Fin 4 → ℕ, ∑ i, α i < 4 → ‖∑ x, mono α (nc x) • KT x‖ ≤ η) :
    ∃ K : Z4 → ℂ, VanMom K 4 ∧
      (∀ z, ‖K z - ktilde KT z‖ ≤ 2 ^ 16 * 81 * η * Real.exp (12 * δ) * Real.exp (-δ * n1 z)) ∧
      ∀ z, ‖K z‖ ≤ (C + 2 ^ 16 * 81 * η * Real.exp (12 * δ)) * Real.exp (-δ * n1 z) := by
  obtain ⟨K, hK, hKd⟩ := moment_correction hδ hη (ktilde_summable KT) fun α hα => by
    rw [mom_ktilde]; exact hmom α hα
  refine ⟨K, hK, hKd, fun z => ?_⟩
  have h1 := hKd z
  have h2 := ktilde_decay KT hC hdec z
  have := norm_le_insert' (K z) (ktilde KT z)
  calc ‖K z‖ ≤ ‖K z - ktilde KT z‖ + ‖ktilde KT z‖ := by
        have := norm_sub_norm_le (K z) (ktilde KT z); linarith
    _ ≤ _ := by nlinarith

end VanishingMoments
end CoreLean

end
