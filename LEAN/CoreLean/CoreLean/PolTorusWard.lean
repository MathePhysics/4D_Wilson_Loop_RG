module

public import CoreLean.PolarisationApprox2
public import Mathlib.Data.ZMod.ValMinAbs

@[expose] public section

/-! # `prop:polarisation`(iv) on the torus: the moments and the Ward identities cut at the seam

BALABAN_CORE.tex (`7b1bc7ee4571`), proof of `prop:polarisation`(iv): "We write `N ≔ ℓ_𝕋/a_j`, an even integer, and
`n(x) ∈ ℤ⁴`, with the coordinates in `(−½N, ½N]`, for the representative of `x/a_j` … for a polynomial `p` … let
`λ_p(x) ≔ p(n(x))`; then `λ_p(x + a_je_ν) − λ_p(x) = p(n(x) + e_ν) − p(n(x))` unless `n_ν(x) = ½N`, so that (iii) gives
`eq:polarisation-ward`."

The points of `T^{(j)}` are the `x : (ℤ/N)⁴`, with the representatives `nc x` (`valMinAbs`, the coordinates in
`(−N/2, N/2]`). A kernel `K_{μν}(x)` on the torus is read on `ℤ⁴` by `toZ K` (periodically), and its moments over the box
`boxS = nc((ℤ/N)⁴)` are the moments of `eq:polarisation-moments` (`m0_eq`, `m1_eq`, `m2_eq`), so that the identities of
`PolarisationWard` apply to the Ward sums over the box (`ward_eq`). If `Σ_{x,ν}K_{μν}(x)(λ(x + e_ν) − λ(x)) = 0` for every
function `λ` on the torus, the Ward sum of a polynomial `p` over the box is the sum, over the `x` and `ν` with
`n_ν(x) = N/2`, of `K_{μν}(x)(p(n(x) + e_ν) − p(n(x + e_ν)))` (`ward_seam`), since `n(x + e_ν) = n(x) + e_ν` elsewhere
(`nc_add_single`, `N` even).
* `nc`, `nc_cast`, `nc_injective`, `boxS`, `toZ`, `toZ_nc`, `sum_boxS`, `m0_eq`, `m1_eq`, `m2_eq`, `ward_eq`,
  `nc_add_single`, `ward_seam`. -/

open Finset

noncomputable section

namespace CoreLean
namespace Polarisation

variable {n : ℕ} [NeZero n]

/-- The representative of a point of the torus, with the coordinates in `(−n/2, n/2]`. -/
def nc (x : Fin 4 → ZMod n) : Fin 4 → ℤ := fun κ => (x κ).valMinAbs

omit [NeZero n] in
lemma nc_cast (x : Fin 4 → ZMod n) : (fun κ => ((nc x κ : ℤ) : ZMod n)) = x :=
  funext fun _ => ZMod.coe_valMinAbs _

omit [NeZero n] in
lemma nc_injective : Function.Injective (nc (n := n)) := fun x y h => by
  rw [← nc_cast x, ← nc_cast y, h]

lemma two_nc_mem (x : Fin 4 → ZMod n) (κ : Fin 4) : -(n : ℤ) < nc x κ * 2 ∧ nc x κ * 2 ≤ n :=
  ZMod.valMinAbs_mem_Ioc (x κ)

variable (n) in
/-- The box `(−n/2, n/2]⁴ ∩ ℤ⁴`. -/
def boxS : Finset (Fin 4 → ℤ) := univ.image (nc (n := n))

/-- The kernel read on `ℤ⁴`. -/
def toZ (K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → ℝ) : Fin 4 → Fin 4 → (Fin 4 → ℤ) → ℝ :=
  fun μ ν m => K μ ν (fun κ => (m κ : ZMod n))

variable (K : Fin 4 → Fin 4 → (Fin 4 → ZMod n) → ℝ)

omit [NeZero n] in
lemma toZ_nc (μ ν : Fin 4) (x : Fin 4 → ZMod n) : toZ K μ ν (nc x) = K μ ν x := by
  unfold toZ; rw [nc_cast]

lemma sum_boxS (f : (Fin 4 → ℤ) → ℝ) : ∑ m ∈ boxS n, f m = ∑ x : Fin 4 → ZMod n, f (nc x) :=
  sum_image fun _ _ _ _ h => nc_injective h

lemma m0_eq (μ ν : Fin 4) : m0 (boxS n) (toZ K) μ ν = ∑ x, K μ ν x := by
  unfold m0; rw [sum_boxS]; simp only [toZ_nc]

lemma m1_eq (μ ν κ : Fin 4) : m1 (boxS n) (toZ K) μ ν κ = ∑ x, K μ ν x * (nc x κ : ℝ) := by
  unfold m1; rw [sum_boxS]; simp only [toZ_nc]

lemma m2_eq (μ ν κ l : Fin 4) :
    m2 (boxS n) (toZ K) μ ν κ l = ∑ x, K μ ν x * ((nc x κ : ℝ) * (nc x l : ℝ)) := by
  unfold m2; rw [sum_boxS]; simp only [toZ_nc]

lemma ward_eq (μ : Fin 4) (p : (Fin 4 → ℤ) → ℝ) :
    ward (boxS n) (toZ K) μ p = ∑ x, ∑ ν, K μ ν x * (p (nc x + Pi.single ν 1) - p (nc x)) := by
  unfold ward; rw [sum_boxS]; simp only [toZ_nc]

/-- **The representative moves with the point**, except at the seam (`n` even). -/
lemma nc_add_single (hn : Even n) (x : Fin 4 → ZMod n) (ν : Fin 4) (h : nc x ν * 2 ≠ n) :
    nc (x + Pi.single ν 1) = nc x + Pi.single ν 1 := by
  funext κ
  by_cases hκ : κ = ν
  · subst hκ
    simp only [nc, Pi.add_apply, Pi.single_eq_same]
    obtain ⟨h1, h2⟩ := two_nc_mem x κ
    obtain ⟨k, hk⟩ := hn
    have h2' : nc x κ * 2 + 2 ≤ (n : ℤ) := by
      have hlt : nc x κ * 2 < (n : ℤ) := lt_of_le_of_ne h2 h
      have hk' : (n : ℤ) = (k : ℤ) + k := by exact_mod_cast hk
      omega
    refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, ⟨by unfold nc at h1; linarith, by unfold nc at h2'; linarith⟩⟩
    simp
  · simp only [nc, Pi.add_apply, Pi.single_eq_of_ne hκ, add_zero]

/-- **The Ward identity of a polynomial, cut at the seam.** -/
theorem ward_seam (hn : Even n) (μ : Fin 4)
    (hW : ∀ lam : (Fin 4 → ZMod n) → ℝ, ∑ x, ∑ ν, K μ ν x * (lam (x + Pi.single ν 1) - lam x) = 0)
    (p : (Fin 4 → ℤ) → ℝ) :
    |ward (boxS n) (toZ K) μ p| ≤ ∑ x, ∑ ν, if nc x ν * 2 = n then
      |K μ ν x| * |p (nc x + Pi.single ν 1) - p (nc (x + Pi.single ν 1))| else 0 := by
  have h0 := hW (fun x => p (nc x))
  have e : ward (boxS n) (toZ K) μ p =
      ∑ x, ∑ ν, K μ ν x * (p (nc x + Pi.single ν 1) - p (nc (x + Pi.single ν 1))) := by
    rw [ward_eq]
    have hd : ∀ (x : Fin 4 → ZMod n) (ν : Fin 4), K μ ν x * (p (nc x + Pi.single ν 1) - p (nc x)) =
        K μ ν x * (p (nc x + Pi.single ν 1) - p (nc (x + Pi.single ν 1))) +
          K μ ν x * (p (nc (x + Pi.single ν 1)) - p (nc x)) := fun x ν => by ring
    simp only [hd, Finset.sum_add_distrib, h0, add_zero]
  rw [e]
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
  refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ν _ => ?_)
  by_cases h : nc x ν * 2 = n
  · simp only [h, ↓reduceIte, abs_mul, le_refl]
  · simp only [h, ↓reduceIte, nc_add_single hn x ν h, sub_self, mul_zero, abs_zero, le_refl]

end Polarisation
end CoreLean

end
