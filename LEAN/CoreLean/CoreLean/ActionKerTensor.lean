module

public import CoreLean.ActionKerMoments

@[expose] public section

/-! # The moments of the kernel of the minimal form, componentwise

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(iii): "so that the identities
`eq:polarisation-moments` hold for `Π^∞` with the number `1` in the place of `β`".

From the moments in the directions `v = e_κ` and `v = e_κ + e_λ` (`kerK_moments_v`): `Σ_xK_{μν}(x) = 0` exactly
(`kerK_sum_zero`), `|Σ_xK_{μν}(x)x_κ| ⩽ 4E` and
`|Σ_xK_{μν}(x)x_κx_λ − (δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} − 2δ_{μν}δ_{κλ})| ⩽ 24E` (`kerK_moments`), with `x` the centred
coordinates of the torus of the side `K₀` in the unit `a_j`. In particular `Σ_xK_{12}(x)x₁x₂` is `1` up to `24E`.
* `dlt`, `tensorT`, `kerK_sum_zero`, `cvec_single`, `cvec_pair`, `kerK_moments`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open TorusFourier MomentumSymbols

/-- `δ_{ab}`. -/
def dlt (a b : Fin 4) : ℝ := if a = b then 1 else 0

/-- `δ_{μκ}δ_{νλ} + δ_{μλ}δ_{νκ} − 2δ_{μν}δ_{κλ}`. -/
def tensorT (μ ν κ l : Fin 4) : ℝ := dlt μ κ * dlt ν l + dlt μ l * dlt ν κ - 2 * dlt μ ν * dlt κ l

/-- **The kernel has the sum zero.** -/
lemma kerK_sum_zero (r K : ℕ) [NeZero K] (μ ν : Fin 4) : ∑ x : TorusFourier.Tor K, kerK r K μ ν x = 0 := by
  have h := hat_kerK r K μ ν 0
  simp only [↓reduceIte] at h
  unfold hat at h
  simp only [neg_zero, ch_zero_left, one_mul] at h
  exact_mod_cast h

/-- The unit vector `e_κ ∈ ℤ⁴`. -/
def ev (κ : Fin 4) : Fin 4 → ℤ := Pi.single κ 1

lemma ev_apply (κ i : Fin 4) : ev κ i = if i = κ then 1 else 0 := by
  unfold ev; by_cases h : i = κ
  · subst h; simp
  · simp [h]

lemma cvec_single (μ ν κ : Fin 4) : cvec μ ν (ev κ) = dlt μ ν - dlt μ κ * dlt ν κ := by
  unfold cvec dlt
  simp only [ev_apply]
  by_cases h1 : μ = κ <;> by_cases h2 : ν = κ <;> by_cases h5 : μ = ν <;>
    simp_all

lemma cvec_pair (μ ν κ l : Fin 4) (hkl : κ ≠ l) :
    cvec μ ν (ev κ + ev l) = 2 * dlt μ ν - (dlt μ κ + dlt μ l) * (dlt ν κ + dlt ν l) := by
  unfold cvec dlt
  simp only [Pi.add_apply, ev_apply]
  fin_cases κ <;> fin_cases l <;> fin_cases μ <;> fin_cases ν <;> simp_all [Fin.sum_univ_four] <;> norm_num

/-- The real form of the bounds of `kerK_moments_v`. -/
lemma kerK_moments_v_real (r rL K₀ : ℕ) [NeZero K₀] (hrL : 1 ≤ rL) (hK₀ : 4 ≤ K₀) (μ ν : Fin 4) {C δ : ℝ}
    (hδ : 0 < δ)
    (hdec : ∀ m (x : TorusFourier.Tor (Kc rL K₀ m)), |kerK r (Kc rL K₀ m) μ ν x| ≤ C * Real.exp (-(δ * Blocks.dinf 0 x)))
    {v : Fin 4 → ℤ} (hv1 : ∀ i, |v i| ≤ 1) (hv0 : v ≠ 0) :
    |∑ x : TorusFourier.Tor K₀, kerK r K₀ μ ν x * ∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ)| ≤
        4 * (momB C δ * Real.exp (-(δ * K₀ / 4)) / (1 - Real.exp (-(δ / 2)))) ∧
      |∑ x : TorusFourier.Tor K₀, kerK r K₀ μ ν x * (∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ)) ^ 2 -
        -2 * cvec μ ν v| ≤ 16 * (momB C δ * Real.exp (-(δ * K₀ / 4)) / (1 - Real.exp (-(δ / 2)))) := by
  obtain ⟨h1, h2⟩ := kerK_moments_v r rL K₀ hrL hK₀ μ ν hδ hdec hv1 hv0
  constructor
  · have h1' : ‖((∑ x : TorusFourier.Tor K₀, kerK r K₀ μ ν x * ∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ) : ℝ) : ℂ)‖ ≤
        4 * (momB C δ * Real.exp (-(δ * K₀ / 4)) / (1 - Real.exp (-(δ / 2)))) := by push_cast at h1 ⊢; exact h1
    rwa [Complex.norm_real, Real.norm_eq_abs] at h1'
  · have h2' : ‖((∑ x : TorusFourier.Tor K₀, kerK r K₀ μ ν x * (∑ i, (v i : ℝ) * (Polarisation.nc x i : ℝ)) ^ 2 -
        -2 * cvec μ ν v : ℝ) : ℂ)‖ ≤ 16 * (momB C δ * Real.exp (-(δ * K₀ / 4)) / (1 - Real.exp (-(δ / 2)))) := by
      push_cast at h2 ⊢; exact h2
    rwa [Complex.norm_real, Real.norm_eq_abs] at h2'

/-- **The moments of the kernel** (see the module documentation). -/
theorem kerK_moments (r rL K₀ : ℕ) [NeZero K₀] (hrL : 1 ≤ rL) (hK₀ : 4 ≤ K₀) (μ ν : Fin 4) {C δ : ℝ} (hδ : 0 < δ)
    (hdec : ∀ m (x : TorusFourier.Tor (Kc rL K₀ m)), |kerK r (Kc rL K₀ m) μ ν x| ≤ C * Real.exp (-(δ * Blocks.dinf 0 x))) :
    ∑ x : TorusFourier.Tor K₀, kerK r K₀ μ ν x = 0 ∧
      (∀ κ, |∑ x : TorusFourier.Tor K₀, kerK r K₀ μ ν x * (Polarisation.nc x κ : ℝ)| ≤
        4 * (momB C δ * Real.exp (-(δ * K₀ / 4)) / (1 - Real.exp (-(δ / 2))))) ∧
      (∀ κ l, |∑ x : TorusFourier.Tor K₀, kerK r K₀ μ ν x * ((Polarisation.nc x κ : ℝ) * (Polarisation.nc x l : ℝ)) -
        tensorT μ ν κ l| ≤ 24 * (momB C δ * Real.exp (-(δ * K₀ / 4)) / (1 - Real.exp (-(δ / 2))))) := by
  set E := momB C δ * Real.exp (-(δ * K₀ / 4)) / (1 - Real.exp (-(δ / 2))) with hE
  have hev1 : ∀ κ i, |ev κ i| ≤ 1 := fun κ i => by rw [ev_apply]; split_ifs <;> simp
  have hev0 : ∀ κ, ev κ ≠ 0 := fun κ h => by have := congrFun h κ; rw [ev_apply] at this; simp at this
  have hw1 : ∀ κ (x : TorusFourier.Tor K₀), ∑ i, (ev κ i : ℝ) * (Polarisation.nc x i : ℝ) = Polarisation.nc x κ :=
    fun κ x => by
      rw [Finset.sum_eq_single κ (fun i _ hi => by simp [ev_apply, hi]) (by simp)]
      rw [ev_apply]; simp
  have hs : ∀ κ, |∑ x : TorusFourier.Tor K₀, kerK r K₀ μ ν x * (Polarisation.nc x κ : ℝ) ^ 2 -
      -2 * cvec μ ν (ev κ)| ≤ 16 * E := fun κ => by
    have := (kerK_moments_v_real r rL K₀ hrL hK₀ μ ν hδ hdec (hev1 κ) (hev0 κ)).2
    simp only [hw1] at this
    exact this
  have hE0 : 0 ≤ E := by
    have h := (abs_nonneg _).trans (hs 0)
    linarith
  refine ⟨kerK_sum_zero r K₀ μ ν, fun κ => ?_, fun κ l => ?_⟩
  · have := (kerK_moments_v_real r rL K₀ hrL hK₀ μ ν hδ hdec (hev1 κ) (hev0 κ)).1
    simp only [hw1] at this
    exact this
  · by_cases hkl : κ = l
    · subst hkl
      have h := hs κ
      have e : tensorT μ ν κ κ = -2 * cvec μ ν (ev κ) := by
        rw [cvec_single]; unfold tensorT dlt; split_ifs <;> simp_all <;> norm_num
      rw [e]
      simp only [← sq]
      linarith only [h, hE0]
    · have hev1' : ∀ i, |(ev κ + ev l) i| ≤ 1 := fun i => by
        fin_cases i <;> fin_cases κ <;> fin_cases l <;> simp_all [ev_apply]
      have hev0' : ev κ + ev l ≠ 0 := fun h => by
        have := congrFun h κ
        simp only [Pi.add_apply, ev_apply, Pi.zero_apply, ite_true, hkl, ite_false] at this
        norm_num at this
      have hp := (kerK_moments_v_real r rL K₀ hrL hK₀ μ ν hδ hdec hev1' hev0').2
      have hw2 : ∀ x : TorusFourier.Tor K₀, ∑ i, (((ev κ + ev l) i : ℤ) : ℝ) * (Polarisation.nc x i : ℝ) =
          Polarisation.nc x κ + Polarisation.nc x l := fun x => by
        simp only [Pi.add_apply, Int.cast_add, add_mul, Finset.sum_add_distrib, hw1]
      simp only [hw2] at hp
      have hsk := hs κ
      have hsl := hs l
      have e : tensorT μ ν κ l = (-(-2 * cvec μ ν (ev κ + ev l)) + (-2 * cvec μ ν (ev κ)) +
          (-2 * cvec μ ν (ev l))) / (-2) := by
        rw [cvec_pair μ ν κ l hkl, cvec_single, cvec_single]
        unfold tensorT; simp only [dlt, hkl, ite_false]; ring
      have hsplit : ∑ x : TorusFourier.Tor K₀, kerK r K₀ μ ν x * ((Polarisation.nc x κ : ℝ) * (Polarisation.nc x l : ℝ)) =
          ((∑ x : TorusFourier.Tor K₀, kerK r K₀ μ ν x * ((Polarisation.nc x κ : ℝ) + Polarisation.nc x l) ^ 2) -
            (∑ x : TorusFourier.Tor K₀, kerK r K₀ μ ν x * (Polarisation.nc x κ : ℝ) ^ 2) -
            (∑ x : TorusFourier.Tor K₀, kerK r K₀ μ ν x * (Polarisation.nc x l : ℝ) ^ 2)) / 2 := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
      rw [hsplit, e]
      rw [abs_le] at hp hsk hsl ⊢
      constructor <;> linarith [hp.1, hp.2, hsk.1, hsk.2, hsl.1, hsl.2]

end RetainedSmallField
end CoreLean

end
