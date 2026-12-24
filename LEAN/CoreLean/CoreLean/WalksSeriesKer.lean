/-
The kernel of `FΣ_nRⁿ` (BALABAN_CORE.tex, the proof of the statements of `thm:walks` on the block inverse, "The
series": "By `lem:composition` with `α = ½`, `S = 0`, … `R_Cⁿ` has the block bound `(c_Σ^{n-1}(C_rcM⁻¹)ⁿ, 0, δ/32)`, …
the term `C_0R_Cⁿ` has the block bound `(48B_sf(c_ΣC_rcM⁻¹)ⁿ, -4, δ/32)`; so the series converges in the norm of the
kernel bound, and its sum has the block bound `(96B_sf, -4, δ/32)`"): with the factors on one set (`pts = univ`),
each term is a walk (`walk_bound`), and the geometric series is summed under the kernel norm (`nrm_tsum_le`).

* `series_kernel`.
-/
module

public import CoreLean.WalksKer

@[expose] public section

open Finset Filter Topology

noncomputable section

namespace CoreLean
namespace WalksG

section SeriesKer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {β : Type*} [Fintype β] [DecidableEq β] {nrm : V → β → ℝ} {d : β → β → ℝ} {δ : ℝ}

/-- **The kernel of `FΣ_nRⁿ`** from the kernels of `F` and `R` on all of `β`, with `bc ≤ ½`. -/
theorem series_kernel (F R : V →L[ℂ] V) (hn : ∀ v y, 0 ≤ nrm v y) (hle : ∀ v y, nrm v y ≤ ‖v‖)
    (hsub2 : ∀ v w y, nrm (v + w) y ≤ nrm v y + nrm w y) (hneg : ∀ v y, nrm (-v) y = nrm v y)
    (hd : ∀ y y', 0 ≤ d y y') (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) (hδ : 0 < δ)
    {bF : β → ℝ} (hbF : ∀ y, 0 ≤ bF y) {b c : ℝ} (hb : 0 ≤ b)
    (hF : FBound nrm d δ ⇑F Finset.univ bF) (hR : FBound nrm d δ ⇑R Finset.univ fun _ => b)
    (hR1 : ‖R‖ < 1) (hsum : ∀ x, ∑ z, Real.exp (-(δ / 2 * d x z)) ≤ c) (hsmall : b * c ≤ 1 / 2) (μ : V) (y : β) :
    nrm ((F * ∑' n : ℕ, R ^ n) μ) y ≤ 2 * bF y * ∑ y', Real.exp (-(δ / 2 * d y y')) * nrm μ y' := by
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le).trans (hsum y)
  have hsumR : Summable fun n : ℕ => R ^ n := summable_geometric_of_norm_lt_one hR1
  set S := ∑ y', Real.exp (-(δ / 2 * d y y')) * nrm μ y' with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le (hn _ _)
  -- each term of the series as a walk on one set
  have hterm : ∀ n : ℕ, nrm ((F * R ^ n) μ) y ≤ bF y * (b * c) ^ n * S := fun n => by
    have hw := walk_bound (nrm := nrm) (pts := fun (_ : Unit) => (Finset.univ : Finset β)) (d := d) hn hd hδ
      (fun (_ : Unit) => ⇑F) (fun (_ : Unit) => ⇑R) hbF hb (fun _ => hF) (fun _ => hR) hsum () (List.replicate n ())
      μ y (fun y' => d y y') (fun y' _ => IsLow_dist (fun _ => Finset.univ) hd_tri _ y y')
    rw [applyE_replicate] at hw
    simp only [List.length_replicate] at hw
    rw [ContinuousLinearMap.mul_apply]
    exact hw
  have hq : 0 ≤ b * c := by positivity
  have hq1 : b * c < 1 := by linarith
  have hgeom : Summable fun n : ℕ => bF y * (b * c) ^ n * S :=
    ((summable_geometric_of_lt_one hq hq1).mul_left (bF y)).mul_right S
  have happ : (F * ∑' n : ℕ, R ^ n) μ = ∑' n : ℕ, (F * R ^ n) μ := by
    rw [← hsumR.tsum_mul_left]
    exact (ContinuousLinearMap.apply ℂ V μ).map_tsum (hsumR.mul_left _)
  have hsumv : Summable fun n : ℕ => (F * R ^ n) μ :=
    ((hsumR.mul_left F).mapL (ContinuousLinearMap.apply ℂ V μ))
  rw [happ]
  refine (nrm_tsum_le nrm hn hsub2 hneg hle _ hsumv y _ hgeom hterm).trans ?_
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hq hq1]
  have h2 : (1 - b * c)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hbF0 := hbF y
  calc bF y * (1 - b * c)⁻¹ * S ≤ bF y * 2 * S := by gcongr
    _ = 2 * bF y * S := by ring

end SeriesKer

end WalksG
end CoreLean

end
