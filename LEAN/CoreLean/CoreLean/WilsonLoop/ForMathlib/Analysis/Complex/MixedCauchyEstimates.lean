module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
public import Mathlib.Analysis.Normed.Module.Completion

/-!
# Cauchy estimates for mixed directional derivatives

## Main definitions and statements

* `mixedFDeriv 𝕜 w n l` differentiates in each direction `w i` in order, `n i` times.
* `AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_line'` gives the line estimate for
  arbitrary complex normed targets by passing to the completion.
* `AnalyticOnNhd.norm_mixedFDeriv_le_of_polydisc` combines these estimates on slices.

## Implementation notes

The calculus of mixed derivatives works over any nontrivially normed field. Only the
estimates use complex analysis, as in `Mathlib/Analysis/Complex/CauchyIntegral.lean`.

## References

[WL] `lem:pair-norm`(iii).
-/

@[expose] public section

noncomputable section

open Set UniformSpace

variable {ι D E : Type*} [NormedAddCommGroup D] [NormedAddCommGroup E]
  {s : Set D} {u v : D → E}

section Mixed

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 D] [NormedSpace 𝕜 E]
  (w : ι → D) (n : ι → ℕ)

/-- Mixed derivatives in the directions `w i`, with `n i` differentiations in each direction
([WL] `lem:pair-norm`(iii)). The list fixes the order before any appeal to symmetry.
Its head gives the outermost derivative. -/
def mixedFDeriv : List ι → (D → E) → D → E
  | [], a => a
  | i :: l, a => fun x ↦ iteratedFDeriv 𝕜 (n i) (mixedFDeriv l a) x (fun _ ↦ w i)

@[simp] theorem mixedFDeriv_nil (u : D → E) : mixedFDeriv 𝕜 w n [] u = u := rfl

theorem mixedFDeriv_cons (i : ι) (l : List ι) (u : D → E) (x : D) :
    mixedFDeriv 𝕜 w n (i :: l) u x =
      iteratedFDeriv 𝕜 (n i) (mixedFDeriv 𝕜 w n l u) x (fun _ ↦ w i) := rfl

variable {𝕜}

/-- Mixed derivatives remain analytic on an open set ([WL] `lem:pair-norm`(iii)). -/
theorem AnalyticOnNhd.mixedFDeriv (hu : AnalyticOnNhd 𝕜 u s) (hs : IsOpen s) (l : List ι) :
    AnalyticOnNhd 𝕜 (_root_.mixedFDeriv 𝕜 w n l u) s := by
  induction l with
  | nil => exact hu
  | cons i l ih =>
    intro x hx
    exact ((ContinuousMultilinearMap.apply 𝕜 (fun _ : Fin (n i) ↦ D) E
      (fun _ ↦ w i)).analyticAt _).comp (ih.iteratedFDeriv_of_isOpen hs (n i) x hx)

/-- Subtract before or after taking mixed derivatives on an open set
([WL] `lem:pair-norm`(iii)). -/
theorem mixedFDeriv_sub (hu : AnalyticOnNhd 𝕜 u s) (hv : AnalyticOnNhd 𝕜 v s)
    (hs : IsOpen s) (l : List ι) :
    EqOn (mixedFDeriv 𝕜 w n l (u - v)) (mixedFDeriv 𝕜 w n l u - mixedFDeriv 𝕜 w n l v) s := by
  induction l with
  | nil => exact fun _ _ ↦ rfl
  | cons i l ih =>
    intro x hx
    have he := (ih.eventuallyEq_of_mem (hs.mem_nhds hx)).iteratedFDeriv 𝕜 (n i)
    have hcd {a : D → E} (ha : AnalyticOnNhd 𝕜 a s) :
        ContDiffAt 𝕜 (n i) (mixedFDeriv 𝕜 w n l a) x :=
      ((ha.mixedFDeriv w n hs l).contDiffOn hs.uniqueDiffOn).contDiffAt (hs.mem_nhds hx)
    rw [Pi.sub_apply, mixedFDeriv_cons, he.eq_of_nhds,
      iteratedFDeriv_sub_apply (hcd hu) (hcd hv), sub_apply,
      mixedFDeriv_cons, mixedFDeriv_cons]

end Mixed

variable [NormedSpace ℂ D] [NormedSpace ℂ E]

/-- The line estimate for a possibly incomplete target on an open set
([WL] `lem:pair-norm`(iii)). Pass to the completion before applying Cauchy's estimate. -/
theorem AnalyticOnNhd.norm_iteratedFDeriv_apply_le_of_line' (hu : AnalyticOnNhd ℂ u s)
    (hs : IsOpen s) {x y : D} {r M : ℝ}
    (hr : 0 < r)
    (hline : ∀ t : ℂ, ‖t‖ < r → x + t • y ∈ s)
    (hM : ∀ t : ℂ, ‖t‖ < r → ‖u (x + t • y)‖ ≤ M) (k : ℕ) :
    ‖iteratedFDeriv ℂ k u x (fun _ ↦ y)‖ ≤ M * (k.factorial / r ^ k) := by
  let L : E →L[ℂ] Completion E := Completion.toComplL
  have hx : x ∈ s := by simpa using hline 0 (by simpa using hr)
  have ha : AnalyticOnNhd ℂ (L ∘ u) s := fun z hz ↦ (L.analyticAt _).comp (hu z hz)
  have hn (z : E) : ‖L z‖ = ‖z‖ := Completion.norm_coe _
  have h := ha.norm_iteratedFDeriv_apply_le_of_line (x := x) (v := y) zero_le_one hr
    (fun t ht ↦ hline t (by simpa using ht))
    (fun t ht ↦ (hn _).trans_le (hM t (by simpa using ht))) k
  have hcd : ContDiffAt ℂ k u x := (hu.contDiffOn hs.uniqueDiffOn).contDiffAt (hs.mem_nhds hx)
  rw [L.iteratedFDeriv_comp_left hcd le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, hn,
    one_pow, mul_one, mul_comm, mul_div_assoc] at h
  exact h

variable (w : ι → D) (n : ι → ℕ)

/-- Cauchy's estimate with separate radii and derivative orders on a polydisc in the
directions `w` ([WL] `lem:pair-norm`(iii)). Take the coordinate vectors for ordinary
partial derivatives. -/
theorem AnalyticOnNhd.norm_mixedFDeriv_le_of_polydisc (hu : AnalyticOnNhd ℂ u s)
    (hs : IsOpen s) {l : List ι} (hl : l.Nodup) {r : ι → ℝ} (hr : ∀ i ∈ l, 0 < r i)
    {x : D} (hdisc : ∀ z : ι → ℂ, (∀ i ∈ l, ‖z i‖ < r i) →
      x + (l.map fun i ↦ z i • w i).sum ∈ s) {M : ℝ} (hM : ∀ z ∈ s, ‖u z‖ ≤ M) :
    ‖_root_.mixedFDeriv ℂ w n l u x‖ ≤ M * (l.map fun i ↦ (n i).factorial / r i ^ n i).prod := by
  classical
  induction l generalizing x with
  | nil => simpa using hM _ (hdisc 0 (by simp))
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp hl
    have hri := hr i (by simp)
    have hrl (j) (hj : j ∈ l) := hr j (List.mem_cons_of_mem _ hj)
    have hslice (t : ℂ) (ht : ‖t‖ < r i) (z : ι → ℂ) (hz : ∀ j ∈ l, ‖z j‖ < r j) :
        x + t • w i + (l.map fun j ↦ z j • w j).sum ∈ s := by
      have h := hdisc (Function.update z i t) (by
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · simpa using ht
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
          exact hz j hj)
      have he : (l.map fun j ↦ Function.update z i t j • w j) =
          l.map fun j ↦ z j • w j := List.map_congr_left fun j hj ↦ by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
      simpa only [List.map_cons, List.sum_cons, Function.update_self, he, add_assoc] using h
    rw [mixedFDeriv_cons, List.map_cons, List.prod_cons, mul_comm (_ / _), ← mul_assoc]
    refine (hu.mixedFDeriv w n hs l).norm_iteratedFDeriv_apply_le_of_line' hs hri ?_
      (fun t ht ↦ ih hl hrl (hslice t ht)) (n i)
    intro t ht
    simpa using hslice t ht 0 (fun j hj ↦ by simpa using hrl j hj)
