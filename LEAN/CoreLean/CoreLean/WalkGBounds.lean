/-
The bounds of `G` from those of the factors (BALABAN_CORE.tex, the proof of `thm:walks`, "the bounds of `G` in the
supremum and in the Hölder norms", (a): "Since `GJ = Σ_□F_□(Σ_RJ)`, the bounds of `F_□`, `𝒟F_□`, `Δ_𝐔F_□`, and
`ζ𝒟F_□` on the restrictions of `Σ_RJ` to the blocks give the bounds of `GJ`, `𝒟GJ`, `Δ_𝐔GJ`, and `ζ𝒟GJ`"), in
abstract form with the block-bound calculus:

* `BB_of_KB`: a kernel bound is a block bound with `p = 0` in `𝕋`;
* `BB_after_series`: if `E` (any of `G_0`, `𝒟G_0`, `Δ_𝐔G_0`, `ζ𝒟G_0`, each a sum `Σ_□` of the corresponding operation on
  `F_□`, whose block bound `BB_sum_count` gives from those of the cubes) has the block bound `(b_E, p, δ)`, and
  `Σ_R = I + (Σ_R - I)` with `Σ_R - I` of the kernel bound `(2b, δ/2)` (`KB_series`), then `EΣ_R` has the block bound
  `(b_E + cb_E·2b, p, δ/4)` (`lem:composition` with `α = ½`; the core halves the rate at each of these steps).
-/
module

public import CoreLean.WalkGPowers
public import CoreLean.BlockCalcDiag

@[expose] public section

open Finset

noncomputable section

namespace CoreLean
namespace WalkGSeries

open BlockCalc

variable {β : Type*} [Fintype β] [DecidableEq β] {V W : Type*}

/-- A kernel bound is a block bound with `p = 0` in `𝕋`. -/
lemma BB_of_KB {a : β → ℝ} {d : β → β → ℝ} {nrm : V → β → ℝ} {T : V → V} {b δ : ℝ} (h : KB nrm d T b δ) :
    BB a d T nrm nrm Finset.univ Finset.univ b 0 δ := by
  intro f y
  refine ⟨fun hy => absurd (Finset.mem_univ y) hy, fun _ => ?_⟩
  simpa using h f y

/-- **The block bound after the series**: `EΣ_R = E + E(Σ_R - I)` has the block bound `(b_E + cb_E·2b, p, δ/4)`. -/
theorem BB_after_series [AddCommGroup V] [AddCommGroup W] {a : β → ℝ} {d : β → β → ℝ} (ha : ∀ y, 0 < a y)
    (hd : ∀ y z, 0 ≤ d y z) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z) {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 ≤ ε)
    (hup : ∀ y z, a z ≤ L * a y * Real.exp (ε * d y z))
    (hdn : ∀ y z, (a z)⁻¹ ≤ L * (a y)⁻¹ * Real.exp (ε * d y z))
    {nrm₁ : V → β → ℝ} {nrm₂ : W → β → ℝ} (hn₁ : ∀ v y, 0 ≤ nrm₁ v y) (hn₂ : ∀ v y, 0 ≤ nrm₂ v y)
    (hsub₂ : ∀ u v y, nrm₂ (u + v) y ≤ nrm₂ u y + nrm₂ v y)
    (E : V →+ W) (Sg S1 : V → V) (hS : ∀ f, Sg f = f + S1 f) {Xo : Finset β} {bE b δ c : ℝ} {p : ℤ}
    (hbE : 0 ≤ bE) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hsum : ∀ y, ∑ z, Real.exp (-(1 / 2 * (δ / 2) / 2 * d y z)) ≤ c)
    (hE : BB a d E nrm₁ nrm₂ Xo Finset.univ bE p δ)
    (hS1 : BB a d S1 nrm₁ nrm₁ Finset.univ Finset.univ (2 * b) 0 (δ / 2)) :
    BB a d (E ∘ Sg) nrm₁ nrm₂ Xo Finset.univ (bE + c * (bE * (2 * b))) p (δ / 4) := by
  have hba : ∀ y, 0 ≤ bE * a y ^ p := fun y => mul_nonneg hbE (zpow_pos (ha y) p).le
  have hE2 : BB a d E nrm₁ nrm₂ Xo Finset.univ bE p (δ / 2) :=
    BB_rate_mono hd hn₁ (fun y _ => hba y) (by linarith) hE
  have hc := BB_comp ha hd hd_tri hL hε hup hdn hn₁ hn₁ hbE (by positivity) (by positivity)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    (by simp; positivity : ((0 : ℤ).natAbs : ℝ) * ε ≤ 1 / 2 * (δ / 2) / 2) hsum hE2 hS1
  have hc' : BB a d (E ∘ S1) nrm₁ nrm₂ Xo Finset.univ (c * (bE * (2 * b))) p (δ / 4) := by
    have e1 : (1 - 1 / 2 : ℝ) * (δ / 2) = δ / 4 := by ring
    rw [e1, add_zero] at hc
    simpa using hc
  have hE4 : BB a d E nrm₁ nrm₂ Xo Finset.univ bE p (δ / 4) :=
    BB_rate_mono hd hn₁ (fun y _ => hba y) (by linarith) hE
  have e : (E ∘ Sg) = fun f => E f + (E ∘ S1) f := funext fun f => by
    simp only [Function.comp, hS, map_add]
  rw [e]
  exact BB_add hsub₂ hn₂ hE4 hc'

end WalkGSeries
end CoreLean

end
