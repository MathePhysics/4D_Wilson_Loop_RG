module

public import CoreLean.WilsonLoop.Core.PairBase
public import CoreLean.LieCChart
public import CoreLean.RelativeAverageOrder

/-!
# A base under a small complex gauge transformation

Core, `def:evaluation-pairs`(ii), `def:chain-base`(iii): a base `W` over the gauge field `U` is a minimiser at complex data up to a transformation `e^{iλ}u`, where `u` has its values in `G` and `λ` is small in the supremum.  The condition does not bound the differences of `λ`.  Hence `W^{e^{il}}` is a base
over the same gauge field for every small function `l` with values in `𝔤^c`, with a larger distance.

## Main statements

* `MinimiserConstants.IsMinimiserBase.gauge_exp`: if `W` is a base with the distance `η` and `‖l‖ ≤ δ`, then `W^{e^{il}}` is a base with the distance `η + 2δ`.

## References

* Core `def:evaluation-pairs`, `def:chain-base`, `lem:argument-gauge`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

namespace MinimiserConstants.IsMinimiserBase

variable {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {S : Scales} {ϱ ε η δ : ℝ} {j : ℕ} {Λ : ℕ → Finset (Site S.size)} {X : Finset (Site S.size)} {U W : Config N S.size}

/-- **A base under a small complex gauge transformation**: `W^{e^{il}}` is a base over the same gauge field, with the distance `η + 2δ` if `‖l‖ ≤ δ`. -/
theorem gauge_exp (h : K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X U W) (hη : η ≤ 1 / 256) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 32) {l : Site S.size → Matrix (Fin N) (Fin N) ℂ} (hl : ∀ x, l x ∈ G.lieC) (hlδ : ∀ x, ‖l x‖ ≤ δ) :
    K.IsMinimiserBase hr hG Kd S ϱ ε (η + 2 * δ) j Λ X U (W.gauge fun x ↦ expU (Complex.I • l x)) := by
  obtain ⟨e, he, R, hR, D, heM₁, T, Z, V, g, u, hfit, hD, hT, hreg, hZ, hV, hg, hU, hW⟩ := h
  refine ⟨e, he, R, hR, D, heM₁, T, Z, V, fun x ↦ expU (Complex.I • l x) * g x, u, hfit, hD, hT, hreg, hZ, fun i hi ↦ (hV i hi).mono Subset.rfl (by linarith only [hδ₀]), fun x ↦ ?_, hU, fun b hb ↦ ?_⟩
  · obtain ⟨m, hm, hmη, hgx⟩ := hg x
    have hl₁ : ‖l x‖ ≤ 1 / 32 := (hlδ x).trans hδ
    have hm₁ : ‖m‖ ≤ 1 / 256 := hmη.trans hη
    refine ⟨psi (l x) m, psi_mem (G := G) hG (X := l x) (Y := m) (hl x) hm (by linarith only [hl₁, hm₁]), ?_, ?_⟩
    · have hpsi : ‖psi (l x) m‖ ≤ ‖m‖ + 2 * ‖l x‖ := norm_psi_le_add (W := l x) (Z := m) hl₁ hm₁
      linarith only [hpsi, hmη, hlδ x]
    · beta_reduce
      rw [hgx]
      exact (RelativeAverage.expU_mul_psi (G := l x) (S := m) hl₁ (hm₁.trans (by norm_num))).1
  · simp only [Config.gauge, hW b hb]
    group

end MinimiserConstants.IsMinimiserBase

end CoreLean.WilsonLoop

end
