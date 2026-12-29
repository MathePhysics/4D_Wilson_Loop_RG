module

public import CoreLean.WilsonLoop.RGConstruction
public import CoreLean.WilsonLoop.Proof.Tube

/-!
# The coupling flow of an RG construction from histories of tubes

`RGConstruction.CouplingFlow` states [WL] `thm:coupling-flow` for the running couplings of an
`RGConstruction`.  The proof of the theorem produces, for every target `(K, ḡ)`, a history
`(y₀, …, y_K)` of the tube of the target with `y_K = ḡ⁻²`
(`CoreLean.WilsonLoop.Tube.exists_history_flow`).  This file proves that the couplings
`g_k = y_k^{-1/2}` of such histories satisfy `RGConstruction.CouplingFlow`: the window
[WL] `eq:coupling-window` is the statement that `(y₀, …, y_K)` is a history.

## Main results

* `CoreLean.WilsonLoop.RGConstruction.couplingFlow_of_histories`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}

namespace RGConstruction

variable {L : ℕ} {rg : RGConstruction G L}

/-- If the constants of the window are those of the first coefficient `c₁`, and, for every
target `(K, ḡ)` with `ḡ ∈ (0, γ₀]`, the inverse squares of the running couplings of the run at
the cutoff `K` form a history of a tube with the constants `b`, `b'`, `C_W` of the construction
and the coupling `ḡ`, and this history ends at `ḡ⁻²`, then the construction has the coupling
flow of [WL] `thm:coupling-flow`. -/
theorem couplingFlow_of_histories {c₁ : ℝ} (hrate : rg.constants.HasOneLoopRate c₁ L)
    (h : ∀ gbar : ℝ, 0 < gbar → gbar ≤ rg.constants.γ₀ → ∀ K : ℕ,
      ∃ (𝔠 : TubeClass) (T : Tube 𝔠) (y : ℕ → ℝ),
        T.gbar = gbar ∧ T.b = rg.constants.b ∧ T.b' = rg.constants.b' ∧
        T.CW = rg.constants.CW ∧ T.IsHistory K K y ∧ y K = T.t ∧
        ∀ k, k ≤ K → rg.runningCoupling K gbar k = (√(y k))⁻¹) :
    rg.CouplingFlow c₁ := by
  refine ⟨hrate, fun gbar hg hg' K ↦ ?_⟩
  obtain ⟨𝔠, T, y, rfl, hb, hb', hCW, hy, hyK, hrun⟩ := h gbar hg hg' K
  refine ⟨by rw [hrun K le_rfl, hyK, T.inv_sqrt_t], fun k hk ↦ ?_⟩
  rw [hrun k hk, hy.coupling_zpow hk, ← hb, ← hb', ← hCW]
  refine ⟨hy.coupling_pos hk, ?_, ?_, fun l hkl hl ↦ ?_⟩
  · simpa [Tube.lower, Tube.t] using hy.lower_le k hk
  · simpa [Tube.upper, Tube.t] using hy.le_upper k hk
  · rw [hrun l hl, hy.coupling_zpow hl]
    exact hy.sub_CW_le hkl hl

end RGConstruction

end WilsonLoop

end CoreLean
