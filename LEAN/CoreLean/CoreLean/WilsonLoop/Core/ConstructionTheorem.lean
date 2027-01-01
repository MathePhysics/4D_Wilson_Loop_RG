module

public import CoreLean.WilsonLoop.Core.ConstructionCredit

/-!
# The theorem on the construction

Core (`BALABAN_CORE.tex`), `thm:step-density`, `thm:r-operation`, `thm:inductive`(i), (ii), `prop:large-field-factors`, `prop:summed-factors`. The proof of `thm:r-operation` proceeds jointly with `thm:inductive`: it uses the densities of
all earlier orders with the bounds of their components, and the frame of the step and that of the operation are the same. So these results are stated together, for a sequence of densities.

* `exists_construction`: the theorem. Its proof is open.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N]

/-- **The construction** (Core, `thm:step-density`, `thm:r-operation`, `thm:inductive`(i), (ii), `prop:large-field-factors`, `prop:summed-factors`). With the constants of `thm:step-density`, and the exponents `p₁ < p₀`, `p_⋆ = 2p₁ - 14r > 4r + 1` of the operation, there
are one frame and one choice of the numbers of the operations such that every sequence of densities of the construction of the order `n < k` has a fresh density of the order `n + 1`, and the operation carries every such
fresh density to a density of the construction with the clauses of `thm:r-operation`. The components of the regions of large fields of all these densities have the factors of `prop:large-field-factors` and
`prop:summed-factors`, for every number `β'` of the relative factor and every `E₁` which is at least a number `E₁₀(β')` of the construction (Core, the remark after `prop:lower-scale-chain`: `E₁(β') ≥ 2 C_low`). The ratio `C_ρ = C^α₁/C^α₀` of the radii is given before the block size `M = L^e` (Core, the constants of the construction).

The proof is open. The step is `step_density`, together with the index and the measures of its terms and `prop:step-locality`; the operation is `thm:r-operation`. -/
theorem exists_construction (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) (hLo : Odd L) :
    ∃ (r : ℝ) (hr : G.IsLogRadius r) (Kₘ : MinimiserConstants G r L) (eMc : ℕ), Kₘ.IsMinimalOrbit hr hG ∧
    ∃ κ₁ : ℝ, ∀ κ κ₀ Cρ : ℝ, κ₁ ≤ κ → 8 < κ₀ → 0 < Cρ → ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∃ (e₂ : ℕ) (cA β M₀ aStar : ℝ) (s₀ : LumpedNumbers), 0 < cA ∧
    ∀ (D : ThresholdData), 1 / 2 < D.p₀ → D.p₀ + 2 < D.q₀ → D.p₀ + D.r * Real.log 4 / Real.log L + 1 < D.q₀ → D.q₁ = D.q₀ → D.Cα₁ = Cρ * D.Cα₀ → D.A₁ ≤ cA * D.A₀ → D.p₁ < D.p₀ → 18 * D.r + 1 < 2 * D.p₁ → ∀ b β' : ℝ, 0 ≤ b → 0 < β' →
    ∃ E₀c cθ ch E₁₀ : ℝ, 0 < E₀c ∧ 0 < cθ ∧ 0 < ch ∧ 0 ≤ E₁₀ ∧ ∀ E₁ : ℝ, E₁₀ ≤ E₁ → ∃ cstar CS γ₅ : ℝ, 0 < cstar ∧ 0 < CS ∧ 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ →
    ∀ (C : CubeSystem) (s : StepNumbers), s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L → C.eM = e → C.eM₂ = e₂ → 20 * C.M * C.L ^ C.k < C.size →
      (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) → s.κs ≤ 1 / 4 → (∀ j, 1 ≤ j → j ≤ C.k → |(s.g (j - 1) ^ 2)⁻¹ - (s.g j ^ 2)⁻¹| ≤ b) →
    ∃ (Φ : StepFrame C G) (op : ℕ → ROperationParams) (h28 : 28 ≤ C.L) (K : StepConsts G) (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k), Φ.IsFor s κ κ₀ E₀c cθ ch ∧ Φ.c.HasMinimiser Kₘ eMc ∧ Φ.IsOperationNumbers op { D with γ := γ, γ_pos := hγ } β M₀ aStar ∧
      Nonempty (Φ.Run op h28 s₀ K 0 C.k.zero_le) ∧
      (∀ n (hk : n < C.k) (𝓡 : Φ.Run op h28 s₀ K n hk.le), ∃ ϱ, 𝓡.IsNext hk ϱ) ∧
      (∀ n (hn : n ≤ C.k) (𝓡 : Φ.Run op h28 s₀ K n hn), 𝓡.HasFactors heM₁ E₁ β' ⟨cstar, 2 * D.p₁ - 14 * D.r, CS, 4 * D.r + 1⟩) ∧
      ∀ n (hk : n < C.k) (𝓡 : Φ.Run op h28 s₀ K n hk.le) (ϱ : IndexedDensity C G (n + 1) hk), 𝓡.IsNext hk ϱ →
        𝓡.HasFreshFactors heM₁ E₁ β' ⟨cstar, 2 * D.p₁ - 14 * D.r, CS, 4 * D.r + 1⟩ ϱ ∧ ∃ ϱ', Φ.HasOperation op h28 s₀ K cstar (2 * D.p₁ - 14 * D.r) ϱ ϱ' := by
  sorry

end CoreLean.WilsonLoop

end
