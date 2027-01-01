module

public import CoreLean.WilsonLoop.Core.SeedIdentificationMass

/-!
# The proposition on the terms which the treated components leave behind

Core, `prop:r-local-terms`, `cor:assigned-terms`: the statement with the constants of `exists_construction`. Its proof is open.

The terms are the data `StepFrame.Run.SeedTermData`: one term for every member of a fresh density, every orientation, and every choice of the treated components, with

* the statements (i)–(v) of `StepFrame.OperationTerms.IsLocal`,
* one identification of the fields of the components for the whole density, at which the terms of two choices agree in a set, component by component (`IndexedDensity.SeedIdentification.AgreeIn`),
* the measurability of the terms on their domains (`StepFrame.OperationTerms.IsSeedBorel`), which the integrals of the operation use,
* the bound of the integral of a component.
-/

@[expose] public section

open Finset MeasureTheory

open scoped Classical ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages MultiscaleAverages WalkFamilies WalkLocal RetainedUnit PairConcrete

open Cubes CubeGrid CoreTerm DensityTerm.ComponentForm HistoryTests Label

variable {N : ℕ} [NeZero N]

/-- **The terms which a treated component leaves behind** (Core, `prop:r-local-terms`, `cor:assigned-terms`), with the constants of `exists_construction`: there are one frame and one choice of the numbers of the operations such that every sequence of densities of the
construction has a fresh density of the next order, and every such fresh density has the terms (i)–(v), with the rate `κ' = κ + κ_loss + 1`, `κ_loss = κ₂ + κ_c + 2⁹ + 1`, and with a bound `α` which is as small as we like if `γ` is small. The ratio `C_ρ = C^α₁/C^α₀` of the radii is given before the block size `M = L^e` (Core, the constants of the construction).

The proof is open. -/
theorem exists_localTerms (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hG : G.LieInput) (hsimple : G.IsSimple) {L : ℕ} (hL : 49 ≤ L) (hLo : Odd L) :
    ∃ (r : ℝ) (hr : G.IsLogRadius r) (Kₘ : MinimiserConstants G r L) (eMc : ℕ), Kₘ.IsMinimalOrbit hr hG ∧
    ∃ κ₁ : ℝ, ∀ κ κ₀ Cρ : ℝ, κ₁ ≤ κ → 8 < κ₀ → 0 < Cρ → ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∃ (e₂ : ℕ) (cA β M₀ aStar : ℝ) (s₀ : LumpedNumbers), 0 < cA ∧
    ∀ (D : ThresholdData), 1 / 2 < D.p₀ → D.p₀ + 2 < D.q₀ → D.p₀ + D.r * Real.log 4 / Real.log L + 1 < D.q₀ → D.q₁ = D.q₀ → D.Cα₁ = Cρ * D.Cα₀ → D.A₁ ≤ cA * D.A₀ → D.p₁ < D.p₀ → 18 * D.r + 1 < 2 * D.p₁ → ∀ b β' : ℝ, 0 ≤ b → 0 < β' →
    ∃ E₀c cθ ch E₁₀ : ℝ, 0 < E₀c ∧ 0 < cθ ∧ 0 < ch ∧ 0 ≤ E₁₀ ∧ ∀ E₁ : ℝ, E₁₀ ≤ E₁ → ∃ CM : ℝ, 0 ≤ CM ∧ ∀ α : ℝ, 0 < α → ∃ γ₅ : ℝ, 0 < γ₅ ∧ ∀ (γ : ℝ) (hγ : 0 < γ), γ ≤ γ₅ →
    ∀ (C : CubeSystem) (s : StepNumbers), s.IsAdmissible { D with γ := γ, γ_pos := hγ } C → C.L = L → C.eM = e → C.eM₂ = e₂ → 20 * C.M * C.L ^ C.k < C.size →
      (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) → s.κs ≤ 1 / 4 → (∀ j, 1 ≤ j → j ≤ C.k → |(s.g (j - 1) ^ 2)⁻¹ - (s.g j ^ 2)⁻¹| ≤ b) →
    ∃ (Φ : StepFrame C G) (op : ℕ → ROperationParams) (h28 : 28 ≤ C.L) (K : StepConsts G) (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k), Φ.IsFor s κ κ₀ E₀c cθ ch ∧ Φ.c.HasMinimiser Kₘ eMc ∧ Φ.IsOperationNumbers op { D with γ := γ, γ_pos := hγ } β M₀ aStar ∧
      (∀ q, Φ.Sp.relicNumber q = relicCount C s.ĝ q.1) ∧ Nonempty (Φ.Run op h28 s₀ K 0 C.k.zero_le) ∧
      (∀ n (hk : n < C.k) (𝓡 : Φ.Run op h28 s₀ K n hk.le), ∃ ϱ, 𝓡.IsNext hk ϱ) ∧
      ∀ n (hk : n < C.k) (𝓡 : Φ.Run op h28 s₀ K n hk.le) (ϱ : IndexedDensity C G (n + 1) hk), 𝓡.IsNext hk ϱ → Nonempty (𝓡.SeedTermData heM₁ E₁ β' CM (4 * D.r + 2) α (κ + (PolymerGrid.kappa2 + kappaC + 2 ^ 9 + 1) + 1) ϱ) := by
  sorry

end CoreLean.WilsonLoop

end
