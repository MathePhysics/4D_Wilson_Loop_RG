module

public import CoreLean.WilsonLoop.Core.StepDensity
public import CoreLean.WilsonLoop.Core.TermsInSet

/-!
# The configurations at which the terms of a label are read in a set

Core (`BALABAN_CORE.tex`), `prop:chain-membership`(iii), `prop:lower-scale-chain`: the conditions on a real configuration at which the regular terms, the terms of the coupling, and the `𝐑`-terms of a
label which count in a set are read.

* `Label.IsRegularInside`: the configuration is regular inside a set, in the units of the layers.
* `StepFrame.ReadsTermsIn`: the conditions on the configuration.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedUnit PairConcrete Blocks Cubes CubeGrid Label _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {P : Type*}

/-- **The field `U` is regular inside the set `Y`**: on every set of points of `Ω_i`, `1 ≤ i ≤ n`, at a distance of at least `Ma_i` from the complement of `Y`, its plaquettes and its current
have the bounds of `𝔘(α)` in the unit `a_i` (Core `eq:plaquette-regular`). -/
def Label.IsRegularInside (ℓ : Label C n) (hG : G.LieInput) (Y : Finset (Site C.size)) (α : ℝ) (U : GField G C.size) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → ∀ S ⊆ ℓ.Ω i, (∀ x ∈ S, ∀ y ∉ Y, C.M * C.L ^ i ≤ dinf x y) →
    (∀ p ∈ plaquettesIn S, (plaqDev U p : ℝ) ≤ α * (C.spacing 0 / C.spacing i) ^ 2) ∧
      ∀ b ∈ innerBondsIn S, ‖current (C.spacing 0 : ℂ) hG U.toConfig b.1 b.2‖ ≤ α / C.spacing i ^ 3

/-- A field which is regular inside a set is so with a larger constant. -/
theorem Label.IsRegularInside.mono {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {hG : G.LieInput} {Y : Finset (Site C.size)} {α α' : ℝ} {U : GField G C.size} (h : ℓ.IsRegularInside hG Y α U) (hα : α ≤ α') :
    ℓ.IsRegularInside hG Y α' U := fun i hi hin S hS hSY =>
  ⟨fun p hp => ((h i hi hin S hS hSY).1 p hp).trans (mul_le_mul_of_nonneg_right hα (sq_nonneg _)),
    fun b hb => ((h i hi hin S hS hSY).2 b hb).trans (div_le_div_of_nonneg_right hα (pow_pos (C.spacing_pos i) 3).le)⟩

/-- **The configuration `U` reads the terms of a label which count in `Y`** (Core `prop:chain-membership`(iii), `prop:lower-scale-chain`): it is regular inside `Y`, and its pairs lie in the spaces of the
terms which count in `Y`; at the scale `n` its plaquettes at the terms of the coupling are at most `½ (a₀/a_n)²`. -/
structure StepFrame.ReadsTermsIn [NeZero N] [CompactSpace G.carrier] {C : CubeSystem} (Φ : StepFrame C G) {n : ℕ} (ℓ : Label C n) (T : TermAction N C P) (Y : Finset (Site C.size)) (α : ℝ) (U : GField G C.size) : Prop where
  regular : ℓ.IsRegularInside Φ.c.hG Y α U
  first : ∀ j : Fin n, (j : ℕ) + 1 = n → ∀ X ∈ ℓ.domainsIn Y j, (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.Λ (j + 1) → ∀ V ∈ ({U.toConfig, 1} : Set (Config N C.size)),
    PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ V ∈ pairSpace Φ.Pd (j + 1) ((C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X) Φ.c.ᾱ₀ Φ.c.ᾱ₁ Φ.c.ᾱ₀
  second : ∀ j : Fin n, ∀ X ∈ ℓ.domainsIn Y j, (C.pi (j + 1) (ℓ.succ_le_k j)).unionSites X ⊆ ℓ.Λ (j + 1) →
    PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ U.toConfig ∈ Φ.Sp.derived (j + 1) (ℓ.succ_le_k j) X
  rTerm : ∀ j : Fin n, ∀ X ∈ T.rDomains ℓ j, X ∈ ℓ.domainsIn Y j → ∀ V ∈ ({U.toConfig, 1} : Set (Config N C.size)), PairOn.ofCurrent (C.spacing 0 : ℂ) Φ.c.hG _ V ∈ (T.R (j + 1) (ℓ.succ_le_k j)).domain X
  coupling : ∀ j : Fin n, (j : ℕ) + 1 = n → ∀ z, ℓ.couplingDomain j z ∈ ℓ.domainsIn Y j → ∀ x, T.cutoff (j + 1) x ≠ 0 → (C.cells (j + 1) (ℓ.succ_le_k j)).hat z x ≠ 0 → ∀ μ ν : Fin 4, μ < ν →
    ‖((plaq U.toConfig μ ν x : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 1 / 2 / ((C.cells (j + 1) (ℓ.succ_le_k j)).side : ℝ) ^ 2

end CoreLean.WilsonLoop

end
