module

public import CoreLean.HolderNorm
public import CoreLean.WilsonLoop.Core.RegularFields

/-!
# A small gauge on a set of sites of the torus

Core (`BALABAN_CORE.tex`) `def:pair-space`(i), `eq:pair-space-real`, and `lem:twist-interpolation`:
the condition that a gauge field is `e^{iaA}` on a set of sites in a *given* gauge `v`, with bounds
of `A` and of its first differences.

* `IsSmallGaugeOn G a U X s r v`: the condition, in the form of `HasUnitGaugeOn`
  (`Core/ReferenceField.lean`), with the gauge as an argument and without the second differences.
* `isSmallGaugeOn_iff`: the condition with the transform and the differences written out, as in
  `HasGaugeOn`, the condition on a set of the covering space (`Core/PairSpace.lean`).

`HasGaugeOn.exists_torus` (`Core/SpaceBounds.lean`) carries a small gauge from the covering space to
the torus.
-/

@[expose] public section

open Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks Transports LatticePaths

variable {N n : ℕ} [NeZero n]

/-- **A small gauge on a set `X` of sites**: `U^v = e^{iaA}` on the bonds of `X` with a `1`-form `A`
with values in `𝔤`, `s ‖A‖ ≤ r` on the bonds of `X` and `s² ‖∇_{id} A‖ ≤ r` on the plaquettes of `X`
(Core `lem:twist-interpolation`, the hypothesis on `v_y`; `def:pair-space`(i) with the gauge
named). -/
def IsSmallGaugeOn (G : GaugeGroup N) (a : ℝ) (U : Config N n) (X : Finset (Site n)) (s r : ℝ)
    (v : Site n → G.carrier) : Prop :=
  ∃ A : Form1 N n,
    (∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lie ∧
      U.gauge (fun x ↦ (v x : (Matrix (Fin N) (Fin N) ℂ)ˣ)) b.1 b.2 = expU ((I * a) • A b.1 b.2) ∧
        s * ‖A b.1 b.2‖ ≤ r) ∧
    ∀ x μ ν, plaqCorners x μ ν ⊆ X → s ^ 2 * ‖gradU (a : ℂ) 1 A (μ, ν) x‖ ≤ r

/-- The condition with the transform and the differences written out. -/
theorem isSmallGaugeOn_iff {G : GaugeGroup N} {a : ℝ} {U : Config N n} {X : Finset (Site n)}
    {s r : ℝ} {v : Site n → G.carrier} :
    IsSmallGaugeOn G a U X s r v ↔ ∃ A : Form1 N n,
      (∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lie ∧
        (v b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) * U b.1 b.2 *
            ((v (b.2 + unit n b.1) : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹ =
          expU ((I * a) • A b.1 b.2) ∧ s * ‖A b.1 b.2‖ ≤ r) ∧
      ∀ x μ ν, plaqCorners x μ ν ⊆ X →
        s ^ 2 * ‖(a : ℂ)⁻¹ • (A ν (x + unit n μ) - A ν x)‖ ≤ r := by
  have e (A : Form1 N n) (μ ν : Fin 4) (x : Site n) :
      gradU (a : ℂ) 1 A (μ, ν) x = (a : ℂ)⁻¹ • (A ν (x + unit n μ) - A ν x) := by
    simp [gradU, Dfw, Ad]
  simp only [IsSmallGaugeOn, e]
  rfl

end CoreLean.WilsonLoop
