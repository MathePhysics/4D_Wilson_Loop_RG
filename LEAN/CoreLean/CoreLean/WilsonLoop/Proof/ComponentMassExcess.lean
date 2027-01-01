module

public import CoreLean.WilsonLoop.Core.ComponentMassBound
import CoreLean.WilsonLoop.Proof.ExcessInterpolation

/-!
# The factor of a component on the excess of the tests — Supplement `eq:excess-tests`

In the integration on the excess (Supplement, section `sec:two-run-density-operation`), the factor
`𝔗_n(X; ·)` of an untreated component is applied to the excess `(P_B - P_A)⁺` of the tests of side B
over those of side A. The factor is an infimum over measurable majorants which hold at all fields
outside the component (Core, `def:component-factor`), and not an integral. It is monotone,
subadditive and homogeneous in the weight, and this is all that the combination of the failure
estimate with the shell estimate uses.

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.mul_weightedMass_excess_le`: the two bounds on `K 𝔗_n(X; ·)`, for
  a constant `K` such as the exponential of the relative costs of Core `def:relative-factor`, give
  `K 𝔗_n(X; (q - p)⁺) ≤ (D + x^{1/4}) e^{-A} M`.
* `CoreLean.WilsonLoop.CoreTerm.weightedMass_excess_le`: the case `K = 1`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `eq:excess-tests` and its proof.
* Core (`BALABAN_CORE.tex`), `def:component-factor`, `def:relative-factor`,
  `lem:untreated-factor`.
-/

public section

open scoped ENNReal

namespace CoreLean.WilsonLoop.CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {t : CoreTerm C G n}

/-- **A multiple of the factor of a component on the excess of the tests** (Supplement, the last
step of the proof of `eq:excess-tests`).

This is `weightedMass_excess_le` for `K 𝔗_n(X; ·)` in the place of `𝔗_n(X; ·)`, with any constant
`K`. For `K = e^{𝖪 + 𝖡 + 𝖤}` it is the relative factor `𝔗_n^rel(X; ·)` of Core
`def:relative-factor`. The failure and the shell estimate are both assumed for the multiple. -/
theorem mul_weightedMass_excess_le (c : DensityConstants C G) (Sp : DensitySpaces N C)
    (f : t.ComponentForm) (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ)
    (g : ℕ → ℝ) (X : t.label.largeComponents) (K : ℝ≥0∞) (p q : t.Field → f.Φ X → ℝ)
    (D x A B : ℝ) (M : ℝ≥0∞) (hD : 0 ≤ D) (hx : 0 ≤ x) (hA : 0 ≤ A) (hBA : B ≤ A / 2)
    (hpq : ∀ y z, p y z ≤ 1 ∧ q y z ≤ 1)
    (hfail : K * weightedMass c Sp f P heM₁ a g X (fun y z ↦ ENNReal.ofReal (1 - p y z)) ≤
      ENNReal.ofReal (Real.exp (-2 * A + B)) * M)
    (hshell : D < 1 → x < 1 → K * weightedMass c Sp f P heM₁ a g X
        (fun y z ↦ ENNReal.ofReal (q y z - p y z - D * (1 - p y z))) ≤
      ENNReal.ofReal (x * Real.exp B) * M) :
    K * weightedMass c Sp f P heM₁ a g X (fun y z ↦ ENNReal.ofReal (q y z - p y z)) ≤
      ENNReal.ofReal ((D + x ^ (1 / 4 : ℝ)) * Real.exp (-A)) * M :=
  excess_le_of_failure_and_shell (α := t.Field × f.Φ X)
    (T := fun w ↦ K * weightedMass c Sp f P heM₁ a g X fun y z ↦ w (y, z))
    (p := fun w ↦ p w.1 w.2) (q := fun w ↦ q w.1 w.2)
    (fun _ _ h ↦ mul_le_mul_right (weightedMass_mono c Sp f P heM₁ a g X fun y z ↦ h (y, z)) K)
    (fun _ _ ↦ (mul_le_mul_right (weightedMass_add_le c Sp f P heM₁ a g X _ _) K).trans_eq
      (mul_add ..))
    (fun r _ ↦ (mul_le_mul_right (weightedMass_const_mul_le c Sp f P heM₁ a g X r _) K).trans_eq
      (mul_left_comm ..))
    hD hx hA hBA (fun w ↦ (hpq w.1 w.2).1) (fun w ↦ (hpq w.1 w.2).2) hfail hshell

/-- **The factor of a component on the excess of the tests** (Supplement, the last step of the proof
of `eq:excess-tests`).

Let `p, q ≤ 1` be functions of the fields: the products `P_A`, `P_B` of the tests, at the fields
`z` of the component `X` and `y` elsewhere. Assume

* the failure estimate `𝔗_n(X; 1 - p) ≤ e^{-2A + B} M` (Core, the first inequality in the proof of
  `lem:untreated-factor`);
* the shell estimate `𝔗_n(X; (q - p - D (1 - p))⁺) ≤ x e^B M`, needed only when `D < 1` and `x < 1`.

If `0 ≤ D`, `0 ≤ x`, `0 ≤ A` and `B ≤ A / 2`, then `𝔗_n(X; (q - p)⁺) ≤ (D + x^{1/4}) e^{-A} M`.
In the source `D` is the allowance for the gauge densities, `x = η / δ_*`, `A = c_⋆ ℓ^p`,
`B = C ℓ^{4r+1}(1 + log ℓ)` and `M = 𝔗_h^rel(Z)`. The positive parts are taken by `ENNReal.ofReal`.
No measurability of `p` and `q` is assumed, and `M = ∞` is allowed. -/
theorem weightedMass_excess_le (c : DensityConstants C G) (Sp : DensitySpaces N C)
    (f : t.ComponentForm) (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k) (a : ℝ)
    (g : ℕ → ℝ) (X : t.label.largeComponents) (p q : t.Field → f.Φ X → ℝ) (D x A B : ℝ)
    (M : ℝ≥0∞) (hD : 0 ≤ D) (hx : 0 ≤ x) (hA : 0 ≤ A) (hBA : B ≤ A / 2)
    (hpq : ∀ y z, p y z ≤ 1 ∧ q y z ≤ 1)
    (hfail : weightedMass c Sp f P heM₁ a g X (fun y z ↦ ENNReal.ofReal (1 - p y z)) ≤
      ENNReal.ofReal (Real.exp (-2 * A + B)) * M)
    (hshell : D < 1 → x < 1 → weightedMass c Sp f P heM₁ a g X
        (fun y z ↦ ENNReal.ofReal (q y z - p y z - D * (1 - p y z))) ≤
      ENNReal.ofReal (x * Real.exp B) * M) :
    weightedMass c Sp f P heM₁ a g X (fun y z ↦ ENNReal.ofReal (q y z - p y z)) ≤
      ENNReal.ofReal ((D + x ^ (1 / 4 : ℝ)) * Real.exp (-A)) * M := by
  simpa only [one_mul] using mul_weightedMass_excess_le c Sp f P heM₁ a g X 1 p q D x A B M
    hD hx hA hBA hpq (by simpa only [one_mul] using hfail)
    (by simpa only [one_mul] using hshell)

end CoreLean.WilsonLoop.CoreTerm
