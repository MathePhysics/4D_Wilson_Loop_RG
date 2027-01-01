module

public import CoreLean.WilsonLoop.Core.OperationFactor
import CoreLean.WilsonLoop.Proof.ComponentMassExcess

/-!
# The relative factor on the excess of the operation — Supplement `eq:excess-tests`

In the integration on the excess (Supplement, section `sec:two-run-density-operation`), the relative
factor `𝔗_n^rel(X; ·)` of an untreated component is applied to the excess `(P_B - P_A)⁺` of the
tests. After subtraction of the allowance `D (1 - P_A)` for the gauge densities, the rest is at most
a finite sum of error terms: the errors of the soft tests and the shells of the displaced sharp
tests, each with its prefix of the run A, and the error of the box. Each term is integrated
separately. This file passes from the estimates of the terms to the shell estimate of the sum, and
combines it with the failure estimate of Core `lem:untreated-factor`.

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.mul_weightedMass_le_of_le_sum`: a multiple of the factor of a
  component, on a weight below a finite sum, from bounds of the terms.
* `CoreLean.WilsonLoop.CoreTerm.mul_weightedMass_excess_le_of_le_sum`: the bound on the excess
  `(q - p)⁺` of two functions of the fields, with a finite sum of error terms.
* `CoreLean.WilsonLoop.CoreTerm.relative_operation_excess_le`: the case of the product `P_A` of
  Core `eq:operation-factors`, with the exponential of the relative costs.

## Implementation notes

The function `q` stands for the product `P_B` of the other run, transferred to the fields of the
run A. No measurability is assumed, of `q` or of the error terms, and the old mass `M` may be zero
or infinite.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`), `sec:two-run-density-operation`, `eq:excess-tests` and its
  proof.
* Core (`BALABAN_CORE.tex`), `def:r-operation`, `eq:operation-factors`, `def:relative-factor`,
  `lem:untreated-factor`.
-/

public section

open Finset

open scoped ENNReal

namespace CoreLean.WilsonLoop.CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {t : CoreTerm C G n} (c : DensityConstants C G) (Sp : DensitySpaces N C) (f : t.ComponentForm)
  (P : ROperationParams) (heM₁ : c.minimiser.eM₁ ≤ C.mT + C.k)

/-- **The factor of a component on a finite sum of error terms**: if the weight `r` is at most
`∑ w i` and `K 𝔗_n(X; w i) ≤ b i M` for every term, then `K 𝔗_n(X; r) ≤ (∑ b i) M`. -/
theorem mul_weightedMass_le_of_le_sum (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents)
    {ι : Type*} (I : Finset ι) {K M : ℝ≥0∞} {r : t.Field → f.Φ X → ℝ≥0∞}
    {w : ι → t.Field → f.Φ X → ℝ≥0∞} {b : ι → ℝ≥0∞} (hr : ∀ y z, r y z ≤ ∑ i ∈ I, w i y z)
    (hw : ∀ i ∈ I, K * weightedMass c Sp f P heM₁ a g X (w i) ≤ b i * M) :
    K * weightedMass c Sp f P heM₁ a g X r ≤ (∑ i ∈ I, b i) * M :=
  calc K * weightedMass c Sp f P heM₁ a g X r
      ≤ K * ∑ i ∈ I, weightedMass c Sp f P heM₁ a g X (w i) :=
        mul_le_mul_right ((weightedMass_mono c Sp f P heM₁ a g X hr).trans
          (weightedMass_sum_le c Sp f P heM₁ a g X I w)) K
    _ ≤ (∑ i ∈ I, b i) * M := by
        rw [mul_sum, sum_mul]
        exact sum_le_sum hw

/-- **The factor of a component on the excess, with a finite sum of error terms** (Supplement, the
proof of `eq:excess-tests`).

Let `p, q ≤ 1` be functions of the fields, `0 ≤ D`, `0 ≤ x`, `0 ≤ A` and `B ≤ A / 2`. Assume the
failure estimate `K 𝔗_n(X; 1 - p) ≤ e^{-2A + B} M` and, only when `D < 1` and `x < 1`,

* `q - p - D (1 - p) ≤ ∑ w i` where `p < q`;
* `K 𝔗_n(X; w i) ≤ b i M` for every term, with `∑ b i ≤ x e^B`.

Then `K 𝔗_n(X; (q - p)⁺) ≤ (D + x^{1/4}) e^{-A} M`. -/
theorem mul_weightedMass_excess_le_of_le_sum (a : ℝ) (g : ℕ → ℝ) (X : t.label.largeComponents)
    {ι : Type*} (I : Finset ι) {K M : ℝ≥0∞} {p q : t.Field → f.Φ X → ℝ} {D x A B : ℝ}
    {w : ι → t.Field → f.Φ X → ℝ≥0∞} {b : ι → ℝ≥0∞} (hD : 0 ≤ D) (hx : 0 ≤ x) (hA : 0 ≤ A)
    (hBA : B ≤ A / 2) (hp : ∀ y z, p y z ≤ 1) (hq : ∀ y z, q y z ≤ 1)
    (hfail : K * weightedMass c Sp f P heM₁ a g X (fun y z ↦ ENNReal.ofReal (1 - p y z)) ≤
      ENNReal.ofReal (Real.exp (-2 * A + B)) * M)
    (hterms : D < 1 → x < 1 →
      (∀ y z, p y z < q y z →
        ENNReal.ofReal (q y z - p y z - D * (1 - p y z)) ≤ ∑ i ∈ I, w i y z) ∧
      (∀ i ∈ I, K * weightedMass c Sp f P heM₁ a g X (w i) ≤ b i * M) ∧
      (∑ i ∈ I, b i) ≤ ENNReal.ofReal (x * Real.exp B)) :
    K * weightedMass c Sp f P heM₁ a g X (fun y z ↦ ENNReal.ofReal (q y z - p y z)) ≤
      ENNReal.ofReal ((D + x ^ (1 / 4 : ℝ)) * Real.exp (-A)) * M := by
  refine mul_weightedMass_excess_le c Sp f P heM₁ a g X K p q D x A B M hD hx hA hBA
    (fun y z ↦ ⟨hp y z, hq y z⟩) hfail fun hD1 hx1 ↦ ?_
  obtain ⟨hle, hmass, hsum⟩ := hterms hD1 hx1
  refine (mul_weightedMass_le_of_le_sum c Sp f P heM₁ a g X I (fun y z ↦ ?_) hmass).trans
    (mul_le_mul_left hsum M)
  rcases lt_or_ge (p y z) (q y z) with hlt | hge
  · exact hle y z hlt
  · -- Without an excess the rest is nonpositive, since the allowance is nonnegative.
    rw [ENNReal.ofReal_of_nonpos]
    · exact zero_le
    · linarith [mul_nonneg hD (sub_nonneg.2 (hp y z))]

/-- **The relative factor on the excess of the tests of the operation** (Supplement, the proof of
`eq:excess-tests`).

Let `P_A` be the product `P_X` of Core `eq:operation-factors` at the fields `z` of the component `X`
and `y` elsewhere, and let `q ≤ 1` be the product `P_B` of the other run at the same fields. The
number `u` stands for the sum of the relative costs `𝖪 + 𝖡 + 𝖤` of Core `def:relative-factor`, for
which `e^u 𝔗_n(X; ·)` is the relative factor. The number `d i` is the allowance for the gauge
density at the stage `i`, and `D = ∑ d i`. Assume

* the failure estimate `e^u 𝔗_n(X; 1 - P_A) ≤ e^{-2A + B} M` (Core, the first inequality in the
  proof of `lem:untreated-factor`);
* only when `D < 1` and `x < 1`: where `P_A < q`, the excess after the allowance `D (1 - P_A)` is at
  most a finite sum of error terms `w i`, with `e^u 𝔗_n(X; w i) ≤ b i M` and `∑ b i ≤ x e^B`.

If `0 ≤ d i`, `0 ≤ x`, `0 ≤ A` and `B ≤ A / 2`, then
`e^u 𝔗_n(X; (q - P_A)⁺) ≤ (D + x^{1/4}) e^{-A} M`. In the source `x = η / δ_*`, `A = c_⋆ ℓ^p`,
`B = C ℓ^{4r+1}(1 + log ℓ)` and `M = 𝔗_h^rel(Z)`; the power `1/4` falls on the geometric error
only. The error terms are the soft errors and the marked shells, with their prefixes, and the error
of the box, in any splitting. -/
theorem relative_operation_excess_le (g : ℕ → ℝ) (X : t.label.largeComponents) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4)) (s u : ℝ) {ι : Type*} (I : Finset ι)
    (q : t.Field → f.Φ X → ℝ) (d : Fin P.depth → ℝ) (x A B : ℝ) (M : ℝ≥0∞)
    (w : ι → t.Field → f.Φ X → ℝ≥0∞) (b : ι → ℝ≥0∞) (hd : ∀ i, 0 ≤ d i) (hx : 0 ≤ x)
    (hA : 0 ≤ A) (hBA : B ≤ A / 2) (hq : ∀ y z, q y z ≤ 1)
    (hfail : ENNReal.ofReal (Real.exp u) * weightedMass c Sp f P heM₁ (2 * P.aStar) g X
        (fun y z ↦ ENNReal.ofReal
          (1 - t.operationAverageFactor P hL 𝔫 X.1 R s (f.replace X y z))) ≤
      ENNReal.ofReal (Real.exp (-2 * A + B)) * M)
    (hterms : (∑ i, d i) < 1 → x < 1 →
      (∀ y z, t.operationAverageFactor P hL 𝔫 X.1 R s (f.replace X y z) < q y z →
        ENNReal.ofReal (q y z - t.operationAverageFactor P hL 𝔫 X.1 R s (f.replace X y z) -
          (∑ i, d i) * (1 - t.operationAverageFactor P hL 𝔫 X.1 R s (f.replace X y z))) ≤
            ∑ i ∈ I, w i y z) ∧
      (∀ i ∈ I, ENNReal.ofReal (Real.exp u) *
        weightedMass c Sp f P heM₁ (2 * P.aStar) g X (w i) ≤ b i * M) ∧
      (∑ i ∈ I, b i) ≤ ENNReal.ofReal (x * Real.exp B)) :
    ENNReal.ofReal (Real.exp u) * weightedMass c Sp f P heM₁ (2 * P.aStar) g X
        (fun y z ↦ ENNReal.ofReal
          (q y z - t.operationAverageFactor P hL 𝔫 X.1 R s (f.replace X y z))) ≤
      ENNReal.ofReal (((∑ i, d i) + x ^ (1 / 4 : ℝ)) * Real.exp (-A)) * M :=
  mul_weightedMass_excess_le_of_le_sum c Sp f P heM₁ (2 * P.aStar) g X I
    (sum_nonneg fun i _ ↦ hd i) hx hA hBA
    (fun _ _ ↦ (t.operationAverageFactor_mem_Icc P hL 𝔫 _).2) hq hfail hterms

end CoreLean.WilsonLoop.CoreTerm
