import CoreLean.WilsonLoop.Proof.Reduction
import CoreLean.WilsonLoop.Proof.UniformBound

/-!
# The uniform bound of an RG construction from identities at the stopping scale

This file states, for a number `W`, the conjunction of the three results from which [WL] derives
the uniform bound: the identity at the stopping scale ([WL] `thm:stopping-identity`), the bound
on its terms ([WL] `lem:term-bound`), and the weight of the terms with large fields
([WL] `prop:large-field-weight`).  It proves that an RG construction whose renormalised
expectations have such identities, with bounds which do not depend on the cutoff `K`, has the
uniform bound `RGConstruction.UniformBound` of [WL] `thm:uniform-bound`.

The terms of the density at the stopping step are not yet defined in Lean, and
`CoreLean.WilsonLoop.HasStoppingIdentity` keeps of them what the proof of the bound uses: a
finite family of terms `ℓ` with integrals `Z ℓ ≥ 0`, the term `ℓ₀` without large fields, the
expectations `a ℓ = ⟨Ŵ_ℓ⟩_ℓ`, and the costs `ω ℓ = ∏_{X ∈ Z(ℓ)} ω_A(X)` of the large-field
regions.

## Main definitions

* `CoreLean.WilsonLoop.HasStoppingIdentity W A δ`: `W` is a convex combination of terms as in
  [WL] `eq:stopping-identity`, bounded as in [WL] `eq:term-bound` with `A = e^{B_E + I_*}`, and
  the terms with large fields have the weight at most `δ = δ̄_LF` as in
  [WL] `eq:large-field-weight`.

## Main results

* `CoreLean.WilsonLoop.HasStoppingIdentity.norm_le`: `|W| ≤ A (1 + δ)` ([WL] `eq:uniform-bound`).
* `CoreLean.WilsonLoop.RGConstruction.uniformBound_of_stoppingIdentity`.
-/

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-- The number `W` has an identity at the stopping scale with the bounds `A` and `δ`: there are
a finite family `s` of terms with integrals `Z ℓ ≥ 0` of positive sum, a term `ℓ₀ ∈ s`, numbers
`a ℓ` and costs `ω ℓ` with `ω ℓ₀ = 1`, such that

* `W = ∑_{ℓ | Z ℓ > 0} w_ℓ a ℓ` with `w_ℓ = Z ℓ / ∑_{ℓ'} Z ℓ'` ([WL] `eq:stopping-identity`);
* `|a ℓ| ≤ A ω ℓ` on the terms with `Z ℓ > 0` ([WL] `eq:term-bound`);
* `∑_{ℓ ≠ ℓ₀} Z ℓ ω ℓ ≤ δ Z ℓ₀` ([WL] `eq:large-field-weight`). -/
def HasStoppingIdentity (W : ℂ) (A δ : ℝ) : Prop :=
  ∃ (ι : Type) (_ : DecidableEq ι) (s : Finset ι) (ℓ₀ : ι) (Z ω : ι → ℝ) (a : ι → ℂ),
    ℓ₀ ∈ s ∧ (∀ ℓ ∈ s, 0 ≤ Z ℓ) ∧ 0 < ∑ ℓ ∈ s, Z ℓ ∧ ω ℓ₀ = 1 ∧
    (∀ ℓ ∈ s, 0 < Z ℓ → ‖a ℓ‖ ≤ A * ω ℓ) ∧
    ∑ ℓ ∈ s.erase ℓ₀, Z ℓ * ω ℓ ≤ δ * Z ℓ₀ ∧
    W = ∑ ℓ ∈ s with 0 < Z ℓ, ((Z ℓ / ∑ ℓ' ∈ s, Z ℓ' : ℝ) : ℂ) * a ℓ

/-- [WL] `eq:uniform-bound`: `|W| ≤ A (1 + δ)`. -/
theorem HasStoppingIdentity.norm_le {W : ℂ} {A δ : ℝ} (h : HasStoppingIdentity W A δ)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) : ‖W‖ ≤ A * (1 + δ) := by
  obtain ⟨ι, _, s, ℓ₀, Z, ω, a, hℓ₀, hZ, hpos, hω₀, ha, hweight, rfl⟩ := h
  exact norm_sum_weights_le hℓ₀ hZ hpos hA hδ hω₀ ha hweight

variable {N : ℕ} {G : GaugeGroup N}

namespace RGConstruction

variable {L : ℕ} [NeZero L] [CompactSpace G.carrier] {rg : RGConstruction G L}

/-- **[WL] `thm:uniform-bound`** from the identity at the stopping scale.  If for every coupling
and level there are numbers `A(𝒞) = e^{B_E(𝒞) + I_*(𝒞)} ≥ 0` and `δ̄_LF ≥ 0`, which depend on
an ensemble through its data and not on `K`, such that `W_K(𝒞)` has an identity at the stopping
scale with these bounds for every `K > j_q`, then the construction has the uniform bound, with
`B(𝒞) = A(𝒞) (1 + δ̄_LF)`. -/
theorem uniformBound_of_stoppingIdentity {Λstar : ℝ}
    (h : ∀ (mT : ℕ) (gbar : ℝ), 0 < gbar → gbar ≤ rg.constants.γ₀ → ∀ q : ℕ, 1 ≤ mT + q →
      ∃ A δ : EnsembleData G → ℝ, (∀ d, 0 ≤ A d) ∧ (∀ d, 0 ≤ δ d) ∧
        ∀ E : Ensemble (2 * L ^ (mT + q)) G, E.Admissible Λstar →
          rg.constants.qsharp E.repConst gbar ≤ q →
          ∀ K : ℕ, rg.stoppingIndex gbar q < K →
            HasStoppingIdentity (rg.renormExpect mT q gbar E K) (A E.data) (δ E.data)) :
    rg.UniformBound Λstar := by
  intro mT gbar hg hg' q hq
  obtain ⟨A, δ, hA, hδ, hid⟩ := h mT gbar hg hg' q hq
  exact ⟨fun d ↦ A d * (1 + δ d), fun E hE hlevel K hK ↦
    (hid E hE hlevel K hK).norm_le (hA _) (hδ _)⟩

end RGConstruction

end WilsonLoop

end CoreLean
