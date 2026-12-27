module

public import CoreLean.WilsonLoop.Core.EffectiveActionBound
public import CoreLean.WilsonLoop.Core.TermFibre

/-!
# The function `Φ` of a term of a density is bounded

The proof of `lem:step-term` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The identity of the
step") applies `thm:step-identity` to the function `Φ = w e^{𝒲(U_n) − E}` of a term of a density,
with the densities `w` of its measures `τ_X`, which must be bounded: "These bounded factors", and
"It is bounded, the terms being bounded, the relic terms bounded above (`def:other-terms`(iii)), and
the action of a configuration on the finite torus being bounded."  This file proves it, the weight
being bounded by `IsDensityTerm.bddAbove_weight`.  `Φ` (`CoreTerm.expExponent`) vanishes off the
fields of the history set at which `χ_n(Ω_n) ≠ 0`; at those fields the background lies in the
domains of the terms (`def:density`(v), `IsDensityTerm.backgroundIn`), so the effective action is
bounded (`TermAction.exists_norm_eval_le`: the regular families of the density are bounded on their
sets by `def:regular-terms`(iii) and `def:derived-terms`(iii), the `𝐑`-terms and the boundary terms
on their domains by `def:other-terms`(i), (ii)), and the arguments of the relic terms are real
(`IsDensityTerm.fluct_mem`, `IsDensityTerm.boundaryField_mem`), so that the real part of their sum
is bounded above (`TermAction.exists_re_relicPart_le`, `def:other-terms`(iii)).

## Main statements

* `CoreLean.WilsonLoop.CoreTerm.norm_expExponent_le`: `|Φ| ≤ K e^M` when the weight is at most
  `K` and the real part of the exponent is at most `M` at the fields of the term.
* `CoreLean.WilsonLoop.CoreTerm.IsDensityTerm.exists_re_exponent_le`: the real part of the
  exponent of a term of a density whose regular families are in their classes is bounded above at
  the fields of the term.
* `CoreLean.WilsonLoop.CoreTerm.IsDensityTerm.exists_norm_expExponent_le`: `Φ` is bounded.
* `CoreLean.WilsonLoop.Density.IsDensity.exists_re_exponent_le`,
  `Density.IsDensity.exists_norm_expExponent_le`,
  `Density.IsDensity.exists_norm_reducedIntegrand_le`: the same for every term of a density, and
  its reduced integrand is bounded.

## References

* Core, `lem:step-term` and its proof, `def:density`, `def:regular-terms`, `def:derived-terms`,
  `def:other-terms`.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} [NeZero N] {n : ℕ}

namespace CoreTerm

variable {t : CoreTerm C G n} {c : DensityConstants C G} {D : DensityCouplings N C}
  {S : DensitySpaces N C}

/-- **`Φ` is bounded by `K e^M`** when the weight is at most `K` and the real part of the exponent
is at most `M` at the fields of the history set at which `χ_n(Ω_n) ≠ 0`: there
`|Φ| = w e^{Re 𝒲(U_n) − E}`, and `Φ = 0` elsewhere. -/
theorem norm_expExponent_le {K : ℝ≥0} {M : ℝ} (hw : ∀ x, t.weight x ≤ K)
    (h : ∀ x ∈ t.history, t.testFunction c x ≠ 0 → (t.exponent c D x).re ≤ M) (x : t.Field) :
    ‖t.expExponent c D x‖ ≤ K * Real.exp M := by
  by_cases hx : x ∈ t.history ∧ t.testFunction c x ≠ 0
  · rw [expExponent_of_mem hx.1 hx.2, norm_mul, Complex.norm_exp]
    exact mul_le_mul (by simpa using hw x) (Real.exp_le_exp.2 (h x hx.1 hx.2)) (Real.exp_pos _).le
      K.2
  · rw [expExponent, Set.indicator_of_notMem hx, norm_zero]
    exact mul_nonneg K.2 (Real.exp_pos M).le

/-- **The real part of the exponent of a term of a density is bounded above at the fields of the
term** (Core, the proof of `lem:step-term`, "The identity of the step"), when the regular families
of the density are in their classes (`def:regular-terms`, `def:derived-terms`, the clauses
`Density.IsDensity.regular` and `Density.IsDensity.regularC`): at the fields of the history set at
which `χ_n(Ω_n) ≠ 0`, the background lies in the domains of the terms (`def:density`(v)), where
the regular terms, the `𝐑`-terms and the boundary terms are bounded and the action of the gauge
field is bounded (`TermAction.exists_norm_eval_le`), and the relic terms are bounded above at the
real arguments (`TermAction.exists_re_relicPart_le`). -/
theorem IsDensityTerm.exists_re_exponent_le (ht : t.IsDensityTerm c D S)
    (hE : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n →
      (D.E j hj).IsRegular G (S.regularPairs c j hj) c.E₀ c.κ)
    (hEc : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n →
      (D.Ec j hj).IsRegularAlong G (S.families j hj) (S.derived j hj) (c.Ec j) c.κ) :
    ∃ M, ∀ x ∈ t.history, t.testFunction c x ≠ 0 → (t.exponent c D x).re ≤ M := by
  choose margin hB using ht.boundary
  obtain ⟨M₁, hM₁⟩ := TermAction.exists_norm_eval_le (T := t.action) (D := D)
    (a := (C.spacing 0 : ℂ)) (hG := c.hG) (𝔘 := S.regularPairs c) (𝔓 := S.derived)
    (fun j ↦ (hE _ _ (Nat.succ_pos _) j.isLt).normLeOn)
    (fun j ↦ (hEc _ _ (Nat.succ_pos _) j.isLt).normLeOn)
    (fun j ↦ (ht.rTerm j).normLeOn.mono (fun _ hX ↦ (TermAction.mem_rDomains.1 hX).1)
      fun _ ↦ le_rfl)
    (fun j ↦ (hB j).normLeOn)
  obtain ⟨M₂, hM₂⟩ := TermAction.exists_re_relicPart_le (T := t.action) (hG := c.hG)
    (fun r hr ↦ (ht.relic r hr).bddAbove) (Complex.ofReal_im (C.spacing 0))
  refine ⟨M₁ + M₂, fun x hx hχ ↦ ?_⟩
  have hb := ht.backgroundIn x hx hχ
  have hU := t.isGField_backgroundConfig x
  rw [exponent, Complex.add_re]
  exact add_le_add ((Complex.re_le_norm _).trans (hM₁ _ _ _ _ hU.gauge hb))
    (hM₂ _ _ _ _ hU (ht.fluct_mem x hx) (ht.boundaryField_mem x hx) hb.relic)

/-- **`Φ` is bounded for a term of a density** whose regular families are in their classes (Core,
the proof of `lem:step-term`, "The identity of the step": "It is bounded"):
`IsDensityTerm.exists_re_exponent_le`, the bound of the weight (`IsDensityTerm.bddAbove_weight`)
and `norm_expExponent_le`. -/
theorem IsDensityTerm.exists_norm_expExponent_le (ht : t.IsDensityTerm c D S)
    (hE : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n →
      (D.E j hj).IsRegular G (S.regularPairs c j hj) c.E₀ c.κ)
    (hEc : ∀ j (hj : j ≤ C.k), 1 ≤ j → j ≤ n →
      (D.Ec j hj).IsRegularAlong G (S.families j hj) (S.derived j hj) (c.Ec j) c.κ) :
    ∃ M, ∀ x, ‖t.expExponent c D x‖ ≤ M :=
  let ⟨M, hM⟩ := ht.exists_re_exponent_le hE hEc
  let ⟨K, hK⟩ := ht.bddAbove_weight
  ⟨K * Real.exp M, norm_expExponent_le (fun x ↦ hK ⟨x, rfl⟩) hM⟩

end CoreTerm

namespace Density

variable {ϱ : Density C G n} {c : DensityConstants C G} {S : DensitySpaces N C}

/-- **The real part of the exponent of every term of a density is bounded above at the fields of
the term** (Core, the proof of `lem:step-term`; `CoreTerm.IsDensityTerm.exists_re_exponent_le`
with the classes of the regular families of the density). -/
theorem IsDensity.exists_re_exponent_le (hϱ : ϱ.IsDensity c S) (i : ϱ.Index) :
    ∃ M, ∀ x ∈ (ϱ.term i).history, (ϱ.term i).testFunction c x ≠ 0 →
      ((ϱ.term i).exponent c ϱ.couplings x).re ≤ M :=
  (hϱ.term i).exists_re_exponent_le hϱ.regular hϱ.regularC

/-- **`Φ` is bounded** (Core, the proof of `lem:step-term`, "The identity of the step": "It is
bounded, the terms being bounded, the relic terms bounded above (`def:other-terms`(iii)), and the
action of a configuration on the finite torus being bounded"), for every term of a density: `Φ`
vanishes off the fields of the history set at which `χ_n(Ω_n) ≠ 0`, and there the real part of
the exponent is bounded above (`IsDensity.exists_re_exponent_le`): the background lies in the
domains of the terms (`IsDensityTerm.backgroundIn`), the regular families of the density are
bounded on their sets (`IsDensity.regular`, `IsDensity.regularC`), the `𝐑`-terms and the boundary
terms on their domains (`IsDensityTerm.rTerm`, `IsDensityTerm.boundary`), the relic terms are
bounded above at the real arguments (`IsDensityTerm.relic`, `IsDensityTerm.fluct_mem`,
`IsDensityTerm.boundaryField_mem`), and the action of a gauge field on the finite torus is bounded
(`norm_weightedAction_le`). -/
theorem IsDensity.exists_norm_expExponent_le (hϱ : ϱ.IsDensity c S) (i : ϱ.Index) :
    ∃ M, ∀ x, ‖(ϱ.term i).expExponent c ϱ.couplings x‖ ≤ M :=
  (hϱ.term i).exists_norm_expExponent_le hϱ.regular hϱ.regularC

/-- **The reduced integrand of a term of a density is bounded**: it is `Φ`
(`IsDensityTerm.reducedIntegrand_eq`), which is bounded (`IsDensity.exists_norm_expExponent_le`). -/
theorem IsDensity.exists_norm_reducedIntegrand_le (hϱ : ϱ.IsDensity c S) (i : ϱ.Index) :
    ∃ M, ∀ x, ‖(ϱ.term i).reducedIntegrand c x‖ ≤ M := by
  rw [(hϱ.term i).reducedIntegrand_eq]
  exact hϱ.exists_norm_expExponent_le i

end Density

end WilsonLoop

end CoreLean
