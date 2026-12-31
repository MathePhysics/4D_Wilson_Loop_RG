module

public import CoreLean.WilsonLoop.Core.BoxBackground
public import CoreLean.WilsonLoop.Proof.SoftShells

/-!
# One-sided comparison of the soft test of an infimum

In Supplement `sec:two-run-density-operation`, the outer box test `f_{n,Λ}` of Core
`def:box-background`(i) is an infimum over extensions, and the cutoff
`χ_{n,Λ} = χ̄(f_{n,Λ}/(2ε_n))` decreases. A positive difference `χ^B_{n,Λ} - χ^A_{n,Λ}` is
therefore controlled by a one-sided bound `f^A_{n,Λ} ≤ f^B_{n,Λ} + δ·2ε_n`. That bound is
needed only at the B extensions below the upper cutoff `(1 + κ_s)·2ε_n`. The B infimum need not
be attained, and the two extension types need not be identified.

## Main results

* `posPart_softChi_div_sub_le`: a one-sided form of [WL] `lem:soft-shells`. If `g ≤ f + δ t`
  whenever `f < (1 + κ) t`, the positive part of `χ̄(f/t) - χ̄(g/t)` is at most `δ / κ`.
* `posPart_softChi_iInf_sub_le`: the same with `f` the infimum of a family. The comparison
  is needed only at the members below the upper cutoff.
* `CubeTestParams.boxTest_eq_iInf`: `f_{n,Λ}` is an indexed infimum over the admissible
  extensions, that is, the extensions at which `U_{n,Z}` is defined.
* `CubeTestParams.posPart_boxTestFactor_sub_le`: the comparison for `χ_{n,Λ}` used in
  Supplement `sec:two-run-density-operation` before `eq:box-aligned`.

## Implementation notes

Both values live in `[0, ∞]`. The B infimum is `∞` when no extension is admissible. Then the
B cutoff vanishes and nothing is to be proved. The comparison value `a` is arbitrary. For the
two runs it is the A box test, bounded at a common extension by `CubeTestParams.boxTest_le`.

## References

* Supplement `sec:two-run-density-operation` (the paragraph before `eq:box-aligned`),
  `prop:two-run-density-operation`, `eq:excess-tests`.
* Core `def:box-background`(i), `def:soft-test`; [WL] `lem:soft-shells`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

section Soft

variable {κ : ℝ} {t f g : ℝ≥0∞} {δ : ℝ≥0}

/-- A one-sided form of [WL] `lem:soft-shells`. Since `χ̄` decreases, an increase of the
soft test from `g` to `f` needs only the bound `g ≤ f + δ t`, and only where `f` lies below
the upper cutoff `(1 + κ) t`. The arguments may be infinite. -/
theorem posPart_softChi_div_sub_le (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞)
    (h : f < (1 + ENNReal.ofReal κ) * t → g ≤ f + δ * t) :
    (softChi κ (f / t) - softChi κ (g / t))⁺ ≤ δ / κ := by
  have hg : softChi κ (max f g / t) ≤ softChi κ (g / t) :=
    softChi_antitone hκ.le (ENNReal.div_le_div_right (le_max_right f g) t)
  calc (softChi κ (f / t) - softChi κ (g / t))⁺
      ≤ (softChi κ (f / t) - softChi κ (max f g / t))⁺ := posPart_mono (sub_le_sub_left hg _)
    _ ≤ |softChi κ (f / t) - softChi κ (max f g / t)| := max_le (le_abs_self _) (abs_nonneg _)
    _ ≤ δ / κ := abs_softChi_div_sub_le hκ ht0 htop fun hlt ↦ ?_
  rw [min_eq_left (le_max_left f g)] at hlt
  rw [absDiff_of_le (le_max_left f g), tsub_le_iff_left]
  exact max_le le_self_add (h hlt)

/-- The one-sided soft-shell bound of `posPart_softChi_div_sub_le` for the soft test of an
infimum (Supplement `sec:two-run-density-operation`, before `eq:box-aligned`). The
comparison `a ≤ b i + δ t` is needed only at the members `b i` below the upper cutoff
`(1 + κ) t`. The infimum need not be attained, and the family may be empty. -/
theorem posPart_softChi_iInf_sub_le {ι : Type*} {b : ι → ℝ≥0∞} {a : ℝ≥0∞}
    (hκ : 0 < κ) (ht0 : t ≠ 0) (htop : t ≠ ∞)
    (h : ∀ i, b i < (1 + ENNReal.ofReal κ) * t → a ≤ b i + δ * t) :
    (softChi κ ((⨅ i, b i) / t) - softChi κ (a / t))⁺ ≤ δ / κ := by
  refine posPart_softChi_div_sub_le hκ ht0 htop fun hlt ↦ ?_
  obtain ⟨k, hk⟩ := iInf_lt_iff.mp hlt
  rw [ENNReal.iInf_add]
  refine le_iInf fun i ↦ ?_
  by_cases hi : b i < (1 + ENNReal.ofReal κ) * t
  · exact h i hi
  · exact (h k hk).trans (add_le_add_left (hk.le.trans (not_lt.mp hi)) _)

end Soft

namespace CubeTestParams

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {P : CubeTestParams C G} {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k}
  {Z Λ T : Finset (Site C.size)}

/-- The test of the box `f_{n,Λ}` (Core `def:box-background`(i)) as an indexed infimum over the
admissible extensions: the extensions `W` of the outer field into `Λ` at which `U_{n,Z}` is
defined. -/
theorem boxTest_eq_iInf (V : GField G (C.cellNum n)) :
    P.boxTest 𝔱 n hn Z Λ T V =
      ⨅ W : {W // W ∈ GField.extensions (C.bondsMeeting n hn Λ) V ∧ P.IsFreeDefined 𝔱 n hn Z W},
        C.plaqTestValue n T (P.freeMinimiser 𝔱 n hn Z W) := by
  simp only [boxTest, iInf_and', iInf_subtype']

/-- **One-sided comparison of the outer box cutoff** (Supplement
`sec:two-run-density-operation`, the paragraph before `eq:box-aligned`; an input of
`prop:two-run-density-operation`). Let `a` be at most `f + δ·2ε` for the plaquette value `f`
of every admissible extension with `f` below the upper cutoff `(1 + κ)·2ε`. Then
`χ_{n,Λ} = χ̄(f_{n,Λ}/(2ε))` exceeds `χ̄(a/(2ε))` by at most `δ / κ`.

For the two runs, `a` is the A box test, bounded at a common extension by `boxTest_le`.
Only the B extensions below the cutoff are compared, as in the source. -/
theorem posPart_boxTestFactor_sub_le {V : GField G (C.cellNum n)} {a : ℝ≥0∞} {κ ε : ℝ}
    {δ : ℝ≥0} (hκ : 0 < κ) (hε : 0 < ε)
    (h : ∀ W ∈ GField.extensions (C.bondsMeeting n hn Λ) V, P.IsFreeDefined 𝔱 n hn Z W →
      C.plaqTestValue n T (P.freeMinimiser 𝔱 n hn Z W) <
          (1 + ENNReal.ofReal κ) * ENNReal.ofReal (2 * ε) →
        a ≤ C.plaqTestValue n T (P.freeMinimiser 𝔱 n hn Z W) + δ * ENNReal.ofReal (2 * ε)) :
    (P.boxTestFactor 𝔱 n hn Z Λ κ ε T V - softChi κ (a / ENNReal.ofReal (2 * ε)))⁺ ≤ δ / κ := by
  rw [boxTestFactor, boxTest_eq_iInf]
  exact posPart_softChi_iInf_sub_le hκ (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top fun W hW ↦ h W W.2.1 W.2.2 hW

end CubeTestParams

end CoreLean.WilsonLoop
