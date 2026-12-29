module

public import CoreLean.RetainedBackgroundUniformBudgets
public import CoreLean.RetainedSupportTheorem
public import CoreLean.WilsonLoop.GaugeGroup.Connected

/-!
# The minimal orbit on a support, and the minimisers at two cutoffs

The minimisers of the action on a support (upstream's `SupportedMinimalField`) are taken among
the regular fields with a cutoff `a`, the constant `a^v_0` of Core `thm:minimiser`. This file
gives the orbit of `thm:support` on the sequence with its blocks and compares the minimisers at two
cutoffs.

## Main statements

* `RetainedSupportCoreTheoremAt.minimalOrbitAt_reblock`: the minimal orbit of `thm:support`, on the
  sequence with the blocks of this theorem.
* `RetainedSupportedMinimalOrbitAt.regular_of_minimal`: the minimal configurations of such an orbit
  satisfy its bound.
* `SupportedMinimalField.mono_class`: a minimiser which is regular at a smaller cutoff is a
  minimiser at that cutoff.
* `RetainedSupportedMinimalOrbitAt.supportedMinimalField_iff`: the minimisers do not depend on
  the cutoff above the regularity constant of their orbit.

## References

Core, `def:minimal`, `def:support`, `thm:support`, `thm:minimiser`(i)–(ii).
-/

@[expose] public section

noncomputable section

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceIndex RetainedGauge PairConcrete WalkLocal
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}
  {W : Set (Site (SequenceAverages.N0 S))} {V : LBond S → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {U : SupportedConfig S W N}

/-- The minimum on the larger regularity class remains a minimum on any smaller
class containing it (Core `def:minimal`, `def:support`). -/
theorem SupportedMinimalField.mono_class {a a' : ℝ} (h : SupportedMinimalField S hG W a V U)
    (ha : a' ≤ a) (hU : SupportedRegularField S hG W U a') :
    SupportedMinimalField S hG W a' V U :=
  ⟨h.1, hU, fun X hx hX ↦ h.2.2 X hx (retained_supported_regularField_mono hG S W X ha hX)⟩

variable [NeZero N]

/-- **The minimal orbit on a support** (Core `thm:support`, `thm:minimiser`(i)–(ii)), on the
sequence with the blocks of the support theorem. -/
theorem RetainedSupportCoreTheoremAt.minimalOrbitAt_reblock
    {L m₁ R₁ R₂ : ℕ} {ρ cBox BBox aV0 aV1 B₃ : ℝ}
    (h : RetainedSupportCoreTheoremAt hG L m₁ R₁ R₂ ρ cBox BBox aV0 aV1 B₃)
    (hSL : S.L = L) (hm : m₁ ≤ S.mM) (hM : S.L * R₂ * S.L ^ m₁ ≤ S.L ^ S.mM)
    (hw : 10 * S.L ^ S.mM < S.L ^ S.mT) {W : Set (Tor (ellT S.L S.mT))}
    (hW : RetainedSupportWideCollar S m₁ R₂ W) :
    let T := retainedBaseReblock S m₁ hm (retained_base_cells hm)
    ∀ {V : LBond T → (Matrix (Fin N) (Fin N) ℂ)ˣ} {ε : ℝ}, (∀ c, V c ∈ G.carrier) → 0 ≤ ε →
      ε ≤ aV1 → SupportedRegularData T (T.ef ⁻¹' W) V ε →
      RetainedSupportedMinimalOrbitAt hG T (T.ef ⁻¹' W) V aV0 (B₃ * ε) := by
  intro T V ε hV hε hε' hreg
  have hwalk : 10 * T.L ^ T.mM < T.L ^ T.mT :=
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right S.Lpos hm)).trans_lt hw
  exact (h.minimalOrbit T hSL rfl (retained_background_reblocked_separation S hm hM) hwalk W hW V hV
    ε hε hε' hreg).orbit hG T W

variable [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- The minimal configurations of a supported orbit satisfy its bound (Core `thm:minimiser`(ii)). -/
theorem RetainedSupportedMinimalOrbitAt.regular_of_minimal {a α : ℝ}
    (h : RetainedSupportedMinimalOrbitAt hG S W V a α) (hU : SupportedMinimalField S hG W a V U) :
    SupportedRegularField S hG W U α := by
  obtain ⟨-, -, -, -, hc⟩ := id h
  exact h.regular_of_critical G.carrier_le_complexified U hU.1 hU.2.1 (hc U hU)

/-- **Minimisers at a smaller cutoff** (Core `thm:minimiser`(i), `def:support`). When the orbit
of the minimisers at the cutoff `a₀` is regular with the constant `α`, the minimisers at every
cutoff `a` between `α` and `a₀` are the same. A consumer with a cutoff `a ≤ a₀` of its own
passes in this way to the numbers of `exists_supported_dataActionSlices`. -/
theorem RetainedSupportedMinimalOrbitAt.supportedMinimalField_iff {a₀ α a : ℝ}
    (h : RetainedSupportedMinimalOrbitAt hG S W V a₀ α) (hα : α ≤ a) (ha : a ≤ a₀) :
    SupportedMinimalField S hG W a V U ↔ SupportedMinimalField S hG W a₀ V U := by
  refine ⟨fun hU ↦ ?_, fun hU ↦ hU.mono_class ha ?_⟩
  · obtain ⟨X, hX, hmin, -⟩ := h
    have hX' := hmin.mono_class ha (retained_supported_regularField_mono hG S W X hα hX)
    exact ⟨hU.1, retained_supported_regularField_mono hG S W U ha hU.2.1, fun Y hY hYr ↦
      (hU.2.2 X hX'.1 hX'.2.1).trans (hmin.2.2 Y hY hYr)⟩
  · exact retained_supported_regularField_mono hG S W U hα (h.regular_of_minimal hU)

end CoreLean.RetainedVariational
