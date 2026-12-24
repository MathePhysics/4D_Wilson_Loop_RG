module

public import CoreLean.TacticBase
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

/-! # A function holomorphic on a polydisc is bounded on a smaller polydisc

The hypothesis `hfF` of `eq:parameter-localisation` at the parameter `κ'` of a polydisc inside the polydisc of the
radius `e^{κ₁}` on which the cube function is holomorphic: the closed polydisc of the radius `R' < R` is compact (the
closed ball of the sup norm in finite dimension) and lies in the open polydisc of the radius `R`, where the function is
continuous.
* `exists_bound_polydisc`. -/

open Metric

namespace CoreLean
namespace RemainderLocal

/-- **A function holomorphic on the open polydisc of the radius `R` is bounded on the polydisc of a radius `R' < R`.** -/
theorem exists_bound_polydisc {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E] {f : (ι → ℂ) → E}
    {R R' : ℝ} (hR' : R' < R) (hf : ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R) → AnalyticAt ℂ f p) :
    ∃ F : ℝ, ∀ p : ι → ℂ, (∀ i, ‖p i‖ < R') → ‖f p‖ ≤ F := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨‖f 0‖, fun p _ => by rw [Subsingleton.elim p 0]⟩
  rcases lt_or_ge R' 0 with hneg | hnn
  · exact ⟨0, fun p hp => by
      have h := hp (Classical.arbitrary ι)
      exact absurd (lt_of_le_of_lt (norm_nonneg _) h) (by linarith)⟩
  · have hK : IsCompact (closedBall (0 : ι → ℂ) R') := isCompact_closedBall 0 R'
    have hc : ContinuousOn f (closedBall (0 : ι → ℂ) R') := fun p hp => by
      have hp' : ∀ i, ‖p i‖ ≤ R' := (pi_norm_le_iff_of_nonneg hnn).1 (mem_closedBall_zero_iff.1 hp)
      exact (hf p fun i => lt_of_le_of_lt (hp' i) hR').continuousAt.continuousWithinAt
    obtain ⟨F, hF⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨F, fun p hp => hF p (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg hnn).2 fun i => (hp i).le))⟩

end RemainderLocal
end CoreLean
