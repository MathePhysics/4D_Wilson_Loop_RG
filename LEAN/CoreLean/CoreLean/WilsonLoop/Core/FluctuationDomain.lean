module

public import CoreLean.WilsonLoop.ForMathlib.Topology.SecondCountable
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# The domain of the fluctuation integral

## Main definition

* `fluctDomain hG g a` consists of fields with `g ‖A(b)‖ ≤ a` at every bond (Core,
  `thm:step-identity`). This is also the set which carries the cut-off of a step.

## Main statements

* `isClosed_fluctDomain`, `measurableSet_fluctDomain`, `isCompact_fluctDomain` give the
  topological and measure properties used in the fluctuation integral.
* `norm_val_smul_le_of_mem_fluctDomain` bounds the scaled field entering the coordinates.

## Implementation notes

The operator norm is taken after inclusion in the matrix space. Compactness for positive
coupling follows from compactness of each factor, even for an infinite set of bonds.

## References

* Core `thm:step-identity`, `eq:step-identity`, `thm:fluctuation-coordinates`.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type*} {g : ℝ} {A : β → LieSpace hG}

variable (hG) in
/-- **The fluctuations `A` with `g ‖A‖_∞ ≤ a`** (Core, `thm:step-identity`): the functions on `β`
with values in `𝔤` with `g ‖A(b)‖ ≤ a` at every `b`, the norm being the operator norm of the
matrix `A(b)`.  The integral over `A` in `eq:step-identity` is over this set at
`a = (π/2) C₁₂ ε_n`. -/
def fluctDomain (g a : ℝ) : Set (β → LieSpace hG) :=
  {A | ∀ b, g * ‖val (A b)‖ ≤ a}

theorem mem_fluctDomain {a : ℝ} : A ∈ fluctDomain hG g a ↔ ∀ b, g * ‖val (A b)‖ ≤ a :=
  Iff.rfl

theorem isClosed_fluctDomain (g a : ℝ) : IsClosed (fluctDomain hG (β := β) g a) := by
  simp only [fluctDomain, Set.ofPred_forall]
  exact isClosed_iInter fun b ↦ isClosed_le
    (continuous_const.mul ((continuous_val.comp (continuous_apply b)).norm)) continuous_const

theorem measurableSet_fluctDomain [Finite β] (g a : ℝ) :
    MeasurableSet (fluctDomain hG (β := β) g a) :=
  (isClosed_fluctDomain g a).measurableSet

/-- **The domain of the integral over `A` is compact**: the functions `A` with `g ‖A(b)‖ ≤ a` at
every bond, for `g > 0` (on any set of bonds: `𝔤` is finite-dimensional, and the set is a product
of closed balls). -/
theorem isCompact_fluctDomain {g : ℝ} (hg : 0 < g) (a : ℝ) :
    IsCompact (fluctDomain hG (β := β) g a) := by
  have hK : IsCompact (val (hG := hG) ⁻¹' Metric.closedBall 0 (a / g)) :=
    (LinearMap.isClosedEmbedding_of_injective (LinearMap.ker_eq_bot.2 val_injective))
      |>.isCompact_preimage (isCompact_closedBall _ _)
  have e : fluctDomain hG (β := β) g a =
      Set.univ.pi fun _ ↦ val (hG := hG) ⁻¹' Metric.closedBall 0 (a / g) := by
    ext A
    simp [mem_fluctDomain, le_div_iff₀ hg, mul_comm]
  rw [e]
  exact isCompact_univ_pi fun _ ↦ hK

/-- The domain contains `A = 0` for `a ≥ 0`. -/
theorem zero_mem_fluctDomain {a : ℝ} (ha : 0 ≤ a) : (0 : β → LieSpace hG) ∈ fluctDomain hG g a :=
  fun _ ↦ by simpa using ha

/-- The domain grows with `a`. -/
theorem fluctDomain_mono {a a' : ℝ} (h : a ≤ a') :
    fluctDomain hG (β := β) g a ⊆ fluctDomain hG g a' :=
  fun _ hA b ↦ (hA b).trans h

/-- **The scaled fluctuation `g A` of a fluctuation with `g ‖A(b)‖ ≤ a` has `‖g A(b)‖ ≤ a`** at
every bond, for `g ≥ 0`: the variable `B̃ = g A` of the coordinates of a step lies in the ball of
radius `a` (`thm:fluctuation-coordinates`). -/
theorem norm_val_smul_le_of_mem_fluctDomain {a : ℝ} (hg : 0 ≤ g) (hA : A ∈ fluctDomain hG g a)
    (b : β) : ‖val (g • A b)‖ ≤ a := by
  rw [map_smul, norm_smul, Real.norm_of_nonneg hg]
  exact hA b

end CoreLean.WilsonLoop
