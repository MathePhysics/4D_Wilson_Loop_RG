import CoreLean.WilsonLoop.Core.AverageCovariance

/-!
# The logarithm of the inverse near a point where it is odd

The logarithm series `Log W = Σ_{n ≥ 1} (-1)^{n+1} n⁻¹ (W - 1)ⁿ` (`CoreLean.LogM`, Core
`def:chart`) satisfies `Log W⁻¹ = -Log W` wherever both series converge and the identity holds at
one point of a connected piece: `W` and `W⁻¹` commute, so do their logarithms (`Commute.LogM`),
and `e^{Log W⁻¹ + Log W} = W⁻¹ W = 1` (`exp_LogM_inv_add_LogM`).  The sum `Log W⁻¹ + Log W` is
continuous on `{‖W - 1‖ < 1, ‖W⁻¹ - 1‖ < 1}` and the exponential is injective near `0`
(`LogM_exp`, on the ball of radius `log 2`), so where the sum vanishes at `W₀` it vanishes near
`W₀` (`eventually_LogM_inv_eq_neg`).  At an element of a gauge group in the ball of radius `r_G`
the identity holds (`Average.logU_inv_of_mem`, Core `lem:logarithm`(i), (ii)), and so it holds
near it (`eventually_LogM_inv_eq_neg_of_mem`).

This is the form of Core `lem:average`(i) for the complex configurations near a gauge field that
the symmetry of the average under the reflections needs (`lem:average`(iv) at the reflection in
the direction of a bond, `Core/AverageLatticeSymmComplex.lean`).  Upstream's
`AverageHolo.LogM_inv` proves `Log W⁻¹ = -Log W` for `‖W - 1‖ ≤ 1/4` only; the radius `r_G` of
`def:average` is any number below `1` (`GaugeGroup.IsLogRadius`).

## Main statements

* `Commute.LogM`: the logarithms of commuting matrices commute.
* `CoreLean.exp_LogM_inv_add_LogM`: `e^{Log W⁻¹ + Log W} = 1` for `‖W - 1‖, ‖W⁻¹ - 1‖ < 1`.
* `ContinuousAt.eventually_LogM_inv_eq_neg`, `CoreLean.eventually_LogM_inv_eq_neg`: the identity
  `Log W⁻¹ = -Log W` at `W₀` propagates to a neighbourhood of `W₀`, along continuous families.
* `ContinuousAt.eventually_LogM_inv_eq_neg_of_mem`: the same near an element of `G` in the ball of
  radius `r_G`.

## References

* Core `def:chart`, `lem:chart`(iv), `lem:logarithm`(i), (ii), `lem:average`(i).
-/

open NormedSpace Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

local notation "Mat" N => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" N => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {N : ℕ} {X : Type*} [TopologicalSpace X]

/-- **The inverse of a family of units is continuous where the family is**, read in a complete
normed ring: inversion is continuous at the units (`NormedRing.inverse_continuousAt`). -/
theorem ContinuousAt.coe_units_inv {R : Type*} [NormedRing R] [HasSummableGeomSeries R]
    {f : X → Rˣ} {p₀ : X} (hf : ContinuousAt (fun p ↦ (f p : R)) p₀) :
    ContinuousAt (fun p ↦ (((f p)⁻¹ : Rˣ) : R)) p₀ := by
  have e : (fun p ↦ (((f p)⁻¹ : Rˣ) : R)) = Ring.inverse ∘ fun p ↦ (f p : R) := by
    funext p
    simp only [Function.comp_apply, Ring.inverse_unit]
  rw [e]
  exact (NormedRing.inverse_continuousAt (f p₀)).comp (f := fun p ↦ (f p : R)) hf

/-- **The logarithms of commuting matrices commute**: whatever commutes with `u` commutes with the
series `log (1 + u)` (`Commute.log1p_right`). -/
theorem Commute.LogM {A B : Mat N} (h : Commute A B) :
    Commute (CoreLean.LogM A) (CoreLean.LogM B) :=
  ((h.sub_right (Commute.one_right A)).sub_left (Commute.one_left _)).log1p_right.log1p_left

namespace CoreLean

/-- The logarithms of a matrix and of its inverse commute. -/
theorem commute_LogM_inv_LogM (W : GLN N) :
    Commute (LogM ((W⁻¹ : GLN N) : Mat N)) (LogM (W : Mat N)) :=
  (Commute.refl (W : Mat N)).units_inv_left.LogM

/-- **`e^{Log W⁻¹ + Log W} = 1`** where both series converge: the two logarithms commute
(`commute_LogM_inv_LogM`) and `e^{Log W} = W` (`exp_LogM`, Core `lem:chart`(iv)). -/
theorem exp_LogM_inv_add_LogM {W : GLN N} (hW : ‖(W : Mat N) - 1‖ < 1)
    (hW' : ‖((W⁻¹ : GLN N) : Mat N) - 1‖ < 1) :
    exp (LogM ((W⁻¹ : GLN N) : Mat N) + LogM (W : Mat N)) = 1 := by
  rw [Matrix.exp_add_of_commute _ _ (commute_LogM_inv_LogM W), exp_LogM hW', exp_LogM hW,
    Units.inv_mul]

end CoreLean

open CoreLean

/-- **The logarithm of the inverse is the negative of the logarithm near a point where it is**,
along a family of invertible matrices continuous at `p₀`: if `‖W₀ - 1‖ < 1`, `‖W₀⁻¹ - 1‖ < 1` and
`Log W₀⁻¹ = -Log W₀` for `W₀ = f p₀`, then `Log (f p)⁻¹ = -Log (f p)` for `p` near `p₀`.  The sum
`Log W⁻¹ + Log W` is continuous, vanishes at `W₀`, and has the exponential `1`
(`exp_LogM_inv_add_LogM`); near `0` the exponential is injective (`LogM_exp`). -/
theorem ContinuousAt.eventually_LogM_inv_eq_neg {f : X → GLN N} {p₀ : X}
    (hf : ContinuousAt (fun p ↦ (f p : Mat N)) p₀) (h₁ : ‖(f p₀ : Mat N) - 1‖ < 1)
    (h₂ : ‖(((f p₀)⁻¹ : GLN N) : Mat N) - 1‖ < 1)
    (h₀ : LogM (((f p₀)⁻¹ : GLN N) : Mat N) = -LogM (f p₀ : Mat N)) :
    ∀ᶠ p in 𝓝 p₀, LogM (((f p)⁻¹ : GLN N) : Mat N) = -LogM (f p : Mat N) := by
  have hf' := hf.coe_units_inv
  have hL : ContinuousAt (fun p ↦ LogM (f p : Mat N)) p₀ :=
    (analyticOnNhd_LogM _ h₁).continuousAt.comp (f := fun p ↦ (f p : Mat N)) hf
  have hL' : ContinuousAt (fun p ↦ LogM (((f p)⁻¹ : GLN N) : Mat N)) p₀ :=
    (analyticOnNhd_LogM _ h₂).continuousAt.comp
      (f := fun p ↦ (((f p)⁻¹ : GLN N) : Mat N)) hf'
  have hS : ‖LogM (((f p₀)⁻¹ : GLN N) : Mat N) + LogM (f p₀ : Mat N)‖ < Real.log 2 := by
    rw [h₀, neg_add_cancel, norm_zero]
    exact Real.log_pos one_lt_two
  filter_upwards [(hL'.add hL).norm.eventually_lt continuousAt_const hS,
    (hf.sub continuousAt_const).norm.eventually_lt continuousAt_const h₁,
    (hf'.sub continuousAt_const).norm.eventually_lt continuousAt_const h₂] with p hp hp₁ hp₂
  simp only [Pi.add_apply, Pi.sub_apply] at hp hp₁ hp₂
  refine eq_neg_of_add_eq_zero_left ?_
  rw [← LogM_exp hp, exp_LogM_inv_add_LogM hp₁ hp₂, LogM_one]

namespace CoreLean

/-- **The logarithm of the inverse is the negative of the logarithm near a point where it is**:
if `‖W₀ - 1‖ < 1`, `‖W₀⁻¹ - 1‖ < 1` and `Log W₀⁻¹ = -Log W₀`, then `Log W⁻¹ = -Log W` for `W` near
`W₀` (`ContinuousAt.eventually_LogM_inv_eq_neg`).  This extends upstream's
`AverageHolo.LogM_inv`, which needs `‖W - 1‖ ≤ 1/4`. -/
theorem eventually_LogM_inv_eq_neg {W₀ : GLN N} (h₁ : ‖(W₀ : Mat N) - 1‖ < 1)
    (h₂ : ‖((W₀⁻¹ : GLN N) : Mat N) - 1‖ < 1)
    (h₀ : LogM ((W₀⁻¹ : GLN N) : Mat N) = -LogM (W₀ : Mat N)) :
    ∀ᶠ W in 𝓝 W₀, LogM ((W⁻¹ : GLN N) : Mat N) = -LogM (W : Mat N) :=
  ContinuousAt.eventually_LogM_inv_eq_neg (f := id) Units.continuous_val.continuousAt h₁ h₂ h₀

end CoreLean

/-- **Near an element of a gauge group in the ball of radius `r_G`, the logarithm of the inverse is
the negative of the logarithm** (Core `lem:average`(i) near a gauge field): along a family of
invertible matrices continuous at `p₀` whose value at `p₀` lies in `G` within `r_G` of `1`,
`Log (f p)⁻¹ = -Log (f p)` for `p` near `p₀`.  At `p₀` this is `Average.logU_inv_of_mem`
(`lem:logarithm`(i), (ii)); `‖W⁻¹ - 1‖ = ‖W - 1‖ ≤ r_G < 1` for unitary `W`. -/
theorem ContinuousAt.eventually_LogM_inv_eq_neg_of_mem {G : GaugeGroup N} {r : ℝ}
    (hr : G.IsLogRadius r) {f : X → GLN N} {p₀ : X}
    (hf : ContinuousAt (fun p ↦ (f p : Mat N)) p₀) (hmem : f p₀ ∈ G.carrier)
    (hb : Average.InBall r (f p₀)) :
    ∀ᶠ p in 𝓝 p₀, LogM (((f p)⁻¹ : GLN N) : Mat N) = -LogM (f p : Mat N) := by
  have h₁ : ‖(f p₀ : Mat N) - 1‖ < 1 := lt_of_le_of_lt hb hr.lt_one
  refine hf.eventually_LogM_inv_eq_neg h₁ ?_ (Average.logU_inv_of_mem hr hmem hb)
  exact lt_of_le_of_lt ((Average.inBall_inv (G.unitary _ hmem) r).2 hb) hr.lt_one
