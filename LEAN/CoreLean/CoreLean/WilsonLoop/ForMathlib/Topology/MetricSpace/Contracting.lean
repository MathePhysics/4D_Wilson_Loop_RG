import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Fixed points of maps which contract on a set

Mathlib's `ContractingWith.dist_le_of_fixedPoint` bounds the distance to the fixed point of a map
which contracts the whole space.  Here the map need only be `K`-Lipschitz, with `K < 1`, on a set
containing the points involved, and the fixed points of a family of such maps depend continuously
on the parameter.  Neither statement needs completeness: the fixed points are given, not
constructed.

## Main statements

* `LipschitzOnWith.dist_le_of_isFixedPt`: `dist x y ≤ dist x (f x) / (1 - K)` if `y` is a fixed
  point and `f` is `K`-Lipschitz on a set containing `x` and `y`.
* `continuousAt_of_isFixedPt_of_lipschitzOnWith`: the fixed points of a family of contractions
  which is continuous in the parameter are continuous in the parameter.
-/

open Filter Function Set

open scoped Topology NNReal

variable {X Z : Type*} [PseudoMetricSpace Z]

/-- **The distance to a fixed point** of a map which is `K`-Lipschitz, `K < 1`, on a set `s`
containing the two points: `dist x y ≤ dist x (f x) / (1 - K)`.  The version on a set of
`ContractingWith.dist_le_of_fixedPoint`. -/
theorem LipschitzOnWith.dist_le_of_isFixedPt {f : Z → Z} {s : Set Z} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) (hK : K < 1) {x y : Z} (hx : x ∈ s) (hy : y ∈ s)
    (hfy : IsFixedPt f y) : dist x y ≤ dist x (f x) / (1 - K) := by
  have hK' : (0 : ℝ) < 1 - K := sub_pos.2 (by exact_mod_cast hK)
  rw [le_div_iff₀ hK']
  have h : dist x y ≤ dist x (f x) + K * dist x y :=
    calc dist x y ≤ dist x (f x) + dist (f x) (f y) := by
          rw [hfy.eq]; exact dist_triangle _ _ _
      _ ≤ dist x (f x) + K * dist x y := by gcongr; exact hf.dist_le_mul _ hx _ hy
  linarith

/-- **Fixed points of contractions depend continuously on a parameter.**  Let `Φ (x, ·)` be
`K`-Lipschitz on `s` for every `x` near `x₀`, with `K < 1`, and let `f x ∈ s` be a fixed point of
`Φ (x, ·)` for every `x` near `x₀`.  If `x ↦ Φ (x, f x₀)` is continuous at `x₀`, then `f` is
continuous at `x₀`: `dist (f x₀) (f x) ≤ dist (f x₀) (Φ (x, f x₀)) / (1 - K)`
(`LipschitzOnWith.dist_le_of_isFixedPt`). -/
theorem continuousAt_of_isFixedPt_of_lipschitzOnWith [TopologicalSpace X] {Φ : X × Z → Z}
    {f : X → Z} {s : Set Z} {K : ℝ≥0} {x₀ : X} (hK : K < 1)
    (hΦ : ContinuousAt (fun x ↦ Φ (x, f x₀)) x₀)
    (hlip : ∀ᶠ x in 𝓝 x₀, LipschitzOnWith K (fun z ↦ Φ (x, z)) s)
    (hfix : ∀ᶠ x in 𝓝 x₀, IsFixedPt (fun z ↦ Φ (x, z)) (f x)) (hs : ∀ᶠ x in 𝓝 x₀, f x ∈ s) :
    ContinuousAt f x₀ := by
  have key : ∀ᶠ x in 𝓝 x₀, dist (f x) (f x₀) ≤ dist (f x₀) (Φ (x, f x₀)) / (1 - K) := by
    filter_upwards [hlip, hfix, hs] with x hlx hfx hsx
    rw [dist_comm]
    exact hlx.dist_le_of_isFixedPt hK hs.self_of_nhds hsx hfx
  have hlim : Tendsto (fun x ↦ dist (f x₀) (Φ (x, f x₀)) / (1 - K)) (𝓝 x₀) (𝓝 0) := by
    have := ((tendsto_const_nhds (x := f x₀)).dist hΦ.tendsto).div_const (1 - (K : ℝ))
    simpa [hfix.self_of_nhds.eq] using this
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) key hlim)
