import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Fixed points of maps which contract on a set

Mathlib's `ContractingWith.dist_le_of_fixedPoint` bounds the distance to the fixed point of a map
which contracts the whole space.  Here the map need only be `K`-Lipschitz, with `K < 1`, on a set
containing the points involved, and the fixed points of a family of such maps depend continuously
on the parameter; and a fixed point lies in every nonempty closed set which the map preserves.
None of these statements needs completeness: the fixed points are given, not constructed.

## Main statements

* `LipschitzOnWith.dist_le_of_isFixedPt`: `dist x y ≤ dist x (f x) / (1 - K)` if `y` is a fixed
  point and `f` is `K`-Lipschitz on a set containing `x` and `y`.
* `continuousAt_of_isFixedPt_of_lipschitzOnWith`: the fixed points of a family of contractions
  which is continuous in the parameter are continuous in the parameter.
* `LipschitzOnWith.mem_of_isFixedPt`: a fixed point in `s` of a map which contracts `s` lies in
  every nonempty closed subset of `s` which the map preserves.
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

/-- **A fixed point lies in every closed invariant set.**  Let `f` be `K`-Lipschitz, `K < 1`, on a
set `s`, and let `t ⊆ s` be a nonempty closed set which `f` maps into itself.  Then every fixed
point `x ∈ s` of `f` lies in `t`: the iterates `f^[n] y` of a point `y ∈ t` stay in `t` and
converge to `x`, since `dist (f^[n] y) x ≤ K ^ n dist y x`. -/
theorem LipschitzOnWith.mem_of_isFixedPt {f : Z → Z} {s t : Set Z} {K : ℝ≥0}
    (hf : LipschitzOnWith K f s) (hK : K < 1) (ht : IsClosed t) (hts : t ⊆ s) (hft : MapsTo f t t)
    (hne : t.Nonempty) {x : Z} (hx : x ∈ s) (hfx : IsFixedPt f x) : x ∈ t := by
  obtain ⟨y, hy⟩ := hne
  have hd : ∀ n : ℕ, dist (f^[n] y) x ≤ K ^ n * dist y x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc dist (f^[n + 1] y) x = dist (f (f^[n] y)) (f x) := by
            rw [iterate_succ_apply', hfx.eq]
        _ ≤ K * dist (f^[n] y) x := hf.dist_le_mul _ (hts (hft.iterate n hy)) _ hx
        _ ≤ K * (K ^ n * dist y x) := by gcongr
        _ = K ^ (n + 1) * dist y x := by ring
  have hlim : Tendsto (fun n : ℕ ↦ (K : ℝ) ^ n * dist y x) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one K.2 (by exact_mod_cast hK)).mul_const
      (dist y x)
  exact ht.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ ↦ dist_nonneg) hd hlim)) (Eventually.of_forall fun n ↦ hft.iterate n hy)
