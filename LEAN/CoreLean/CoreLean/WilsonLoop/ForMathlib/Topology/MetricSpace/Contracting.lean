module

public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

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
* `tendsto_of_isFixedPt_of_lipschitzOnWith`, `continuousAt_of_isFixedPt_of_lipschitzOnWith`,
  `continuousWithinAt_of_isFixedPt_of_lipschitzOnWith`,
  `continuousOn_of_isFixedPt_of_lipschitzOnWith`: the fixed points of a family of contractions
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

/-- **Fixed points of contractions depend continuously on a parameter**, along a filter.  Let
`Φ x` be `K`-Lipschitz on `s` for `x` eventually along `l`, with `K < 1`, and let `f x ∈ s` be a
fixed point of `Φ x` eventually along `l`.  If `Φ x z₀ → z₀` along `l` for a point `z₀ ∈ s`, then
`f x → z₀` along `l`: `dist (f x) z₀ ≤ dist z₀ (Φ x z₀) / (1 - K)`
(`LipschitzOnWith.dist_le_of_isFixedPt`).  Only the continuity of `x ↦ Φ x z₀` at the one point
`z₀` is asked for, not the joint continuity of `Φ`. -/
theorem tendsto_of_isFixedPt_of_lipschitzOnWith {Φ : X → Z → Z} {f : X → Z} {s : Set Z}
    {K : ℝ≥0} {l : Filter X} {z₀ : Z} (hK : K < 1) (hz₀ : z₀ ∈ s)
    (hΦ : Tendsto (Φ · z₀) l (𝓝 z₀)) (hlip : ∀ᶠ x in l, LipschitzOnWith K (Φ x) s)
    (hfix : ∀ᶠ x in l, IsFixedPt (Φ x) (f x)) (hs : ∀ᶠ x in l, f x ∈ s) :
    Tendsto f l (𝓝 z₀) := by
  have key : ∀ᶠ x in l, dist (f x) z₀ ≤ dist z₀ (Φ x z₀) / (1 - K) := by
    filter_upwards [hlip, hfix, hs] with x hlx hfx hsx
    rw [dist_comm]
    exact hlx.dist_le_of_isFixedPt hK hz₀ hsx hfx
  have hlim : Tendsto (fun x ↦ dist z₀ (Φ x z₀) / (1 - K)) l (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := z₀)).dist hΦ).div_const (1 - (K : ℝ))
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) key hlim)

/-- **Fixed points of contractions depend continuously on a parameter.**  Let `Φ x` be
`K`-Lipschitz on `s` for every `x` near `x₀`, with `K < 1`, and let `f x ∈ s` be a fixed point of
`Φ x` for every `x` near `x₀`.  If `x ↦ Φ x (f x₀)` is continuous at `x₀`, then `f` is continuous
at `x₀` (`tendsto_of_isFixedPt_of_lipschitzOnWith`). -/
theorem continuousAt_of_isFixedPt_of_lipschitzOnWith [TopologicalSpace X] {Φ : X → Z → Z}
    {f : X → Z} {s : Set Z} {K : ℝ≥0} {x₀ : X} (hK : K < 1)
    (hΦ : ContinuousAt (Φ · (f x₀)) x₀) (hlip : ∀ᶠ x in 𝓝 x₀, LipschitzOnWith K (Φ x) s)
    (hfix : ∀ᶠ x in 𝓝 x₀, IsFixedPt (Φ x) (f x)) (hs : ∀ᶠ x in 𝓝 x₀, f x ∈ s) :
    ContinuousAt f x₀ :=
  tendsto_of_isFixedPt_of_lipschitzOnWith hK hs.self_of_nhds
    (by simpa only [ContinuousAt, hfix.self_of_nhds.eq] using hΦ) hlip hfix hs

/-- **Fixed points of contractions depend continuously on a parameter**, within a set `t` of
parameters: the version of `continuousAt_of_isFixedPt_of_lipschitzOnWith` within `t`, for
`x₀ ∈ t`. -/
theorem continuousWithinAt_of_isFixedPt_of_lipschitzOnWith [TopologicalSpace X]
    {Φ : X → Z → Z} {f : X → Z} {s : Set Z} {t : Set X} {K : ℝ≥0} {x₀ : X} (hK : K < 1)
    (hx₀ : x₀ ∈ t) (hΦ : ContinuousWithinAt (Φ · (f x₀)) t x₀)
    (hlip : ∀ᶠ x in 𝓝[t] x₀, LipschitzOnWith K (Φ x) s)
    (hfix : ∀ᶠ x in 𝓝[t] x₀, IsFixedPt (Φ x) (f x)) (hs : ∀ᶠ x in 𝓝[t] x₀, f x ∈ s) :
    ContinuousWithinAt f t x₀ :=
  tendsto_of_isFixedPt_of_lipschitzOnWith hK (hs.self_of_nhdsWithin hx₀)
    (by simpa only [ContinuousWithinAt, (hfix.self_of_nhdsWithin hx₀).eq] using hΦ) hlip hfix hs

/-- **Fixed points of contractions depend continuously on a parameter**, on a set `t` of
parameters: if for every `x ∈ t` the map `Φ x` is `K`-Lipschitz on `s`, with `K < 1`, and has the
fixed point `f x ∈ s`, and if `x' ↦ Φ x' (f x)` is continuous within `t` at `x`, then `f` is
continuous on `t`. -/
theorem continuousOn_of_isFixedPt_of_lipschitzOnWith [TopologicalSpace X] {Φ : X → Z → Z}
    {f : X → Z} {s : Set Z} {t : Set X} {K : ℝ≥0} (hK : K < 1)
    (hΦ : ∀ x ∈ t, ContinuousWithinAt (Φ · (f x)) t x)
    (hlip : ∀ x ∈ t, LipschitzOnWith K (Φ x) s) (hfix : ∀ x ∈ t, IsFixedPt (Φ x) (f x))
    (hs : ∀ x ∈ t, f x ∈ s) :
    ContinuousOn f t := fun x₀ hx₀ ↦
  continuousWithinAt_of_isFixedPt_of_lipschitzOnWith hK hx₀ (hΦ x₀ hx₀)
    (eventually_nhdsWithin_of_forall hlip) (eventually_nhdsWithin_of_forall hfix)
    (eventually_nhdsWithin_of_forall hs)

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
