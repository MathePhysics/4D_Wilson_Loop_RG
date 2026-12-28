module

public import CoreLean.AverageHolo
public import CoreLean.SmallPlaquettes
public import Mathlib.Tactic.Monotonicity.Lemmas
public import BakerCampbellHausdorff.Dexp
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.CharP.Pi
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

/-! # `lem:space-admissible`, SA2d: the transports of a moved configuration

For a configuration `U` with values in `G` along a path `γ` and the moved configuration `e^{iB}U`, with the exponents
`Yb` of its bonds relative to `U` of norm at most `ε ≤ 1/32`, the adjoint actions of the two transports differ by at
most `((1 + 6ε)^{|γ|} - 1)‖W‖` on `W`, by induction along the path: one step adds `(Ad_{e^{iY}} - 1)Ad_u` of norm at
most `6ε` times the norm, and `Ad_u` is isometric. With `6|γ|ε ≤ 1/2` this is at most `12|γ|ε‖W‖`.
* `one_add_pow_le`, `hol_congr_of`, `hol_mem_G`, `norm_Ad_hol_move_sub`, `norm_Ad_hol_move_sub_le`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `(1 + x)^d ≤ 1 + 2dx` for `0 ≤ x` and `dx ≤ 1/2`. -/
lemma one_add_pow_le {x : ℝ} (hx : 0 ≤ x) : ∀ d : ℕ, (d : ℝ) * x ≤ 1 / 2 → (1 + x) ^ d ≤ 1 + 2 * d * x
  | 0, _ => by simp
  | d + 1, h => by
    have hd : (d : ℝ) * x ≤ 1 / 2 := by push_cast at h; nlinarith
    have ih := one_add_pow_le hx d hd
    rw [pow_succ]
    push_cast at h ⊢
    have h1 : 0 ≤ 1 + x := by linarith
    calc (1 + x) ^ d * (1 + x) ≤ (1 + 2 * d * x) * (1 + x) := mul_le_mul_of_nonneg_right ih h1
      _ = 1 + (2 * d + 1) * x + 2 * (d * x) * x := by ring
      _ ≤ 1 + (2 * d + 1) * x + 1 * x := by nlinarith
      _ = 1 + 2 * (d + 1) * x := by ring

variable {n : ℕ} [NeZero n]

lemma hol_mem_G (G : GaugeGroup N) {U : Config N n} {γ : List (Bond n)} (h : ∀ t ∈ γ, U.val t ∈ G.carrier) :
    U.hol γ ∈ G.carrier := by
  unfold Config.hol
  refine Subgroup.list_prod_mem _ fun g hg => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hg
  exact h t ht

/-- **The transports of `e^{iB}U` and `U` along a path differ by at most `((1 + 6ε)^{|γ|} - 1)‖W‖` on `W`.** -/
theorem norm_Ad_hol_move_sub (G : GaugeGroup N) (U : Config N n) (B : Fin 4 → Site n → Mat) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 32) :
    ∀ (γ : List (Bond n)), (∀ t ∈ γ, U.val t ∈ G.carrier) → (∀ t ∈ γ, ‖Yb U B t‖ ≤ ε) → ∀ W : Mat,
      ‖Ad ((moveC U B).hol γ) W - Ad (U.hol γ) W‖ ≤ ((1 + 6 * ε) ^ γ.length - 1) * ‖W‖
  | [], _, _, W => by simp [Config.hol]
  | t :: γ, hU, hY, W => by
    have hU' : ∀ s ∈ γ, U.val s ∈ G.carrier := fun s hs => hU s (List.mem_cons_of_mem _ hs)
    have hY' : ∀ s ∈ γ, ‖Yb U B s‖ ≤ ε := fun s hs => hY s (List.mem_cons_of_mem _ hs)
    have ih := norm_Ad_hol_move_sub G U B hε0 hε γ hU' hY' W
    have hut : U.val t ∈ G.carrier := hU t List.mem_cons_self
    have hYt : ‖Yb U B t‖ ≤ ε := hY t List.mem_cons_self
    have hHU : U.hol γ ∈ G.carrier := hol_mem_G G hU'
    set a := Ad ((moveC U B).hol γ) W with ha
    set b := Ad (U.hol γ) W with hb
    have hbn : ‖b‖ = ‖W‖ := SmallPlaquettes.norm_Ad_unitary G hHU W
    have e : Ad ((moveC U B).hol (t :: γ)) W - Ad (U.hol (t :: γ)) W =
        (Ad (expU (Complex.I • Yb U B t)) (Ad (U.val t) a) - Ad (U.val t) a) + Ad (U.val t) (a - b) := by
      simp only [Config.hol, List.map_cons, List.prod_cons] at ha hb ⊢
      rw [Ad_mul, Ad_mul, val_moveC, Ad_mul, ← ha, ← hb, Ad_sub]
      abel
    rw [e]
    have h1 : ‖Ad (expU (Complex.I • Yb U B t)) (Ad (U.val t) a) - Ad (U.val t) a‖ ≤ 6 * ε * ‖a‖ := by
      refine (norm_Ad_exp_sub_le (hYt.trans hε) _).trans ?_
      rw [SmallPlaquettes.norm_Ad_unitary G hut]
      gcongr
    have h2 : ‖Ad (U.val t) (a - b)‖ = ‖a - b‖ := SmallPlaquettes.norm_Ad_unitary G hut _
    have h3 : ‖a‖ ≤ (1 + 6 * ε) ^ γ.length * ‖W‖ := by
      have : ‖a‖ ≤ ‖a - b‖ + ‖b‖ := by
        calc ‖a‖ = ‖(a - b) + b‖ := by rw [sub_add_cancel]
          _ ≤ ‖a - b‖ + ‖b‖ := norm_add_le _ _
      rw [hbn] at this
      linarith
    have hpos : 0 ≤ 6 * ε := by linarith
    calc ‖(Ad (expU (Complex.I • Yb U B t)) (Ad (U.val t) a) - Ad (U.val t) a) + Ad (U.val t) (a - b)‖ ≤
        6 * ε * ‖a‖ + ‖a - b‖ := (norm_add_le _ _).trans (by rw [h2]; linarith)
      _ ≤ 6 * ε * ((1 + 6 * ε) ^ γ.length * ‖W‖) + ((1 + 6 * ε) ^ γ.length - 1) * ‖W‖ := by
          gcongr
      _ = ((1 + 6 * ε) ^ (t :: γ).length - 1) * ‖W‖ := by
          rw [List.length_cons, pow_succ]; ring

/-- **With `6|γ|ε ≤ 1/2` the difference is at most `12|γ|ε‖W‖`.** -/
theorem norm_Ad_hol_move_sub_le (G : GaugeGroup N) (U : Config N n) (B : Fin 4 → Site n → Mat) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 32) (γ : List (Bond n)) (hU : ∀ t ∈ γ, U.val t ∈ G.carrier)
    (hY : ∀ t ∈ γ, ‖Yb U B t‖ ≤ ε) (hd : 6 * γ.length * ε ≤ 1 / 2) (W : Mat) :
    ‖Ad ((moveC U B).hol γ) W - Ad (U.hol γ) W‖ ≤ 12 * γ.length * ε * ‖W‖ := by
  refine (norm_Ad_hol_move_sub G U B hε0 hε γ hU hY W).trans ?_
  have hp := one_add_pow_le (x := 6 * ε) (by linarith) γ.length (by linarith)
  have hW := norm_nonneg W
  nlinarith

end WalkFamilies
end CoreLean

end
