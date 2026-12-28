module

public import CoreLean.MomentumTorus
public import CoreLean.ActionSymbolZero
public import Mathlib.Tactic.Monotonicity.Lemmas
public import BakerCampbellHausdorff.AnalyticLog
public import BakerCampbellHausdorff.Dexp
public import BakerCampbellHausdorff.ExpBounds
public import BakerCampbellHausdorff.Lie
public import BakerCampbellHausdorff.LogExp
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.CharP.Pi
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Ring.Action.Pointwise.Finset
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Module.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.UniformSpace.Uniformizable

@[expose] public section

/-! # The minimal form at the fields of one bond

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:action-coefficient`(iii): "Expanding the square on the right and using
`σ_{μν} = σ_{νμ}`, it is `ℓ^{−4}Σ_{q ≠ 0}Σ_{μ,ν}\overline{b_μ(q)}Π^♯_{μν}(q)b_ν(q)` with the Hermitian matrix
`eq:action-symbol`."

The bilinear form of `rhs` (`rhsB`) satisfies `rhs(u + v) − rhs(u − v) = 4rhsB(u, v)` (`rhs_polar`). At the fields
`δ_{yμ}` of one bond (`deltaF`) the transform of `∂¹_κδ_λ − ∂¹_λδ_κ` is `(δ_{λμ}∂¹_κ − δ_{κμ}∂¹_λ)χ_{−q}(y)`, and the sum
over `κ, λ` with the weights `σ_{κλ}` is `2Π^♯_{μν}` (`sum_delta_sym`), so
`rhsB(δ_{yμ}, δ_{xν}) = K^{−4}Σ_{q ≠ 0}Re χ_q(y − x)Π^♯_{μν}(q)` (`rhsB_delta`).
* `sigma_comm`, `hat_delta`, `rhsB`, `rhs_polar`, `deltaF`, `sum_delta_sym`, `rhsB_delta`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open TorusFourier MomentumSymbols MomentumMinimal

lemma sigma_comm (r : ℕ) (μ ν : Fin 4) (p : Fin 4 → ℝ) : sigma r μ ν p = sigma r ν μ p := by
  unfold sigma; rw [mul_comm (Del0 p * phi r μ p) (Del0 p * phi r ν p)]

lemma hat_delta {K : ℕ} [NeZero K] (y s : TorusFourier.Tor K) :
    hat (fun z => if z = y then (1 : ℂ) else 0) s = ch (-s) y := by
  unfold hat
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma hat_add' {K : ℕ} [NeZero K] (f g : TorusFourier.Tor K → ℂ) : hat (fun z => f z + g z) = fun s => hat f s + hat g s := by
  funext s; unfold hat; rw [← Finset.sum_add_distrib]; congr 1; funext z; ring

variable (r K : ℕ) [NeZero K]

/-- The bilinear form of `rhs`. -/
def rhsB (u v : Fin 4 → TorusFourier.Tor K → ℂ) : ℝ :=
  1 / 2 * ∑ μ, ∑ ν, ((K : ℝ) ^ 4)⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : TorusFourier.Tor K => q ≠ 0),
    sigma r μ ν (MomentumTorus.pk K q) *
      (starRingEnd ℂ (hat (fun y => MomentumTorus.d1 K μ (u ν) y - MomentumTorus.d1 K ν (u μ) y) q) *
        hat (fun y => MomentumTorus.d1 K μ (v ν) y - MomentumTorus.d1 K ν (v μ) y) q).re

/-- The transforms of the curvatures of `u ± v`. -/
lemma norm_hat_polar (u v : Fin 4 → TorusFourier.Tor K → ℂ) (μ ν : Fin 4) (q : TorusFourier.Tor K) :
    ‖hat (fun y => MomentumTorus.d1 K μ (fun y => u ν y + v ν y) y -
        MomentumTorus.d1 K ν (fun y => u μ y + v μ y) y) q‖ ^ 2 -
      ‖hat (fun y => MomentumTorus.d1 K μ (fun y => u ν y - v ν y) y -
        MomentumTorus.d1 K ν (fun y => u μ y - v μ y) y) q‖ ^ 2 =
      4 * (starRingEnd ℂ (hat (fun y => MomentumTorus.d1 K μ (u ν) y - MomentumTorus.d1 K ν (u μ) y) q) *
        hat (fun y => MomentumTorus.d1 K μ (v ν) y - MomentumTorus.d1 K ν (v μ) y) q).re := by
  have e1 : (fun y => MomentumTorus.d1 K μ (fun y => u ν y + v ν y) y -
      MomentumTorus.d1 K ν (fun y => u μ y + v μ y) y) =
      fun y => (MomentumTorus.d1 K μ (u ν) y - MomentumTorus.d1 K ν (u μ) y) +
        (MomentumTorus.d1 K μ (v ν) y - MomentumTorus.d1 K ν (v μ) y) := by
    funext y; simp only [MomentumTorus.d1]; ring
  have e2 : (fun y => MomentumTorus.d1 K μ (fun y => u ν y - v ν y) y -
      MomentumTorus.d1 K ν (fun y => u μ y - v μ y) y) =
      fun y => (MomentumTorus.d1 K μ (u ν) y - MomentumTorus.d1 K ν (u μ) y) -
        (MomentumTorus.d1 K μ (v ν) y - MomentumTorus.d1 K ν (v μ) y) := by
    funext y; simp only [MomentumTorus.d1]; ring
  have ha := congrFun (hat_add' (fun y => MomentumTorus.d1 K μ (u ν) y - MomentumTorus.d1 K ν (u μ) y)
    (fun y => MomentumTorus.d1 K μ (v ν) y - MomentumTorus.d1 K ν (v μ) y)) q
  have hb := congrFun (hat_sub (fun y => MomentumTorus.d1 K μ (u ν) y - MomentumTorus.d1 K ν (u μ) y)
    (fun y => MomentumTorus.d1 K μ (v ν) y - MomentumTorus.d1 K ν (v μ) y)) q
  rw [e1, e2, ha, hb]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub]
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- **`rhs(u + v) − rhs(u − v) = 4rhsB(u, v)`.** -/
lemma rhs_polar (u v : Fin 4 → TorusFourier.Tor K → ℂ) :
    MomentumTorus.rhs r K (fun μ y => u μ y + v μ y) - MomentumTorus.rhs r K (fun μ y => u μ y - v μ y) =
      4 * rhsB r K u v := by
  unfold MomentumTorus.rhs rhsB
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h : ∀ μ, ∑ ν, ((K : ℝ) ^ 4)⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : TorusFourier.Tor K => q ≠ 0),
      sigma r μ ν (MomentumTorus.pk K q) * ‖hat (fun y => MomentumTorus.d1 K μ (fun y => u ν y + v ν y) y -
        MomentumTorus.d1 K ν (fun y => u μ y + v μ y) y) q‖ ^ 2 -
      ∑ ν, ((K : ℝ) ^ 4)⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : TorusFourier.Tor K => q ≠ 0),
      sigma r μ ν (MomentumTorus.pk K q) * ‖hat (fun y => MomentumTorus.d1 K μ (fun y => u ν y - v ν y) y -
        MomentumTorus.d1 K ν (fun y => u μ y - v μ y) y) q‖ ^ 2 =
      4 * ∑ ν, ((K : ℝ) ^ 4)⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : TorusFourier.Tor K => q ≠ 0),
        sigma r μ ν (MomentumTorus.pk K q) *
          (starRingEnd ℂ (hat (fun y => MomentumTorus.d1 K μ (u ν) y - MomentumTorus.d1 K ν (u μ) y) q) *
            hat (fun y => MomentumTorus.d1 K μ (v ν) y - MomentumTorus.d1 K ν (v μ) y) q).re := fun μ => by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_sub, norm_hat_polar]
    ring
  simp only [h]
  rw [← Finset.mul_sum]
  ring

/-- The field of one bond, `δ_{yμ}`. -/
def deltaF (y : TorusFourier.Tor K) (μ : Fin 4) : Fin 4 → TorusFourier.Tor K → ℂ := fun κ z => if κ = μ then (if z = y then 1 else 0) else 0

/-- **`Σ_{κ,λ}σ_{κλ}\overline{a^μ_{κλ}}a^ν_{κλ} = 2Π^♯_{μν}`** with `a^μ_{κλ} = δ_{λμ}D_κ − δ_{κμ}D_λ`. -/
lemma sum_delta_sym (σ : Fin 4 → Fin 4 → ℝ) (hs : ∀ κ l, σ κ l = σ l κ) (D : Fin 4 → ℂ) (μ ν : Fin 4) :
    ∑ κ : Fin 4, ∑ l : Fin 4, (σ κ l : ℂ) *
      (starRingEnd ℂ ((if l = μ then D κ else 0) - (if κ = μ then D l else 0)) *
        ((if l = ν then D κ else 0) - (if κ = ν then D l else 0))) =
      2 * ((if μ = ν then ∑ κ, (σ κ μ : ℂ) * ((‖D κ‖ ^ 2 : ℝ) : ℂ) else 0) -
        (σ μ ν : ℂ) * (D μ * starRingEnd ℂ (D ν))) := by
  have hσ : σ = fun κ l => if κ ≤ l then σ κ l else σ l κ := by
    funext κ l
    split_ifs
    · rfl
    · exact hs κ l
  have hn : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ z * z := fun z => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hσ]
  simp only [hn]
  fin_cases μ <;> fin_cases ν <;>
    simp (config := { decide := true }) [Fin.sum_univ_four] <;> ring

/-- The transform of the curvature of `δ_{yμ}`. -/
lemma hat_curv_delta (y : TorusFourier.Tor K) (μ κ l : Fin 4) (q : TorusFourier.Tor K) :
    hat (fun z => MomentumTorus.d1 K κ (deltaF K y μ l) z - MomentumTorus.d1 K l (deltaF K y μ κ) z) q =
      ((if l = μ then d1sym (MomentumTorus.pk K q) κ else 0) -
        (if κ = μ then d1sym (MomentumTorus.pk K q) l else 0)) * ch (-q) y := by
  have hd : ∀ ρ : Fin 4, hat (MomentumTorus.d1 K ρ (fun z => if z = y then (1 : ℂ) else 0)) q =
      d1sym (MomentumTorus.pk K q) ρ * ch (-q) y := fun ρ => by
    rw [MomentumTorus.hat_d1, hat_delta]
  have e : (fun z => MomentumTorus.d1 K κ (deltaF K y μ l) z - MomentumTorus.d1 K l (deltaF K y μ κ) z) =
      fun z => (if l = μ then MomentumTorus.d1 K κ (fun z => if z = y then (1 : ℂ) else 0) z else 0) -
        (if κ = μ then MomentumTorus.d1 K l (fun z => if z = y then (1 : ℂ) else 0) z else 0) := by
    funext z
    unfold deltaF MomentumTorus.d1
    split_ifs <;> simp
  rw [e, hat_sub]
  beta_reduce
  have h1 : hat (fun z => if l = μ then MomentumTorus.d1 K κ (fun z => if z = y then (1 : ℂ) else 0) z else 0) q =
      (if l = μ then d1sym (MomentumTorus.pk K q) κ else 0) * ch (-q) y := by
    split_ifs
    · exact hd κ
    · simp [hat]
  have h2 : hat (fun z => if κ = μ then MomentumTorus.d1 K l (fun z => if z = y then (1 : ℂ) else 0) z else 0) q =
      (if κ = μ then d1sym (MomentumTorus.pk K q) l else 0) * ch (-q) y := by
    split_ifs
    · exact hd l
    · simp [hat]
  rw [h1, h2, sub_mul]

omit [NeZero K] in
/-- The sum over `κ, λ` at one momentum, with abstract symbols. -/
lemma delta_q_sum (σ : Fin 4 → Fin 4 → ℝ) (hs : ∀ κ l, σ κ l = σ l κ) (D : Fin 4 → ℂ) (cy cx : ℂ) (μ ν : Fin 4) :
    ∑ κ : Fin 4, ∑ l : Fin 4, σ κ l *
      (starRingEnd ℂ (((if l = μ then D κ else 0) - (if κ = μ then D l else 0)) * cy) *
        (((if l = ν then D κ else 0) - (if κ = ν then D l else 0)) * cx)).re =
      2 * (starRingEnd ℂ cy * cx * ((if μ = ν then ∑ κ, (σ κ μ : ℂ) * ((‖D κ‖ ^ 2 : ℝ) : ℂ) else 0) -
        (σ μ ν : ℂ) * (D μ * starRingEnd ℂ (D ν)))).re := by
  have e : ∀ κ l, σ κ l * (starRingEnd ℂ (((if l = μ then D κ else 0) - (if κ = μ then D l else 0)) * cy) *
      (((if l = ν then D κ else 0) - (if κ = ν then D l else 0)) * cx)).re =
      (starRingEnd ℂ cy * cx * ((σ κ l : ℂ) * (starRingEnd ℂ ((if l = μ then D κ else 0) -
        (if κ = μ then D l else 0)) * ((if l = ν then D κ else 0) - (if κ = ν then D l else 0))))).re :=
    fun κ l => by
      rw [← Complex.re_ofReal_mul]
      refine congrArg Complex.re ?_
      rw [map_mul]
      ring
  simp only [e]
  simp only [← Complex.re_sum, ← Finset.mul_sum]
  rw [sum_delta_sym σ hs D μ ν, ← Complex.re_ofReal_mul]
  refine congrArg Complex.re ?_
  push_cast
  ring

lemma conj_ch_mul (q y x : TorusFourier.Tor K) : starRingEnd ℂ (ch (-q) y) * ch (-q) x = ch q (y - x) := by
  rw [conj_ch, neg_neg, ch_neg_left, sub_eq_add_neg, ch_add_right]

/-- `rhsB` with the sum over the momenta outside. -/
lemma rhsB_eq (u v : Fin 4 → TorusFourier.Tor K → ℂ) :
    rhsB r K u v = ((K : ℝ) ^ 4)⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : TorusFourier.Tor K => q ≠ 0),
      1 / 2 * ∑ μ : Fin 4, ∑ ν : Fin 4, sigma r μ ν (MomentumTorus.pk K q) *
        (starRingEnd ℂ (hat (fun y => MomentumTorus.d1 K μ (u ν) y - MomentumTorus.d1 K ν (u μ) y) q) *
          hat (fun y => MomentumTorus.d1 K μ (v ν) y - MomentumTorus.d1 K ν (v μ) y) q).re := by
  unfold rhsB
  simp only [← Finset.mul_sum]
  have hs : ∀ f : Fin 4 → Fin 4 → TorusFourier.Tor K → ℝ, ∑ μ : Fin 4, ∑ ν : Fin 4,
      ∑ q ∈ Finset.univ.filter (fun q : TorusFourier.Tor K => q ≠ 0), f μ ν q =
      ∑ q ∈ Finset.univ.filter (fun q : TorusFourier.Tor K => q ≠ 0), ∑ μ : Fin 4, ∑ ν : Fin 4, f μ ν q := fun f => by
    calc ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ q ∈ Finset.univ.filter (fun q : TorusFourier.Tor K => q ≠ 0), f μ ν q =
        ∑ μ : Fin 4, ∑ q ∈ Finset.univ.filter (fun q : TorusFourier.Tor K => q ≠ 0), ∑ ν : Fin 4, f μ ν q :=
          Finset.sum_congr rfl (fun μ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hs]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun μ _ => Finset.sum_congr rfl (fun ν _ => ?_)))
  ring

/-- **`rhsB(δ_{yμ}, δ_{xν}) = K^{−4}Σ_{q ≠ 0}Re χ_q(y − x)Π^♯_{μν}(q)`.** -/
lemma rhsB_delta (y x : TorusFourier.Tor K) (μ ν : Fin 4) :
    rhsB r K (deltaF K y μ) (deltaF K x ν) =
      ((K : ℝ) ^ 4)⁻¹ * ∑ q ∈ Finset.univ.filter (fun q : TorusFourier.Tor K => q ≠ 0),
        (ch q (y - x) * actSym r μ ν (MomentumTorus.pk K q)).re := by
  rw [rhsB_eq]
  congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [hat_curv_delta]
  rw [delta_q_sum (fun κ l => sigma r κ l (MomentumTorus.pk K q)) (fun κ l => sigma_comm r κ l _)
    (d1sym (MomentumTorus.pk K q)) (ch (-q) y) (ch (-q) x) μ ν, conj_ch_mul]
  unfold actSym
  ring

end RetainedSmallField
end CoreLean

end
