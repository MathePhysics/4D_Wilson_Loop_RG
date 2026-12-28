/-
`eq:vertex-weights` (BALABAN_CORE.tex, `lem:vertex`) under local hypotheses: the bounds `kV_bound`, `k0V_bound` of
`VertexWeakBound2` with the transports of the links within one step of `x` only (`VWHypL`), which is what a
configuration small near a cube provides. The proofs are those of `VertexWeakBound` and `VertexWeakBound2`, whose
uses of the transport bound are all at such links.
* `VWHypL`, `kV_boundL`, `k0V_boundL`.
-/
module

public import CoreLean.LocalData
public import CoreLean.VertexWeakBound2
public import Mathlib.Tactic.Monotonicity.Lemmas
public import BakerCampbellHausdorff.AnalyticLog
public import BakerCampbellHausdorff.LogExp
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.CharP.Pi
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Ring.Action.Pointwise.Finset
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Order.Interval.Finset.Box
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

open Matrix Complex
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} [NeZero n] (a : ℂ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The hypotheses of the bounds at a site. -/
structure VWHypL (U : Config N n) (A : Form1 N n) (l₂ : Form0 N n) (K : Form2 N n) (ψ : Form0 N n) (p : Form1 N n)
    (x : Site n) (P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ : ℝ) : Prop where
  hP : ∀ μ, ‖p μ x‖ ≤ P
  hK : ∀ μ ν z, near1 x z → ‖K μ ν z‖ ≤ Kb
  hψ : ∀ z, near1 x z → ‖ψ z‖ ≤ Ψ
  hA : ∀ μ z, near1 x z → ‖A μ z‖ ≤ ΛA
  hl₀ : ∀ z, near1 x z → ‖l₂ z‖ ≤ Λ₀
  hl₁ : ∀ μ z, near1 x z → ‖Dfw a U μ l₂ z‖ ≤ Λ₁ ∧ ‖Dbw a U μ l₂ z‖ ≤ Λ₁
  hdA : ∀ μ ν, ‖Dfw a U μ (A ν) x‖ ≤ ΛdA ∧ ‖Dbw a U μ (A ν) x‖ ≤ ΛdA
  hLap : ‖Lap a U l₂ x‖ ≤ ΛR
  hD1 : ∀ μ ν, ‖D1 a U (D0 a U l₂) μ ν x‖ ≤ Φ * Λ₀
  hκ : ∀ μ ν (Z : Form0 N n), ‖kappaT a U μ ν Z x‖ ≤ Φ * ‖Z (x - unit n μ - unit n ν)‖
  h2 : ∀ μ ν, ‖l₂ (x - unit n μ - unit n ν)‖ ≤ Λ₀ ∧ ∀ ρ σ, ‖K ρ σ (x - unit n μ - unit n ν)‖ ≤ Kb
  hT : ∀ μ z (Z : Mat), (near1 x z ∨ near1 x (z + unit n μ)) → ‖Ad (U μ z) Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad (U μ z)⁻¹ Z‖ ≤ 2 * ‖Z‖

variable {a}

section Bounds

variable {U : Config N n} {A : Form1 N n} {l₂ : Form0 N n} {K : Form2 N n} {ψ : Form0 N n} {p : Form1 N n}
  {x : Site n} {P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ : ℝ}

lemma VWHypL.norm_X (h : VWHypL a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) {z : Site n}
    (hz : near1 x z) : ‖Xv a U A l₂ μ z‖ ≤ 2 * ΛA + Λ₁ := by
  have h1 : ‖(2 * I) • A μ z‖ ≤ 2 * ΛA := by
    rw [norm_smul]; simp only [norm_mul, Complex.norm_ofNat, norm_I, mul_one]
    exact mul_le_mul_of_nonneg_left (h.hA μ z hz) (by norm_num)
  have h2 : ‖I • Dfw a U μ l₂ z‖ ≤ Λ₁ := by rw [norm_smul, norm_I, one_mul]; exact (h.hl₁ μ z hz).1
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

lemma VWHypL.norm_Y (h : VWHypL a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) {z : Site n}
    (hz : near1 x z) : ‖Yv a A l₂ μ z‖ ≤ ‖a‖ * ΛA + Λ₀ := by
  have h1 : ‖(I * a) • A μ z‖ ≤ ‖a‖ * ΛA := by
    rw [norm_smul, norm_mul, norm_I, one_mul]
    exact mul_le_mul_of_nonneg_left (h.hA μ z hz) (norm_nonneg _)
  have h2 : ‖I • l₂ z‖ ≤ Λ₀ := by rw [norm_smul, norm_I, one_mul]; exact h.hl₀ z hz
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

lemma norm_aDbwL (h : VWHypL a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) (f : Form0 N n) (z : Site n) (hz : near1 x z) :
    ‖a • Dbw a U μ f z‖ ≤ 2 * ‖f (z - unit n μ)‖ + ‖f z‖ := by
  have hV : ∀ Z : Mat, ‖Ad (U.val ⟨z, μ, false⟩) Z‖ ≤ 2 * ‖Z‖ := fun Z => (h.hT μ (z - unit n μ) Z (Or.inr (by rw [sub_add_cancel]; exact hz))).2
  rw [norm_smul]
  by_cases ha : a = 0
  · rw [ha, norm_zero, zero_mul]; positivity
  · exact norm_a_dbw_le a ha U μ z f hV

lemma norm_aDfwL (h : VWHypL a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) (f : Form0 N n) (z : Site n) (hz : near1 x z) :
    ‖a • Dfw a U μ f z‖ ≤ 2 * ‖f (z + unit n μ)‖ + ‖f z‖ := by
  rw [norm_smul]
  by_cases ha : a = 0
  · rw [ha, norm_zero, zero_mul]; positivity
  · exact norm_a_dfw_le a ha U μ z f fun Z => (h.hT μ z Z (Or.inl hz)).1

lemma VWHypL.nonneg (h : VWHypL a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) :
    0 ≤ P ∧ 0 ≤ Kb ∧ 0 ≤ Ψ ∧ 0 ≤ ΛA ∧ 0 ≤ Λ₀ ∧ 0 ≤ Λ₁ ∧ 0 ≤ ΛdA ∧ 0 ≤ ΛR ∧ 0 ≤ Φ * Λ₀ :=
  ⟨(norm_nonneg _).trans (h.hP 0), (norm_nonneg _).trans (h.hK 0 0 x (near1_self x)),
    (norm_nonneg _).trans (h.hψ x (near1_self x)), (norm_nonneg _).trans (h.hA 0 x (near1_self x)),
    (norm_nonneg _).trans (h.hl₀ x (near1_self x)), (norm_nonneg _).trans (h.hl₁ 0 x (near1_self x)).1,
    (norm_nonneg _).trans (h.hdA 0 0).1, (norm_nonneg _).trans h.hLap, (norm_nonneg _).trans (h.hD1 0 0)⟩

/-- `‖D^*_μY_μ‖` near `x`. -/
lemma VWHypL.norm_DbwY (h : VWHypL a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) {z : Site n}
    (hz : near1 x z) (hz' : near1 x (z - unit n μ)) : ‖Dbw a U μ (Yv a A l₂ μ) z‖ ≤ 3 * ΛA + Λ₁ := by
  have e : Dbw a U μ (Yv a A l₂ μ) z = I • (a • Dbw a U μ (A μ) z) + I • Dbw a U μ l₂ z := by
    have : Yv a A l₂ μ = fun y => (I * a) • A μ y + I • l₂ y := rfl
    rw [this, Dbw_add']
    simp only [Dbw, Ad_smul, smul_sub, smul_smul]
    module
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_I, one_mul]
    have := norm_aDbwL h μ (A μ) z hz
    linarith [h.hA μ _ hz', h.hA μ _ hz]
  · rw [norm_smul, norm_I, one_mul]; exact (h.hl₁ μ z hz).2

/-- `‖D_μY_κ‖` near `x`. -/
lemma VWHypL.norm_DfwY (h : VWHypL a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ κ : Fin 4) {z : Site n}
    (hz : near1 x z) (hz' : near1 x (z + unit n μ)) : ‖Dfw a U μ (Yv a A l₂ κ) z‖ ≤ 3 * ΛA + Λ₁ := by
  have e : Dfw a U μ (Yv a A l₂ κ) z = I • (a • Dfw a U μ (A κ) z) + I • Dfw a U μ l₂ z := by
    have : Yv a A l₂ κ = fun y => (I * a) • A κ y + I • l₂ y := rfl
    rw [this, Dfw_add'']
    simp only [Dfw, Ad_smul, smul_sub, smul_smul]
    module
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, norm_I, one_mul]
    have := norm_aDfwL h μ (A κ) z hz
    linarith [h.hA κ _ hz', h.hA κ _ hz]
  · rw [norm_smul, norm_I, one_mul]; exact (h.hl₁ μ z hz).1

end Bounds

variable {U : Config N n} {A : Form1 N n} {l₂ : Form0 N n} {K : Form2 N n} {ψ : Form0 N n} {p : Form1 N n}
  {x : Site n} {P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ : ℝ}

/-- **The bound of the part of `ψ` in `k_μ`.** -/
lemma kpsi_boundL (h : VWHypL a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) :
    ‖kpsi a U A l₂ ψ μ x‖ ≤ (62 * ΛA + 24 * Λ₁) * Ψ := by
  obtain ⟨-, -, hΨ0, hA0, -, hl10, -, -, -⟩ := h.nonneg
  have hT := h.hT
  have xe : x + unit n μ - unit n μ = x := add_sub_cancel_right _ _
  have hψ1 := h.hψ _ (near1_add x μ)
  have hψ0 := h.hψ _ (near1_self x)
  have t1 : ‖-Ad (U μ x) (brk (Xv a U A l₂ μ (x + unit n μ)) (ψ (x + unit n μ)))‖ ≤ 4 * (2 * ΛA + Λ₁) * Ψ := by
    rw [norm_neg]
    have := brk_le_of (h.norm_X μ (near1_add x μ)) hψ1
    linarith [(hT μ x (brk (Xv a U A l₂ μ (x + unit n μ)) (ψ (x + unit n μ))) (Or.inl (near1_self x))).1]
  have t2 : ‖-Ad (U μ x) (brk (a • Dbw a U μ (Xv a U A l₂ μ) (x + unit n μ)) (ψ (x + unit n μ)))‖ ≤
      12 * (2 * ΛA + Λ₁) * Ψ := by
    rw [norm_neg]
    have hd := norm_aDbwL h μ (Xv a U A l₂ μ) (x + unit n μ) (near1_add x μ)
    rw [xe] at hd
    have hd' : ‖a • Dbw a U μ (Xv a U A l₂ μ) (x + unit n μ)‖ ≤ 3 * (2 * ΛA + Λ₁) := by
      linarith [h.norm_X μ (near1_self x), h.norm_X μ (near1_add x μ)]
    have := brk_le_of hd' hψ1
    linarith [(hT μ x (brk (a • Dbw a U μ (Xv a U A l₂ μ) (x + unit n μ)) (ψ (x + unit n μ))) (Or.inl (near1_self x))).1]
  have t3 : ‖Ad (U μ x) (brk (I • A μ (x + unit n μ)) (ψ (x + unit n μ))) - brk (I • A μ x) (ψ x)‖ ≤ 6 * ΛA * Ψ := by
    refine (norm_sub_le _ _).trans ?_
    have a1 : ‖I • A μ (x + unit n μ)‖ ≤ ΛA := by rw [norm_smul, norm_I, one_mul]; exact h.hA μ _ (near1_add x μ)
    have a2 : ‖I • A μ x‖ ≤ ΛA := by rw [norm_smul, norm_I, one_mul]; exact h.hA μ _ (near1_self x)
    have b1 := brk_le_of a1 hψ1
    have b2 := brk_le_of a2 hψ0
    linarith [(hT μ x (brk (I • A μ (x + unit n μ)) (ψ (x + unit n μ))) (Or.inl (near1_self x))).1]
  have t4 : ‖brk (Dbw a U μ (Yv a A l₂ μ) x) (ψ x)‖ ≤ 2 * (3 * ΛA + Λ₁) * Ψ :=
    brk_le_of (h.norm_DbwY μ (near1_self x) (near1_sub x μ)) hψ0
  have t5 : ‖Ad (U μ x) (brk (Dbw a U μ (Yv a A l₂ μ) (x + unit n μ)) (ψ (x + unit n μ))) -
      brk (Dbw a U μ (Yv a A l₂ μ) x) (ψ x)‖ ≤ 6 * (3 * ΛA + Λ₁) * Ψ := by
    refine (norm_sub_le _ _).trans ?_
    have b1 := brk_le_of (h.norm_DbwY μ (near1_add x μ) (by rw [xe]; exact near1_self x)) hψ1
    linarith [(hT μ x (brk (Dbw a U μ (Yv a A l₂ μ) (x + unit n μ)) (ψ (x + unit n μ))) (Or.inl (near1_self x))).1]
  unfold kpsi
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add t1 t2)) t3)) t4)) t5).trans ?_
  nlinarith

/-- **The bound of the part of `K` with the first index in `k_μ`.** -/
lemma kK1_boundL (h : VWHypL a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) :
    ‖kK1 a U A l₂ K μ x‖ ≤ (48 * ΛA + 24 * Λ₁) * Kb := by
  obtain ⟨-, hK0, -, hA0, -, hl10, -, -, -⟩ := h.nonneg
  unfold kK1
  refine (norm_sum_ite_le μ (T := 8 * (2 * ΛA + Λ₁) * Kb) fun ν _ => ?_).trans (by nlinarith)
  have hd := norm_aDfwL h μ (Xv a U A l₂ ν) x (near1_self x)
  have hd' : ‖a • Dfw a U μ (Xv a U A l₂ ν) x‖ ≤ 3 * (2 * ΛA + Λ₁) := by
    linarith [h.norm_X ν (near1_self x), h.norm_X ν (near1_add x μ)]
  have k1 := h.hK μ ν x (near1_self x)
  have b1 := brk_le_of (h.norm_X ν (near1_self x)) k1
  have b2 := brk_le_of hd' k1
  refine (norm_add_le _ _).trans ?_
  nlinarith

/-- **The bound of the part of `K` with the second index in `k_μ`.** -/
lemma kK2_boundL (h : VWHypL a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) :
    ‖kK2 a U A l₂ K μ x‖ ≤ (90 * ΛA + 24 * Λ₁) * Kb := by
  obtain ⟨-, hK0, -, hA0, -, hl10, -, -, -⟩ := h.nonneg
  have hT := h.hT
  unfold kK2
  refine (norm_sum_ite_le' μ (T := (30 * ΛA + 8 * Λ₁) * Kb) fun ν _ => ?_).trans (by nlinarith)
  have xe' : x - unit n ν + unit n ν = x := sub_add_cancel _ _
  have hY1 := h.norm_DfwY ν μ (near1_self x) (near1_add x ν)
  have hY2 := h.norm_DfwY ν μ (near1_sub x ν) (by rw [xe']; exact near1_self x)
  have k1 := h.hK ν μ x (near1_self x)
  have k2 := h.hK ν μ _ (near1_sub x ν)
  have a1 : ‖I • A μ x‖ ≤ ΛA := by rw [norm_smul, norm_I, one_mul]; exact h.hA μ x (near1_self x)
  have a2 : ‖I • A μ (x - unit n ν)‖ ≤ ΛA := by rw [norm_smul, norm_I, one_mul]; exact h.hA μ _ (near1_sub x ν)
  have s1 := brk_le_of hY1 k1
  have s2 : ‖Ad (U ν (x - unit n ν))⁻¹ (brk (I • A μ (x - unit n ν)) (K ν μ (x - unit n ν))) -
      brk (I • A μ x) (K ν μ x)‖ ≤ 6 * ΛA * Kb := by
    refine (norm_sub_le _ _).trans ?_
    have b1 := brk_le_of a2 k2
    have b2 := brk_le_of a1 k1
    linarith [(hT ν (x - unit n ν) (brk (I • A μ (x - unit n ν)) (K ν μ (x - unit n ν))) (Or.inl (near1_sub x ν))).2]
  have s3 : ‖Ad (U ν (x - unit n ν))⁻¹ (brk (Dfw a U ν (Yv a A l₂ μ) (x - unit n ν)) (K ν μ (x - unit n ν))) -
      brk (Dfw a U ν (Yv a A l₂ μ) x) (K ν μ x)‖ ≤ 6 * (3 * ΛA + Λ₁) * Kb := by
    refine (norm_sub_le _ _).trans ?_
    have b1 := brk_le_of hY2 k2
    linarith [(hT ν (x - unit n ν) (brk (Dfw a U ν (Yv a A l₂ μ) (x - unit n ν)) (K ν μ (x - unit n ν))) (Or.inl (near1_sub x ν))).2]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add s1 s2)) s3).trans ?_)
  nlinarith

/-- **The bound of `k_μ`** (`C_Vw₁`, `C_V = 400`). -/
theorem kV_boundL (h : VWHypL a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (μ : Fin 4) :
    ‖kV a U A l₂ K ψ p μ x‖ ≤ 400 * (P * (‖a‖ * ΛA + Λ₀) + (Kb + Ψ) * (ΛA + Λ₁)) := by
  obtain ⟨hP0, hK0, hΨ0, hA0, hl00, hl10, -, -, -⟩ := h.nonneg
  have hp : ‖brk (Yv a A l₂ μ x) (p μ x)‖ ≤ 2 * (‖a‖ * ΛA + Λ₀) * P :=
    brk_le_of (h.norm_Y μ (near1_self x)) (h.hP μ)
  unfold kV
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add (kK1_boundL h μ) (kK2_boundL h μ))) (kpsi_boundL h μ))) hp).trans ?_)
  have ha0 := norm_nonneg a
  nlinarith [mul_nonneg hP0 (mul_nonneg ha0 hA0), mul_nonneg hP0 hl00, mul_nonneg hK0 hA0, mul_nonneg hK0 hl10,
    mul_nonneg hΨ0 hA0, mul_nonneg hΨ0 hl10]

/-- **The bound of `k₀`** (`C_Vw₀`, `C_V = 400`). -/
theorem k0V_boundL (h : VWHypL a U A l₂ K ψ p x P Kb Ψ ΛA Λ₀ Λ₁ ΛdA ΛR Φ) (hΦ : 0 ≤ Φ) :
    ‖k0V a U A l₂ K ψ p x‖ ≤ 400 * (P * (ΛA + Λ₁) + (Kb + Ψ) * (ΛdA + ΛR + Φ * Λ₀)) := by
  obtain ⟨hP0, hK0, hΨ0, hA0, hl00, hl10, hdA0, hR0, hΦ0⟩ := h.nonneg
  -- the part of `p`
  have hp : ‖∑ μ, brk (Xv a U A l₂ μ x) (p μ x)‖ ≤ 4 * (2 * (2 * ΛA + Λ₁) * P) := by
    refine (norm_sum_le _ _).trans ?_
    have : ∀ μ, ‖brk (Xv a U A l₂ μ x) (p μ x)‖ ≤ 2 * (2 * ΛA + Λ₁) * P := fun μ =>
      brk_le_of (h.norm_X μ (near1_self x)) (h.hP μ)
    refine (Finset.sum_le_sum fun μ _ => this μ).trans ?_
    simp
  -- the part of `ψ`
  have hpsi : ‖k0psi a U A l₂ ψ x‖ ≤ 2 * (8 * ΛdA + ΛR) * Ψ := by
    have e : k0psi a U A l₂ ψ x = brk ((2 * I) • ∑ μ, Dbw a U μ (A μ) x - I • Lap a U l₂ x) (ψ x) := by
      unfold k0psi
      rw [← brk_sum_left']
      congr 1
      have : ∀ μ, Dbw a U μ (Xv a U A l₂ μ) x = (2 * I) • Dbw a U μ (A μ) x - I • Dbw a U μ (Dfw a U μ l₂) x :=
        fun μ => by
          have hX : Xv a U A l₂ μ = fun y => (2 * I) • A μ y - I • Dfw a U μ l₂ y := rfl
          rw [hX]
          simp only [Dbw, Ad_sub, Ad_smul, smul_sub, smul_smul]
          module
      simp only [this, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rfl
    rw [e]
    refine brk_le_of ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (h.hψ x (near1_self x))
    · rw [norm_smul]; simp only [norm_mul, Complex.norm_ofNat, norm_I, mul_one]
      have : ‖∑ μ, Dbw a U μ (A μ) x‖ ≤ 4 * ΛdA := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_sum fun μ _ => (h.hdA μ μ).2).trans ?_
        simp
      linarith
    · rw [norm_smul, norm_I, one_mul]; exact h.hLap
  -- the part of `K`
  have hK : ‖k0K a U A l₂ K x‖ ≤ 12 * ((4 * ΛdA + 2 * (Φ * Λ₀)) * Kb) := by
    unfold k0K
    refine (norm_sum_le _ _).trans ?_
    have hμ : ∀ μ, ‖∑ ν, (if μ ≠ ν then brk ((2 * I) • Dfw a U μ (A ν) x) (K μ ν x) +
        (1 / 2 : ℂ) • brk (-I • D1 a U (D0 a U l₂) μ ν x) (K μ ν x) +
        (1 / 2 : ℂ) • kappaT a U μ ν (fun z => brk (I • l₂ z) (K μ ν z)) x else 0)‖ ≤
        3 * ((4 * ΛdA + 2 * (Φ * Λ₀)) * Kb) := fun μ => by
      refine norm_sum_ite_le μ fun ν _ => ?_
      have k1 := h.hK μ ν x (near1_self x)
      have c1 : ‖(2 * I) • Dfw a U μ (A ν) x‖ ≤ 2 * ΛdA := by
        rw [norm_smul]; simp only [norm_mul, Complex.norm_ofNat, norm_I, mul_one]
        exact mul_le_mul_of_nonneg_left (h.hdA μ ν).1 (by norm_num)
      have c2 : ‖-I • D1 a U (D0 a U l₂) μ ν x‖ ≤ Φ * Λ₀ := by
        rw [norm_smul, norm_neg, norm_I, one_mul]; exact h.hD1 μ ν
      have c3 : ‖kappaT a U μ ν (fun z => brk (I • l₂ z) (K μ ν z)) x‖ ≤ Φ * (2 * Λ₀ * Kb) := by
        refine (h.hκ μ ν _).trans ?_
        refine mul_le_mul_of_nonneg_left ?_ hΦ
        have l1 : ‖I • l₂ (x - unit n μ - unit n ν)‖ ≤ Λ₀ := by
          rw [norm_smul, norm_I, one_mul]; exact (h.h2 μ ν).1
        exact brk_le_of l1 ((h.h2 μ ν).2 μ ν)
      have e1 := brk_le_of c1 k1
      have e2 := brk_le_of c2 k1
      have half : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      have e3 : ‖(1 / 2 : ℂ) • brk (-I • D1 a U (D0 a U l₂) μ ν x) (K μ ν x)‖ ≤ (1 / 2) * (2 * (Φ * Λ₀) * Kb) := by
        rw [norm_smul, half]; exact mul_le_mul_of_nonneg_left e2 (by norm_num)
      have e4 : ‖(1 / 2 : ℂ) • kappaT a U μ ν (fun z => brk (I • l₂ z) (K μ ν z)) x‖ ≤
          (1 / 2) * (Φ * (2 * Λ₀ * Kb)) := by
        rw [norm_smul, half]; exact mul_le_mul_of_nonneg_left c3 (by norm_num)
      have hs1 := norm_add_le (brk ((2 * I) • Dfw a U μ (A ν) x) (K μ ν x) +
        (1 / 2 : ℂ) • brk (-I • D1 a U (D0 a U l₂) μ ν x) (K μ ν x))
        ((1 / 2 : ℂ) • kappaT a U μ ν (fun z => brk (I • l₂ z) (K μ ν z)) x)
      have hs2 := norm_add_le (brk ((2 * I) • Dfw a U μ (A ν) x) (K μ ν x))
        ((1 / 2 : ℂ) • brk (-I • D1 a U (D0 a U l₂) μ ν x) (K μ ν x))
      nlinarith
    refine (Finset.sum_le_sum fun μ _ => hμ μ).trans ?_
    simp; ring_nf; rfl
  unfold k0V
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hK hpsi)) hp).trans ?_)
  nlinarith [mul_nonneg hP0 hA0, mul_nonneg hP0 hl10, mul_nonneg hK0 hdA0, mul_nonneg hK0 hR0, mul_nonneg hK0 hΦ0,
    mul_nonneg hΨ0 hdA0, mul_nonneg hΨ0 hR0, mul_nonneg hΨ0 hΦ0]

end CoreLean

end
