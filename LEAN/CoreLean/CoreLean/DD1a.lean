module

public import CoreLean.CubeDivision
public import CoreLean.SS7a
public import CoreLean.RetainedRegularTerms
public import CoreLean.CubicGradient
public import CoreLean.CubicCauchy

@[expose] public section

/-! # `lem:direct-division` (part 1): the interpolation and the path of pairs

Proof of `lem:direct-division`: "The pair depends on `(t, t_□)` through the field `(t + t_□ζ_□)𝓗_n`, holomorphically,
and `Σ_□ζ_□ = 1`; so the derivative of `φ(t, 0)` with respect to `t` is the sum over `□` of the derivatives with
respect to `t_□` at `t_□ = 0`, a finite sum."

The interpolation `cube_division` of `CubeDivision` for complex-valued functions (`cube_division_c`), and the analyticity
of the coordinates of the pair `(e^{ia₀𝐀}U|_X, J(e^{ia₀𝐀}U)|_X)` in the field `𝐀` (`pathPair_coords_analyticAt`), from
`expMul_family_analyticAt` and `current_family_analyticAt`; these pairs lie in the manifold of the pairs for a
`G^c`-valued `U` and a `𝔤^c`-valued `𝐀` (`pathPair_mem`).
* `CubeDivision.cube_division_c`, `pathPair_coords_analyticAt`, `pathPair_mem`, `expMul_zero'`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace CubeDivision

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The partial derivative in `t_□` at `t_□ = 0`, complex values. -/
theorem partial_eq_c {Ψ : V → ℂ} {D : V →L[ℝ] ℂ} {x : V} (hd : HasFDerivAt Ψ D x) (h : V) :
    HasDerivAt (fun r : ℝ => Ψ (x + r • h)) (D h) 0 := by
  have hl : HasDerivAt (fun r : ℝ => x + r • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  have hd' : HasFDerivAt Ψ D (x + (0 : ℝ) • h) := by simpa using hd
  have := hd'.comp_hasDerivAt (0 : ℝ) hl
  simpa [Function.comp_def] using this

/-- **`eq:cube-division`**, the interpolation, complex values. -/
theorem cube_division_c {ι : Type*} (s : Finset ι) (Ψ : V → ℂ) (DΨ : ℝ → V →L[ℝ] ℂ) (H : V) (h : ι → V)
    (hsum : ∑ i ∈ s, h i = H) (hd : ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt Ψ (DΨ t) (t • H))
    (hc : ContinuousOn DΨ (Icc 0 1)) :
    Ψ H - Ψ 0 = ∑ i ∈ s, ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => Ψ (t • H + r • h i)) 0 := by
  have hpart : ∀ i ∈ s, ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => Ψ (t • H + r • h i)) 0 =
      ∫ t in (0 : ℝ)..1, DΨ t (h i) := by
    intro i _
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    exact (partial_eq_c (hd t ht) (h i)).deriv
  rw [Finset.sum_congr rfl hpart]
  have hcont : ∀ v : V, ContinuousOn (fun t => DΨ t v) (Icc 0 1) := fun v =>
    (ContinuousLinearMap.apply ℝ ℂ v).continuous.comp_continuousOn hc
  rw [← intervalIntegral.integral_finsetSum fun i _ =>
    (hcont (h i)).intervalIntegrable_of_Icc zero_le_one]
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun t : ℝ => Ψ (t • H)) (∑ i ∈ s, DΨ t (h i)) t := by
    intro t ht
    have hl : HasDerivAt (fun t : ℝ => t • H) H t := by simpa using (hasDerivAt_id t).smul_const H
    have := (hd t ht).comp_hasDerivAt t hl
    rw [← map_sum, hsum]
    simpa [Function.comp_def] using this
  have hcs : ContinuousOn (fun t => ∑ i ∈ s, DΨ t (h i)) (Icc 0 1) :=
    continuousOn_finsetSum _ fun i _ => hcont (h i)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (fun t ht => (hseg t ht).continuousAt.continuousWithinAt)
    (fun t ht => hseg t (Ioo_subset_Icc_self ht)) (hcs.intervalIntegrable_of_Icc zero_le_one)]
  simp

end CubeDivision

namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

omit [NeZero N] in
lemma expMul_zero' {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) : expMul a (0 : Form1 N n) U = U := by
  funext μ x
  show expU ((Complex.I * a) • (0 : Mat)) * U μ x = U μ x
  rw [smul_zero, expU_zero, one_mul]

/-- **The coordinates of the pair `(e^{ia₀𝐀}U|_X, J(e^{ia₀𝐀}U)|_X)` are holomorphic in `𝐀`.** -/
theorem pathPair_coords_analyticAt (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (A₀ : Form1 N (SequenceAverages.N0 S)) :
    AnalyticAt ℂ (fun A : Form1 N (SequenceAverages.N0 S) =>
      pairCoords S (currentPair S hG X (expMul (aC S) A U))) A₀ := by
  have hA : ∀ μ x, AnalyticAt ℂ (fun A : Form1 N (SequenceAverages.N0 S) => A μ x) A₀ := fun μ x => by
    have h1 : AnalyticAt ℂ (fun A : Form1 N (SequenceAverages.N0 S) => A μ) A₀ :=
      analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := A₀)) μ
    exact analyticAt_pi_iff.1 h1 x
  have hE := expMul_family_analyticAt (aC S) (fun _ : Form1 N (SequenceAverages.N0 S) => U) (fun A => A)
    (fun _ _ => analyticAt_const) hA
  refine AnalyticAt.prod (analyticAt_pi_iff.2 fun b => hE b.val.1 b.val.2) (analyticAt_pi_iff.2 fun b => ?_)
  exact current_family_analyticAt (aC S) hG (fun A => expMul (aC S) A U) hE b.val.1 b.val.2

/-- **The path pairs lie in the manifold of the pairs.** -/
theorem pathPair_mem (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, U μ x ∈ G.complexified) {A : Form1 N (SequenceAverages.N0 S)} (hA : ∀ μ x, A μ x ∈ G.lieC) :
    currentPair S hG X (expMul (aC S) A U) ∈ PairManifold S G X := fun b =>
  ⟨expMul_mem (aC S) hG hU hA b.val.1 b.val.2,
    current_mem (aC S) hG (expMul_mem (aC S) hG hU hA) b.val.1 b.val.2⟩

end RetainedSmallField
end CoreLean

end
