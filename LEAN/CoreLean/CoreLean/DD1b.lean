module

public import CoreLean.DD1a

@[expose] public section

/-! # `lem:direct-division` (part 2): the division over a partition of unity

Proof of `lem:direct-division`: "The pair depends on `(t, t_□)` through the field `(t + t_□ζ_□)𝓗_n`, holomorphically,
and `Σ_□ζ_□ = 1`; so the derivative of `φ(t, 0)` with respect to `t` is the sum over `□` of the derivatives with
respect to `t_□` at `t_□ = 0`, a finite sum."

For a function `F` of the pairs on `X`, holomorphic (`HolomorphicOnPairs`) on a set containing the pairs
`(e^{ia₀tH}U|_X, J(e^{ia₀tH}U)|_X)`, `t ∈ [0, 1]`, and real functions `ζ_□` on the sites with `Σ_□ζ_□ = 1`:
`F(e^{ia₀H}U, ·) − F(U, ·) = Σ_□∫_0^1 ∂/∂t_□ F(e^{ia₀(t + t_□ζ_□)H}U, ·)|_{t_□=0} dt` (`path_division`), with `ζ_□` at
the first end of each bond. The function `x ↦ F(e^{ia₀(Σ_□x_□ζ_□)H}U, ·)` of `x ∈ ℝ^□` is near each point of the
diagonal a holomorphic function of the coordinates composed with a real-linear map (`Psi_contDiffAt`), and
`cube_division_c` applies with `H = (1, …, 1)` and `h_□ = e_□`.
* `fldL`, `fldL_apply`, `Psi_contDiffAt`, `path_division`. -/

open Set Filter Topology
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom)

/-- The real-linear field `x ↦ (Σ_□x_□ζ_□)H`. -/
def fldL {ι : Type*} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 S) → ℝ) (H : Form1 N (SequenceAverages.N0 S)) :
    (ι → ℝ) →L[ℝ] Form1 N (SequenceAverages.N0 S) :=
  ∑ i, (ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).smulRight (fun μ y => ((ζ i y : ℝ) : ℂ) • H μ y)

omit [NeZero N] in
lemma fldL_apply {ι : Type*} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 S) → ℝ)
    (H : Form1 N (SequenceAverages.N0 S)) (x : ι → ℝ) (μ : Fin 4) (y : Site (SequenceAverages.N0 S)) :
    fldL S ζ H x μ y = ((∑ i, x i * ζ i y : ℝ) : ℂ) • H μ y := by
  simp only [fldL, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply]
  push_cast
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.coe_smul, smul_smul]

/-- **The function of the parameters is smooth near the diagonal.** -/
theorem Psi_contDiffAt (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, U μ x ∈ G.complexified) {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ μ x, H μ x ∈ G.lieC)
    {F : PairOn (N := N) S X → ℂ} {𝔇 : Set (PairOn (N := N) S X)} (hF : HolomorphicOnPairs S G F 𝔇)
    {ι : Type*} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 S) → ℝ) {x₀ : ι → ℝ}
    (hx₀ : currentPair S hG X (expMul (aC S) (fldL S ζ H x₀) U) ∈ 𝔇) :
    ContDiffAt ℝ 1 (fun x => F (currentPair S hG X (expMul (aC S) (fldL S ζ H x) U))) x₀ := by
  obtain ⟨O, -, hDO, hrep⟩ := hF
  have hmem : ∀ x : ι → ℝ, ∀ μ y, fldL S ζ H x μ y ∈ G.lieC := fun x μ y => by
    rw [fldL_apply]; exact (GaugeGroup.lieCSubmodule hG).smul_mem _ (hH μ y)
  obtain ⟨Fr, hFr, hev⟩ := hrep _ (pathPair_mem S hG X hU (hmem x₀)) (hDO _ hx₀)
  -- the coordinates of the pair, as a function of the parameters
  have hg : ContDiffAt ℝ 1 (fun x => pairCoords S (currentPair S hG X (expMul (aC S) (fldL S ζ H x) U))) x₀ :=
    ((pathPair_coords_analyticAt S hG X U (fldL S ζ H x₀)).contDiffAt.restrict_scalars ℝ).comp x₀
      (fldL S ζ H).contDiff.contDiffAt |>.of_le le_top
  have hFr' : ContDiffAt ℝ 1 Fr (pairCoords S (currentPair S hG X (expMul (aC S) (fldL S ζ H x₀) U))) :=
    (hFr.contDiffAt.restrict_scalars ℝ).of_le le_top
  have hcomp := hFr'.comp x₀ hg
  refine hcomp.congr_of_eventuallyEq ?_
  have ht := hg.continuousAt.tendsto.eventually hev
  filter_upwards [ht] with x hx
  exact hx _ (pathPair_mem S hG X hU (hmem x)) rfl

/-- **The division of the change of `F` along the path over a partition of unity.** -/
theorem path_division (hG : G.LieInput) (X : Set (Tor (ellT S.L S.mT))) {U : Config N (SequenceAverages.N0 S)}
    (hU : ∀ μ x, U μ x ∈ G.complexified) {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ μ x, H μ x ∈ G.lieC)
    {F : PairOn (N := N) S X → ℂ} {𝔇 : Set (PairOn (N := N) S X)} (hF : HolomorphicOnPairs S G F 𝔇)
    (hpath : ∀ t ∈ Icc (0 : ℝ) 1, currentPair S hG X (expMul (aC S) ((t : ℂ) • H) U) ∈ 𝔇)
    {ι : Type*} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 S) → ℝ) (hζ : ∀ y, ∑ i, ζ i y = 1) :
    F (currentPair S hG X (expMul (aC S) H U)) - F (currentPair S hG X U) =
      ∑ i, ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => F (currentPair S hG X
        (expMul (aC S) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y) U))) 0 := by
  classical
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (ι → ℝ) → ℂ,
      Ψ = fun x => F (currentPair S hG X (expMul (aC S) (fldL S ζ H x) U)) := ⟨_, rfl⟩
  -- the field on the diagonal and off it
  have hdiag : ∀ t : ℝ, fldL S ζ H (t • (1 : ι → ℝ)) = (t : ℂ) • H := fun t => by
    funext μ y
    rw [fldL_apply]
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← Finset.mul_sum, hζ, mul_one]
  have hoff : ∀ (t r : ℝ) (i : ι), fldL S ζ H (t • (1 : ι → ℝ) + r • Pi.single i 1) =
      fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y := fun t r i => by
    funext μ y
    rw [fldL_apply]
    congr 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, add_mul, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hζ, mul_one]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; ring) (by simp)]
    simp
  have hsmooth : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 Ψ (t • (1 : ι → ℝ)) := fun t ht => by
    rw [hΨ]
    exact Psi_contDiffAt S hG X hU hH hF ζ (by rw [hdiag]; exact hpath t ht)
  have hcs : Continuous (fun s : ℝ => s • (1 : ι → ℝ)) := continuous_id.smul continuous_const
  have hdiv := CubeDivision.cube_division_c Finset.univ Ψ (fun t => fderiv ℝ Ψ (t • (1 : ι → ℝ))) 1
    (fun i => Pi.single i 1) (Finset.univ_sum_single (fun _ => (1 : ℝ)))
    (fun t ht => ((hsmooth t ht).differentiableAt one_ne_zero).hasFDerivAt)
    (fun t ht => (ContinuousAt.comp (f := fun s : ℝ => s • (1 : ι → ℝ)) (x := t)
      ((hsmooth t ht).continuousAt_fderiv one_ne_zero) hcs.continuousAt).continuousWithinAt)
  have h1 : Ψ 1 = F (currentPair S hG X (expMul (aC S) H U)) := by
    have e := hdiag 1
    rw [one_smul, Complex.ofReal_one, one_smul] at e
    rw [hΨ]; beta_reduce; rw [e]
  have h0 : Ψ 0 = F (currentPair S hG X U) := by
    rw [hΨ]; beta_reduce; rw [map_zero, expMul_zero']
  rw [h1, h0] at hdiv
  rw [hdiv]
  refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun t _ => ?_
  rw [hΨ]
  simp only [hoff]

omit [NeZero N] in
/-- **The division of the change of a function of the configurations along the path** over a partition of unity, for
a function whose composition with the path is of class `C¹` near the diagonal (as `path_division`). -/
theorem config_path_division (S : SeqDom) (F : Config N (SequenceAverages.N0 S) → ℂ) (U : Config N (SequenceAverages.N0 S))
    (H : Form1 N (SequenceAverages.N0 S)) {ι : Type*} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 S) → ℝ)
    (hζ : ∀ y, ∑ i, ζ i y = 1)
    (hsmooth : ∀ t ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 1 (fun x => F (expMul (aC S) (fldL S ζ H x) U)) (t • (1 : ι → ℝ))) :
    F (expMul (aC S) H U) - F U =
      ∑ i, ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ =>
        F (expMul (aC S) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y) U)) 0 := by
  classical
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (ι → ℝ) → ℂ, Ψ = fun x => F (expMul (aC S) (fldL S ζ H x) U) := ⟨_, rfl⟩
  have hdiag : ∀ t : ℝ, fldL S ζ H (t • (1 : ι → ℝ)) = (t : ℂ) • H := fun t => by
    funext μ y
    rw [fldL_apply]
    simp only [Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← Finset.mul_sum, hζ, mul_one]
  have hoff : ∀ (t r : ℝ) (i : ι), fldL S ζ H (t • (1 : ι → ℝ) + r • Pi.single i 1) =
      fun μ y => ((t + r * ζ i y : ℝ) : ℂ) • H μ y := fun t r i => by
    funext μ y
    rw [fldL_apply]
    congr 2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, add_mul, Finset.sum_add_distrib]
    rw [← Finset.mul_sum, hζ, mul_one]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj]; ring) (by simp)]
    simp
  have hsmooth' : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 Ψ (t • (1 : ι → ℝ)) := fun t ht => by
    rw [hΨ]; exact hsmooth t ht
  have hcs : Continuous (fun s : ℝ => s • (1 : ι → ℝ)) := continuous_id.smul continuous_const
  have hdiv := CubeDivision.cube_division_c Finset.univ Ψ (fun t => fderiv ℝ Ψ (t • (1 : ι → ℝ))) 1
    (fun i => Pi.single i 1) (Finset.univ_sum_single (fun _ => (1 : ℝ)))
    (fun t ht => ((hsmooth' t ht).differentiableAt one_ne_zero).hasFDerivAt)
    (fun t ht => (ContinuousAt.comp (f := fun s : ℝ => s • (1 : ι → ℝ)) (x := t)
      ((hsmooth' t ht).continuousAt_fderiv one_ne_zero) hcs.continuousAt).continuousWithinAt)
  have h1 : Ψ 1 = F (expMul (aC S) H U) := by
    have e := hdiag 1
    rw [one_smul, Complex.ofReal_one, one_smul] at e
    rw [hΨ]; beta_reduce; rw [e]
  have h0 : Ψ 0 = F U := by
    rw [hΨ]; beta_reduce; rw [map_zero, expMul_zero']
  rw [h1, h0] at hdiv
  rw [hdiv]
  refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun t _ => ?_
  rw [hΨ]
  simp only [hoff]

end RetainedSmallField
end CoreLean

end
