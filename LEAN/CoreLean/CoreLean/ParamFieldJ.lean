module

public import CoreLean.RetainedTripleSetTransposeRows
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-!
# The transpose of a lift on the rows of a set

For a lift `H` of the rows of `Z` with the weighted bound `‖Hν‖_w ≤ B‖ν‖_w` for the weights of a rate `θ`, and its
transpose `Hᵀ` with respect to the pairings of `def:landau-operators`(ii), the current `f = D^*K + Dψ + p` of a source
gives `a_c³‖(Hᵀf)(c)‖ ≤ N B C_sum(32M_K + 8L²e^{6θ}M_ψ + 4M_p)` (`tripleSet_lift_transpose_bound`, the computation of
`eq:minimiser-transpose`, for the rows of a triple). The backward differences of `Hν` enter through
`retained_landau_Ds1_weighted_of_backward_transport`: the transports are needed only along the bonds at which a
difference of `Hν` does not vanish.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceIndex SequenceAverages SequenceOperators PairConcrete Transports Filter Topology
  ConcretePairing SmallFieldBlocks SFBounds BlockFormDirichlet

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Scalars" => Form0 N (SequenceAverages.N0 S)
local notation "Tensors" => Form2 N (SequenceAverages.N0 S)
local notation "Cfg" => Config N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "Rows[" Z "]" => (retainedTripleSetRows Z → Mat)
local notation "spc[" x "]" => vectorBlockSpacing S x
set_option quotPrecheck false in
local notation "P[" x "]" => (⟨bc S.toDomSeq x, bc_mem_detB S x⟩ : Bp S)
local notation "RM" => ((S.R * S.L ^ S.mM : ℕ) : ℝ)

/-- **The transpose of a lift on the rows of a set** applied to the current of a source (`eq:minimiser-transpose`). -/
theorem tripleSet_lift_transpose_bound (Z : Set Torus) (V : Cfg)
    (H : Rows[Z] →ₗ[ℂ] Forms) (Ht : Forms →ₗ[ℂ] Rows[Z])
    (hHt : ∀ W ν, wpair (fun c : retainedTripleSetRows Z => c.val.ac ^ 4) ν (Ht W) = pair1 (aC S) (H ν) W)
    (hRM : 8 * (S.L : ℝ) ^ 2 ≤ RM) {B θ Csum : ℝ} (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hCsum : 0 ≤ Csum)
    (hSum : ∀ c : Bp S, (∑ y : Bp S, Real.exp (-(θ * dB S y c))) ≤ Csum)
    (hH : ∀ w : Bp S → ℝ, landauWeightOfRate θ w → ∀ ν : Rows[Z],
      landauFieldNorm V w (H ν) ≤ B * retainedTripleSetLayerNorm Z w ν)
    (hTr : ∀ (ν : Rows[Z]) (i : Fin 4) (x : Fine),
      ‖Ad (V i (x - unit _ i))⁻¹ (Dfw (aC S) V i (H ν i) (x - unit _ i))‖ ≤
        2 * ‖Dfw (aC S) V i (H ν i) (x - unit _ i)‖)
    (K : Tensors) (ψ : Scalars) (p : Forms) (hKanti : ∀ i j x, K i j x = -K j i x)
    {MK Mψ Mp : ℝ} (hMK : 0 ≤ MK) (hMψ : 0 ≤ Mψ) (hMp : 0 ≤ Mp)
    (hK : ∀ i j x, spc[x] ^ 2 * ‖K i j x‖ ≤ MK) (hψ : ∀ x, spc[x] ^ 2 * ‖ψ x‖ ≤ Mψ)
    (hp : ∀ i x, spc[x] ^ 3 * ‖p i x‖ ≤ Mp) (c : retainedTripleSetRows Z) :
    c.val.ac ^ 3 * ‖Ht (landauDivergenceCurrent V K ψ p) c‖ ≤
      (N : ℝ) * (B * Csum * (32 * MK + 8 * (S.L : ℝ) ^ 2 * Real.exp (6 * θ) * Mψ + 4 * Mp)) := by
  let f := landauDivergenceCurrent V K ψ p
  let y₀ := layerInitialCenter c.val
  let Cdiv := 8 * (S.L : ℝ) ^ 2 * Real.exp (6 * θ)
  have hCdiv : 0 ≤ Cdiv := by positivity
  have hC : 0 ≤ B * Csum * (32 * MK + Cdiv * Mψ + 4 * Mp) := by positivity
  refine retainedDivergence_layer_test_of_spacing (fun q : retainedTripleSetRows Z => q.val.ac) c c.val.ac_pos
    (Ht f) hC fun Zm => ?_
  let ν : Rows[Z] := Pi.single c Zm
  let u := H ν
  let w (y : Bp S) := Real.exp (θ * dB S y y₀)
  let M := B * (c.val.ac * ‖Zm‖)
  have hM : 0 ≤ M := mul_nonneg hB (mul_nonneg c.val.ac_pos.le (norm_nonneg _))
  have hw := retainedLinearisingLocalWeight θ hθ y₀
  have hU : landauFieldNorm V w u ≤ M :=
    (hH w hw ν).trans (mul_le_mul_of_nonneg_left (retainedTripleSet_single_layer_norm Z c θ Zm) hB)
  have hu (i : Fin 4) (x : Fine) : w (P[x]) * spc[x] * ‖u i x‖ ≤ M := by
    have h := (landauValue_sample_le w (-1) u i x).trans ((le_max_left _ _).trans hU)
    simpa only [landauSiteWeight, neg_neg, Real.rpow_one] using h
  have hD (i j : Fin 4) (x : Fine) : w (P[x]) * spc[x] ^ 2 * ‖Dfw (aC S) V i (u j) x‖ ≤ M := by
    have h := (landauValue_sample_le w (-2)
      (fun q : Fin 4 × Fin 4 => Dfw (aC S) V q.1 (u q.2)) (i, j) x).trans ((le_max_right _ _).trans hU)
    simpa only [landauSiteWeight, neg_neg, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] using h
  have hDs (x : Fine) : w (P[x]) * spc[x] ^ 2 * ‖Ds1L (aC S) V u x‖ ≤ Cdiv * M :=
    (retained_landau_Ds1_weighted_of_backward_transport V hθ hRM w hw u (hTr ν) x).trans
      (mul_le_mul_of_nonneg_left hU hCdiv)
  have hv1 : ∀ y : Bp S, (0 : ℝ) < (fun _ => (1 : ℝ)) y := fun _ => zero_lt_one
  have h := retainedDivergence_adjoint_trace_bound V w (fun _ => 1) hw.1 hv1 u p K ψ hM hCdiv hKanti hu hD hDs
    (fun i j x => by simpa only [one_mul] using hK i j x) (fun x => by simpa only [one_mul] using hψ x)
    (fun i x => by simpa only [one_mul] using hp i x)
  have hWt : (∑ y : Bp S, (w y * (fun _ => (1 : ℝ)) y)⁻¹) ≤ Csum := by
    refine (Finset.sum_le_sum fun y _ => ?_).trans (hSum y₀)
    simp only [mul_one, w, ← Real.exp_neg]
    exact le_rfl
  have hSrc : 0 ≤ 32 * MK + Cdiv * Mψ + 4 * Mp := by positivity
  change ‖wpair (fun d : retainedTripleSetRows Z => d.val.ac ^ 4) ν (Ht f)‖ ≤
    c.val.ac * (B * Csum * (32 * MK + Cdiv * Mψ + 4 * Mp)) * ‖Zm‖
  rw [hHt]
  refine h.trans ?_
  calc (∑ y : Bp S, (w y * (fun _ => (1 : ℝ)) y)⁻¹) * M * (32 * MK + Cdiv * Mψ + 4 * Mp)
      ≤ Csum * M * (32 * MK + Cdiv * Mψ + 4 * Mp) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hWt hM) hSrc
    _ = c.val.ac * (B * Csum * (32 * MK + Cdiv * Mψ + 4 * Mp)) * ‖Zm‖ := by ring

end CoreLean.WalkLocal
