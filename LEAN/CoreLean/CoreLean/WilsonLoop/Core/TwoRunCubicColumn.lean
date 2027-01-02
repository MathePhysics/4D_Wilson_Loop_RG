module

public import CoreLean.WilsonLoop.Core.TwoRunLineariseDerivative
import CoreLean.PairQuadraticProbe
import CoreLean.WilsonLoop.Core.BlockBoxes
import CoreLean.WilsonLoop.Core.ParameterLineariseLocal
import CoreLean.WilsonLoop.Core.QuadraticTransposeBound
import CoreLean.WilsonLoop.Core.RegularAverageField
import CoreLean.WilsonLoop.Core.SourceMapBounds
import CoreLean.WilsonLoop.Core.TwoRunFirstAverageRegion
import CoreLean.WilsonLoop.Core.TwoRunFirstRemainderLocal
import CoreLean.WilsonLoop.Core.TwoRunMassBounds
import CoreLean.WilsonLoop.Core.TwoRunNeighbouringFields
import CoreLean.WilsonLoop.Core.TwoRunOperatorDefects
import CoreLean.WilsonLoop.Core.TwoRunQuadraticSingle
import CoreLean.WilsonLoop.Core.TwoRunResponseSamples

/-!
# Columns of the quadratic part of the constraint in two runs

## Main statements

* `fderiv_retainedTripleSetQuadratic_lieProjection` differentiates the projected quadratic
  average on every sequence.
* `TwoRunStep.IsParameter.fieldMap_retainedLieProjection` commutes the projection with the
  first average on the bonds of `Y(σ)`.
* `TwoRunStep.exists_sum_norm_fderiv_quadratic_sub_le` compares the derivatives in the sums
  of norms at corresponding fields.

## Implementation notes

The row identity for the quadratic part leaves the second derivative of the first remainder
and a bilinear term in the shift error. We cut off both arguments of this term to the bonds
read by the rows of run A.

## References

Supplement `prop:two-run-gradients`, `eq:two-run-gradient-triple`, `lem:moved-average`,
`lem:two-run-linearising`. Core `prop:relative-average`, `eq:remainder-transposes`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages WalkLocal WalkFamilies
  PairConcrete ConcretePairing SequenceOperators RelativeAverage BlockHolonomies RegularAverages
  LatticePaths Finset

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

omit [NeZero N] in
/-- The two mixed terms of the derivative of `𝖢^{(2)}(PX,PX)` in Supplement
`prop:two-run-gradients`, without a symmetry or chart assumption. -/
theorem fderiv_retainedTripleSetQuadratic_lieProjection {S : SeqDom}
    (Z : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S))
    (A W : Form1 N (SequenceAverages.N0 S)) :
    fderiv ℂ (fun X ↦ retainedTripleSetQuadratic (S := S) Z U
        (retainedLieProjection (S := S) hG X).val (retainedLieProjection (S := S) hG X).val) A W =
      retainedTripleSetQuadratic (S := S) Z U (retainedLieProjection (S := S) hG A).val
          (retainedLieProjection (S := S) hG W).val +
        retainedTripleSetQuadratic (S := S) Z U (retainedLieProjection (S := S) hG W).val
          (retainedLieProjection (S := S) hG A).val := by
  let P := (lieForms hG).subtypeL.comp (retainedLieProjection (S := S) hG)
  exact DFunLike.congr_fun ((retainedTripleSetQuadraticL (S := S) Z U).hasFDerivAt_of_bilinear
    (P.hasFDerivAt (x := A)) P.hasFDerivAt).fderiv W

namespace TwoRunStep

variable {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
  {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}

local notation "Q" => (T.shift.fieldMap T.quadB.U)
local notation "PA" => (retainedLieProjection (S := T.A) hG)
local notation "PB" => (retainedLieProjection (S := T.shift.fine) hG)
local notation "cut" => (Form1.cutOffL (averageBonds (S := T.A) (T.zA Yc σ)))

/-- On bonds of `Y(σ)` the first average commutes with the Lie projection for small curvature
(Supplement `prop:two-run-gradients`, Core `prop:relative-average`). -/
theorem IsParameter.fieldMap_retainedLieProjection (hs : T.IsParameter Yc σ s)
    (hα : 4096 * Real.sqrt N * T.α ≤ 1) (X : Form1 N (SequenceAverages.N0 T.shift.fine))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 T.A)) (hx : x ∈ bondsOf (T.sitesA Yc σ) μ) :
    Q (PB X).val μ x = (PA (Q X)).val μ x := by
  obtain ⟨y, rfl⟩ := Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0) x
  have hP := T.curvature.mono (hs.boxR_subset_of_mem_bondsOf hx) le_rfl
  rw [T.shift.curvature_eq] at hP
  obtain ⟨hω₀, hω⟩ := T.plaqThreshold_bounds hα
  have hloop : Real.sqrt N * (4 * (2 * (hS T.A : ℝ) + 1) ^ 2 *
      (T.α / ((T.A.L : ℝ) ^ (T.n + 1)) ^ 2)) ≤ 1 / 32 := by linarith only [hω]
  -- Both summands of the trace decomposition are stable under the average.
  have hQ (V : Submodule ℂ (Matrix (Fin N) (Fin N) ℂ)) (hV : G.carrier ≤ V.adStabilizer)
      (B : Form1 N (SequenceAverages.N0 T.shift.fine)) (hB : ∀ ρ z, B ρ z ∈ V) :
      Q B μ (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)) ∈ V := by
    refine Set.mem_of_eq_of_mem (T.shift.firstQ_apply_cast T.quadB.U B μ y) ?_
    change Qlin T.quadB.U (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) μ (hS T.A) B ∈ V
    exact Qlin_mem_of_adStabilizer (fun ρ z ↦ hV (T.gauge ρ z)) hB
      (goodAt_of_plaqBoundHS T.gauge.gauge (hP.mono (regB_subset_boxR _ μ) le_rfl) hω)
      (goodAt_of_plaqBoundHS T.gauge.gauge (hP.mono (regB_cPlus_subset_boxR _ μ) le_rfl) hω)
      ((loopsIn_of_plaqBoundHS T.gauge.gauge hω₀ (hP.mono (Set.union_subset
        (regB_subset_boxR _ μ) (regB_cPlus_subset_boxR _ μ)) le_rfl)).mono
          fun _ h ↦ h.trans hloop)
  rw [retainedLieProjection_apply]
  refine (proj_eq hG (hQ _ (GaugeGroup.carrier_le_adStabilizer_lieC hG) _ (PB X).property)
    ((orth_iff G).2 ?_)).symm
  intro Z hZ
  rw [← Pi.sub_apply, ← Pi.sub_apply, ← map_sub, ntr_mul_comm, ntr_eq_zero_iff]
  refine GaugeGroup.mem_traceComplement.1 (hQ _
    (GaugeGroup.carrier_le_adStabilizer_traceComplement hG) _ ?_) Z hZ
  intro ρ z
  refine GaugeGroup.mem_traceComplement.2 fun Y hY ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, retainedLieProjection_apply, ← ntr_eq_zero_iff, ntr_mul_comm,
    Matrix.mul_sub, ntr_sub, ntr_mul_proj hG hY, sub_self]

variable (hG ν) in
/-- The first average in sums of norms, restricted to bonds read by run A
(Supplement `prop:two-run-gradients`, Core `prop:relative-average`). -/
private theorem exists_mass_cutOff_fieldMap_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      ∀ W : Form1 N (SequenceAverages.N0 T.shift.fine),
        a0 T.A ^ 4 * Form1.mass (Form1.cutOffL (averageBonds (T.zA Yc σ))
          (T.shift.fieldMap T.quadB.U W)) ≤ C * (a0 T.shift.fine ^ 4 * Form1.mass W) := by
  obtain ⟨c, C, hc, hC, H⟩ := exists_norm_Qstep_apply_le N ((ν.L - 1) / 2)
  refine ⟨c, hc, 8 * C * (ν.L : ℝ) ^ 4, by positivity, fun T hT Yc σ s hs W ↦ ?_⟩
  rw [← show hS T.A = (ν.L - 1) / 2 by rw [hS, T.L_eq]] at H
  have hn : 4 * hS T.A + 4 ≤ nn (hS T.A) T.A.mT (T.A.k + 1) 0 :=
    RetainedSmallField.level_size_all T.shift.fine (by
      have := T.shift.fine.mM_le; have := T.termsB.three_le; omega) 0
  have hω : (a0 T.shift.fine / T.spacing) ^ 2 ≤ 1 :=
    pow_le_one₀ (div_pos (a0_pos _) T.spacing_pos).le
      ((div_le_one T.spacing_pos).2 T.a0_fine_le_spacing)
  have hmass : Form1.mass (Form1.cutOffL (averageBonds (T.zA Yc σ))
      (T.shift.fieldMap T.quadB.U W)) ≤ 8 * C * Form1.mass W := by
    rw [Form1.mass]
    calc _ ≤ ∑ _μ : Fin 4, C * (2 * Form1.mass W) := by
          refine sum_le_sum fun μ _ ↦ ?_
          rw [← Function.Bijective.sum_comp
            ⟨Site.cast_injective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0),
              Site.cast_surjective (nn_succ_succ (hS T.A) T.A.mT T.A.k 0)⟩]
          refine le_trans ?_ (mul_le_mul_of_nonneg_left
            (sum_mass_cutOff_boxBond_le (h := hS T.A) (m := T.A.mT) (k := T.A.k) μ W) hC)
          rw [mul_sum]
          refine sum_le_sum fun y _ ↦ ?_
          rw [Form1.cutOffL_apply]
          by_cases hy : averageBonds (S := T.A) (T.zA Yc σ) μ
              (y.cast (nn_succ_succ (hS T.A) T.A.mT T.A.k 0))
          · rw [Form1.cutOff_apply_of_mem hy]
            refine (congrArg norm (T.shift.firstQ_apply_cast T.quadB.U W μ y)).trans_le ?_
            have hP := T.curvature.mono (hs.boxR_subset_of_mem_bondsOf
              (mem_bondsOf_of_averageBonds hy)) ((mul_le_of_le_one_right T.α_nonneg hω).trans hT)
            refine H (m := T.A.mT) (k := T.A.k + 1) (j := 0) hn T.gauge.gauge
              hc.le le_rfl (Form1.mass_nonneg _) hP fun ρ z hz ↦ ?_
            let Z := Form1.cutOff (BoxBond (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (hS T.A) μ) W
            exact (congrArg norm (Form1.cutOff_apply_of_mem (A := W) hz).symm).trans_le
              ((norm_le_pi_norm (Z ρ) z).trans
                ((norm_le_pi_norm Z ρ).trans (Form1.norm_le_mass Z)))
          · rw [Form1.cutOff_apply_of_notMem hy, norm_zero]
            exact mul_nonneg hC (Form1.mass_nonneg _)
      _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  refine (mul_le_mul_of_nonneg_left hmass (pow_nonneg (a0_pos T.A).le 4)).trans_eq ?_
  rw [T.shift.a0_eq_mul_a0_fine, T.L_eq]
  ring

variable (hG) in
/-- The projected shift error on the bonds read by the averages in Supplement
`prop:two-run-gradients`, using operator closeness and the local bound of `r₁`. -/
private theorem exists_landauValueNorm_cutOff_shiftError_le (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) {D : ℝ} (hD : 0 ≤ D) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lieC) →
        T.normB A' ≤ c →
        landauValueNorm (S := T.A) (fun _ ↦ 1) (-1)
          (Form1.cutOffL (averageBonds (T.zA Yc σ))
            (retainedLieProjection (S := T.A) hG (T.shiftError Yc σ s A')).val) ≤
          C * T.ε * T.normB A' ^ 2 := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_normA_shiftError_sub_firstRemainder_le hG hGc hν hD
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_firstRemainder_le_of_dist hG ν hGc
  obtain ⟨c₃, hc₃, _, _, H₃⟩ := exists_layerNorm_lineariseB_le_and_normB_unshift_le hG hν
  refine ⟨min c₁ (min (c₂ / 2) c₃), by positivity, Real.sqrt N * (C₁ + 4 * C₂),
    by positivity, fun T hT Yc σ s hs hop A' hA' hle ↦ ?_⟩
  obtain ⟨hα₁, hα₂, -⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨hr₁, hr₂, hr₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  have hE := (H₁ T hα₁ Yc σ s hs hop A' hA' hr₁).1
  have hu := (H₃ T Yc σ s hs A' hA' hr₃).2
  have hε := T.ε_pos
  have ht := T.spacing_pos
  have hr := T.normB_nonneg A'
  refine landauValueNorm_le _ _ _ fun μ x ↦ ?_
  rw [landauSiteWeight, T.vectorBlockSpacing_A, neg_neg, Real.rpow_one, one_mul,
    Form1.cutOffL_apply]
  by_cases hx : averageBonds (S := T.A) (T.zA Yc σ) μ x
  swap
  · rw [Form1.cutOff_apply_of_notMem hx, norm_zero, mul_zero]
    positivity
  rw [Form1.cutOff_apply_of_mem hx, retainedLieProjection_apply]
  obtain ⟨b, hb⟩ := hx
  have hd := T.dist_le_of_mem_layerAverageSupport b.val (e := (x, μ)) hb
  have hR : T.spacing * ‖T.firstRemainderB Yc σ s A' μ x‖ ≤
      C₂ * T.ε * (2 * T.normB A') ^ 2 := by
    refine (H₂ T (by linarith) Yc σ s hs _ (hu.trans (by linarith)) x
      ⟨_, T.zA_subset_zB hs b.property, hd.trans (by linarith)⟩ μ 0).1.trans ?_
    have := T.a0_div_spacing_le_ε
    have := T.normB_nonneg (T.famB.unshift Yc σ s T.quadB A')
    gcongr
  have hdiff := (T.sample_le_normA _ μ 0 x x).trans hE
  have hdiff := (le_add_of_nonneg_right (by positivity)).trans hdiff
  rw [Pi.sub_apply, Pi.sub_apply] at hdiff
  refine (mul_le_mul_of_nonneg_left (opNorm_proj_le hG _) ht.le).trans ?_
  rw [mul_left_comm]
  have h := mul_le_mul_of_nonneg_left
    (norm_le_norm_sub_add (T.shiftError Yc σ s A' μ x) (T.firstRemainderB Yc σ s A' μ x))
      ht.le
  rw [mul_add] at h
  exact (mul_le_mul_of_nonneg_left (h.trans (add_le_add hdiff hR))
    (Real.sqrt_nonneg _)).trans_eq (by ring)

/-- The two error terms after differentiation of the quadratic averages in Supplement
`prop:two-run-gradients`, using the polarised identity of `lem:moved-average`(ii). -/
private theorem rowsA_fderiv_quadratic_sub_eq (hs : T.IsParameter Yc σ s)
    (hν : ν.IsLinearising hG) (hα : 4096 * Real.sqrt N * T.α ≤ 1)
    {A' W : Form1 N (SequenceAverages.N0 T.shift.fine)} (hA' : ∀ μ x, A' μ x ∈ G.lieC)
    (hW : ∀ μ x, W μ x ∈ G.lieC)
    (hrow : T.rowsA Yc σ (retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ)
      T.quadB.U A' W) = retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U
        (Q A') (Q W) + T.rowAverageA Yc σ
          ((2 : ℂ)⁻¹ • fderiv ℂ (fderiv ℂ (T.nearRemainder Yc σ)) 0 A' W)) :
    T.rowsA Yc σ (fderiv ℂ (fun X ↦ retainedTripleSetQuadratic (S := T.shift.fine)
        (T.zB Yc σ) T.quadB.U (PB X).val (PB X).val) A' W) -
      fderiv ℂ (fun X ↦ retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U
        (PA X).val (PA X).val) (T.shiftedArgument Yc σ s A') (Q W) =
      T.rowAverageA Yc σ (fderiv ℂ (fderiv ℂ (T.nearRemainder Yc σ)) 0 A' W) -
        retainedTripleSetQuadraticDerivative (S := T.A) (T.zA Yc σ) T.quadA.U
          (cut (PA (T.shiftError Yc σ s A')).val) (cut (Q W)) := by
  obtain ⟨B⟩ := hν.exists_rowBounds
  have hA := (B.linearising.rowBounds B.rows T.numA T.termsA.three_le hs.isDefinedAtA).1
  have hB := (B.linearising.rowBounds B.rows T.numB T.termsB.three_le hs.isDefinedAtB).1
  have hn := RetainedSmallField.level_size_all T.A (by
    have := T.A.mM_le; have := T.termsA.three_le; omega)
  have hp {X : Form1 N (SequenceAverages.N0 T.shift.fine)} (hX : ∀ μ x, X μ x ∈ G.lieC)
      (b : retainedTripleSetRows (S := T.A) (T.zA Yc σ)) (e)
      (he : e ∈ layerAverageSupport T.A b.val) : (PA (Q X)).val e.2 e.1 = Q X e.2 e.1 := by
    rw [← hs.fieldMap_retainedLieProjection hα X _ _
      (mem_bondsOf_of_averageBonds (averageBonds_of_mem b he)),
      retainedLieProjection_self (S := T.shift.fine) hG ⟨X, hX⟩]
  let F := retainedTripleSetQuadraticL (S := T.A) (T.zA Yc σ) T.quadA.U
  let E := (PA (T.shiftError Yc σ s A')).val
  have hshift : retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U
      (PA (T.shiftedArgument Yc σ s A')).val (PA (Q W)).val =
      F (Q A') (Q W) + F (cut E) (cut (Q W)) := by
    rw [shiftedArgument, map_add, Submodule.coe_add]
    change F ((PA (Q A')).val + E) (PA (Q W)).val = _
    rw [map_add, _root_.add_apply]
    refine congrArg₂ (· + ·) ?_ ?_
    · funext b
      exact C2_congr_support T.A T.quadA.U b.val hn (hA b).analytic_zero.contDiffAt
        _ _ _ _ (hp hA' b) (hp hW b)
    · funext b
      exact C2_congr_support T.A T.quadA.U b.val hn (hA b).analytic_zero.contDiffAt
        _ _ _ _ (fun _ he ↦ (Form1.cutOff_apply_of_mem (averageBonds_of_mem b he)).symm)
          fun e he ↦ (hp hW b e he).trans
            (Form1.cutOff_apply_of_mem (averageBonds_of_mem b he)).symm
  rw [fderiv_retainedTripleSetQuadratic_lieProjection,
    fderiv_retainedTripleSetQuadratic_lieProjection,
    retainedLieProjection_self (S := T.shift.fine) hG ⟨A', hA'⟩,
    retainedLieProjection_self (S := T.shift.fine) hG ⟨W, hW⟩,
    retainedTripleSetQuadratic_symm _ _ hB W A',
    retainedTripleSetQuadratic_symm _ _ hA (PA (Q W)).val _, hshift]
  rw [← two_smul ℂ, rowsA_eq_funLeft hs, map_smul, ← rowsA_eq_funLeft hs, hrow,
    smul_add, ← map_smul, smul_inv_smul₀ two_ne_zero, ← two_smul ℂ, smul_add]
  exact add_sub_add_left_eq_sub _ _ _

variable (hG) in
/-- For small curvature and a small field, the quadratic part subtracted in `𝖣₃` has derivative
difference bounded in sums of norms by `C ε_n ‖A'‖^B_{1,β₀}` times the mass of the direction
(Supplement `prop:two-run-gradients`, `eq:two-run-gradient-triple`).
The numbers satisfy `ν.IsLinearising hG`, as supplied by
`TwoRunStep.exists_twoRunNumbers_isLinearising`. Operator closeness at `D * T.ε` is a
hypothesis. `TwoRunStep.exists_hasCloseOperators` supplies a suitable `D ≥ 0`, and the
constants `c` and `C` depend on `D`. -/
theorem exists_sum_norm_fderiv_quadratic_sub_le (hGc : IsClosed G.mats)
    (hν : ν.IsLinearising hG) {D : ℝ} (hD : 0 ≤ D) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s →
      T.HasCloseOperators Yc σ s (D * T.ε) →
      ∀ A' : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, A' μ x ∈ G.lieC) →
        T.normB A' ≤ c →
      ∀ W : Form1 N (SequenceAverages.N0 T.shift.fine), (∀ μ x, W μ x ∈ G.lieC) →
        T.spacing ^ 4 * ∑ b, ‖(T.rowsA Yc σ (fderiv ℂ (fun X ↦
              retainedTripleSetQuadratic (S := T.shift.fine) (T.zB Yc σ) T.quadB.U
                (retainedLieProjection (S := T.shift.fine) hG X).val
                (retainedLieProjection (S := T.shift.fine) hG X).val) A' W) -
          fderiv ℂ (fun X ↦ retainedTripleSetQuadratic (S := T.A) (T.zA Yc σ) T.quadA.U
                (retainedLieProjection (S := T.A) hG X).val
                (retainedLieProjection (S := T.A) hG X).val)
            (T.shiftedArgument Yc σ s A') (T.shift.fieldMap T.quadB.U W)) b‖ ≤
          C * T.ε * T.normB A' * (a0 T.shift.fine ^ 4 * Form1.mass W) := by
  obtain ⟨c₁, hc₁, H₁⟩ := exists_rowsA_quadratic_eq hG hGc hν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_mass_fderiv_fderiv_nearRemainder_le hG ν hGc
  obtain ⟨c₃, hc₃, H₃⟩ := exists_sum_norm_Qseq_quadA_le hG ν hGc
  obtain ⟨c₄, hc₄, C₄, hC₄, H₄⟩ := exists_mass_cutOff_fieldMap_le hG ν
  obtain ⟨c₅, hc₅, C₅, hC₅, H₅⟩ := exists_landauValueNorm_cutOff_shiftError_le hG hGc hν hD
  obtain ⟨K, hK, HK⟩ := ParameterFamilies.exists_constraintTranspose_quadratic_le hν
  have hN := Real.sqrt_pos.2 (Nat.cast_pos (α := ℝ).2 (NeZero.pos N))
  refine ⟨min (min c₁ (min c₂ c₃)) (min c₄ (min c₅ (min 1 (1 / (4096 * Real.sqrt N))))),
    by positivity, 48 * C₂ * (ν.L : ℝ) ^ 4 + N * K * C₅ * C₄, by positivity,
    fun T hT Yc σ s hs hop A' hA' hle W hW ↦ ?_⟩
  obtain ⟨⟨h₁, h₂, h₃⟩, h₄, h₅, -, hα⟩ : (_ ∧ _ ∧ _) ∧ _ ∧ _ ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hT
  obtain ⟨-, -, hr₅, hr₁, -⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hle
  rw [le_div_iff₀' (by positivity)] at hα
  have hε := T.ε_pos
  have hr := T.normB_nonneg A'
  have hm := Form1.mass_nonneg W
  have ha := a0_pos T.A
  have hb := a0_pos T.shift.fine
  rw [rowsA_fderiv_quadratic_sub_eq hs hν hα hA' hW (H₁ T h₁ Yc σ s hs A' W)]
  set R := fderiv ℂ (fderiv ℂ (T.nearRemainder Yc σ)) 0 A' W
  set E := Form1.cutOffL (averageBonds (T.zA Yc σ))
    (retainedLieProjection (S := T.A) hG (T.shiftError Yc σ s A')).val
  set V := Form1.cutOffL (averageBonds (T.zA Yc σ)) (T.shift.fieldMap T.quadB.U W)
  -- The averaged second derivative of the first remainder.
  have hR : Form1.mass R ≤ C₂ * T.ε * T.normB A' * Form1.mass W := by
    refine (H₂ T h₂ Yc σ s hs A' W).trans ?_
    have := T.a0_div_spacing_le_ε
    have := T.landauValueNorm_le_normB A'
    have := retainedLinearisingValue_nonneg (S := T.shift.fine) (fun _ ↦ 1) (fun _ ↦ zero_le_one) A'
    gcongr
  have hsumR : T.spacing ^ 4 * ∑ b, ‖T.rowAverageA Yc σ R b‖ ≤
      48 * (a0 T.A ^ 4 * (C₂ * T.ε * T.normB A' * Form1.mass W)) :=
    (H₃ T h₃ Yc σ s hs R).trans (by gcongr)
  -- The shift error, by duality with the quadratic transpose.
  have hE : landauValueNorm (S := T.A) (fun _ ↦ 1) (-1) E ≤ C₅ * T.ε * T.normB A' :=
    (H₅ T h₅ Yc σ s hs hop A' hA' hr₅).trans (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_of_le_one_left hr hr₁) (by positivity))
  have hV := H₄ T h₄ Yc σ s hs W
  have hsumE := sum_norm_le_of_constraintTranspose_le T.isFullA (mul_nonneg hK
    (retainedLinearisingValue_nonneg _ (fun _ ↦ zero_le_one) E))
    (HK T.numA T.termsA.three_le hs.isDefinedAtA E) V
  have hbound := hsumE.trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hE hK) (Nat.cast_nonneg N)) hV
      (mul_nonneg (pow_nonneg ha.le 4) (Form1.mass_nonneg V)) (by positivity))
  refine le_trans ?_ ((add_le_add hsumR hbound).trans_eq ?_)
  · rw [spacing, ← mul_add, ← sum_add_distrib]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun b _ ↦ norm_sub_le _ _)
      (pow_nonneg T.spacing_pos.le 4)
  · rw [T.shift.a0_eq_mul_a0_fine, T.L_eq]
    ring

end TwoRunStep

end CoreLean.WilsonLoop
