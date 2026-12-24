module

public import CoreLean.WalkTA9
public import CoreLean.WalkW1Bound
public import CoreLean.WalkW2Cov
public import CoreLean.KindsBlockNorm0

@[expose] public section

/-! # The fields of the walk families of `lem:scalar-walk-expansion` in the form of `IsWalkFamily`

BALABAN_CORE.tex, l. 9815–9826. The bound of the block norm `N_y` of a walk term of `G'` (`walk_fieldNorm_bound`) has
the factors `a₀⁻¹a_{j(y)}`; the walk term in the family carries the factor `a₀²`, and the norm is homogeneous, so the
term is bounded by the number of the walk times `a₀a_{j(y)} = 𝔞_y`, with the sum over the points of the last cube a sum
over the points of `□̃⁴` (`fieldKind_bound_glue`). The covariance of the walk terms (`walkTerm_cov_complex`) and of the
transposed walk terms (`transposed_cov`) is the covariance of the operators of the families under the actions of the
kinds (`walk_cov_glue`, `transposed_cov_glue`). -/

namespace CoreLean.WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SmallFieldDecay SmallFieldBlocks
  CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The bound of a walk term of `G'` in the form of (W1).** -/
lemma fieldKind_bound_glue {ΩD : Set (Tor (ellT S.L S.mT))} {hD : GridDirichlet S hM hR ΩD} (hM₃ : 3 ≤ S.mM)
    (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (w f : Fine → Mat) (y : Bp S) (qn : Cube S hM hR)
    (hqn : (toDomainsDirichlet S hM hR hD).InD qn) (n : ℕ) {F t θ Bw r δ : ℝ} (D : Bp S → ℝ)
    (hD0 : ∀ z, 0 ≤ D z)
    (hW : retainedBlockNorm U β (.field 1) (fun _ => w) y ≤
      (SequenceAverages.a0 S)⁻¹ * F * aB S y * t ^ n *
        ∑ z ∈ ptsB hM hR qn, Real.exp (-(r * D z)) * nrmB S f z)
    (hF0 : 0 ≤ F) (hF : F ≤ Bw) (ht0 : 0 ≤ t) (ht : t ≤ θ) (hδr : δ ≤ r) :
    (fieldKind (N := N) (S := S) β).blk U ((((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2) • w) y ≤
      Bw * θ ^ n * WalkLocal.vectorBlockSpacing S y.1 ^ (1 : ℤ) *
        ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl qn (0 + 4)),
          Real.exp (-(δ * D z)) * (sourceKind (N := N) (S := S)).blk U f z := by
  have ha := SequenceAverages.a0_pos S
  have haB := aB_pos S y
  rw [(fieldKind_isBlockNorm β).smul, zpow_one]
  have hn : ‖(((SequenceAverages.a0 S : ℝ) : ℂ) ^ 2)‖ = SequenceAverages.a0 S ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [hn]
  have hsp : WalkLocal.vectorBlockSpacing S y.1 = SequenceAverages.a0 S * aB S y := rfl
  rw [hsp]
  have hS1 : 0 ≤ ∑ z ∈ ptsB hM hR qn, Real.exp (-(r * D z)) * nrmB S f z :=
    Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have hS : ∑ z ∈ ptsB hM hR qn, Real.exp (-(r * D z)) * nrmB S f z ≤
      ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl qn (0 + 4)),
        Real.exp (-(δ * D z)) * (sourceKind (N := N) (S := S)).blk U f z :=
    le_trans (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right hδr (hD0 z)))) (nrmB_nonneg _ _)) (sum_ptsB_le_enl hM₃ hqn U f fun z => δ * D z)
  have hW' : (fieldKind (N := N) (S := S) β).blk U w y ≤ (SequenceAverages.a0 S)⁻¹ * F * aB S y * t ^ n *
      ∑ z ∈ ptsB hM hR qn, Real.exp (-(r * D z)) * nrmB S f z := hW
  calc SequenceAverages.a0 S ^ 2 * (fieldKind (N := N) (S := S) β).blk U w y
      ≤ SequenceAverages.a0 S ^ 2 * ((SequenceAverages.a0 S)⁻¹ * F * aB S y * t ^ n *
        ∑ z ∈ ptsB hM hR qn, Real.exp (-(r * D z)) * nrmB S f z) := mul_le_mul_of_nonneg_left hW' (by positivity)
    _ = F * t ^ n * (SequenceAverages.a0 S * aB S y) *
        ∑ z ∈ ptsB hM hR qn, Real.exp (-(r * D z)) * nrmB S f z := by field_simp
    _ ≤ Bw * θ ^ n * (SequenceAverages.a0 S * aB S y) *
        ∑ z ∈ Finset.univ.filter (fun z : Bp S => z.1 ∈ enl qn (0 + 4)),
          Real.exp (-(δ * D z)) * (sourceKind (N := N) (S := S)).blk U f z := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hF (pow_le_pow_left₀ ht0 ht n) (pow_nonneg ht0 _)
        (hF0.trans hF)) (by positivity)) hS hS1 ?_
      have : 0 ≤ θ := ht0.trans ht
      exact mul_nonneg (mul_nonneg (hF0.trans hF) (pow_nonneg this n)) (mul_nonneg ha.le haB.le)

variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)

/-- **(W2) covariance of the walk terms of `G'` under the actions of the kinds.** -/
lemma walk_cov_glue {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hM₃ : 3 ≤ S.mM)
    (he : 2 ≤ e)
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hIn : ∀ z ∈ q :: l, (toDomainsDirichlet S hM hR hD).InD z)
    (hcone : ∀ z ∈ q :: l, ConeHyp (hM := hM) (hR := hR) z U ∧ ConeHyp (hM := hM) (hR := hR) z (U.gauge u))
    (c : ℂ) (f : Fine → Mat) :
    LinearMap.toContinuousLinearMap (c • WalksG.walkTerm (DeltaS S.toDomSeq (U.gauge u) (Wf S (U.gauge u)))
        (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r))
          (scalarCubeOp hM hR hme heM hD (U.gauge u) r)) q l) ((sourceKind (N := N) (S := S)).act u f) =
      (fieldKind (N := N) (S := S) β).act u (LinearMap.toContinuousLinearMap (c • WalksG.walkTerm
        (DeltaS S.toDomSeq U (Wf S U)) (hCDir (N := N) S hM hR hD)
        (fun r => cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD r)) (scalarCubeOp hM hR hme heM hD U r)) q l) f) := by
  have h := LinearMap.congr_fun (walkTerm_cov_complex hM hR hme heM hD U u hM₃ he hn2 q l hIn hcone) f
  have hk : (sourceKind (N := N) (S := S)).act u f = SFCov.AdL0 S u f := rfl
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_toContinuousLinearMap', LinearMap.smul_apply,
    LinearMap.smul_apply, hk]
  rw [mul_apply_eq_comp, mul_apply_eq_comp] at h
  rw [h, ← map_smul]
  rfl

/-- **(W2) covariance of the transposed walk terms under the actions of the kinds.** -/
lemma transposed_cov_glue {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)
    (U : Config N (SequenceAverages.N0 S)) (u : Fine → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hM₃ : 3 ≤ S.mM)
    (he : 2 ≤ e)
    (hn2 : ∀ l, 4 * SequenceAverages.hS S + 2 ≤ MultiscaleAverages.nn (SequenceAverages.hS S) S.mT S.k l)
    (q : Cube S hM hR) (l : List (Cube S hM hR)) (hIn : ∀ z ∈ q :: l, (toDomainsDirichlet S hM hR hD).InD z)
    (hcone : ∀ z ∈ q :: l, ConeHyp (hM := hM) (hR := hR) z U ∧ ConeHyp (hM := hM) (hR := hR) z (U.gauge u))
    (β : ℝ) (c : ℂ) (μ : Fin 4) (k : Fine → Mat) :
    ((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap (c • scalarDirichletWalkTLinear hM hR hme heM hD (U.gauge u) q l *
          DbwL S (U.gauge u) μ)).prod (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S))))
        ((sourceKind (N := N) (S := S)).act u k) =
      (divKind (N := N) (S := S) β).act u (((0 : (Fine → Mat) →L[ℂ] Form2 N (SequenceAverages.N0 S)).prod
        ((LinearMap.toContinuousLinearMap (c • scalarDirichletWalkTLinear hM hR hme heM hD U q l * DbwL S U μ)).prod
          (0 : (Fine → Mat) →L[ℂ] Form1 N (SequenceAverages.N0 S)))) k) := by
  have h := transposed_cov hme heM hD U u hM₃ he hn2 q l hIn hcone c μ k
  simp only [ContinuousLinearMap.prod_apply, zero_apply, LinearMap.coe_toContinuousLinearMap']
  rw [h]
  have hz : ∀ x, Ad (u x) (0 : Mat) = 0 := fun x => by simp [Ad]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · funext μ ν x
    exact (hz x).symm
  · rfl
  · funext μ x
    exact (hz x).symm

end CoreLean.WalkFamilies
