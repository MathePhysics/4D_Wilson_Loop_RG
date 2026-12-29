module

public import CoreLean.WilsonLoop.Core.LandauLineMinimiser
public import CoreLean.WilsonLoop.Core.LevelFormInverseMatrixElements

/-!
# The minimiser of the levels extends holomorphically along the lines of the background

Supplement `S-lem:top-taylor`(ii), for the minimiser `H = G Qᵀ (Q G Qᵀ)⁻¹` of
`S-eq:pbg-propagators`: the minimiser of a level at `U(B)` and its current, as a function of the
field `B` of the top lattice, extends holomorphically along every line `t ↦ tB`, `‖B‖_∞ ≤ 1`, to a
disc whose radius does not depend on the level, the torus nor the field, with a uniform bound of its
matrix elements in the units of the level.  Cauchy's estimate then bounds its derivative at `B = 0`,
"the other derivative falls on `H`" in the mixed term of `S-prop:top-level`(c).

The extension is the complex minimiser `H_π` of Core `def:landau-operators`(iii) at the pairs of the
complex lines of the background (`Core/LandauLineMinimiser.lean`), bounded by the test of Schur; no
symmetry of the complex operator is used.  At the real points near `0` its real part is the
minimiser of the level (`ZeroCouplingSetting.landauMinimiser_valL2_eq_levelLandauMinimiser`).

## Main statements

* `ZeroCouplingSetting.exists_hasBoundedHolomorphicMatrixElements_levelLandauMinimiser`: **the
  matrix elements of `H` have bounded holomorphic extensions**, uniformly in the level `j ≤ n + 1`
  and the torus.
* `ZeroCouplingSetting.exists_eventually_norm_fderiv_levelLandauMinimiser_le`: **the derivative of
  `H` in the field at `B = 0` is bounded**, uniformly.

## References

* Supplement `S-lem:top-taylor`(ii), `S-prop:top-level`(c), "First order in `J` and in `U`".
* Core `def:landau-operators`(iii), (iv), `thm:landau-operators`(i), (iii).
-/

@[expose] public section

open Filter LinearMap Metric
open scoped Matrix.Norms.L2Operator RealInnerProductSpace Topology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace Lattices PairConcrete
  RelativeAverage SequenceIndex WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

omit [NeZero N] in
/-- The pairing with a fixed form is analytic along the analytic families of forms. -/
private theorem analyticAt_pair1_left {K : ℕ} [NeZero K] (A₀ : Form1 N K) {A : ℂ → Form1 N K}
    {z : ℂ} (hA : AnalyticAt ℂ A z) : AnalyticAt ℂ (fun z ↦ pair1 1 A₀ (A z)) z := by
  simp only [← ConcretePairing.pairForm1_apply]
  exact ((ConcretePairing.pairForm1 1 A₀).toContinuousLinearMap.analyticAt _).comp hA

/-- **The matrix elements of the minimiser `H` of a level have bounded holomorphic extensions along
the lines of the background** (Supplement `S-lem:top-taylor`(ii); Core `thm:landau-operators`(i),
(iii)): there are a radius `ρ > 0` and a bound `M`, depending on `G` and `L` only, such that in the
regime, for every step `n + 1`, on every torus of the chain and at every level `j ≤ n + 1`, the
matrix elements `t ↦ ⟪u, H(tB) w⟫`, `‖B‖_∞, ‖u‖, ‖w‖ ≤ 1`, at `U(tB)` and its current extend
holomorphically to the disc `|t| < ρ` with the bound `M`. -/
theorem exists_hasBoundedHolomorphicMatrixElements_levelLandauMinimiser
    [ConnectedSpace G.carrier] :
    ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ n m : ℕ, ∀ j ≤ n + 1,
      HasBoundedHolomorphicMatrixElements (configFamily (P.chainLandauConfig n m) fun U ↦
        P.levelLandauMinimiser n m U j) 0 ρ M := by
  obtain ⟨ρ₀, hρ₀, B₆, hB₆, hline⟩ := exists_isLandauLine (G := G) (L := L)
  obtain ⟨δ, hδ, B', hB', Bβ, H⟩ := exists_landauMinimiser_isLandauLine (G := G) (L := L)
  obtain ⟨ρ, hρ, H⟩ := H hB₆
  refine ⟨min ρ₀ ρ, lt_min hρ₀ hρ, 8 * √N * B' * summationC1 L (1 / 2) (δ / 2), ?_⟩
  filter_upwards [hline, H, eventually_threshold_le G L (δ / 2),
    eventually_isRealLandauPair_and_bondAverageL2_eq_nhds_one G L] with P hP hK hR hbr
  refine fun n m j hj ↦ .of_re fun B hB ↦ ?_
  obtain ⟨A, hA⟩ := hP n m B hB
  have hz₀ {z : ℂ} (hz : z ∈ ball (0 : ℂ) (min ρ₀ ρ)) : z ∈ ball (0 : ℂ) ρ₀ :=
    ball_subset_ball (min_le_left _ _) hz
  have hzB {z : ℂ} (hz : z ∈ ball (0 : ℂ) (min ρ₀ ρ)) : ‖z‖ * ‖B‖ < ρ :=
    (mul_le_of_le_one_right (norm_nonneg _) hB).trans_lt
      ((mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _))
  set D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j hj
  have h : D.toSeqDom.IsFull j := DomainSeq.isFull_toSeqDom_torus hj
  have hLj : 0 < (L : ℝ) ^ (2 * j) := P.L_pow_pos _
  have hC : 0 ≤ 8 * √N * B' * summationC1 L (1 / 2) (δ / 2) := by
    have := summationC1_nonneg L (1 / 2) (δ / 2)
    positivity
  let T (z : ℂ) := landauMinimiser D.toSeqDom h𝔤 (AverageHolo.moveC oneC (aC D.toSeqDom • A z))
  refine ⟨fun z u w ↦ (((L : ℝ) ^ (2 * j) : ℝ) : ℂ)⁻¹ * pair1 1 (valForm1L2 h𝔤 _ u)
    (T z (valL2 h𝔤 _ ((h.lbondL2 h𝔤).symm w))), fun u w z hz ↦ ?_, fun z hz u hu w hw ↦ ?_, ?_⟩
  · have hν := (hK n m hA D z (hz₀ hz) (hzB hz)).1 (valL2 h𝔤 _ ((h.lbondL2 h𝔤).symm w))
    exact (analyticAt_const.mul (analyticAt_pair1_left
      (valForm1L2 h𝔤 (P.levelSize n m 0) u) hν)).differentiableAt.differentiableWithinAt
  · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hLj.le,
      inv_mul_le_iff₀ hLj]
    refine (h.norm_pair1_minimiser_valL2_le (hK n m hA D z (hz₀ hz) (hzB hz)).2 hB' hδ
      (hR n m D).1 (hR n m D).2 u _).trans ?_
    rw [mul_comm _ ((_ : ℝ) ^ (2 * j)), mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hC ?_) hLj.le
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
      (((h.lbondL2 h𝔤).symm.norm_map w).trans_le hw)
  · have ht : Tendsto (fun t : ℝ ↦ t • B) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    have hb := ht.eventually (P.eventually_chainLandauConfig_of_nhds_one n m
      (p := fun V ↦ (P.chainLandauPair D V).IsRealLandauPair h𝔤 ∧
        h.bondAverageL2 h𝔤 (Average.InBall P.r) Average.logU (V.cast D.size_eq_N0) =
          seqComp (P.chainLevelStep n m V) j) (hbr n m D h))
    filter_upwards [hA.eventually_chainLandauConfig_eq, hb] with t hU hb u w
    have hU' : AverageHolo.moveC oneC (aC D.toSeqDom • A t) =
        (P.chainLandauConfig n m (t • B)).cast D.size_eq_N0 := by
      rw [hU, Config.cast_cast]
      rfl
    have hw' : h.lbondL2 h𝔤 ((h.lbondL2 h𝔤).symm w) = w :=
      LinearIsometryEquiv.apply_symm_apply _ _
    have hT := (congrArg (fun V ↦ landauMinimiser D.toSeqDom h𝔤 V
      (valL2 h𝔤 _ ((h.lbondL2 h𝔤).symm w))) hU').trans
        ((landauMinimiser_valL2_eq_levelLandauMinimiser h hb.1 hb.2 _).trans
          (congrArg (fun x ↦ valForm1L2 h𝔤 (P.levelSize n m 0) ((L : ℝ) ^ (2 * j) •
            P.levelLandauMinimiser n m (P.chainLandauConfig n m (t • B)) j x)) hw'))
    rw [zero_add]
    refine (congrArg (fun F ↦ ((((L : ℝ) ^ (2 * j) : ℝ) : ℂ)⁻¹ *
      pair1 1 (valForm1L2 h𝔤 (P.levelSize n m 0) u) F).re) hT).trans ?_
    rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, ← inner_projForm1L2,
      projForm1L2_valForm1L2, real_inner_smul_right, inv_mul_cancel_left₀ hLj.ne']
    rfl

/-- **The derivative of the minimiser `H` of a level in the background** (Supplement
`S-lem:top-taylor`(ii), `S-prop:top-level`(c)): in the regime, for every step `n + 1`, on every
torus of the chain and at every level `j ≤ n + 1`, the derivative of `B ↦ H(U(B))` at `B = 0` is
bounded, from the norm of the supremum to the operator norm, by a constant which depends on `G` and
`L` only. -/
theorem exists_eventually_norm_fderiv_levelLandauMinimiser_le [ConnectedSpace G.carrier] :
    ∃ C ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ, ∀ j ≤ n + 1,
      ‖fderiv ℝ (configFamily (P.chainLandauConfig n m) fun U ↦
        P.levelLandauMinimiser n m U j) 0‖ ≤ C := by
  obtain ⟨ρ, hρ, M, h⟩ :=
    exists_hasBoundedHolomorphicMatrixElements_levelLandauMinimiser (G := G) (L := L)
  exact ⟨max (M / ρ) 0, le_max_right _ _, h.mono fun P h n m j hj ↦
    ((h n m j hj).norm_fderiv_le hρ).trans (le_max_left _ _)⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting
