module

public import CoreLean.WilsonLoop.Core.LevelCentralMatrixElements
public import CoreLean.WilsonLoop.Core.LevelGammaMatrixElements
public import CoreLean.WilsonLoop.Core.LevelStarGammaAnalytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealCauchyEstimatesMatrix
public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Matrix.Submatrix
public import CoreLean.WilsonLoop.GaugeGroup.LieL2MatrixElements

/-!
# The derivatives of the operators of the levels at `B = 0`, uniformly in the torus and the step

Supplement `S-prop:one-loop-window`, Step 2, bounds the polarisation of the block of the cosets
`ℤp₀` by the dimension of the block times the norms of the inverses at `B = 0` and of the first two
derivatives at `0` of the two families of operators of each level: the map `ν ↦ (L q_c ν(c))_c` of
the central bonds (`ZeroCouplingSetting.levelCentralOperator`) and the form `Γ = C^* Δ^{(j)} C`
(`ZeroCouplingSetting.levelGammaOperator`), at the configuration `U(B)` in the Landau gauge, as
functions of the field `B` of the top lattice.  The source asserts these bounds in the words "the
block of the cosets `ℤp₀` is regular"; it does not state them.  This file reconstructs them by
the method of Supplement `S-lem:top-taylor`(ii):

1. along every line `t ↦ tB`, `‖B‖_∞ ≤ 1`, the matrix elements `t ↦ ⟪u, F(tB) w⟫`,
   `‖u‖, ‖w‖ ≤ 1`, of each family extend holomorphically to a disc of the complex `t` whose radius
   `ρ` and bound `M` do not depend on the torus, the level nor the step
   (`exists_hasBoundedHolomorphicMatrixElements_levelCentralOperator`,
   `exists_hasBoundedHolomorphicMatrixElements_levelGammaOperator`);
2. Cauchy's estimates on these discs bound the first derivative by `M / ρ` and the second by
   `4 M / ρ²` (`HasBoundedHolomorphicMatrixElements.norm_fderiv_le`,
   `HasBoundedHolomorphicMatrixElements.norm_fderiv_fderiv_le`); the families are analytic at `0`
   (`eventually_analyticAt_levelCentralOperator`, `analyticAt_levelGammaOperator`), hence
   of class `C²` there, as the second estimate needs.

## Main statements

* `ZeroCouplingSetting.exists_hasBoundedHolomorphicMatrixElements_levelCentralOperator`,
  `ZeroCouplingSetting.exists_hasBoundedHolomorphicMatrixElements_levelGammaOperator`: the
  holomorphic extensions of the matrix elements of the operators of the levels, with a radius
  and a bound uniform in the torus, the level and the step.
* `ZeroCouplingSetting.exists_levelOperatorBounds`: the bounds of the first two derivatives at `0`
  of the operators of the levels, uniform in the torus, the level and the step
  (`LevelOperatorBounds`).

## Implementation notes

* **The constants are uniform in the step**, as the source's (`ρ₀` and `C` of `S-lem:top-taylor`,
  which depend on `L` and `G` only): the radius and the bound of the extensions depend on the
  setting only.  The pairs of the complex lines lie in the domain of `thm:unit-lattice`(iii) under
  a condition on `τ` which does not depend on the step (`IsLandauLine.mem_pairDomain`), because
  the remainder of the current is bounded in the weights `a(x)^k` of the regular pairs (Core
  `lem:current-expansion`, `eq:current-remainder`; `norm_current_expMul_oneC_sub_le_of_mul_le`);
  the unweighted bound `norm_current_expMul_oneC_sub_le` would cost a factor `(a(x)/a₀)³`, a power
  of `L^n`.  The bound of the coset `ℤp` takes a constant for each step
  (`exists_norm_polarisation_windowCosetTerm_le`); the uniform form
  (`exists_levelOperatorBounds`) is the one Supplement `S-prop:top-level` needs, which reads
  `S-lem:top-taylor`(ii) uniformly in `k`.
* **The extensions** are read, in the source, from the holomorphy of the operators at the complex
  configurations `U(τ) = e^{ia₀𝓗(τB)}` and their currents, on a disc `|τ| ≤ ρ₀/‖B‖_∞`: the field
  `𝓗(τB)` is a complex line of the configuration in the Landau gauge on a disc of a radius uniform
  in the torus (`ZeroCouplingSetting.exists_isLandauLine`), whose pairs lie in the domain of Core
  `thm:unit-lattice`(iii) (`ZeroCouplingSetting.IsLandauLine.mem_pairDomain`).  The matrix
  elements of the real operators are the real parts of the complex bilinear forms of the
  operators at the complex pairs (`HasBoundedHolomorphicMatrixElements.of_re`).  For `Γ` these are
  the forms of upstream's matrix `GamV` at the pairs of the line, in the orthonormal basis `δ_b e_a`
  of `ℓ²(𝖻^*(𝕋), 𝔤)` (`HasBoundedHolomorphicMatrixElements.of_re_matrix`,
  `Core/LevelGammaMatrixElements.lean`).  For the map of the central bonds they are the forms
  `Σ_c ntr(u_c^* L q_c w_c)` of the complex maps `L q_c` at the averages of the line
  (`GaugeGroup.LieSpace.hasBoundedHolomorphicMatrixElements_of_compress`,
  `Core/LevelCentralMatrixElements.lean`),
  whose bound rests on the averages being near `1` uniformly in the level
  (`MultiscaleAverages.exists_norm_Mpow_inBall_moveC_one_sub_one_le`).

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:one-loop-window` (Step 2), `S-lem:top-taylor`.
* Core (`BALABAN_CORE.tex`) `thm:background-field`(ii), `thm:unit-lattice`(ii), (iii),
  `lem:unit-average-bond`(i), `lem:current-expansion`, `def:unit-form`,
  `prop:relative-average-order`(vi).
-/

@[expose] public section

open Filter Metric
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

/-! ### The holomorphic extensions of the operators of the levels -/

/-- **The matrix elements of the map of the central bonds extend holomorphically, uniformly in the
torus, the level and the step** (Supplement `S-lem:top-taylor`(ii) for the averages, by its method;
Core `lem:unit-average-bond`(i)): in the regime there are a radius `ρ > 0` and a bound `M` such that
for every step `n + 1`, on every torus `𝕋_m` of the chain, at every level
`j + 1 ≤ n + 1`, the matrix elements `t ↦ ⟪u, L q(tB) w⟫`, `‖B‖_∞, ‖u‖, ‖w‖ ≤ 1`, of the map of the
central bonds at `U(tB)` (`levelCentralOperator`) extend holomorphically to the disc `|t| < ρ` with
the bound `M` (`HasBoundedHolomorphicMatrixElements`).

The source does not state this; it is the step of the proof of `S-lem:top-taylor`(ii) for the map
`L q_c` of the averages at `V^{(j)} = M^j(U(τ))`, read at the levels.  The complex configuration
is `U(τB) = e^{ia₀A(τ)}` of a complex line (`exists_isLandauLine`).  Its averages are near `1` at
every level, uniformly (Core `prop:relative-average-order`(vi): "the constants do not depend on
`n`"), so that `L q_c = L⁻³ (1 + E_c)` with `‖E_c‖ ≤ 1/4` is holomorphic in `τ` with
`‖L q_c‖ ≤ (5/4) L⁻³` on a uniform disc (Core `lem:unit-average-bond`(i);
`exists_forall_isLandauLine_analyticAt_smul_unitQc_and_norm_le`).  The map is diagonal in the
central bonds `c`, and its matrix elements are the real parts of `Σ_c ntr(u_c^* L q_c(τ) w_c)`,
holomorphic and at most `N (5/4) L⁻³`
(`GaugeGroup.LieSpace.hasBoundedHolomorphicMatrixElements_of_compress`).  The radius and the
bound depend on the setting only, as the source's constants depend on the constants of the
construction (see the module docstring). -/
theorem exists_hasBoundedHolomorphicMatrixElements_levelCentralOperator
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ n m : ℕ,
      ∀ j : Fin (n + 1),
        HasBoundedHolomorphicMatrixElements (P.levelCentralOperator n m j) 0 ρ M := by
  -- the complex lines `A(τ)` through the fields `B`, on a uniform disc
  obtain ⟨ρ₀, hρ₀, B₆, hB₆, hline⟩ := exists_isLandauLine (G := G) (L := L)
  filter_upwards [hline] with P hP
  -- the maps `L q_c` of the levels along the lines, holomorphic and bounded on a uniform disc
  obtain ⟨ρ, hρ, -, hq⟩ := P.exists_forall_isLandauLine_analyticAt_smul_unitQc_and_norm_le hρ₀ hB₆
  refine ⟨ρ, hρ, N * (5 / (4 * L ^ 3)), fun n m j ↦ ?_⟩
  -- the extensions are the forms `Σ_c ntr(u_c^* L q_c(τ) w_c)` along the line
  refine GaugeGroup.LieSpace.hasBoundedHolomorphicMatrixElements_of_compress (by positivity)
    fun B hB ↦ ?_
  obtain ⟨A, hA⟩ := hP n m B hB
  refine ⟨fun c z ↦ ((P.chainScales n m).L : ℂ) • unitQc P.r (P.chainScales n m).L
      (P.levelUnitData n m j j.is_le ((AverageHolo.moveC RelativeAverage.oneC
        (PairConcrete.aC (P.levelSeqDom n m n le_rfl) • A z)).cast
          (P.size_eq_N0_levelSeqDom le_rfl).symm)).config c.1,
    fun c z hz ↦ (hq n m hB hA j j.is_le z hz c.1).1.differentiableAt.differentiableWithinAt,
    fun c z hz ↦ (hq n m hB hA j j.is_le z hz c.1).2, ?_⟩
  -- at the real `t` near `0` the configuration of the line is `U(tB)`
  filter_upwards [hA.eventually_chainLandauConfig_eq] with t ht w c
  rw [zero_add, levelCentralOperator_apply_ofLp, ht]
  rfl

/-- **The matrix elements of the form `Γ` extend holomorphically, uniformly in the torus, the level
and the step** (Supplement `S-lem:top-taylor`(ii), by its method; Core `thm:unit-lattice`(ii),
(iii)): in the regime there are a radius `ρ > 0` and a bound `M` such that for every step `n + 1`,
on every torus `𝕋_m` of the chain, at every level `j + 1 ≤ n + 1`, the matrix
elements `t ↦ ⟪u, Γ(tB) w⟫`, `‖B‖_∞, ‖u‖, ‖w‖ ≤ 1`, of the form `Γ = C^* Δ^{(j)} C` at `U(tB)`
(`levelGammaOperator`) extend holomorphically to the disc `|t| < ρ` with the bound `M`
(`HasBoundedHolomorphicMatrixElements`).

The source does not state this; it is the step of the proof of `S-lem:top-taylor`(ii) for the
operators of the unit lattice, read at the levels:

* the complex configuration `U(τB) = e^{ia₀A(τ)}` is that of a complex line `A(τ)` of the
  configuration in the Landau gauge, on a disc of a radius uniform in the torus
  (`exists_isLandauLine`), which agrees with `U(tB)` at the real `t` near `0`;
* its pair `(A(τ), J(U(τB)))` lies in the domain of `thm:unit-lattice`(iii) about `(1, 0)` of the
  old sequence of every level for `|τ| < ρ`, `ρ` uniform in the torus, the level and the step
  (`exists_forall_isLandauLine_mem_pairDomain`, from `IsLandauLine.mem_pairDomain`; the current by
  Core `lem:current-expansion` in the weights of the regular pairs);
* there, upstream's matrix `GamV` of the form (`levelGamV`) is holomorphic in the pair and bounded
  on `ℓ²` uniformly in the torus (`exists_analyticAt_levelGamV_and_norm_le`, from
  `RetainedUnit.exists_analyticAt_GamV_of_isStepSequence` and
  `RetainedUnit.exists_l2_opNorm_GamV_le_of_isStepSequence`, by the test of Schur), and so are its
  submatrices (`Matrix.l2_opNorm_submatrix_le`) at upstream's indices of the coordinates
  `δ_b e_a` of `ℓ²(𝖻^*(𝕋), 𝔤)` (`DomainSeq.starIdx`);
* at the real `t` near `0`, the matrix elements of `Γ(tB)` between these coordinates are the real
  parts of the entries of `GamV` at the pair of the line
  (`eventually_inner_single_levelGammaOperator_single_eq_re_levelGamV`), so that the matrix
  elements of `Γ` are the real parts of the bilinear forms of `GamV`
  (`HasBoundedHolomorphicMatrixElements.of_re_matrix`).

The radius and the bound depend on the setting only (see the module docstring). -/
theorem exists_hasBoundedHolomorphicMatrixElements_levelGammaOperator
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ n m : ℕ,
      ∀ j : Fin (n + 1),
        HasBoundedHolomorphicMatrixElements (P.levelGammaOperator n m j) 0 ρ M := by
  -- the complex lines `A(τ)` through the fields `B`, on a uniform disc
  obtain ⟨ρ₀, hρ₀, B₆, hB₆, hline⟩ := exists_isLandauLine (G := G) (L := L)
  -- upstream's matrix of `Γ`, holomorphic and bounded on the domain of `thm:unit-lattice`(iii)
  obtain ⟨a, ha, W, -, hGam⟩ := exists_analyticAt_levelGamV_and_norm_le (G := G) (L := L)
  -- the pairs of the lines lie in the domain on a smaller uniform disc
  obtain ⟨ρ, hρ, hρρ₀, hmem⟩ := exists_forall_isLandauLine_mem_pairDomain (G := G) (L := L) hρ₀
    hB₆ ha
  filter_upwards [hline, hGam, eventually_inner_single_levelGammaOperator_single_eq_re_levelGamV]
    with P hP hPG hPre
  refine ⟨ρ, hρ, W, fun n m j ↦ ?_⟩
  -- upstream's indices of the coordinates
  have hk : (j : ℕ) + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ j.is_le
  set D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1) hk
  have hT : (P.levelSets n m j j.is_le).starBonds =
      (P.chainScales n m).unitStarBondsIn j hk (D.Ω (j + 1)) Finset.univ := by
    rw [Scales.unitStarBondsIn_univ]
    exact DomainSeq.starBonds_stepCoordinateSets _ _ _
  set ι := D.starIdx G.lieInput_of_compactSpace hk hT
  have hι : Function.Injective ι := D.starIdx_injective G.lieInput_of_compactSpace hk hT
  -- the extensions are the forms of `levelGamV` along the line, in the basis `δ_b e_a` of `ℓ²`
  set e := Pi.orthonormalBasis fun _ : (P.levelSets n m j j.is_le).starBonds ↦
    GaugeGroup.LieSpace.hsOrthonormalBasis G.lieInput_of_compactSpace
  refine HasBoundedHolomorphicMatrixElements.of_re_matrix e e fun B hB ↦ ?_
  obtain ⟨A, hA⟩ := hP n m B hB
  have hmemA := hmem P n m hB hA j j.is_le
  refine ⟨fun z ↦ (P.levelGamV n m j (A z)).submatrix ι ι, fun z hz p q ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · -- holomorphic on the disc
    have h := ((hPG n m j (A z) (hmemA z hz)).1 (ι p) (ι q)).comp
      (hA.analyticOnNhd z (ball_subset_ball hρρ₀ hz))
    exact h
  · -- bounded by `W` on the disc
    exact (Matrix.l2_opNorm_submatrix_le _ hι hι).trans (hPG n m j (A z) (hmemA z hz)).2
  · -- at the real points, the real parts are the matrix elements of `Γ(tB)`
    filter_upwards [hPre n m j hA] with t ht p q
    rw [Matrix.submatrix_apply, Pi.orthonormalBasis_apply, Pi.orthonormalBasis_apply, zero_add]
    exact (ht p.1 q.1 (ι p) (ι q) rfl rfl).symm

/-! ### The bounds of the derivatives -/

/-- **The first two derivatives of the operators of the levels at `B = 0` are bounded uniformly in
the torus, the level and the step**: in the regime there is a constant `C` such that for every step
`n + 1`, on every torus `𝕋_m` of the chain, at every level `j + 1 ≤ n + 1`,
the first derivative and the polarisation (the second derivative) at `0` of the map of the central
bonds and of the form `Γ`, as functions of the field `B` of `T^{(n+1)}` with the supremum norm into
the operators on `ℓ²`, have norm at most `C` (`LevelOperatorBounds`).

**The source does not state this.**  It reconstructs what Supplement `S-prop:one-loop-window`,
Step 2, asserts in the words "the block of the cosets `ℤp₀` is regular", by the method of the
proof of `S-lem:top-taylor`(ii): the matrix elements of the operators extend holomorphically to a
disc of the complex `t` along every line `t ↦ tB`, `‖B‖_∞ ≤ 1`, with a radius `ρ` and a bound `M`
uniform in the torus, the level and the step
(`exists_hasBoundedHolomorphicMatrixElements_levelCentralOperator`,
`exists_hasBoundedHolomorphicMatrixElements_levelGammaOperator`), and Cauchy's estimates give
`‖DF(0)‖ ≤ M / ρ` and `‖D²F(0)‖ ≤ 4 M / ρ²` (`HasBoundedHolomorphicMatrixElements.norm_fderiv_le`,
`HasBoundedHolomorphicMatrixElements.norm_fderiv_fderiv_le`), the families being analytic at `0`
(`eventually_analyticAt_levelCentralOperator`, `analyticAt_levelGammaOperator`).
`S-lem:top-taylor` itself states the coefficients along a plane wave and for the top level only;
its proof uses only the bound of the supremum norm of the field.  The constant depends on the
setting only, as the source's constants depend on `L`, `G` and the constants of the construction;
Supplement `S-prop:top-level` needs this uniformity in the step. -/
theorem exists_levelOperatorBounds [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∃ C : ℝ, ∀ n m : ℕ,
      ∀ j : Fin (n + 1),
        P.LevelOperatorBounds n m j C := by
  filter_upwards [exists_hasBoundedHolomorphicMatrixElements_levelCentralOperator,
    exists_hasBoundedHolomorphicMatrixElements_levelGammaOperator,
    eventually_analyticAt_levelCentralOperator] with P hq hΓ hAq
  obtain ⟨ρ₁, hρ₁, M₁, h₁⟩ := hq
  obtain ⟨ρ₂, hρ₂, M₂, h₂⟩ := hΓ
  refine ⟨max (max (M₁ / ρ₁) (4 * M₁ / ρ₁ ^ 2)) (max (M₂ / ρ₂) (4 * M₂ / ρ₂ ^ 2)),
    fun n m j ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ((h₁ n m j).norm_fderiv_le hρ₁).trans ((le_max_left _ _).trans (le_max_left _ _))
  · exact ((h₁ n m j).norm_fderiv_fderiv_le (hAq n m j).contDiffAt hρ₁).trans
      ((le_max_right _ _).trans (le_max_left _ _))
  · exact ((h₂ n m j).norm_fderiv_le hρ₂).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact ((h₂ n m j).norm_fderiv_fderiv_le
      (P.analyticAt_levelGammaOperator n m j).contDiffAt hρ₂).trans
      ((le_max_right _ _).trans (le_max_right _ _))

end ZeroCouplingSetting

end CoreLean.WilsonLoop
