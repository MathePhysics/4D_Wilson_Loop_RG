module

public import CoreLean.WilsonLoop.Core.LandauLineLayerInverse
public import CoreLean.WilsonLoop.Core.LevelBlochAnalytic
public import CoreLean.WilsonLoop.Core.LevelLandauForm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealCauchyEstimates
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConjIsometry

/-!
# The form `(Q G Qᵀ)⁻¹` of the levels extends holomorphically along the lines of the background

Supplement `S-lem:top-taylor`(ii), for the first term of `S-eq:top-expansion`: the form
`(Q G Qᵀ)⁻¹` of a level at `U(B)` and its current, as a function of the field `B` of the top
lattice, extends holomorphically along every line `t ↦ tB`, `‖B‖_∞ ≤ 1`, to a disc whose radius does
not depend on the level, the torus nor the field, with a uniform bound of its matrix elements
(`HasBoundedHolomorphicMatrixElements`).  Cauchy's estimates then bound its first two derivatives at
`B = 0`.

The extension is the complex bilinear form of Core `def:landau-operators`(iii), `(Q G_π Q^*)⁻¹`, at
the pairs of the complex lines of the background (`Core/LandauLineLayerInverse.lean`), bounded by
the test of Schur for the bilinear pairing of the layer; no symmetry of the complex operator is
used.  At the real points near `0` its real part is the form of the level
(`ZeroCouplingSetting.eventually_compressL2_landauLayerInverse_eq_levelLandauPrecision`).

## Main statements

* `ZeroCouplingSetting.exists_hasBoundedHolomorphicMatrixElements_levelFormInverse`: **the matrix
  elements of `(Q G Qᵀ)⁻¹` have bounded holomorphic extensions**, uniformly in the level `j ≤ n + 1`
  and the torus.
* `ZeroCouplingSetting.exists_hasBoundedHolomorphicMatrixElements_levelAnalyticTerm`: so have those
  of the analytic term `(Q G Qᵀ)⁻¹ - 1`.

## References

* Supplement `S-lem:top-taylor`(ii), `S-prop:top-level`(c), "The analytic term".
* Core `def:landau-operators`(iii), (iv), `thm:landau-operators`(i), (iii), (iv).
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

/-- **The gauge fields near `1` contain the background of the fields near `0`**: a property of the
gauge fields near `1` holds along `U(B)` for `B` near `0`. -/
theorem eventually_chainLandauConfig_of_nhds_one (P : ZeroCouplingSetting G L) (n m : ℕ)
    {p : Config N (P.chainScales n m).size → Prop}
    (h : ∀ᶠ U : GField G (P.chainScales n m).size in 𝓝 1, p U.toConfig) :
    ∀ᶠ B in 𝓝 0, p (P.chainLandauConfig n m B) := by
  obtain ⟨V, hVU, hV⟩ := GField.exists_tendsto_of_eventually_isGField (V₀ := 1)
    ((P.analyticAt_chainLandauConfig n m).tendsto (P.chainLandauConfig_zero n m))
    (P.eventually_isGField_chainLandauConfig n m)
  filter_upwards [hV.eventually h, hVU] with B hB he
  rwa [← he]

variable (G L) in
/-- The block size of the regime is above the thresholds of the sums over the points of the layers
of a sequence of domains. -/
theorem eventually_threshold_le (δ : ℝ) :
    ∀ᶠ P in regime G L, ∀ (n m : ℕ)
      (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R),
      D.toSeqDom.L ≤ D.toSeqDom.R * D.toSeqDom.L ^ D.toSeqDom.mM ∧
        summationR1 D.toSeqDom.L (1 / 2) δ ≤
          ((D.toSeqDom.R * D.toSeqDom.L ^ D.toSeqDom.mM : ℕ) : ℝ) := by
  filter_upwards [eventually_le_pow_e G L L, eventually_le_pow_e G L ⌈summationR1 L (1 / 2) δ⌉₊]
    with P hL hR n m D
  have hS : L ^ P.e ≤ D.toSeqDom.R * L ^ P.e := Nat.le_mul_of_pos_left _ D.toSeqDom.one_le_R
  exact ⟨hL.trans hS, (Nat.ceil_le.1 hR).trans (by exact_mod_cast hS)⟩

/-- **The matrix elements of `(Q G Qᵀ)⁻¹` have bounded holomorphic extensions along the lines of
the background** (Supplement `S-lem:top-taylor`(ii); Core `thm:landau-operators`(i), (iii), (iv)):
there are a radius `ρ > 0` and a bound `M`, depending on `G` and `L` only, such that in the regime,
for every step `n + 1`, on every torus of the chain and at every level `j ≤ n + 1`, the matrix
elements `t ↦ ⟪u, (Q G Qᵀ)⁻¹(tB) w⟫`, `‖B‖_∞, ‖u‖, ‖w‖ ≤ 1`, at `U(tB)` and its current extend
holomorphically to the disc `|t| < ρ` with the bound `M`. -/
theorem exists_hasBoundedHolomorphicMatrixElements_levelFormInverse [ConnectedSpace G.carrier] :
    ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ n m : ℕ, ∀ j ≤ n + 1,
      HasBoundedHolomorphicMatrixElements (configFamily (P.chainLandauConfig n m) fun U ↦
        (P.levelLandauPrecision n m U j).blockFormInverse (seqComp (P.chainLevelStep n m U) j))
        0 ρ M := by
  obtain ⟨ρ₀, hρ₀, B₆, hB₆, hline⟩ := exists_isLandauLine (G := G) (L := L)
  obtain ⟨δ, hδ, B', hB', H⟩ := exists_landauLayerInverse_isLandauLine (G := G) (L := L)
  obtain ⟨ρ, hρ, H⟩ := H hB₆
  refine ⟨min ρ₀ ρ, lt_min hρ₀ hρ, 8 * √N * B' * summationC1 L (1 / 2) δ, ?_⟩
  filter_upwards [hline, H, eventually_threshold_le G L δ,
    eventually_compressL2_landauLayerInverse_eq_levelLandauPrecision G L] with P hP hK hR hbr
  refine fun n m j hj ↦ .of_re fun B hB ↦ ?_
  obtain ⟨A, hA⟩ := hP n m B hB
  have hz₀ {z : ℂ} (hz : z ∈ ball (0 : ℂ) (min ρ₀ ρ)) : z ∈ ball (0 : ℂ) ρ₀ :=
    ball_subset_ball (min_le_left _ _) hz
  have hzB {z : ℂ} (hz : z ∈ ball (0 : ℂ) (min ρ₀ ρ)) : ‖z‖ * ‖B‖ < ρ :=
    (mul_le_of_le_one_right (norm_nonneg _) hB).trans_lt
      ((mem_ball_zero_iff.1 hz).trans_le (min_le_right _ _))
  set D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R j hj
  have h : D.toSeqDom.IsFull j := DomainSeq.isFull_toSeqDom_torus hj
  set a := Lattices.sp D.toSeqDom.L D.toSeqDom.k j with ha
  have ha₀ : 0 < a := sp_pos D.toSeqDom.Lpos j
  let v (w : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m j))) :=
    a⁻¹ • valL2 h𝔤 _ ((h.lbondL2 h𝔤).symm w)
  have hC : 0 ≤ 8 * √N * B' * summationC1 L (1 / 2) δ := by
    have := summationC1_nonneg L (1 / 2) δ
    positivity
  refine ⟨fun z u w ↦ pairLB D.toSeqDom N (v u) (landauLayerInverse D.toSeqDom h𝔤
    (AverageHolo.moveC oneC (aC D.toSeqDom • A z)) (v w)), fun u w z hz ↦ ?_,
    fun z hz u hu w hw ↦ ?_, ?_⟩
  · have hν := (hK n m hA D z (hz₀ hz) (hzB hz)).1 (v w)
    exact (((pairLB D.toSeqDom N (v u)).toContinuousLinearMap.analyticAt _).comp
      hν).differentiableAt.differentiableWithinAt
  · refine (h.norm_pairLB_retainedLayerInverseL_valL2_le (hK n m hA D z (hz₀ hz) (hzB hz)).2 hB'
      hδ (hR n m D).1 (hR n m D).2 _ _).trans ?_
    exact mul_le_of_le_one_right hC ((mul_le_of_le_one_left (norm_nonneg _)
      (((h.lbondL2 h𝔤).symm.norm_map u).trans_le hu)).trans
      (((h.lbondL2 h𝔤).symm.norm_map w).trans_le hw))
  · have ht : Tendsto (fun t : ℝ ↦ t • B) (𝓝 0) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) 0 0 (by simp)
    have hb := ht.eventually (P.eventually_chainLandauConfig_of_nhds_one n m
      (p := fun V ↦ compressL2 h𝔤 ((landauLayerInverse D.toSeqDom h𝔤
          (V.cast D.size_eq_N0)).restrictScalars ℝ) =
        (h.lbondL2 h𝔤).symm.toLinearEquiv.conj (((P.chainScales n m).spacing j ^ 2)⁻¹ •
          (P.levelLandauPrecision n m V j).blockFormInverse (seqComp (P.chainLevelStep n m V) j)))
      (hbr n m D h))
    filter_upwards [hA.eventually_chainLandauConfig_eq, hb] with t hU hb u w
    have hU' : AverageHolo.moveC oneC (aC D.toSeqDom • A t) =
        (P.chainLandauConfig n m (t • B)).cast D.size_eq_N0 := by
      rw [hU, Config.cast_cast]
      rfl
    have hs := h.sp_sq_mul_inner_compressL2_retainedLayerInverseL (hG := h𝔤)
      (ΩD := Set.univ) (V := (P.chainLandauConfig n m (t • B)).cast D.size_eq_N0)
      (F := dirichletGpi D.toSeqDom h𝔤 (retainedFunctionalData Set.univ
        ((P.chainLandauConfig n m (t • B)).cast D.size_eq_N0)
        (current (aC D.toSeqDom) h𝔤 ((P.chainLandauConfig n m (t • B)).cast D.size_eq_N0))))
      ((h.lbondL2 h𝔤).symm u) ((h.lbondL2 h𝔤).symm w)
    rw [zero_add]
    refine ((congrArg (fun V ↦ (pairLB D.toSeqDom N (v u)
      (landauLayerInverse D.toSeqDom h𝔤 V (v w))).re) hU').trans hs.symm).trans ?_
    refine (congrArg (fun T : Module.End ℝ (LieSpace.L2 h𝔤 (LBond D.toSeqDom)) ↦
      a ^ 2 * ⟪(h.lbondL2 h𝔤).symm u, T ((h.lbondL2 h𝔤).symm w)⟫) hb).trans ?_
    rw [ha, D.sp_toSeqDom j]
    exact (h.lbondL2 h𝔤).mul_inner_symm_conj_inv_smul
      (pow_ne_zero 2 ((P.chainScales n m).spacing_pos j).ne') _ u w

/-- **The matrix elements of the analytic term have bounded holomorphic extensions along the lines
of the background** (Supplement `S-lem:top-taylor`(ii)), uniformly in the level `j ≤ n + 1` and the
torus: those of `(Q G Qᵀ)⁻¹ - 1`. -/
theorem exists_hasBoundedHolomorphicMatrixElements_levelAnalyticTerm [ConnectedSpace G.carrier] :
    ∃ ρ > (0 : ℝ), ∃ M : ℝ, ∀ᶠ P in regime G L, ∀ n m : ℕ, ∀ j ≤ n + 1,
      HasBoundedHolomorphicMatrixElements
        (configFamily (P.chainLandauConfig n m) (P.levelAnalyticTerm n m · j)) 0 ρ M := by
  obtain ⟨ρ, hρ, M, h⟩ :=
    exists_hasBoundedHolomorphicMatrixElements_levelFormInverse (G := G) (L := L)
  exact ⟨ρ, hρ, M + 1, h.mono fun P h n m j hj ↦ (h n m j hj).sub_const (C := .id ℝ _)
    ContinuousLinearMap.norm_id_le⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting
