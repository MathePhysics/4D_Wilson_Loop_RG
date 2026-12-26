module

public import CoreLean.WilsonLoop.Core.BlockInverseKernelOne
public import CoreLean.WilsonLoop.Core.ChainSeqOperatorsOne
public import CoreLean.WilsonLoop.Core.FullSeqInverseForms
public import CoreLean.WilsonLoop.Core.LandauOperatorsOne
public import CoreLean.WilsonLoop.Core.LevelDeltaAOnePositive
public import CoreLean.WilsonLoop.Core.PairConeAverages
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.InverseLowerBound

/-!
# Lower bounds of the operators of a level at `U = 1`, uniform in the torus and the level

The bounds of the kernels in `thm:propagators` and `thm:landau-operators` hold at `U = 1` with
constants depending on `L` and `G` only. By the test of Schur (`Core/FullSeqInverseForms.lean`) they
bound the forms of `Δ_𝖺(1)⁻¹`, `(Q Δ_𝖺(1)⁻¹ Q^*)⁻¹` and `(Q' G'(1)² Q'^*)⁻¹` on the old sequence of
a level, and hence from below the forms of `Δ_𝖺(1)`, `Q Δ_𝖺(1)⁻¹ Q^*` and `Q' G'(1)² Q'^*`.

**The units.** The operators here are those of the chain in the units of the levels
(`Core/LevelOperatorsChainOne.lean`), in which `a₀ = 1` and `a_j = L^j`, with the averages
`Q̃ = Q̃_{j-1}(1) ⋯ Q̃_0(1)` and `P̃ = P̃_{j-1}(1) ⋯ P̃_0(1)`, for which `P̃ P̃ᵀ = 1`. In them the
bounds scale with the power of `a_j` which their dimension gives:

* `Δ_𝖺(1) ≥ C⁻¹ L^{-2j}`,
* `Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ ≥ C⁻¹ L^{2j}`,
* `P̃ Δ'_𝖺(1)⁻² P̃ᵀ ≥ C⁻¹ L^{4j}`,

with one `C` for all the tori and all the levels `j ≤ n + 1`, the top level `n + 1` included. So in
the units in which `a_j = 1` they do not depend on the level. In the absolute units of the sequence,
where `Δ_𝖺` and `Δ'_𝖺` are `a₀⁻²` times these operators, the first bound reads
`Δ_𝖺(1) ≥ C⁻¹ a_j⁻²`, as in the proof of Core `eq:unit-poincare`.

At `U = 1` the current vanishes and `G_1` and `G_π` are `G = Δ_𝖺⁻¹`
(`PairConcrete.Data.g1_eq_gs`, `PairConcrete.Data.gpi_eq_gs`), so that the bounds of
`thm:landau-operators`(iii) for `G_1` are bounds for `Δ_𝖺(1)⁻¹`.

## Main statements

* `ZeroCouplingSetting.exists_eventually_sq_norm_le_inner_levelDeltaAOne`,
  `ZeroCouplingSetting.exists_eventually_sq_norm_le_inner_averageCovariance_levelDeltaAOne`,
  `ZeroCouplingSetting.exists_eventually_sq_norm_le_inner_averageInverseSq_levelDeltaPOne`: the
  three lower bounds.
* `Lattices.SeqDom.IsFull.compressL2_blockInvD_one`: the real compression of `(Q'G'²Q'^*)⁻¹` at
  `U = 1` in the operators of the levels.

## References

* Core `def:operators`(ii)–(iv), `thm:propagators`(vii), `def:landau-operators`(iv),
  `thm:landau-operators`(iii), `lem:summation`; Supplement `S-sec:symbols` ("Cosets"),
  `S-prop:current-window`.
-/

@[expose] public section

open Filter
open scoped RealInnerProductSpace Matrix.Norms.L2Operator Ring

noncomputable section

namespace CoreLean

open GaugeGroup GaugeGroup.LieSpace Lattices SequenceAverages SequenceOperators SFBounds WalkLocal
  WilsonLoop CompressedInverse MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- The inverse of `Q T⁻² Qᵀ` with the average composed with an equivalence and the two averages
multiplied by inverse scalars. -/
private theorem ringInverse_smul_comp_averageInverseSq {E F F' : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [AddCommGroup F'] [Module ℝ F'] (T : E →ₗ[ℝ] E) (Q : E →ₗ[ℝ] F)
    (e : F ≃ₗ[ℝ] F') {c : ℝ} (hc : c ≠ 0) :
    ((c⁻¹ • (e.toLinearMap ∘ₗ Q)) ∘ₗ T⁻¹ʳ ∘ₗ T⁻¹ʳ ∘ₗ (c • (Q.adjoint ∘ₗ e.symm.toLinearMap)) :
      Module.End ℝ F')⁻¹ʳ = e.conj (T.averageInverseSq Q)⁻¹ʳ := by
  rw [← LinearEquiv.ringInverse_conj]
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, mul_inv_cancel₀ hc, one_smul]
  rfl

/-- **`(Q'G'²Q'^*)⁻¹` at `U = 1` in the operators of the levels** (Core `def:operators`(iii)) on a
full sequence of the order `p`, read on the points of the layer (`bptL2`): it is
`(P̃ G'² P̃ᵀ)⁻¹`, `G' = Δ'_𝖺(1)⁻¹`, with the composite `P̃ = P̃_{p-1}(1) ⋯ P̃_0(1)` of the coarse
gauge averages. The powers of `L` in `Q'(1) = L^{-2p} P̃` and `Q'(1)^* = L^{2p} P̃ᵀ` cancel. -/
theorem Lattices.SeqDom.IsFull.compressL2_blockInvD_one (hG : G.LieInput) {S : SeqDom} {p : ℕ}
    (h : S.IsFull p) {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
    {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} (hlog : log 1 = 0) (aa : ℝ) :
    compressL2 hG ((blockInvD S hG inN log 1 aa Set.univ).restrictScalars ℝ) =
      (h.bptL2 hG).symm.toLinearEquiv.conj (LinearMap.averageInverseSq
        (compressL2 hG ((DeltaP S inN log 1 aa).restrictScalars ℝ))
        (seqComp (levelGaugeAverage hG (hS S) S.mT S.k inN log 1) p))⁻¹ʳ := by
  have hU := hasTransportsIn_one (G := G) (S := S) (inN := inN) hlog
  have hT := preservesLie_DeltaP hG LatticeKappa.isGField_one hU aa
  have hQ := preservesLie_Qpseq hG hU
  have hQs := preservesLie_QpseqStar hG hU
  have hGp := hT.cinv_piFun hG
  have hM : PreservesLie G (Mop (cinv (piFun hG (Site (SequenceAverages.N0 S)))
      (DeltaP S inN log 1 aa)) (Qpseq S inN log 1) (QpseqStar S inN log 1)) :=
    hQ.comp (hGp.comp (hGp.comp hQs))
  rw [blockInvD, piB_univ, Gp, piF0_univ_eq_piFun, compressL2_cinv_piFun hG hM,
    compressL2_Mop_cinv_piFun hG hT hQs, h.compressL2_Qpseq_one hG hlog,
    h.compressL2_QpseqStar_eq hG, h.siteAverageL2_one hG hlog]
  exact ringInverse_smul_comp_averageInverseSq _ _ (h.bptL2 hG).symm.toLinearEquiv
    (L_pow_ne_zero S _)

namespace WilsonLoop.ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "logM" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-- At `U = 1` the averages of the chain agree with upstream's holomorphic ones. -/
private theorem eventually_agreesWithHolomorphic_one :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ,
      (pairData (P.chainSeq n m j) P.r (N := N) 1 0 1).AgreesWithHolomorphic := by
  filter_upwards [eventually_le_pow_e G L L] with P hP n m j
  have hRM := (P.chainScales n m).two_mul_L_le_mul_pow (R := P.R)
    (by have := P.twentySeven_le_R; omega) hP
  have h := ((P.chainTorus n m).truncate j).agreeOnLayerCones_pairData P.isLogRadius hRM le_rfl
    (regAvgSmallConst_pos G P.isLogRadius.pos (P.chainScales n m).L_pos).le
    fun _ _ ↦ DomainSeq.hasSmallPlaquettes_one le_rfl
  rw [GField.toConfig_one, Config.cast_one] at h
  unfold PairConcrete.Data.AgreesWithHolomorphic chainSeq
  rw [DomainSeq.oldSeq_toSeqDom]
  exact h

/-- The real compression of `G_1` at `U = 1` and the current `0`, where it is `G = Δ_𝖺(1)⁻¹`, on
the torus sequence of the order `j`: `a₀²` times the inverse of `levelDeltaAOne`. -/
private theorem compressForm1L2_dirichletG1_one (P : ZeroCouplingSetting G L) {n j : ℕ}
    (hj : j ≤ n + 1) (m : ℕ)
    (ha : (pairData (P.chainSeq n m j) P.r (N := N) 1 0 1).AgreesWithHolomorphic) :
    compressForm1L2 h𝔤
        ((dirichletG1 (S := P.chainSeq n m j) h𝔤 Set.univ 1 0).restrictScalars ℝ) =
      (P.chainScales n m).spacing 0 ^ 2 • (P.levelDeltaAOne n m j)⁻¹ʳ := by
  have hlog : (Average.logU (1 : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = 0 := Average.logU_one
  have h0 := (P.chainScales n m).spacing_pos 0
  have hG := ha.dirichletG1_univ h𝔤 rfl rfl
  rw [show dirichletG1 (S := P.chainSeq n m j) h𝔤 Set.univ 1 0 = _ from hG,
    PairConcrete.Data.g1_eq_gs rfl, compressForm1L2_eq_compressL2]
  have h := compressL2_cinv_piFun h𝔤 (preservesLie_DeltaA_one h𝔤 (P.chainSeq n m j)
    (inN := Average.InBall P.r) hlog 1 (PairConcrete.aC_ne _))
  rw [← conj_Gs_univ] at h
  have hs : (((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaAOne n m j)⁻¹ʳ =
      (P.chainScales n m).spacing 0 ^ 2 • (P.levelDeltaAOne n m j)⁻¹ʳ := by
    rw [Ring.inverse_smul (inv_ne_zero (pow_ne_zero 2 h0.ne')), inv_inv]
  exact h.trans ((congrArg Ring.inverse
    (P.compressL2_DeltaA_oldSeq_one _ (P.isFull_chainSeq hj m))).trans hs)

/-- The real compression of `(QG_1Q^*)⁻¹` at `U = 1` and the current `0` on the torus sequence of
the order `j`: `a₀⁻²` times `(Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹`, read on the bonds of the layer. -/
private theorem compressL2_retainedLayerInverseL_one (P : ZeroCouplingSetting G L) {n j : ℕ}
    (hj : j ≤ n + 1) (m : ℕ)
    (ha : (pairData (P.chainSeq n m j) P.r (N := N) 1 0 1).AgreesWithHolomorphic) :
    compressL2 h𝔤 ((retainedLayerInverseL (S := P.chainSeq n m j) h𝔤 Set.univ 1
        (dirichletG1 (S := P.chainSeq n m j) h𝔤 Set.univ 1 0)).restrictScalars ℝ) =
      ((P.isFull_chainSeq hj m).lbondL2 h𝔤).symm.toLinearEquiv.conj
        (((P.chainScales n m).spacing 0 ^ 2)⁻¹ •
          (P.levelDeltaAOne n m j).blockFormInverse (seqComp (P.chainLevelStep n m 1) j)) := by
  have h0 := (P.chainScales n m).spacing_pos 0
  have hG := ha.retainedLayerInverseL_univ h𝔤 rfl rfl
  rw [show retainedLayerInverseL (S := P.chainSeq n m j) h𝔤 Set.univ 1
      (dirichletG1 (S := P.chainSeq n m j) h𝔤 Set.univ 1 0) = _ from hG,
    (P.isFull_chainSeq hj m).compressL2_blockFormInverse_one h𝔤 rfl rfl rfl
      Average.logU_one]
  refine congrArg _ ?_
  rw [← LinearMap.blockFormInverse_smul (inv_ne_zero (pow_ne_zero 2 h0.ne')),
    ← P.compressL2_DeltaA_oldSeq_one _ (P.isFull_chainSeq hj m)]
  exact congrArg _ (congrArg (seqComp · j) (P.levelStep_oldSeq_one (P.chainTorus n m)))

/-- The real compression of `(Q'G'²Q'^*)⁻¹` at `U = 1` on the torus sequence of the order `j`:
`a₀⁻⁴` times `(P̃ Δ'_𝖺(1)⁻² P̃ᵀ)⁻¹`, read on the points of the layer. -/
private theorem compressL2_blockInvD_chainSeq_one (P : ZeroCouplingSetting G L) {n j : ℕ}
    (hj : j ≤ n + 1) (m : ℕ)
    (ha : (pairData (P.chainSeq n m j) P.r (N := N) 1 0 1).AgreesWithHolomorphic) :
    compressL2 h𝔤 ((blockInvD (P.chainSeq n m j) h𝔤 (fun _ ↦ True) logM 1 1
        Set.univ).restrictScalars ℝ) =
      ((P.isFull_chainSeq hj m).bptL2 h𝔤).symm.toLinearEquiv.conj
        (((P.chainScales n m).spacing 0 ^ 4)⁻¹ • ((P.levelDeltaPOne n m j).averageInverseSq
          (seqComp (P.chainLevelGaugeAverage n m 1) j))⁻¹ʳ) := by
  have h0 := (P.chainScales n m).spacing_pos 0
  have hs := inv_ne_zero (pow_ne_zero 2 h0.ne')
  have hU : AgreeOnLayerCones (P.chainSeq n m j) (Average.InBall P.r) (fun _ ↦ True)
    Average.logU logM (1 : Config N _) := ha
  have he : blockInvD (P.chainSeq n m j) h𝔤 (fun _ ↦ True) logM 1 1 Set.univ =
      blockInvD (P.chainSeq n m j) h𝔤 (Average.InBall P.r) Average.logU 1 1 Set.univ := by
    rw [blockInvD, blockInvD, hU.Gp_eq, hU.Qpseq_eq, hU.QpseqStar_eq]
  have hc : ((((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaPOne n m j).averageInverseSq
      (seqComp (P.chainLevelGaugeAverage n m 1) j))⁻¹ʳ = ((P.chainScales n m).spacing 0 ^ 4)⁻¹ •
        ((P.levelDeltaPOne n m j).averageInverseSq
          (seqComp (P.chainLevelGaugeAverage n m 1) j))⁻¹ʳ := by
    rw [LinearMap.averageInverseSq_smul hs, Ring.inverse_smul (inv_ne_zero (mul_ne_zero hs hs))]
    rw [← mul_inv, ← pow_add, inv_inv]
  rw [he, (P.isFull_chainSeq hj m).compressL2_blockInvD_one h𝔤 Average.logU_one]
  refine congrArg _ (Eq.trans ?_ hc)
  exact congrArg₂ (fun T Q ↦ (LinearMap.averageInverseSq T (seqComp Q j))⁻¹ʳ)
    (P.compressL2_DeltaP_oldSeq_one _ (P.isFull_chainSeq hj m))
    (P.levelGaugeAverage_oldSeq_one (P.chainTorus n m))

/-- The block size of the regime is above the thresholds of the sums over the points of the
layers. -/
private theorem eventually_threshold_le (δ : ℝ) :
    ∀ᶠ P in regime G L, ∀ n m j : ℕ, let S := P.chainSeq n m j
      S.L ≤ S.R * S.L ^ S.mM ∧ summationR1 S.L (1 / 2) δ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by
  filter_upwards [eventually_le_pow_e G L L, eventually_le_pow_e G L ⌈summationR1 L (1 / 2) δ⌉₊]
    with P hL hR n m j
  have hS : L ^ P.e ≤ (P.chainSeq n m j).R * L ^ P.e :=
    Nat.le_mul_of_pos_left _ (P.chainSeq n m j).one_le_R
  exact ⟨hL.trans hS, (Nat.ceil_le.1 hR).trans (by exact_mod_cast hS)⟩

/-- A lower bound of a positive operator from an upper bound of its inverse, read through an
isometry and in other units: `a` is the fine spacing and `l a` that of the level. -/
private theorem sq_norm_le_of_inner_conj_ringInverse_le {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)
    {T : Module.End ℝ F} (hT : T.IsPositive) (hu : IsUnit T) {a l C : ℝ} (ha : 0 < a) (hl : 0 < l)
    {k : ℕ} (h : ∀ z, ⟪z, e.symm.toLinearEquiv.conj ((a ^ k)⁻¹ • T⁻¹ʳ) z⟫ ≤
      C * ((l * a) ^ k)⁻¹ * ‖z‖ ^ 2) (w : F) :
    l ^ k * ‖w‖ ^ 2 ≤ max C 1 * ⟪w, T w⟫ := by
  have h1 := h (e.symm w)
  have h2 : ⟪e.symm w, e.symm.toLinearEquiv.conj ((a ^ k)⁻¹ • T⁻¹ʳ) (e.symm w)⟫ =
      (a ^ k)⁻¹ * ⟪w, T⁻¹ʳ w⟫ := by
    rw [← real_inner_smul_right, ← e.symm.inner_map_map w]
    simp [LinearEquiv.conj_apply]
  rw [h2, e.symm.norm_map, mul_pow, mul_inv, ← mul_assoc, mul_right_comm, mul_comm (_ * _),
    mul_le_mul_iff_right₀ (inv_pos.2 (pow_pos ha k))] at h1
  have h3 := hT.sq_norm_le_mul_re_inner_of_ringInverse hu (C := max C 1 * (l ^ k)⁻¹) (x := w)
    (mul_pos (lt_max_of_lt_right one_pos) (inv_pos.2 (pow_pos hl k)))
    (h1.trans (by gcongr; exact le_max_left _ _))
  rw [mul_assoc, mul_left_comm] at h3
  exact (le_inv_mul_iff₀ (pow_pos hl k)).1 h3

/-- **`Δ_𝖺(1)` is bounded below in the units of the level** (Core `def:operators`(iv),
`thm:propagators`, `eq:unit-poincare`): there is a constant `C`, depending on `L` and `G` only, with
`‖x‖² ≤ C a_j² ⟨x, Δ_𝖺(1) x⟩`, `a_j = L^j`, for all the tori and all the levels `j ≤ n + 1`. In the
units in which `a_j = 1` the bound does not depend on the level. -/
theorem exists_eventually_sq_norm_le_inner_levelDeltaAOne [ConnectedSpace G.carrier] :
    ∃ C > (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m j : ℕ, j ≤ n + 1 →
      ∀ x : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)),
        ‖x‖ ^ 2 ≤ C * (L : ℝ) ^ (2 * j) * ⟪x, P.levelDeltaAOne n m j x⟫ := by
  obtain ⟨K, hK⟩ := exists_eventually_holdsAt_one (G := G) h𝔤 L
  let C := (N : ℝ) ^ 2 * (K.B * summationC1 L (1 / 2) K.δ)
  refine ⟨max C 1, lt_max_of_lt_right one_pos, ?_⟩
  filter_upwards [hK, eventually_agreesWithHolomorphic_one, eventually_threshold_le K.δ]
    with P hP ha hR n m j hj x
  have hLan := (K.holdsAt_one_iff h𝔤 _ 0).1 (hP (P.chainSeq n m j) rfl rfl)
  have h0 := (P.chainScales n m).spacing_pos 0
  have hLj := P.L_pow_pos (2 * j)
  have h := (P.isFull_chainSeq hj m).inner_compressForm1L2_le (hG := h𝔤)
    (hLan.greenBounds_dirichletG1 le_rfl one_pos one_pos le_rfl) K.B_nonneg K.δ_pos
    hLan.pairForm1_dirichletG1_symm (hR n m j).2 x
  rw [P.compressForm1L2_dirichletG1_one hj m (ha n m j)] at h
  have hsp : sp (P.chainSeq n m j).L (P.chainSeq n m j).k j =
      (L : ℝ) ^ j * (P.chainScales n m).spacing 0 := rfl
  rw [hsp] at h
  replace h : (P.chainScales n m).spacing 0 ^ 2 * ⟪x, (P.levelDeltaAOne n m j)⁻¹ʳ x⟫ ≤
      C * ((L : ℝ) ^ j * (P.chainScales n m).spacing 0) ^ 2 * ‖x‖ ^ 2 := by
    rw [← real_inner_smul_right]
    exact h
  refine (P.isPositive_levelDeltaAOne hj).sq_norm_le_mul_re_inner_of_ringInverse
    (P.isUnit_levelDeltaAOne hj)
    (mul_pos (lt_max_of_lt_right one_pos) hLj) ?_
  have h1 : ⟪x, (P.levelDeltaAOne n m j)⁻¹ʳ x⟫ ≤ C * (L : ℝ) ^ (2 * j) * ‖x‖ ^ 2 := by
    refine le_of_mul_le_mul_left (h.trans_eq ?_) (pow_pos h0 2)
    ring
  exact h1.trans (by gcongr; exact le_max_left _ _)

/-- **`Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ` is bounded below in the units of the level** (Core
`def:landau-operators`(iv), `thm:landau-operators`(iii)): there is a constant `C`, depending on `L`
and `G` only, with `a_j² ‖z‖² ≤ C ⟨z, Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ z⟩`, `a_j = L^j`, for all the tori and all the
levels `j ≤ n + 1`. -/
theorem exists_eventually_sq_norm_le_inner_averageCovariance_levelDeltaAOne
    [ConnectedSpace G.carrier] :
    ∃ C > (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m j : ℕ, j ≤ n + 1 →
      ∀ z : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m j)), (L : ℝ) ^ (2 * j) * ‖z‖ ^ 2 ≤
        C * ⟪z, (P.levelDeltaAOne n m j).averageCovariance (seqComp (P.chainLevelStep n m 1) j) z⟫
    := by
  obtain ⟨K, hK⟩ := exists_eventually_holdsAt_one (G := G) h𝔤 L
  let C := 8 * √N * K.B * summationC1 L (1 / 2) K.δ
  refine ⟨max C 1, lt_max_of_lt_right one_pos, ?_⟩
  filter_upwards [hK, eventually_agreesWithHolomorphic_one, eventually_threshold_le K.δ]
    with P hP ha hR n m j hj z
  have hL := ((K.holdsAt_one_iff h𝔤 _ 0).1
    (hP (P.chainSeq n m j) rfl rfl)).layerKernelBounds_dirichletG1
  have hT := P.isPositive_levelDeltaAOne hj (m := m)
  have h := (P.isFull_chainSeq hj m).inner_compressL2_retainedLayerInverseL_le (hG := h𝔤) hL
    K.B_nonneg K.δ_pos (hR n m j).1 (hR n m j).2
  rw [P.compressL2_retainedLayerInverseL_one hj m (ha n m j)] at h
  rw [pow_mul']
  exact sq_norm_le_of_inner_conj_ringInverse_le ((P.isFull_chainSeq hj m).lbondL2 h𝔤)
    (hT.averageCovariance _) (hT.isUnit_averageCovariance
      (P.isUnit_levelDeltaAOne hj)
      (P.surjective_seqComp_chainLevelStep_one m hj))
    ((P.chainScales n m).spacing_pos 0) (P.L_pow_pos j) h z

/-- **`P̃ Δ'_𝖺(1)⁻² P̃ᵀ` is bounded below in the units of the level** (Core `def:operators`(iii),
`thm:propagators`(vii)): there is a constant `C`, depending on `L` and `G` only, with
`a_j⁴ ‖z‖² ≤ C ⟨z, P̃ Δ'_𝖺(1)⁻² P̃ᵀ z⟩`, `a_j = L^j`, for all the tori and all the levels
`j ≤ n + 1`. -/
theorem exists_eventually_sq_norm_le_inner_averageInverseSq_levelDeltaPOne
    [ConnectedSpace G.carrier] :
    ∃ C > (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m j : ℕ, j ≤ n + 1 →
      ∀ z : LieSpace.L2 h𝔤 (Site (P.levelSize n m j)), (L : ℝ) ^ (4 * j) * ‖z‖ ^ 2 ≤
        C * ⟪z, (P.levelDeltaPOne n m j).averageInverseSq
          (seqComp (P.chainLevelGaugeAverage n m 1) j) z⟫ := by
  obtain ⟨δ, hδ, B, hB, Mc, hK⟩ := exists_hasBlockInverseKernelBound_one (G := G) h𝔤 L
  let C := √N * B * summationC1 L (1 / 2) δ
  refine ⟨max C 1, lt_max_of_lt_right one_pos, ?_⟩
  filter_upwards [eventually_le_pow_e G L Mc, eventually_agreesWithHolomorphic_one,
    eventually_threshold_le δ] with P hP ha hR n m j hj z
  have hT : (P.levelDeltaPOne n m j).IsSymmetric :=
    (isPositive_constraintLaplacian (P.aseq_div_L_pow_pos j).le).isSymmetric
  have h := (P.isFull_chainSeq hj m).inner_compressL2_blockInvD_le (hG := h𝔤)
    (hK (P.chainSeq n m j) (P.chainScales_L n m) hP) hB hδ (hR n m j).2
  rw [P.compressL2_blockInvD_chainSeq_one hj m (ha n m j)] at h
  rw [pow_mul']
  exact sq_norm_le_of_inner_conj_ringInverse_le ((P.isFull_chainSeq hj m).bptL2 h𝔤)
    (hT.isPositive_averageInverseSq _) (hT.isUnit_averageInverseSq (P.isUnit_levelDeltaPOne n m j)
      (P.surjective_seqComp_chainLevelGaugeAverage_one hj))
    ((P.chainScales n m).spacing_pos 0) (P.L_pow_pos j) h z

end WilsonLoop.ZeroCouplingSetting

end CoreLean
