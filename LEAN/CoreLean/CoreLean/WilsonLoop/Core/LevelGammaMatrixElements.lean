module

public import CoreLean.WilsonLoop.Core.LandauLinePairDomain
public import CoreLean.WilsonLoop.Core.LevelBlockOperators
public import CoreLean.WilsonLoop.Core.UnitFormAnalytic
public import CoreLean.WilsonLoop.Core.UnitLatticePairBound

/-!
# The matrix elements of `Γ` of the levels as real parts of upstream's matrix `GamV`

The proof of Supplement `S-lem:top-taylor`(ii) reads the operators at the complex pairs
`(U(τ), J(τ))` of the complex lines `U(τ) = e^{ia₀A(τ)}`: the pair is regular, "composed with the
holomorphic map `τ ↦ (A(τ), J(τ))`, the operators are holomorphic in `τ` with these bounds", and
"the test of Schur ... gives `‖X^{[n]}‖ ≤ Cβ_n`, uniformly in `k`".  This file supplies, at the
levels of the tori of the chain, the three facts the method needs about the form
`Γ = C^* Δ^{(j)} C` of the unit lattice (`ZeroCouplingSetting.levelGammaOperator`; Core
`thm:unit-lattice`(ii), (iii)):

* the pairs `(A(τ), J(e^{ia₀A(τ)}))` of the complex lines `A(τ)` of the configuration in the
  Landau gauge (`IsLandauLine`) lie in the domain of `thm:unit-lattice`(iii) about the trivial
  configuration on a disc of a radius uniform in the torus, the level and the step
  (`ZeroCouplingSetting.exists_forall_isLandauLine_mem_pairDomain`);
* upstream's matrix of `Γ` at the pair `(A, J(e^{ia₀A}))` of a complex form `A`
  (`ZeroCouplingSetting.levelGamV`) is holomorphic in `A` and bounded on `ℓ²`, uniformly in the
  torus, the level and the step, at the pairs of that domain
  (`ZeroCouplingSetting.exists_analyticAt_levelGamV_and_norm_le`);
* along a complex line `A(τ)` of the configuration in the Landau gauge (`IsLandauLine`), at the
  real `t` near `0`, the matrix elements of `Γ(tB)` between the vectors `δ_b e_a` of the
  orthonormal basis of `ℓ²(𝖻^*(𝕋), 𝔤)` are the real parts of the entries of `levelGamV (A t)`
  (`ZeroCouplingSetting.eventually_inner_single_levelGammaOperator_single_eq_re_levelGamV`).

## Main definitions

* `ZeroCouplingSetting.levelGamV`: upstream's matrix `GamV` of the level at the pair of a form;
  `levelGamV_apply`.

## Main statements

* `WilsonLoop.inner_single_conj_single`: the matrix elements of an operator on `ℓ²(T, F)` between
  the functions supported at one point are the matrix elements of its kernels (`blockKernel`);
  `blockKernel_congr_of_eq`: the kernels of a family of operators indexed by sets, on equal sets.
* `ZeroCouplingSetting.exists_forall_isLandauLine_mem_pairDomain`.
* `ZeroCouplingSetting.exists_analyticAt_levelGamV_and_norm_le`.
* `ZeroCouplingSetting.eventually_inner_single_levelGammaOperator_single_eq_re_levelGamV`.

## Implementation notes

* **The indices.**  Upstream's indices `IdxO` are the bonds of `bStarOL` of the step with the
  basis vectors of `𝔤`; the bonds of `𝖻^*(𝒪) ∩ Λ^{(n)}_b` lie in `bStarOL` after the transport to
  upstream's lattice (`DomainSeq.cast_mem_bStarOL_iff`), so that the coordinates have indices in
  `IdxO` (`DomainSeq.starIdx`).
* **The pairs.**  `levelGamV` is the function of `exists_analyticAt_GamV_of_isStepSequence` at the
  pairs `(A, J(e^{ia₀A}))`, with the trivial base configuration `oneC`; the pairs of the complex
  lines are of this form (`IsLandauLine.mem_pairDomain`).

## References

* Supplement `S-lem:top-taylor`(ii).
* Core `thm:unit-lattice`(ii), (iii), `def:unit-form`(iii), `def:unit-walks`(iii),
  `def:regular-pairs`.
-/

@[expose] public section

open Filter Metric
open scoped Topology RealInnerProductSpace Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The matrix elements of an operator on `ℓ²` and its kernels -/

namespace WilsonLoop

section Kernel

variable {T F : Type*} [Fintype T] [DecidableEq T] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- **The matrix elements of an operator on `ℓ²(T, F)` between functions supported at one point
are the matrix elements of its kernels**: for an operator `K` on the functions `T → F`, read on
`PiLp 2 (fun _ : T ↦ F)`, `⟪δ_b X, K δ_{b'} Y⟫ = ⟪X, 𝒦(b, b') Y⟫` (`blockKernel`). -/
theorem inner_single_conj_single (K : Module.End ℝ (T → F)) (b b' : T) (X Y : F) :
    ⟪PiLp.single 2 b X, (WithLp.linearEquiv 2 ℝ (T → F)).symm.conj K (PiLp.single 2 b' Y)⟫ =
      ⟪X, blockKernel K b b' Y⟫ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single b (fun c _ hc ↦ by simp [hc]) (by simp)]
  simp [LinearEquiv.conj_apply]

omit [Fintype T] [DecidableEq T] in
/-- **The kernels of a family of operators indexed by sets agree on equal sets**: for operators
`K T` on the functions `T → F` indexed by the finite sets `T`, at `T = T'` the kernels of `K T` and
`K T'` agree at the same points.  This transports the kernels of an operator on a set which is
only propositionally equal to the set of a statement. -/
theorem blockKernel_congr_of_eq {α : Type*} [DecidableEq α]
    (K : ∀ T : Finset α, Module.End ℝ (T → F))
    {T T' : Finset α} (h : T = T') (b b' : T) :
    blockKernel (K T) b b' = blockKernel (K T') ⟨b, h ▸ b.2⟩ ⟨b', h ▸ b'.2⟩ := by
  subst h
  rfl

end Kernel

/-- **The operator `Γ` of the data on `ℓ²(𝖻^*)` is the operator `Γ_T` of its form at `T = 𝖻^*`**
(Core, `def:unit-walks`(iii)): `UnitFormData.starGamma` is `unitGamma` of the form of the data
with its projection (`UnitFormData.forms`), read on `PiLp 2`. -/
theorem UnitFormData.starGamma_eq_conj_unitGamma [NeZero N] {G : GaugeGroup N}
    (hG : G.LieInput) {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m) :
    d.starGamma hG = (WithLp.linearEquiv 2 ℝ _).symm.conj
      (unitGamma hG (d.forms hG) d.sets.starBonds) :=
  rfl

end WilsonLoop

/-! ### Upstream's matrix of `Γ` at the pairs of the levels -/

namespace WilsonLoop.ZeroCouplingSetting

open RelativeAverage RetainedUnit MultiscaleAverages SequenceAverages _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The level `j` of the sequence of the level `j + 1` is the unit lattice of `T^{(j+1)}`
(`DomainSeq.nn_toSeqDom_eq_L_mul_cellNum`). -/
theorem nn_levelSeqDom_eq_L_mul_cellNum {n m j : ℕ} (hj : j ≤ n) :
    nn (hS (P.levelSeqDom n m j hj)) (P.levelSeqDom n m j hj).mT (P.levelSeqDom n m j hj).k j =
      (P.chainScales n m).L * (P.chainScales n m).cellNum (j + 1) :=
  DomainSeq.nn_toSeqDom_eq_L_mul_cellNum _ (Nat.succ_le_succ hj)

/-- **Upstream's matrix of `Γ` of the level `j + 1` at the pair of a form** (Core,
`thm:unit-lattice`(iii), `def:unit-walks`(iii)): upstream's matrix `GamV` of the form
`C^* Δ^{(j)} C` on the functions on `𝖻^*(𝕋)` (the bonds `bStarOL` of the whole torus), on the old
sequence of the step `j` of the sequence of the level (`levelSeqDom`), at the pair
`(e^{ia₀A}, J(e^{ia₀A}))` of a form `A` of the fine lattice with values in `𝔤^c`, with
`V^{(j)} = M^j(e^{ia₀A})` and the Dirichlet domain the torus: the function of
`exists_analyticAt_GamV_of_isStepSequence` at the pair `(A, J(e^{ia₀A}))` of the domain about the
trivial configuration.  At the real `t` near `0` and the form `A(t)` of a complex line, the real
parts of its entries are the matrix elements of `Γ(tB)`
(`eventually_inner_single_levelGammaOperator_single_eq_re_levelGamV`). -/
def levelGamV (n m : ℕ) (j : Fin (n + 1))
    (A : Form1 N (SequenceAverages.N0 (P.levelSeqDom n m j j.is_le))) :
    Matrix (IdxO G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le) j
        ((P.chainScales n m).emb '' (Finset.univ : Finset (Site (P.chainScales n m).size))))
      (IdxO G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le) j
        ((P.chainScales n m).emb '' (Finset.univ : Finset (Site (P.chainScales n m).size)))) ℂ :=
  GamV G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le) j Set.univ
    (AverageHolo.moveC oneC (PairConcrete.aC (oldSeq (P.levelSeqDom n m j j.is_le) j) • A))
    (current (PairConcrete.aC (oldSeq (P.levelSeqDom n m j j.is_le) j)) G.lieInput_of_compactSpace
      (AverageHolo.moveC oneC (PairConcrete.aC (oldSeq (P.levelSeqDom n m j j.is_le) j) • A)))
    (Vq (hS (P.levelSeqDom n m j j.is_le)) (P.levelSeqDom n m j j.is_le).mT
      (P.levelSeqDom n m j j.is_le).k
      (AverageHolo.moveC oneC (PairConcrete.aC (oldSeq (P.levelSeqDom n m j j.is_le) j) • A)) j)
    ((P.chainScales n m).emb '' (Finset.univ : Finset (Site (P.chainScales n m).size)))

/-- The entries of `levelGamV`: those of upstream's `GamV` at the pair `(A, J(e^{ia₀A}))`. -/
theorem levelGamV_apply (n m : ℕ) (j : Fin (n + 1))
    (A : Form1 N (SequenceAverages.N0 (P.levelSeqDom n m j j.is_le)))
    (i i' : IdxO G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le) j
      ((P.chainScales n m).emb '' (Finset.univ : Finset (Site (P.chainScales n m).size)))) :
    P.levelGamV n m j A i i' =
      GamV G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le) j Set.univ
        (AverageHolo.moveC oneC (PairConcrete.aC (oldSeq (P.levelSeqDom n m j j.is_le) j) • A))
        (current (PairConcrete.aC (oldSeq (P.levelSeqDom n m j j.is_le) j))
          G.lieInput_of_compactSpace
          (AverageHolo.moveC oneC (PairConcrete.aC (oldSeq (P.levelSeqDom n m j j.is_le) j) • A)))
        (Vq (hS (P.levelSeqDom n m j j.is_le)) (P.levelSeqDom n m j j.is_le).mT
          (P.levelSeqDom n m j j.is_le).k
          (AverageHolo.moveC oneC (PairConcrete.aC (oldSeq (P.levelSeqDom n m j j.is_le) j) • A)) j)
        ((P.chainScales n m).emb '' (Finset.univ : Finset (Site (P.chainScales n m).size))) i i' :=
  rfl

/-- **Upstream's matrix of `Γ` of the levels is holomorphic and bounded on the domain of
`thm:unit-lattice`(iii)** (Core `thm:unit-lattice`(ii), (iii)): for a compact connected `G` there
are numbers `a > 0` and `W ≥ 0`, depending on `L` and `G` only, such that in the regime, at every
level `j + 1 ≤ n + 1` of every torus `𝕋_m` of the chain, at every form `A` whose pair
`(A, J(e^{ia₀A}))` lies in the domain `PairDomain 1 a` of the old sequence of the step `j`, the
entries of `levelGamV A` are holomorphic in `A` at `A` and `‖levelGamV A‖ ≤ W` on `ℓ²`.

This is `RetainedUnit.exists_analyticAt_GamV_of_isStepSequence` and
`RetainedUnit.exists_l2_opNorm_GamV_le_of_isStepSequence` at the trivial configuration
(`RetainedGauge.regular_oneC`) of the sequence of the level, which is upstream's step in the
regime (`DomainSeq.isStepSequence_toSeqDom`); the pair is holomorphic in `A`
(`AverageHolo.analyticAt_moveC_apply`, `analyticAt_current`). -/
theorem exists_analyticAt_levelGamV_and_norm_le [ConnectedSpace G.carrier] :
    ∃ a > (0 : ℝ), ∃ W ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ (n m : ℕ) (j : Fin (n + 1))
      (A : Form1 N (SequenceAverages.N0 (P.levelSeqDom n m j j.is_le))),
      (A, current (PairConcrete.aC (oldSeq (P.levelSeqDom n m j j.is_le) j))
          G.lieInput_of_compactSpace (AverageHolo.moveC oneC
            (PairConcrete.aC (oldSeq (P.levelSeqDom n m j j.is_le) j) • A))) ∈
        PairDomain G.lieInput_of_compactSpace (oldSeq (P.levelSeqDom n m j j.is_le) j) oneC a →
      (∀ i i', AnalyticAt ℂ (fun A ↦ P.levelGamV n m j A i i') A) ∧ ‖P.levelGamV n m j A‖ ≤ W := by
  obtain ⟨a₁, ha₁, Mc₁, -, Hhol⟩ :=
    exists_analyticAt_GamV_of_isStepSequence G.lieInput_of_compactSpace (G := G) L
  obtain ⟨a₂, ha₂, W, hW, Mc₂, -, Hbd⟩ :=
    exists_l2_opNorm_GamV_le_of_isStepSequence G.lieInput_of_compactSpace (G := G) L
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, W, hW, ?_⟩
  filter_upwards [eventually_regime_iff.2 ⟨1, one_pos, max Mc₁ Mc₂, fun P _ h ↦ h⟩]
    with P hMc n m j A hA
  have hk : (j : ℕ) + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ j.is_le
  set D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1) hk
  have hΩ : D.Ω (j + 2) = ∅ := DomainSeq.torus_Ω_of_lt (Nat.lt_succ_self _)
  have hreg := RetainedGauge.regular_oneC (P.levelSeqDom n m j j.is_le)
    G.lieInput_of_compactSpace 0 le_rfl
  have hM : (((P.levelSeqDom n m j j.is_le).L ^ (P.levelSeqDom n m j j.is_le).mM : ℕ) : ℝ) * 0 ≤
      min a₁ a₂ := by
    rw [mul_zero]
    exact (lt_min ha₁ ha₂).le
  refine ⟨fun i i' ↦ ?_, ?_⟩
  · have hf := Hhol _ rfl (D.isStepSequence_toSeqDom hk hΩ (le_of_max_le_left hMc)
      P.twentySeven_le_R) oneC le_rfl hreg hM (min_le_left _ _) _ hA _ i i'
    have hq : AnalyticAt ℂ (fun A : Form1 N (SequenceAverages.N0 (P.levelSeqDom n m j j.is_le)) ↦
        (A, current (PairConcrete.aC (oldSeq (P.levelSeqDom n m j j.is_le) j))
          G.lieInput_of_compactSpace (AverageHolo.moveC oneC
            (PairConcrete.aC (oldSeq (P.levelSeqDom n m j j.is_le) j) • A)))) A :=
      analyticAt_id.prod (analyticAt_current _ _ fun μ x ↦
        AverageHolo.analyticAt_moveC_apply (fun _ _ ↦ analyticAt_const)
          (analyticAt_id.fun_const_smul (c := _)) μ x)
    exact (hf.comp_of_eq hq rfl).congr
      (Eventually.of_forall fun A' ↦ (P.levelGamV_apply n m j A' i i').symm)
  · exact Hbd _ rfl (D.isStepSequence_toSeqDom hk hΩ (le_of_max_le_right hMc) P.twentySeven_le_R)
      oneC le_rfl hreg (hM.trans (min_le_min_left _ le_rfl)) (min_le_right _ _) _ hA _

/-- **The pairs of the complex lines lie in the domain of `thm:unit-lattice`(iii) on a uniform
disc** (Supplement `S-lem:top-taylor`(ii): the pair `(U(τ), J(τ))` is regular for
`|τ| ≤ ρ₀/‖b‖`): for `ρ₀ > 0`, `B₆ ≥ 0` and `a > 0` there is a radius `0 < ρ ≤ ρ₀`, depending on
them and on `N` only, such that for every complex line `A(τ)` through a field `B` with
`‖B‖_∞ ≤ 1`, on the disc of radius `ρ₀` with the constant `B₆` (`IsLandauLine`), at every level
`j + 1 ≤ n + 1` and every `|τ| < ρ`, the pair `(A(τ), J(e^{ia₀A(τ)}))` lies in `PairDomain 1 a`
of the old sequence of the step `j`: `ε = B₆|τ|‖B‖_∞ ≤ B₆ρ` is small enough for
`IsLandauLine.mem_pairDomain`. -/
theorem exists_forall_isLandauLine_mem_pairDomain {ρ₀ B₆ a : ℝ} (hρ₀ : 0 < ρ₀) (hB₆ : 0 ≤ B₆)
    (ha : 0 < a) :
    ∃ ρ > (0 : ℝ), ρ ≤ ρ₀ ∧ ∀ (P : ZeroCouplingSetting G L) (n m : ℕ)
      {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace}
      {A : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))}, ‖B‖ ≤ 1 →
      P.IsLandauLine n m B ρ₀ B₆ A → ∀ (j : ℕ) (hj : j ≤ n), ∀ τ ∈ ball (0 : ℂ) ρ,
        (A τ, current (PairConcrete.aC (oldSeq (P.levelSeqDom n m j hj) j))
          G.lieInput_of_compactSpace (AverageHolo.moveC oneC
            (PairConcrete.aC (oldSeq (P.levelSeqDom n m j hj) j) • A τ))) ∈
        PairDomain G.lieInput_of_compactSpace (oldSeq (P.levelSeqDom n m j hj) j) oneC a := by
  obtain ⟨ρ, hρ, hρ₀', h⟩ := exists_radius_landauLine N hρ₀ hB₆ ha
  refine ⟨ρ, hρ, hρ₀', fun P n m B A hB hA j hj τ hτ ↦ ?_⟩
  obtain ⟨hε, hεa⟩ := h τ hτ ‖B‖ (norm_nonneg _) hB
  exact hA.mem_pairDomain hj (ball_subset_ball hρ₀' hτ) hε hεa

/-- **Along a complex line, the matrix elements of `Γ` are the real parts of the entries of
`levelGamV`** (Core `def:unit-form`(iii), `def:unit-walks`(iii); Supplement `S-lem:top-taylor`(ii):
the operators at `U(τ)` are those of the unit lattice at the pair `(U(τ), J(τ))`): in the regime, on
every torus `𝕋_m` of the chain, at every level `j + 1 ≤ n + 1`, for a
complex line `A(τ)` through `B` (`IsLandauLine`), at the real `t` near `0`, the matrix element
`⟪δ_b e_a, Γ(tB) δ_{b'} e_{a'}⟫` of the form of the level at `U(tB)` between the vectors of the
orthonormal basis of `ℓ²(𝖻^*(𝕋), 𝔤)` is the real part of the entry of `levelGamV (A t)` at
upstream's indices `(b, a)`, `(b', a')`.

At the real `t` near `0` the configuration `U(tB)` is the gauge field `e^{ia₀A(t)}`
(`IsLandauLine.eventually_chainLandauConfig_eq`, `eventually_isGField_chainLandauConfig`), near
`U(0) = 1 ∈ 𝔘(0)`, and the entries of the kernels of `Γ` are the real parts of those of `GamV`
there (`DomainSeq.exists_eventually_inner_blockKernel_unitGamma_stepData_eq_re_GamV`). -/
theorem eventually_inner_single_levelGammaOperator_single_eq_re_levelGamV :
    ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ (j : Fin (n + 1))
        {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace}
        {ρ B₆ : ℝ} {A : ℂ → Form1 N (SequenceAverages.N0 (P.levelSeqDom n m n le_rfl))},
        P.IsLandauLine n m B ρ B₆ A →
      ∀ᶠ t : ℝ in 𝓝 0, ∀ (b b' : (P.levelSets n m j j.is_le).starBonds)
        (i i' : IdxO G.lieInput_of_compactSpace (P.levelSeqDom n m j j.is_le) j
          ((P.chainScales n m).emb '' (Finset.univ : Finset (Site (P.chainScales n m).size)))),
        i.1.1 = (b.1.1, b.1.2.cast (P.nn_levelSeqDom_eq_L_mul_cellNum j.is_le).symm) →
        i'.1.1 = (b'.1.1, b'.1.2.cast (P.nn_levelSeqDom_eq_L_mul_cellNum j.is_le).symm) →
        ⟪PiLp.single 2 b (LieSpace.hsOrthonormalBasis G.lieInput_of_compactSpace i.2),
          P.levelGammaOperator n m j (t • B)
            (PiLp.single 2 b' (LieSpace.hsOrthonormalBasis G.lieInput_of_compactSpace i'.2))⟫ =
          (P.levelGamV n m j (A t) i i').re := by
  filter_upwards [eventually_regime_iff.2 ⟨1, one_pos, L, fun P _ h ↦ h⟩]
    with P hL n m j B ρ B₆ A hline
  obtain ⟨a, ha, hre⟩ := DomainSeq.exists_eventually_inner_blockKernel_unitGamma_stepData_eq_re_GamV
    P.isLogRadius G.lieInput_of_compactSpace L
  have hk : (j : ℕ) + 1 ≤ (P.chainScales n m).k := Nat.succ_le_succ j.is_le
  set D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1) hk
  have hΩ : D.Ω (j + 2) = ∅ := DomainSeq.torus_Ω_of_lt (Nat.lt_succ_self _)
  -- the configurations `U(tB)` along the line, as gauge fields near `t = 0`
  set Uc : ℝ → Config N (P.chainScales n m).size := fun t ↦ P.chainLandauConfig n m (t • B)
  have hl : Tendsto (fun t : ℝ ↦ t • B) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) 0 0 (by simp)
  have hU : Tendsto Uc (𝓝 0) (𝓝 1) :=
    ((P.analyticAt_chainLandauConfig n m).tendsto (P.chainLandauConfig_zero n m)).comp hl
  obtain ⟨V, hVU, hV⟩ := GField.exists_tendsto_of_eventually_isGField (V₀ := 1)
    hU (hl.eventually (P.eventually_isGField_chainLandauConfig n m))
  have hV0 : V 0 = 1 := GField.toConfig_injective
    (hVU.self_of_nhds.trans (by simp [Uc]))
  have hVc : GField.ContinuousFamilyAt V 0 :=
    GField.continuousFamilyAt_iff_continuousAt.2 (by rwa [ContinuousAt, hV0])
  have hV0reg : SupportField.restrict Finset.univ (V 0) ∈
      regularFields D Finset.univ G.lieInput_of_compactSpace 0 := by
    rw [hV0]
    exact one_mem_regularFields le_rfl
  have hMα : (((P.chainScales n m).L ^ P.e : ℕ) : ℝ) * 0 < a := by
    rw [mul_zero]
    exact ha
  have hT : (P.levelSets n m j j.is_le).starBonds =
      (P.chainScales n m).unitStarBondsIn j hk (D.Ω (j + 1)) Finset.univ := by
    rw [Scales.unitStarBondsIn_univ]
    exact DomainSeq.starBonds_stepCoordinateSets _ _ _
  -- at the real `t` near `0`
  filter_upwards [hre rfl D hk P.twentySeven_le_R hL hΩ le_rfl hMα hV0reg hVc, hVU,
    hline.eventually_chainLandauConfig_eq] with t ht hVt hlt b b' i i' hi hi'
  -- the matrix element is the entry of the kernel of `Γ_T` of the data of the step at `U(tB)`
  -- (`UnitFormData.starGamma` is the operator `Γ_T` of the form of the data, read on `ℓ²`)
  rw [levelGammaOperator, UnitFormData.starGamma_eq_conj_unitGamma]
  refine (inner_single_conj_single (unitGamma G.lieInput_of_compactSpace
    ((P.levelUnitData n m j j.is_le (Uc t)).forms G.lieInput_of_compactSpace)
    (P.levelSets n m j j.is_le).starBonds) b b' _ _).trans ?_
  rw [blockKernel_congr_of_eq (fun T ↦ unitGamma G.lieInput_of_compactSpace
    ((P.levelUnitData n m j j.is_le (Uc t)).forms G.lieInput_of_compactSpace) T) hT]
  -- the data of the step at `U(tB)` and its current
  have hd : P.levelUnitData n m j j.is_le (Uc t) = D.stepData P.r j hk (V t).toConfig
      (current ((P.chainScales n m).spacing 0 : ℂ) G.lieInput_of_compactSpace (Uc t)) := by
    rw [hVt]
    rfl
  rw [hd, ht _ Finset.univ _ _ i i' hi hi', D.cast_current_spacing_zero]
  -- at the gauge field `e^{ia₀A(t)}`
  have hUt : Uc t = (AverageHolo.moveC oneC (PairConcrete.aC (P.levelSeqDom n m n le_rfl) •
      A t)).cast (P.size_eq_N0_levelSeqDom le_rfl).symm := hlt
  rw [hVt, hUt, Config.cast_cast, Config.cast_cast]
  -- the entry of `levelGamV` at `A t`, up to `averaged = Vq` (`RetainedGauge.averaged_eq_Vq`), the
  -- spacing `a₀` of the levels (the same at every level, `RetainedUnit.aC_oldSeq`) and the
  -- transports between the equal fine lattices of the levels, all definitional; upstream's
  -- statements mix the lattices of a sequence and of its old sequence, so that the goal is closed
  -- by unfolding, not by rewriting
  exact congrArg Complex.re (P.levelGamV_apply n m j (A t) i i').symm

end WilsonLoop.ZeroCouplingSetting

end CoreLean
