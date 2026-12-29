module

public import CoreLean.WilsonLoop.Core.CriticalPathLinear
public import CoreLean.WilsonLoop.Core.FineMinimiserCritical
public import CoreLean.WilsonLoop.Core.LevelLiftDerivative
public import CoreLean.WilsonLoop.Core.LevelMinimiserData
public import CoreLean.WilsonLoop.Core.LinearAverageOne

/-!
# The derivative of the fine lift: the constraint and the criticality

The derivative `D B'_0(0)` of the fine lift `B'_0(B) = (1/i) log U_{n+1}(e^{iB})` is, in the source,
`a₀ H_{n+1} - dΩ` (Supplement `S-lem:level-lift`(ii)), with `H_{n+1} B` a minimiser of
`⟨∂A, ∂A⟩` under `Q_{n+1} A = B` (`S-lem:alias-summability`(i)).  This file gives the two
properties of `D B'_0(0)` which characterise it up to a gradient
(`Scales.exists_eq_minimiserField_add_bondGradient`):

* **the constraint**: the moved minimiser has the data `e^{iB}` on the layer `n + 1`
  (`ZeroCouplingSetting.eventually_fieldAverage_levelMinimiserField`, Core `def:minimal`, in
  `Core/LevelMinimiserData.lean`), so the lift to the level `n + 1` is the identity near `0`
  (`levelLift_last_eventuallyEq`), and the
  derivative of the lift (`exists_hasFDerivAt_levelLift`) gives
  `(L^{n+1} Q_{n+1} - dΛ) ∘ D B'_0(0) = id` (`exists_levelAverage_comp_fderiv_fineLift_eq`);
* **the criticality**: `⟨∂ D B'_0(0) B, ∂δ⟩ = 0` for every `δ` with `Q_{n+1} δ = 0`
  (`curvaturePairing_fderiv_fineLift_eq_zero`), the linearised Euler–Lagrange equation of the
  moved minimiser: `U_{n+1}(e^{itB})` is critical for `t` near `0`
  (`ZeroCouplingSetting.eventually_criticalField_levelMinimiser`), and the derivative at `0` of a
  path of critical fields through `1` is critical for the linearised problem
  (`curvaturePairing_eq_zero_of_hasDerivAt_criticalField`), whose constraint `Q(1)` annihilates
  the fields with `Q_{n+1} δ = 0` (`DomainSeq.Qseq_oneC_eq_zero_of_levelAverage_eq_zero`).

## Main statements

* `ZeroCouplingSetting.eventually_criticalField_levelMinimiser`: `U_{j+1}(e^{iB})` is critical
  for `B` near `0`.
* `ZeroCouplingSetting.levelLift_last_eventuallyEq`: `B'_{n+1}(B) = B` near `0`.
* `exists_levelAverage_comp_fderiv_fineLift_eq`: `(L^{n+1} Q_{n+1} - dΛ) ∘ D B'_0(0) = id`.
* `ZeroCouplingSetting.curvaturePairing_fderiv_eq_zero_of_criticalField`: the derivative of every
  lift `f` with `f(0) = 0` and `e^{if(B)}` critical near `0` takes its values among the critical
  fields of `Q_{n+1}`.
* `curvaturePairing_fderiv_fineLift_eq_zero`: so does `D B'_0(0)`.
* `ZeroCouplingSetting.four_mul_L_le_R_mul_L_pow_mM_chainTorus`,
  `ZeroCouplingSetting.two_le_mT_chainTorus`,
  `ZeroCouplingSetting.four_mul_hS_add_four_le_nn_chainTorus`: the torus sequences of the chain
  satisfy the size hypotheses of upstream's bounds on the averages.

## References

* Supplement `S-lem:level-lift`(ii), `S-lem:alias-summability`(i).
* Core `def:minimal`, `thm:minimiser`(i),(ii), `lem:current-expansion`, `thm:background-field`.
-/

@[expose] public section

open Filter Finset LinearMap
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The moved minimiser is critical** (Core `thm:minimiser`(ii), `def:minimal`(i)): on a torus
of the chain, at every level `j + 1 ≤ n + 1`, for `B` near `0`,
`U_{j+1}(e^{iB})` read on the fine lattice of the torus sequence is a critical field of upstream's
variational problem (`RetainedVariational.CriticalField`): it is the background of a step
(`exists_eventually_isStepSetting_levelStepPoint`), which is critical
(`DomainSeq.IsStepSetting.criticalField_stepBackground`). -/
theorem eventually_criticalField_levelMinimiser {n m j : ℕ} (hj : j ≤ n) :
    ∀ᶠ B in 𝓝 0, RetainedVariational.CriticalField
      (P.levelTorus n m j hj).toSeqDom G.lieInput_of_compactSpace
      ((P.levelMinimiser n m j hj B).cast (DomainSeq.size_eq_N0 _)) := by
  obtain ⟨ε, hεa, hset⟩ := P.exists_eventually_isStepSetting_levelStepPoint hj
  filter_upwards [hset] with B hB
  exact DomainSeq.IsStepSetting.criticalField_stepBackground hB P.le_pow_e hεa
    (TransportRule.mean (P.chainScales n m) P.isLogRadius G.lieInput_of_compactSpace)

/-- **The lift to the level `n + 1` is the identity near `0`**: on a torus of the chain,
`B'_{n+1}(B) = (1/i) log M^{n+1}(U_{n+1}(e^{iB})) = (1/i) log e^{iB} = B`
for `B` near `0` (`eventually_fieldAverage_levelMinimiserField`, `LieSpace.logChart_expChart`). -/
theorem levelLift_last_eventuallyEq (n m : ℕ) :
    P.levelLift n m (Fin.last n) =ᶠ[𝓝 0] id := by
  have hball : ∀ c : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)),
      ∀ᶠ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace in 𝓝 0, ‖LieSpace.val (B c)‖ < Real.pi := fun c ↦
    (LieSpace.continuous_norm_val_apply c).continuousAt.eventually_lt continuousAt_const
      (by simpa using Real.pi_pos)
  filter_upwards [P.eventually_fieldAverage_levelMinimiserField le_rfl,
    eventually_all.2 hball] with B hB hπ
  funext c
  rw [levelLift_apply]
  exact (congrArg _ (hB c.1 c.2)).trans (LieSpace.logChart_expChart (hπ c))

/-- **The torus sequence of the chain has `RM ≥ 4L`**, a hypothesis of upstream's bounds on the
averages: `R ≥ 27` and `M = L^e ≥ L`. -/
theorem four_mul_L_le_R_mul_L_pow_mM_chainTorus (n m : ℕ) :
    4 * (P.chainTorus n m).toSeqDom.L ≤ (P.chainTorus n m).toSeqDom.R *
      (P.chainTorus n m).toSeqDom.L ^ (P.chainTorus n m).toSeqDom.mM :=
  Nat.mul_le_mul (by have := P.twentySeven_le_R; change 4 ≤ P.R; omega) P.le_pow_e

/-- **The torus sequence of the chain has `m_𝕋 ≥ 2`**: `m_𝕋 = e + m + 1` with `e ≥ 1`. -/
theorem two_le_mT_chainTorus (n m : ℕ) : 2 ≤ (P.chainTorus n m).toSeqDom.mT := by
  have he : 1 ≤ P.e := by have := P.eM₁_le; have := P.K.two_le_eM₁; omega
  change 2 ≤ P.e + m + 1
  omega

/-- **The fine lattices of all levels of the torus sequence of the chain have at least `4h + 4`
sites a side**, a hypothesis of upstream's bounds on the averages (`WalkLocal.nn_ge_of`:
`L ≥ 3`, `m_𝕋 ≥ 2`). -/
theorem four_mul_hS_add_four_le_nn_chainTorus (n m l : ℕ) :
    4 * SequenceAverages.hS (P.chainTorus n m).toSeqDom + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS (P.chainTorus n m).toSeqDom)
        (P.chainTorus n m).toSeqDom.mT (P.chainTorus n m).toSeqDom.k l :=
  WalkLocal.nn_ge_of _ P.three_le_L (P.two_le_mT_chainTorus n m) l

end ZeroCouplingSetting

/-! ### The constraint -/

/-- **The derivative of the fine lift inverts the average up to a gradient** (Supplement
`S-lem:level-lift`(ii),(iii) at the level `n + 1`: `a_{n+1} Q_{n+1} H_{n+1} = id`, from
`Q_k H_k B = B`): in the regime, on every torus of the chain, there
is a linear map `Λ` from the fields of the fine lattice to the `0`-forms of `T^{(n+1)}` with
`(L^{n+1} Q_{n+1} - dΛ) ∘ D B'_0(0) = id`.  The lift to the level `n + 1` is the identity near `0`
(`ZeroCouplingSetting.levelLift_last_eventuallyEq`), and its derivative is
`(L^{n+1} Q_{n+1} - dΛ) ∘ D B'_0(0)` (`exists_hasFDerivAt_levelLift`). -/
theorem exists_levelAverage_comp_fderiv_fineLift_eq [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∃ Λ : (Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
          (Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace),
        ((((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ) •
              (P.chainScales n m).levelAverage (LieSpace G.lieInput_of_compactSpace) (n + 1)
                ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) -
            bondGradient (LieSpace G.lieInput_of_compactSpace) ∘ₗ Λ) ∘ₗ
          (fderiv ℝ (P.fineLift n m) 0 : _ →ₗ[ℝ] _) = LinearMap.id := by
  filter_upwards [exists_hasFDerivAt_levelLift] with P hP n m
  obtain ⟨Λ, hΛ⟩ := hP n m (Fin.last n)
  refine ⟨Λ, ?_⟩
  have hid := (hasFDerivAt_id (𝕜 := ℝ) (0 : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
    LieSpace G.lieInput_of_compactSpace)).congr_of_eventuallyEq
      (P.levelLift_last_eventuallyEq n m)
  exact congrArg ContinuousLinearMap.toLinearMap (hΛ.unique hid)

/-! ### The criticality -/

/-- **A lift whose configurations are critical has its derivative among the critical fields of
the average** (Supplement `S-lem:level-lift`(ii) with `S-lem:alias-summability`(i); Core
`def:minimal`(i), `thm:minimiser`(ii), `lem:current-expansion`): on a torus of the chain of the
step `n + 1`, for a map `f` from the fields of `T^{(n+1)}` to those of the fine lattice,
differentiable at `0` with `f(0) = 0`, such that `e^{if(B)}` is critical near `0` (read on the
fine lattice of the torus sequence, `RetainedVariational.CriticalField`), for every field `B` and
every field `δ` of the fine lattice with `Q_{n+1} δ = 0`, `⟨∂ Df(0) B, ∂δ⟩ = 0`
(`curvaturePairing`).

The path `X(t) = f(tB)` has `e^{iX(t)}` critical for real `t` near `0`, so `X'(0)` is critical for
`⟨∂A, ∂A⟩` under the constraint `Q(1) A = 0`
(`curvaturePairing_eq_zero_of_hasDerivAt_criticalField`), and `Q(1) δ = 0` on the torus sequence,
whose layers are those of `T^{(n+1)}`, if `Q_{n+1} δ = 0`
(`DomainSeq.Qseq_oneC_eq_zero_of_levelAverage_eq_zero`).  The lifts of the moved minimiser
(`curvaturePairing_fderiv_fineLift_eq_zero`) and of the configuration in the Landau gauge are such
maps. -/
theorem ZeroCouplingSetting.curvaturePairing_fderiv_eq_zero_of_criticalField
    (P : ZeroCouplingSetting G L) {n m : ℕ}
    {f : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
        LieSpace G.lieInput_of_compactSpace) →
      Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace}
    (hf : DifferentiableAt ℝ f 0) (hf0 : f 0 = 0)
    (hcf : ∀ᶠ B in 𝓝 0, RetainedVariational.CriticalField
      (P.chainTorus n m).toSeqDom G.lieInput_of_compactSpace
      ((expField G.lieInput_of_compactSpace 1 (f B)).toConfig.cast (DomainSeq.size_eq_N0 _)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
    (δ : Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace)
    (hδ : (P.chainScales n m).levelAverage (LieSpace G.lieInput_of_compactSpace) (n + 1)
      ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) δ = 0) :
    curvaturePairing (LieSpace G.lieInput_of_compactSpace) (fderiv ℝ f 0 B) δ = 0 := by
  set D := P.chainTorus n m
  have h : (P.chainScales n m).size = SequenceAverages.N0 D.toSeqDom := D.size_eq_N0
  -- the path `t ↦ B'_0(tB)`, read on the fine lattice of the torus sequence
  set X : ℝ → Fin 4 × Site (SequenceAverages.N0 D.toSeqDom) → LieSpace G.lieInput_of_compactSpace :=
    fun t ↦ formCast (LieSpace G.lieInput_of_compactSpace) h (f (t • B)) with hX
  have hXd : HasDerivAt X
      (formCast (LieSpace G.lieInput_of_compactSpace) h (fderiv ℝ f 0 B)) 0 := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ t • B) B 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const B
    have h₂ : HasFDerivAt f (fderiv ℝ f 0) ((0 : ℝ) • B) := by
      rw [zero_smul]
      exact hf.hasFDerivAt
    have h₃ := h₂.comp_hasDerivAt (0 : ℝ) h₁
    exact (LinearMap.toContinuousLinearMap
      (formCast (LieSpace G.lieInput_of_compactSpace) h).toLinearMap).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) h₃
  have hX0 : X 0 = 0 := by simp [hX, hf0]
  -- `e^{iX(t)}` is the moved minimiser at `tB`, critical for `t` near `0`
  have hT : Tendsto (fun t : ℝ ↦ t • B) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const B
  have hcrit : ∀ᶠ t in 𝓝 0, RetainedVariational.CriticalField D.toSeqDom G.lieInput_of_compactSpace
      (SFBox.cfgX (valForm G.lieInput_of_compactSpace (X t))) := by
    filter_upwards [hT.eventually hcf] with t hc
    rwa [hX, ← Config.cast_toConfig_expField_one]
  -- `Q(1) δ = 0` from `Q_{n+1} δ = 0`: the layers of the torus sequence are at the scale `n + 1`
  have hδ' : SequenceAverages.Qseq D.toSeqDom (fun _ ↦ True)
      (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) RelativeAverage.oneC
        (valForm G.lieInput_of_compactSpace (formCast (LieSpace G.lieInput_of_compactSpace) h δ)) =
          0 := by
    refine D.Qseq_oneC_eq_zero_of_levelAverage_eq_zero (A := fun b ↦ LieSpace.val (δ b))
      fun j hj b hb ↦ ?_
    obtain rfl : j = n + 1 := DomainSeq.mem_torus_layerBonds.1 hb
    have hc := congrFun (Scales.comp_levelAverage (LieSpace.val (hG := G.lieInput_of_compactSpace))
      (hj.trans (Nat.le_add_left _ _)) δ) b
    rw [Function.comp_apply, hδ, Pi.zero_apply, map_zero] at hc
    exact hc.symm
  have hcp := curvaturePairing_eq_zero_of_hasDerivAt_criticalField G.lieInput_of_compactSpace
    (GaugeGroup.isClosed_mats G) (P.four_mul_L_le_R_mul_L_pow_mM_chainTorus n m)
    (P.four_mul_hS_add_four_le_nn_chainTorus n m) hXd hX0 hcrit hδ'
  rwa [curvaturePairing_formCast] at hcp

/-- **The derivative of the fine lift takes its values among the critical fields of the average**
(Supplement `S-lem:level-lift`(ii) with `S-lem:alias-summability`(i); Core `def:minimal`(i),
`thm:minimiser`(ii), `lem:current-expansion`): in the regime, on every torus of the chain,
for every field `B` of `T^{(n+1)}` and every field `δ` of the fine
lattice with values in `𝔤` and `Q_{n+1} δ = 0`, `⟨∂ D B'_0(0) B, ∂δ⟩ = 0` (`curvaturePairing`).

The source: `D B'_0(0) = a₀ H_{n+1} - dΩ` (`S-lem:level-lift`(ii) and the gauge transformation
`w_B` of `eq:moved-minimiser`), with `H_{n+1} B` a minimiser of `⟨∂A, ∂A⟩` under
`Q_{n+1} A = B` (`S-lem:alias-summability`(i)), hence critical (`isMinOn_curvatureEnergy_iff`),
and the gradients are orthogonal to every field (`curvaturePairing_bondGradient_left`).

The proof avoids the fixed-point construction (Core `sec:variational`): the moved minimiser
`U(t) = U_{n+1}(e^{itB}) = e^{iX(t)}`, `X(t) = B'_0(tB)` (`eventually_expField_fineLift`), is
critical for real `t` near `0` (`ZeroCouplingSetting.eventually_criticalField_levelMinimiser`),
and `X` is differentiable at `0` with `X(0) = 0` (`analyticAt_fineLift`); so `X'(0)` is critical
for `⟨∂A, ∂A⟩` under the constraint `Q(1) A = 0`
(`curvaturePairing_eq_zero_of_hasDerivAt_criticalField`), and `Q(1) δ = 0` on the torus sequence,
whose layers are those of `T^{(n+1)}`, if `Q_{n+1} δ = 0`
(`DomainSeq.Qseq_oneC_eq_zero_of_levelAverage_eq_zero`). -/
theorem curvaturePairing_fderiv_fineLift_eq_zero [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace)
        (δ : Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace),
        (P.chainScales n m).levelAverage (LieSpace G.lieInput_of_compactSpace) (n + 1)
            ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) δ = 0 →
          curvaturePairing (LieSpace G.lieInput_of_compactSpace)
            (fderiv ℝ (P.fineLift n m) 0 B) δ = 0 := by
  filter_upwards [analyticAt_fineLift, eventually_expField_fineLift] with P hA hE n m
  refine P.curvaturePairing_fderiv_eq_zero_of_criticalField (hA n m).differentiableAt
    (P.fineLift_zero n m) ?_
  filter_upwards [P.eventually_criticalField_levelMinimiser le_rfl, hE n m] with B hc he
  rwa [he]

end CoreLean.WilsonLoop
