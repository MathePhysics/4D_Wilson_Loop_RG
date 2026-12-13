import CoreLean.WilsonLoop.Core.CriticalPathLinear
import CoreLean.WilsonLoop.Core.FineMinimiserCritical
import CoreLean.WilsonLoop.Core.LevelLiftDerivative
import CoreLean.WilsonLoop.Core.LinearAverageOne

/-!
# The derivative of the fine lift: the constraint and the criticality

The derivative `D B'_0(0)` of the fine lift `B'_0(B) = (1/i) log U_{n+1}(e^{iB})` is, in the source,
`a₀ H_{n+1} - dΩ` (Supplement `S-lem:level-lift`(ii)), with `H_{n+1} B` a minimiser of
`⟨∂A, ∂A⟩` under `Q_{n+1} A = B` (`S-lem:alias-summability`(i)).  This file gives the two
properties of `D B'_0(0)` which characterise it up to a gradient
(`Scales.exists_eq_minimiserField_add_bondGradient`):

* **the constraint**: the moved minimiser has the data `e^{iB}` on the layer `n + 1`
  (`ZeroCouplingSetting.eventually_fieldAverage_levelMinimiserField`, Core `def:minimal`), so the
  lift to the level `n + 1` is the identity near `0` (`levelLift_last_eventuallyEq`), and the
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

* `DomainSeq.IsStepSetting.fieldAverage_stepBackgroundField`: the background of a step has the
  data `V` on the bonds of the layers.
* `ZeroCouplingSetting.eventually_fieldAverage_levelMinimiserField`: `M^{j+1}(U_{j+1}(e^{iB}))`
  is `e^{iB}` for `B` near `0`.
* `ZeroCouplingSetting.eventually_criticalField_levelMinimiser`: `U_{j+1}(e^{iB})` is critical
  for `B` near `0`.
* `ZeroCouplingSetting.levelLift_last_eventuallyEq`: `B'_{n+1}(B) = B` near `0`.
* `exists_levelAverage_comp_fderiv_fineLift_eq`: `(L^{n+1} Q_{n+1} - dΛ) ∘ D B'_0(0) = id`.
* `curvaturePairing_fderiv_fineLift_eq_zero`: `D B'_0(0)` takes its values among the critical
  fields of `Q_{n+1}`.

## References

* Supplement `S-lem:level-lift`(ii), `S-lem:alias-summability`(i).
* Core `def:minimal`, `thm:minimiser`(i),(ii), `lem:current-expansion`, `thm:background-field`.
-/

open Filter Finset LinearMap
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The data of the background of a step -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput}
  {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} {V : Data G S} {ε₁ : ℝ}

/-- **The background of a step has the data `V`** (Core, `def:step-setting`(iii), `def:minimal`:
`U_{n+1} ∈ 𝔙(V)`): in the setting of a step with `L ≤ M_c` and `ε₁ ≤ a^v_1`, for every transport
rule, the average `M^j(U_{n+1})` of the background is `V` at the bonds of the layer `Γ_j`
(`IsStepSetting.isMinimal_stepBackgroundField`).  The form with upstream's averages is
`IsStepSetting.layerData_stepBackground`. -/
theorem IsStepSetting.fieldAverage_stepBackgroundField
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (𝔱 : TransportRule G S) {j : ℕ} (hj : j ≤ S.k) {b : Fin 4 × Site (S.cellNum j)}
    (hb : b ∈ D.layerBonds j hj) :
    fieldAverage S hr j hj (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V) b.1 b.2 =
      V j b.1 b.2 := by
  have h := (hset.isMinimal_stepBackgroundField hLMc hε₁ 𝔱).1.2 j hj b hb (mem_univ _) (mem_univ _)
  rwa [SupportField.extend_restrict_univ] at h

end DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- The block size `M = L^e` of the setting is at least `L`. -/
theorem le_pow_e : L ≤ L ^ P.e :=
  Nat.le_self_pow (by have := P.eM₁_le; have := P.K.two_le_eM₁; omega) L

/-- **The data `e^{iB}` near `0` are in the setting of a step with `M_c = L^e` and some
`ε ≤ a^v_1`**, at every level `j + 1 ≤ n + 1` of a torus of the chain which admits the step
`n + 1` (`eventually_isStepSetting_levelStepPoint` with `ε = a^v_1 / (4 B₃)`). -/
theorem exists_eventually_isStepSetting_levelStepPoint {n m j : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hj : j ≤ n) :
    ∃ ε ≤ P.K.a₁v, ∀ᶠ B in 𝓝 0, (P.levelStepPoint n m j hj B ε).IsStepSetting P.isLogRadius
      G.lieInput_of_compactSpace (L ^ P.e) := by
  have hB₃ : 0 < P.K.B₃ := P.K.B₃_pos
  refine ⟨P.K.a₁v / (4 * P.K.B₃), ?_, P.eventually_isStepSetting_levelStepPoint hm hj le_rfl
    (div_pos P.K.a₁v_pos (by positivity)) (by rw [mul_div_cancel₀ _ (by positivity)])⟩
  rw [div_le_iff₀ (by positivity)]
  nlinarith [P.K.one_le_B₃, P.K.a₁v_pos]

/-- **The moved minimiser has the data `e^{iB}`** (Core, `def:polarisation`, `def:minimal`:
`U_{j+1}(e^{iB}) ∈ 𝔙(e^{iB})`): on a torus of the chain which admits the step `n + 1`, at every
level `j + 1 ≤ n + 1`, for `B` near `0`, the average of the order `j + 1` of `U_{j+1}(e^{iB})`
(`levelMinimiserField`) is `e^{iB}`.  For `B` near `0` the point of the step at the data `e^{iB}`
is in the setting of a step (`exists_eventually_isStepSetting_levelStepPoint`), where the
background has its data (`DomainSeq.IsStepSetting.fieldAverage_stepBackgroundField`), and the
layer `j + 1` of the torus sequence has all the bonds of `T^{(j+1)}`
(`DomainSeq.mem_torus_layerBonds`). -/
theorem eventually_fieldAverage_levelMinimiserField {n m j : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hj : j ≤ n) :
    ∀ᶠ B in 𝓝 0, ∀ μ x, fieldAverage (P.chainScales n m) P.isLogRadius (j + 1)
      (Nat.succ_le_succ hj) (P.levelMinimiserField n m j hj B) μ x =
        LieSpace.expChart (B (μ, x)) := by
  obtain ⟨ε, hεa, hset⟩ := P.exists_eventually_isStepSetting_levelStepPoint hm hj
  filter_upwards [hset] with B hB μ x
  have h := DomainSeq.IsStepSetting.fieldAverage_stepBackgroundField hB P.le_pow_e hεa
    (TransportRule.mean (P.chainScales n m) P.isLogRadius G.lieInput_of_compactSpace)
    (Nat.succ_le_succ hj) (b := (μ, x))
    ((DomainSeq.mem_torus_layerBonds (hp := Nat.succ_le_succ hj)).2 rfl)
  refine h.trans ?_
  simp [Data.expLayer_eq_ofLayer, Data.ofLayer_same]

/-- **The moved minimiser is critical** (Core `thm:minimiser`(ii), `def:minimal`(i)): on a torus
of the chain which admits the step `n + 1`, at every level `j + 1 ≤ n + 1`, for `B` near `0`,
`U_{j+1}(e^{iB})` read on the fine lattice of the torus sequence is a critical field of upstream's
variational problem (`RetainedVariational.CriticalField`): it is the background of a step
(`exists_eventually_isStepSetting_levelStepPoint`), which is critical
(`DomainSeq.IsStepSetting.criticalField_stepBackground`). -/
theorem eventually_criticalField_levelMinimiser {n m j : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hj : j ≤ n) :
    ∀ᶠ B in 𝓝 0, RetainedVariational.CriticalField
      (DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1)
        (Nat.succ_le_succ hj)).toSeqDom G.lieInput_of_compactSpace
      ((P.levelMinimiser n m j hj B).cast (DomainSeq.size_eq_N0 _)) := by
  obtain ⟨ε, hεa, hset⟩ := P.exists_eventually_isStepSetting_levelStepPoint hm hj
  filter_upwards [hset] with B hB
  exact DomainSeq.IsStepSetting.criticalField_stepBackground hB P.le_pow_e hεa
    (TransportRule.mean (P.chainScales n m) P.isLogRadius G.lieInput_of_compactSpace)

/-- **The lift to the level `n + 1` is the identity near `0`**: on a torus of the chain which
admits the step `n + 1`, `B'_{n+1}(B) = (1/i) log M^{n+1}(U_{n+1}(e^{iB})) = (1/i) log e^{iB} = B`
for `B` near `0` (`eventually_fieldAverage_levelMinimiserField`, `LieSpace.logChart_expChart`). -/
theorem levelLift_last_eventuallyEq {n m : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) :
    P.levelLift n m (Fin.last n) =ᶠ[𝓝 0] id := by
  have hball : ∀ c : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)),
      ∀ᶠ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace in 𝓝 0, ‖LieSpace.val (B c)‖ < Real.pi := fun c ↦
    (LieSpace.continuous_norm_val_apply c).continuousAt.eventually_lt continuousAt_const
      (by simpa using Real.pi_pos)
  filter_upwards [P.eventually_fieldAverage_levelMinimiserField hm le_rfl,
    eventually_all.2 hball] with B hB hπ
  funext c
  rw [levelLift_apply]
  exact (congrArg _ (hB c.1 c.2)).trans (LieSpace.logChart_expChart (hπ c))

end ZeroCouplingSetting

/-! ### The constraint -/

/-- **The derivative of the fine lift inverts the average up to a gradient** (Supplement
`S-lem:level-lift`(ii),(iii) at the level `n + 1`: `a_{n+1} Q_{n+1} H_{n+1} = id`, from
`Q_k H_k B = B`): in the regime, on every torus of the chain which admits the step `n + 1`, there
is a linear map `Λ` from the fields of the fine lattice to the `0`-forms of `T^{(n+1)}` with
`(L^{n+1} Q_{n+1} - dΛ) ∘ D B'_0(0) = id`.  The lift to the level `n + 1` is the identity near `0`
(`ZeroCouplingSetting.levelLift_last_eventuallyEq`), and its derivative is
`(L^{n+1} Q_{n+1} - dΛ) ∘ D B'_0(0)` (`exists_hasFDerivAt_levelLift`). -/
theorem exists_levelAverage_comp_fderiv_fineLift_eq [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∃ Λ : (Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace) →ₗ[ℝ]
            (Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace),
          ((((P.chainScales n m).L ^ (n + 1) : ℕ) : ℝ) •
                (P.chainScales n m).levelAverage (LieSpace G.lieInput_of_compactSpace) (n + 1)
                  ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) -
              bondGradient (LieSpace G.lieInput_of_compactSpace) ∘ₗ Λ) ∘ₗ
            (fderiv ℝ (P.fineLift n m) 0 : _ →ₗ[ℝ] _) = LinearMap.id := by
  filter_upwards [exists_hasFDerivAt_levelLift] with P hP n m hm
  obtain ⟨Λ, hΛ⟩ := hP n m hm (Fin.last n)
  refine ⟨Λ, ?_⟩
  have hid := (hasFDerivAt_id (𝕜 := ℝ) (0 : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
    LieSpace G.lieInput_of_compactSpace)).congr_of_eventuallyEq
      (P.levelLift_last_eventuallyEq hm)
  exact congrArg ContinuousLinearMap.toLinearMap (hΛ.unique hid)

/-! ### The criticality -/

/-- **The derivative of the fine lift takes its values among the critical fields of the average**
(Supplement `S-lem:level-lift`(ii) with `S-lem:alias-summability`(i); Core `def:minimal`(i),
`thm:minimiser`(ii), `lem:current-expansion`): in the regime, on every torus of the chain which
admits the step `n + 1`, for every field `B` of `T^{(n+1)}` and every field `δ` of the fine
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
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
            LieSpace G.lieInput_of_compactSpace)
          (δ : Fin 4 × Site (P.chainScales n m).size → LieSpace G.lieInput_of_compactSpace),
          (P.chainScales n m).levelAverage (LieSpace G.lieInput_of_compactSpace) (n + 1)
              ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) δ = 0 →
            curvaturePairing (LieSpace G.lieInput_of_compactSpace)
              (fderiv ℝ (P.fineLift n m) 0 B) δ = 0 := by
  filter_upwards [analyticAt_fineLift, eventually_expField_fineLift] with P hA hE n m hm B δ hδ
  set D := DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (n + 1)
    (Nat.succ_le_succ le_rfl)
  have h : (P.chainScales n m).size = SequenceAverages.N0 D.toSeqDom := D.size_eq_N0
  -- the path `t ↦ B'_0(tB)`, read on the fine lattice of the torus sequence
  set X : ℝ → Fin 4 × Site (SequenceAverages.N0 D.toSeqDom) → LieSpace G.lieInput_of_compactSpace :=
    fun t ↦ formCast (LieSpace G.lieInput_of_compactSpace) h (P.fineLift n m (t • B)) with hX
  have hXd : HasDerivAt X
      (formCast (LieSpace G.lieInput_of_compactSpace) h (fderiv ℝ (P.fineLift n m) 0 B)) 0 := by
    have h₁ : HasDerivAt (fun t : ℝ ↦ t • B) B 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const B
    have h₂ : HasFDerivAt (P.fineLift n m) (fderiv ℝ (P.fineLift n m) 0) ((0 : ℝ) • B) := by
      rw [zero_smul]
      exact (hA n m hm).differentiableAt.hasFDerivAt
    have h₃ := h₂.comp_hasDerivAt (0 : ℝ) h₁
    exact (LinearMap.toContinuousLinearMap
      (formCast (LieSpace G.lieInput_of_compactSpace) h).toLinearMap).hasFDerivAt.comp_hasDerivAt
        (0 : ℝ) h₃
  have hX0 : X 0 = 0 := by simp [hX, P.fineLift_zero hm]
  -- `e^{iX(t)}` is the moved minimiser at `tB`, critical for `t` near `0`
  have hT : Tendsto (fun t : ℝ ↦ t • B) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).smul_const B
  have hcrit : ∀ᶠ t in 𝓝 0, RetainedVariational.CriticalField D.toSeqDom G.lieInput_of_compactSpace
      (SFBox.cfgX (valForm G.lieInput_of_compactSpace (X t))) := by
    filter_upwards [hT.eventually (P.eventually_criticalField_levelMinimiser hm le_rfl),
      hT.eventually (hE n m hm)] with t hc he
    rwa [hX, ← Config.cast_toConfig_expField_one, he]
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
  -- the numbers of the torus sequence
  have hRM : 4 * D.toSeqDom.L ≤ D.toSeqDom.R * D.toSeqDom.L ^ D.toSeqDom.mM :=
    Nat.mul_le_mul (by have := P.twentySeven_le_R; change 4 ≤ P.R; omega) P.le_pow_e
  have hn (l : ℕ) : 4 * SequenceAverages.hS D.toSeqDom + 4 ≤
      MultiscaleAverages.nn (SequenceAverages.hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k l := by
    have he : 1 ≤ P.e := by have := P.eM₁_le; have := P.K.two_le_eM₁; omega
    have hLe := SequenceAverages.L_eq D.toSeqDom
    have h3 : 3 ≤ D.toSeqDom.L := P.three_le_L
    have hmT : 2 ≤ D.toSeqDom.mT + (D.toSeqDom.k - l) := by
      change 2 ≤ P.e + m + 1 + _
      omega
    have hpow : D.toSeqDom.L ^ 2 ≤ D.toSeqDom.L ^ (D.toSeqDom.mT + (D.toSeqDom.k - l)) :=
      Nat.pow_le_pow_right (by omega) hmT
    have h9 : 3 * D.toSeqDom.L ≤ D.toSeqDom.L ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ h3
    rw [MultiscaleAverages.nn, ← hLe]
    linarith
  have hcp := curvaturePairing_eq_zero_of_hasDerivAt_criticalField G.lieInput_of_compactSpace
    (GaugeGroup.isClosed_mats G) hRM hn hXd hX0 hcrit hδ'
  rwa [curvaturePairing_formCast] at hcp

end CoreLean.WilsonLoop
