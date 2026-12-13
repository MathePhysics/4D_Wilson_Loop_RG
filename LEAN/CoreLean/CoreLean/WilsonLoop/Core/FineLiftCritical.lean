import CoreLean.WilsonLoop.Core.FineMinimiserCritical
import CoreLean.WilsonLoop.Core.LevelLiftDerivative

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
  moved minimiser.  It is stated here and **not proved**: see its docstring for the source and
  the route.

## Main statements

* `DomainSeq.IsStepSetting.fieldAverage_stepBackgroundField`: the background of a step has the
  data `V` on the bonds of the layers.
* `ZeroCouplingSetting.eventually_fieldAverage_levelMinimiserField`: `M^{j+1}(U_{j+1}(e^{iB}))`
  is `e^{iB}` for `B` near `0`.
* `ZeroCouplingSetting.levelLift_last_eventuallyEq`: `B'_{n+1}(B) = B` near `0`.
* `exists_levelAverage_comp_fderiv_fineLift_eq`: `(L^{n+1} Q_{n+1} - dΛ) ∘ D B'_0(0) = id`.
* `curvaturePairing_fderiv_fineLift_eq_zero` (stated, not proved): `D B'_0(0)` takes its values
  among the critical fields of `Q_{n+1}`.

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

/-- **The moved minimiser has the data `e^{iB}`** (Core, `def:polarisation`, `def:minimal`:
`U_{j+1}(e^{iB}) ∈ 𝔙(e^{iB})`): on a torus of the chain which admits the step `n + 1`, at every
level `j + 1 ≤ n + 1`, for `B` near `0`, the average of the order `j + 1` of `U_{j+1}(e^{iB})`
(`levelMinimiserField`) is `e^{iB}`.  For `B` near `0` the point of the step at the data `e^{iB}`
is in the setting of a step (`eventually_isStepSetting_levelStepPoint`), where the background has
its data (`DomainSeq.IsStepSetting.fieldAverage_stepBackgroundField`), and the layer `j + 1` of
the torus sequence has all the bonds of `T^{(j+1)}` (`DomainSeq.mem_torus_layerBonds`). -/
theorem eventually_fieldAverage_levelMinimiserField {n m j : ℕ}
    (hm : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1)) (hj : j ≤ n) :
    ∀ᶠ B in 𝓝 0, ∀ μ x, fieldAverage (P.chainScales n m) P.isLogRadius (j + 1)
      (Nat.succ_le_succ hj) (P.levelMinimiserField n m j hj B) μ x =
        LieSpace.expChart (B (μ, x)) := by
  have hB₃ : 0 < P.K.B₃ := P.K.B₃_pos
  set ε := P.K.a₁v / (4 * P.K.B₃)
  have hε : 0 < ε := div_pos P.K.a₁v_pos (by positivity)
  have h₄ : 4 * P.K.B₃ * ε ≤ P.K.a₁v := by
    rw [mul_div_cancel₀ _ (by positivity)]
  have hεa : ε ≤ P.K.a₁v := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [P.K.one_le_B₃, P.K.a₁v_pos]
  have hLe : L ≤ L ^ P.e :=
    Nat.le_self_pow (by have := P.eM₁_le; have := P.K.two_le_eM₁; omega) L
  filter_upwards [P.eventually_isStepSetting_levelStepPoint hm hj le_rfl hε h₄] with B hB μ x
  have h := DomainSeq.IsStepSetting.fieldAverage_stepBackgroundField hB hLe hεa
    (TransportRule.mean (P.chainScales n m) P.isLogRadius G.lieInput_of_compactSpace)
    (Nat.succ_le_succ hj) (b := (μ, x))
    ((DomainSeq.mem_torus_layerBonds (hp := Nat.succ_le_succ hj)).2 rfl)
  refine h.trans ?_
  simp [Data.expLayer_eq_ofLayer, Data.ofLayer_same]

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
`thm:minimiser`(ii), `lem:current-expansion`; **stated, not proved**): in the regime, on every
torus of the chain which admits the step `n + 1`, for every field `B` of `T^{(n+1)}` and every
field `δ` of the fine lattice with values in `𝔤` and `Q_{n+1} δ = 0`,
`⟨∂ D B'_0(0) B, ∂δ⟩ = 0` (`curvaturePairing`).

The source: `D B'_0(0) = a₀ H_{n+1} - dΩ` (`S-lem:level-lift`(ii) and the gauge transformation
`w_B` of `eq:moved-minimiser`), with `H_{n+1} B` a minimiser of `⟨∂A, ∂A⟩` under
`Q_{n+1} A = B` (`S-lem:alias-summability`(i)), hence critical (`isMinOn_curvatureEnergy_iff`),
and the gradients are orthogonal to every field (`curvaturePairing_bondGradient_left`).

The route without the fixed-point construction (Core `sec:variational`): the moved minimiser
`U(t) = U_{n+1}(e^{itB})` is critical for real `t` near `0`
(`DomainSeq.IsStepSetting.criticalField_stepBackground`: the current `J(U(t))` is orthogonal to
the kernel of the linearised average `Q(U(t))`), and analytic in `t` with `U(0) = 1`; the current
is `J(U) = ∂*∂ X + O(X²)` at `U = e^{iX}` (upstream's `current_remainder`, Core
`lem:current-expansion`), the linearised average at `U = 1` is `Q_{n+1}`, and `Q(U(t))` is onto
with a right inverse continuous in `t` (upstream's `retained_Qseq_surjective_torus`); so
differentiating `⟨J(U(t)), δ_t⟩ = 0` at `t = 0`, for `δ_t ∈ ker Q(U(t))` with `δ_0 = δ`, gives
`⟨∂X, ∂δ⟩ = 0` for `X = D B'_0(0) B`. -/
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
  sorry

end CoreLean.WilsonLoop
