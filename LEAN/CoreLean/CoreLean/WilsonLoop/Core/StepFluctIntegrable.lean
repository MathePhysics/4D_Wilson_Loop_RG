module

public import CoreLean.WilsonLoop.Core.ChainOldActionMeasurable
public import CoreLean.WilsonLoop.Core.FluctuationJacobianBound
public import CoreLean.WilsonLoop.Core.StepCoordinateSetting

/-!
# The fluctuation integral of a step on a torus converges

The right side of `eq:step-torus-identity` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:small-field-step`(iii)) is the integral of `χ^{(n)}(A) exp(Σ_Y 𝐕(Y; A))` against the
Gaussian measure `μ_{C^{(n)}}`, which converges (`thm:fluctuation-integral`): the cut-off keeps the
fluctuation in the compact set `g ‖A(b)‖ ≤ t`, where the exponent is a Borel function bounded
above.  The convergence follows from these two properties of the exponent
(`integrable_fluctIntegrand_of_bddAbove`, `Core/CutoffIntegralBound.lean`).  This file proves
them for the remainder `𝐏^{(n)}` of the fluctuation, the part of the exponent which the step itself
defines, and reduces them for the other part, the old action read at the moved minimiser `U_n(A)`,
to the existence of a chain of configurations for the old action (`IsOldActionChain`).

## Main statements

* `torusRemainder_le`: `𝐏^{(n)}(g; A) ≤ g⁻² A(U_{n+1}) + |𝒥(gA)/𝒥(0)| + ½ ⟨A, Γ A⟩`, the actions
  and the gauge-fixing function being nonnegative.
* `exists_forall_abs_torusJacobianRatio_le`: the Jacobian ratio is bounded uniformly in the coupling
  and in the fields whose reference field `V^{(n)}` is a setting of the coordinates
  (`lem:jacobian-factor`); `exists_torusRemainder_sub_half_torusGaussForm_le`: so is
  `𝐏^{(n)} - ½ ⟨A, Γ A⟩ ≤ g⁻² C_A + C_J`, on the fluctuations with `g ‖A(b)‖ ≤ a₈` for the radius
  `fluctCoordRadius` of `thm:fluctuation-coordinates`.
* `ZeroCouplingSetting.eventually_isCoordinateSetting_chainStepReference`: at the data `e^{iB}`, `B`
  near `0`, the reference field of the step is a setting of the coordinates
  (`prop:unit-linearising`(iv)).
* `ZeroCouplingSetting.eventually_measurable_bddAbove_stepRemainder`: in the regime, the remainder
  is Borel and bounded above on the set `g ‖A(b)‖ ≤ t` for small thresholds, at `e^{iB}` near `0`.
* `ZeroCouplingSetting.eventually_integrable_stepFluctIntegrand`: **the integrand is integrable**
  (Core `thm:small-field-step`(iii), `thm:fluctuation-integral`), from these and the chain;
  `ZeroCouplingSetting.eventually_pos_stepFluctIntegral`: the integral is positive.
* `ZeroCouplingSetting.eventually_measurable_bddAbove_stepMovedOldAction` (Core
  `thm:small-field-step`(iii) at the earlier steps, `def:regular-terms`): the old action is Borel
  and bounded above at the moved minimisers, from the chain.
* `exists_isOldActionChain_torusRegularLevel`: the regular configurations of the levels
  (`torusRegularLevel`) form a chain for the old action, as soon as the moves keep them regular
  and the moved exponents are Borel;
  `ZeroCouplingSetting.eventually_isOldActionChain_chainRegularLevel`: so in the regime they form a
  chain, the moves keeping the regular configurations regular (`Core/ChainRegularLevel.lean`), and
  `ZeroCouplingSetting.eventually_exists_isOldActionChain`: the minimal configuration
  `U_{n+1}(e^{iB})` lies in a chain near the trivial data.
* `ZeroCouplingSetting.eventually_measurable_chainMovedExponent` (`def:regular-terms`): the moved
  exponents are Borel at the regular configurations, along the chain of their data
  (`Core/ChainOldActionMeasurable.lean`), for a connected group.

## Implementation notes

* **The old action is read on a set of configurations.**  The old action `torusOldAction` is a
  total function of the configuration, through total definitions (integrals which do not converge
  are `0`, `Real.log 0 = 0`, the minimisers are `1` off regular data, the coordinates are classical
  choices off their domain).  Off the small fields these junk values are not known to be Borel or
  bounded, and the Core makes no claim there.  The bound is stated on the configurations at
  which the fluctuation integral reads the old action, the moved minimisers `U_n(A)` of the
  fluctuations in the support of the cut-off at the data `e^{iB}` near `0`, and comes from the
  bounds along a chain of configurations (`IsOldActionChain.bddAbove_image_torusOldAction`).
* **The chain is that of the regular configurations** (`torusRegularLevel`, the Lean form of
  `def:pair-space` at the critical configurations).  Its analytic fields are proved from the
  regularity with constants uniform in the logarithm radius `r` where a block size is needed, the
  regime not controlling `r`; the moved minimisers stay in the chain
  (`eventually_chainMovedMinimiser_mem_chainRegularLevel`, `Core/ChainRegularLevel.lean`), and
  the exponents are Borel along the chain of their data
  (`eventually_isOldActionMeasurableChain_chainRegularData`).
* **Measurability.**  The objects of a step are Borel along Borel families of fields and
  fluctuations (`Core/TorusStepMeasurable.lean`), and the old action is Borel along chains of data
  (`IsOldActionMeasurableChain`, `Core/TorusOldActionMeasurable.lean`), by induction on the levels
  through the integrals against the Gaussian measures of a Borel family of forms
  (`Measurable.integral_gaussianOfForm`).
* **The term `E(U_{n+1})`** is a constant of the integral over `A`: it plays no part in the
  convergence.

## References

* Core `thm:small-field-step`(iii), `eq:step-torus-identity`, `thm:fluctuation-integral`,
  `eq:fluctuation-weight`, `lem:jacobian-factor`(ii), (iv), `prop:unit-linearising`(iv),
  `lem:minimal-sums`(ii), `def:pair-space`(iv), `prop:space-stability`(ii), `lem:restriction`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)
  (n : ℕ) (hn : n + 1 ≤ S.k)

/-! ### The remainder of the fluctuation -/

/-- **The remainder is bounded by the action of the background, the Jacobian ratio and the form**:
`𝐏^{(n)}(g; A) ≤ g⁻² A(U_{n+1}) + |𝒥(gA)/𝒥(0)| + ½ ⟨A, Γ A⟩` (Core, `eq:fluctuation-weight`),
the action `A(U_n(A))` of a gauge field (`re_action_nonneg`, Core `lem:action`(i)) and the
gauge-fixing function (`gaugeFixingFunction_nonneg`) being nonnegative, and `log x ≤ |x|`. -/
theorem torusRemainder_le (g : ℝ) (W : GField G (S.cellNum (n + 1)))
    (A : TorusFluct hG S e he R n hn) :
    torusRemainder hr hG S e he R a₀v a₁v n hn g W A ≤
      (g ^ 2)⁻¹ * (CoreLean.action
          (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).re +
        |torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A| +
        torusGaussForm hr hG S e he R a₀v a₁v n hn W A / 2 := by
  have h₁ := re_action_nonneg (GField.isGaugeField_toConfig
    (torusBackground hr hG S e he R a₀v a₁v n (by omega)
      (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)))
  have h₂ := (TransportRule.mean S hr hG).gaugeFixingFunction_nonneg n hn Finset.univ
    (torusMovedField hr hG S e he R a₀v a₁v n hn g W A)
  have h₃ : Real.log (torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A) ≤
      |torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A| := by
    rw [← Real.log_abs]
    exact Real.log_le_self (abs_nonneg _)
  have h₄ := mul_nonneg (inv_nonneg.2 (sq_nonneg g)) (add_nonneg h₁ h₂)
  rw [torusRemainder_eq, torusGaugeFixing]
  nlinarith

omit [NeZero N] [NeZero R] in
/-- **The Jacobian ratio is bounded uniformly** (Core, `lem:jacobian-factor`(ii), (iv)): for a
radius `a₈` with `(2 + 4 L³ C_ul) a₈ ≤ a₇` (`thm:fluctuation-coordinates`) there is one constant
bounding `|𝒥(gA)/𝒥(0)|` at every coupling `g ≥ 0`, every field `W` whose reference field `V^{(n)}`
is a setting of the coordinates and every fluctuation with `g ‖A(b)‖ ≤ a₈`
(`exists_abs_fluctJacobian_div_le`). -/
theorem exists_forall_abs_torusJacobianRatio_le {a₈ : ℝ} (ha₈ : 0 ≤ a₈)
    (ha₈' : (2 + 4 * S.L ^ 3 * unitConst r S.L) * a₈ ≤ unitFixedRadius r S.L) :
    ∃ C, ∀ g : ℝ, 0 ≤ g → ∀ W : GField G (S.cellNum (n + 1)),
      IsCoordinateSetting G r (torusStepSets S e he R n hn)
        (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig
        (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig →
      ∀ A ∈ fluctDomain hG g a₈, |torusJacobianRatio hr hG S e he R a₀v a₁v n hn g W A| ≤ C := by
  obtain ⟨C, hC⟩ := exists_abs_fluctJacobian_div_le (S := torusStepSets S e he R n hn) hG hr
    S.odd_L (S.three_le_cellNum_succ hn) ha₈'
  exact ⟨C, fun g hg W hW A hA ↦ hC _ _ hW _ (norm_lieForm_smul_le_of_mem_fluctDomain hg ha₈ hA)⟩

/-- **The remainder less the Gaussian term is bounded at a setting of the coordinates** (Core,
`eq:fluctuation-weight`, `lem:jacobian-factor`(ii), (iv)): there are constants `C_A` and `C_J`
with `𝐏^{(n)}(g; A) - ½ ⟨A, Γ A⟩ ≤ g⁻² C_A + C_J` at every coupling `g ≥ 0`, every field `W`
whose reference field `V^{(n)}` is a setting of the coordinates and every fluctuation with
`g ‖A(b)‖ ≤ a₈` (`fluctCoordRadius`): `C_A` bounds the action of the gauge fields
(`bddAbove_range_re_action`) and `C_J` the Jacobian ratio
(`exists_forall_abs_torusJacobianRatio_le`), in `torusRemainder_le`. -/
theorem exists_torusRemainder_sub_half_torusGaussForm_le :
    ∃ CA CJ : ℝ, ∀ g : ℝ, 0 ≤ g → ∀ W : GField G (S.cellNum (n + 1)),
      IsCoordinateSetting G r (torusStepSets S e he R n hn)
        (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig
        (torusReference hr hG S e he R a₀v a₁v n hn W).toConfig →
      ∀ A ∈ fluctDomain hG g (fluctCoordRadius r S.L),
        torusRemainder hr hG S e he R a₀v a₁v n hn g W A -
          torusGaussForm hr hG S e he R a₀v a₁v n hn W A / 2 ≤ (g ^ 2)⁻¹ * CA + CJ := by
  obtain ⟨CJ, hCJ⟩ := exists_forall_abs_torusJacobianRatio_le hr hG S e he R a₀v a₁v n hn
    (fluctCoordRadius_pos hr.pos S.L_pos).le (mul_fluctCoordRadius_le hr.pos S.L_pos)
  obtain ⟨CA, hCA⟩ := bddAbove_range_re_action (G := G) S.size
  refine ⟨CA, CJ, fun g hg W hW A hA ↦ ?_⟩
  have hP := torusRemainder_le hr hG S e he R a₀v a₁v n hn g W A
  have hJ := hCJ g hg W hW A hA
  have hA' : (g ^ 2)⁻¹ * (CoreLean.action
      (torusBackground hr hG S e he R a₀v a₁v (n + 1) hn W).toConfig).re ≤ (g ^ 2)⁻¹ * CA :=
    mul_le_mul_of_nonneg_left (hCA ⟨_, rfl⟩) (inv_nonneg.2 (sq_nonneg g))
  linarith

end Torus

/-! ### The regular configurations of the levels form a chain -/

section RegularChain

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

variable (G) in
/-- **The regular configurations of the levels form a chain for the old action, as soon as the
moves keep them regular and the moved exponents are Borel** (Core, `thm:small-field-step`(iii),
`thm:unit-lattice`(i), `prop:unit-linearising`(iv), `lem:jacobian-factor`(ii), (iv)): for a
connected `G` there is a block size `M_c`, depending on `L` and `G` only, and for every logarithm
radius `r` numbers `a > 0` and `ε > 0`, depending on `L`, `G` and `r` only, such that for every
torus with the scale factor `L`, `R ≥ 27` and `M = L^e ≥ M_c`, every constant `0 ≤ α` with
`M α ≤ a`, every level `n ≤ k`, all couplings `g_j > 0` and thresholds `0 ≤ t_j ≤ ε`, the sets
`𝒰_j` of the regular configurations of the levels `j` with the constant `α` (`torusRegularLevel`)
form a chain (`IsOldActionChain`) when the moves of the fluctuations with `g_j ‖A(b)‖ ≤ t_j` map
`𝒰_{j+1}` into `𝒰_j` and the moved exponents are Borel there.  The analytic properties of the
chain are those of `Core/TorusRegularLevel.lean`: `Γ` is positive definite
(`exists_posDef_torusGaussForm`), the average real and the factor of the central bonds bounded
(`exists_isRealUnitAverage_and_centralFactor_le`), and `𝐏 - ⟨A, Γ A⟩/2 ≤ g⁻² A(U_{j+1}) +
|𝒥(gA)/𝒥(0)|` (`torusRemainder_le`) is bounded, the action being bounded
(`bddAbove_range_re_action`) and the Jacobian ratio bounded at a setting of the coordinates
(`exists_forall_abs_torusJacobianRatio_le`, `exists_isCoordinateSetting_torusReference`), for
`ε` the radius `a₈` of `thm:fluctuation-coordinates`. -/
theorem exists_isOldActionChain_torusRegularLevel [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r), ∃ a > (0 : ℝ), ∃ ε > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R], 27 ≤ R →
      Mc ≤ S.L ^ e → ∀ {a₀v a₁v α : ℝ}, 0 ≤ α → ((S.L ^ e : ℕ) : ℝ) * α ≤ a →
      ∀ {n : ℕ} (hnk : n ≤ S.k) {g β : ℕ → ℝ} {χ : ℕ → ℝ → ℝ} {t : ℕ → ℝ},
      (∀ j < n, 0 < g j) → (∀ j < n, 0 ≤ t j ∧ t j ≤ ε) →
      (∀ j (hj : j + 1 ≤ n),
        ∀ U ∈ torusRegularLevel hr G.lieInput_of_compactSpace S e he R a₀v a₁v α (j + 1)
          (hj.trans hnk),
        ∀ A ∈ fluctDomain G.lieInput_of_compactSpace (g j) (t j),
          torusBackground hr G.lieInput_of_compactSpace S e he R a₀v a₁v j
              ((Nat.le_succ j).trans (hj.trans hnk))
            (torusMovedField hr G.lieInput_of_compactSpace S e he R a₀v a₁v j (hj.trans hnk)
              (g j) (fieldAverage S hr (j + 1) (hj.trans hnk) U) A) ∈
          torusRegularLevel hr G.lieInput_of_compactSpace S e he R a₀v a₁v α j
            ((Nat.le_succ j).trans (hj.trans hnk))) →
      (∀ j (hj : j + 1 ≤ n),
        ∀ U ∈ torusRegularLevel hr G.lieInput_of_compactSpace S e he R a₀v a₁v α (j + 1)
          (hj.trans hnk),
        Measurable ((fluctDomain G.lieInput_of_compactSpace (g j) (t j)).domRestrict
          (torusMovedExponent hr G.lieInput_of_compactSpace S e he R a₀v a₁v j (hj.trans hnk)
            (g j) (torusOldAction hr G.lieInput_of_compactSpace S e he R a₀v a₁v g β χ j)
            (fieldAverage S hr (j + 1) (hj.trans hnk) U)))) →
      IsOldActionChain hr G.lieInput_of_compactSpace S e he R a₀v a₁v n g β χ t hnk
        fun j ↦ ⋃ hj : j ≤ S.k,
          torusRegularLevel hr G.lieInput_of_compactSpace S e he R a₀v a₁v α j hj := by
  set hG := G.lieInput_of_compactSpace
  obtain ⟨Mc, hLMc, hpd⟩ := exists_posDef_torusGaussForm hG L
  refine ⟨Mc, fun {r} hr ↦ ?_⟩
  obtain ⟨a₉, ha₉, hpd⟩ := hpd hr
  obtain ⟨β₁, hβ₁, hreal⟩ := exists_isRealUnitAverage_and_centralFactor_le hG hr L
  obtain ⟨β₂, hβ₂, hset⟩ := exists_isCoordinateSetting_torusReference hG hr L
  -- the radius `a₈` of `thm:fluctuation-coordinates`
  rcases Nat.eq_zero_or_pos L with rfl | hL0
  · exact ⟨1, one_pos, 1, one_pos, fun {S} hS ↦ absurd hS S.L_pos.ne'⟩
  refine ⟨min a₉ (min β₁ β₂), lt_min ha₉ (lt_min hβ₁ hβ₂), fluctCoordRadius r L,
    fluctCoordRadius_pos hr.pos hL0,
    fun {S} hS e he R _ hR hMc a₀v a₁v α hα hMα n hnk g β χ t hg ht hmaps hmeas ↦ ?_⟩
  subst hS
  have hαa : α ≤ min a₉ (min β₁ β₂) :=
    (le_mul_of_one_le_left hα (by exact_mod_cast Nat.one_le_pow _ _ S.L_pos)).trans hMα
  have hRM := S.two_mul_L_le_mul_pow (R := R) (by omega) (hLMc.trans hMc)
  have hα₁ : α ≤ β₁ := hαa.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₂ : α ≤ β₂ := hαa.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the membership in the sets of the chain
  have hmem {j : ℕ} (hj : j + 1 ≤ n) {U : GField G S.size}
      (hU : U ∈ ⋃ hj : j + 1 ≤ S.k, torusRegularLevel hr hG S e he R a₀v a₁v α (j + 1) hj) :
      U ∈ torusRegularLevel hr hG S e he R a₀v a₁v α (j + 1) (hj.trans hnk) := by
    exact (Set.mem_iUnion.1 hU).elim fun _ h ↦ h
  refine
    { torusBackground_fieldAverage := fun hj U hU ↦ (hmem hj hU).1
      mapsTo := fun hj U hU A hA ↦ Set.mem_iUnion.2 ⟨_, hmaps _ hj U (hmem hj hU) A hA⟩
      posDef := fun hj U hU ↦ hpd rfl hR hMc hα (hMα.trans (min_le_left _ _)) _ U (hmem hj hU)
      isRealUnitAverage := fun hj U hU ↦ (hreal rfl hRM hα hα₁ _ U (hmem hj hU)).1
      measurable := fun hj U hU ↦ hmeas _ hj U (hmem hj hU)
      bddAbove_remainder_sub_half_gaussForm := fun {j} hj ↦ ?_
      bddAbove_centralFactor := fun {j} hj ↦ ⟨_, Set.forall_mem_image.2 fun U hU ↦
        (hreal rfl hRM hα hα₁ _ U (hmem hj hU)).2⟩ }
  -- the remainder less the Gaussian term
  have hjk : j + 1 ≤ S.k := hj.trans hnk
  obtain ⟨CA, CJ, hC⟩ := exists_torusRemainder_sub_half_torusGaussForm_le hr hG S e he R a₀v a₁v
    j hjk
  refine ⟨((g j) ^ 2)⁻¹ * CA + CJ, Set.forall_mem_image2.2 fun U hU A hA ↦ ?_⟩
  have h := hC (g j) (hg j (by omega)).le _ (hset rfl hRM hα hα₂ hjk U (hmem hj hU)) A
    (fluctDomain_mono (ht j (by omega)).2 hA)
  linarith

end RegularChain

/-! ### The step on the tori of the chain -/

namespace ZeroCouplingSetting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The reference field `V^{(n)}` of the step `n + 1`** on the torus `𝕋_m` of the chain at the
data `e^{iB}` (`torusReference`). -/
abbrev chainStepReference (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    GField G ((P.chainScales n m).L * (P.chainScales n m).cellNum (n + 1)) :=
  torusReference P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) (GField.expChart B)

/-- **The moved field `e^{iB'(gA)} V^{(n)}` of the step `n + 1`** on the torus `𝕋_m` of the chain
at the data `e^{iB}`, the coupling `g` and the fluctuation `A` (`torusMovedField`), a gauge field
of `T^{(n)}`. -/
abbrev stepMovedField (g : ℝ) (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
    (A : P.StepFluct n m) : GField G ((P.chainScales n m).cellNum n) :=
  torusMovedField P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) g
    (GField.expChart B) A

/-- **The moved minimiser `U_n(A)` of the step `n + 1`** on the torus `𝕋_m` of the chain at the
data `e^{iB}`, the coupling `g` and the fluctuation `A`: the minimal configuration of the old
sequence for the field `e^{iB'(gA)} V^{(n)}` (`stepMovedField`), at which the fluctuation
integral reads the old action. -/
abbrev stepMovedMinimiser (g : ℝ) (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
    (A : P.StepFluct n m) : GField G (P.chainScales n m).size :=
  torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (Nat.le_of_succ_le (P.succ_le_k_chainScales n m))
    (P.stepMovedField g n m B A)

/-- **The gauge-fixing function `𝐆(Γ_{n+1}, e^{iB'(gA)} V^{(n)})` of the step `n + 1`** on the
torus `𝕋_m` of the chain at the data `e^{iB}` (`torusGaugeFixing`). -/
abbrev stepGaugeFixing (g : ℝ) (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
    (A : P.StepFluct n m) : ℝ :=
  torusGaugeFixing P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) g
    (GField.expChart B) A

/-- **The Jacobian ratio `𝒥(gA)/𝒥(0)` of the step `n + 1`** on the torus `𝕋_m` of the chain at the
data `e^{iB}` (`torusJacobianRatio`). -/
abbrev stepJacobianRatio (g : ℝ) (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace)
    (A : P.StepFluct n m) : ℝ :=
  torusJacobianRatio P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) g
    (GField.expChart B) A

/-- **At the data `e^{iB}`, `B` near `0`, the reference field of the step is a setting of the
coordinates** (Core, `prop:unit-linearising`(iv), the case of a step), in the regime, on every
torus of the chain: the point of the step at `e^{iB}`
(`levelStepPoint`) with a constant `ε` of the regularity of the data so small that
`exists_isNearTrivialWith_stepBackground_of_le` applies is in the setting of a step for `B` near
`0` (`eventually_isStepSetting_levelStepPoint`), and the average `V^{(n)}` of its background is
the reference field (`config_stepData_stepBackground`). -/
theorem eventually_isCoordinateSetting_chainStepReference :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      ∀ᶠ B in 𝓝 0,
        IsCoordinateSetting G P.r (torusStepSets (P.chainScales n m) P.e Scales.le_mT_torusChain
            P.R n (P.succ_le_k_chainScales n m))
          (P.chainStepReference n m B).toConfig (P.chainStepReference n m B).toConfig := by
  refine eventually_regime_iff.2 ⟨1, one_pos, L, fun P _ hL n m ↦ ?_⟩
  obtain ⟨α, hα, h⟩ := StepPoint.eventually_smallRegularSteps_iff.1
    (DomainSeq.exists_isNearTrivialWith_stepBackground_of_le P.isLogRadius
      G.lieInput_of_compactSpace L)
  have hB₃ := P.K.B₃_pos
  have ha₁ := P.K.a₁v_pos
  set ε := min (P.K.a₁v / (4 * P.K.B₃)) (α / (2 * P.K.B₃))
  have hε : 0 < ε := lt_min (div_pos ha₁ (by positivity)) (div_pos hα (by positivity))
  have h₄ : 4 * P.K.B₃ * ε ≤ P.K.a₁v := by
    have := min_le_left (P.K.a₁v / (4 * P.K.B₃)) (α / (2 * P.K.B₃))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h₂ : 2 * P.K.B₃ * ε ≤ α := by
    have := min_le_right (P.K.a₁v / (4 * P.K.B₃)) (α / (2 * P.K.B₃))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  filter_upwards [P.eventually_isStepSetting_levelStepPoint (n := n) m le_rfl hL hε h₄] with B hB
  have hnear := h (P.levelStepPoint n m n le_rfl B ε) rfl L hB le_rfl hB₃.le
    (show ε ≤ P.K.a₁v by nlinarith [P.K.one_le_B₃]) h₂
  refine isCoordinateSetting_self_iff.2 fun c hc ↦ ?_
  obtain ⟨u, A, hA, -⟩ := hnear c hc
  refine ⟨u, A, ?_⟩
  have hV : (P.levelStepPoint n m n le_rfl B ε).backgroundData P.isLogRadius
      G.lieInput_of_compactSpace = _ := StepPoint.backgroundData_eq _ _ _
  rw [hV, DomainSeq.config_stepData_toConfig (hr := P.isLogRadius)] at hA
  dsimp only [levelStepPoint] at hA
  rw [Data.expLayer_eq_ofLayer] at hA
  exact hA

/-- **In the regime the remainder is Borel and bounded above on the set `g ‖A(b)‖ ≤ t`** (Core,
`eq:fluctuation-weight`, `thm:fluctuation-integral`), for the thresholds `t ≤ ε` of a radius of
`thm:fluctuation-coordinates`, at the data `e^{iB}`, `B` near `0`, on every torus of the chain: the
reference field is a setting of the coordinates
(`eventually_isCoordinateSetting_chainStepReference`), so the remainder is Borel there
(`measurable_domRestrict_torusRemainder`, the minimiser of the torus being Borel by
`thm:minimiser`), and bounded by `g⁻² A(U_{n+1})`, the bound of the Jacobian ratio
(`exists_forall_abs_torusJacobianRatio_le`) and that of `Γ` on a compact set
(`torusRemainder_le`). -/
theorem eventually_measurable_bddAbove_stepRemainder :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ n m : ℕ,
      ∀ᶠ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace in 𝓝 0,
        ∀ g t : ℝ, 0 < g → 0 ≤ t → t ≤ ε →
          Measurable ((fluctDomain G.lieInput_of_compactSpace g t).domRestrict
            (torusRemainder P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) g
              (GField.expChart B))) ∧
          BddAbove (torusRemainder P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m)
            P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n (P.succ_le_k_chainScales n m) g
            (GField.expChart B) '' fluctDomain G.lieInput_of_compactSpace g t) := by
  filter_upwards [eventually_isCoordinateSetting_chainStepReference] with P hP
  have hL0 : 0 < L := P.odd_L.pos
  refine ⟨fluctCoordRadius P.r L, fluctCoordRadius_pos P.isLogRadius.pos hL0, fun n m ↦ ?_⟩
  filter_upwards [hP n m] with B hB
  intro g t hg ht hta
  have hRM : P.K.Fits (P.chainTorus n m) := P.fitsBlock_chainScales _
  have hU := measurable_torusBackground P.isLogRadius G.lieInput_of_compactSpace
    (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v
    (Nat.le_of_succ_le (P.succ_le_k_chainScales n m))
    hRM.two_mul_L_le
    (P.isMinimalOrbit.minimalOrbit_univ (P.fitsBlock_chainScales _)) P.K.a₁v_pos.le
    P.K.a₀v_pos.le P.K.a₀v_le_regAvgSmallConst
  refine ⟨measurable_domRestrict_torusRemainder P.isLogRadius G.lieInput_of_compactSpace
    (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n
    (P.succ_le_k_chainScales n m) ht hta (mul_fluctCoordRadius_le P.isLogRadius.pos hL0) hg.le hB
    hU, ?_⟩
  obtain ⟨CA, CJ, hC⟩ := exists_torusRemainder_sub_half_torusGaussForm_le P.isLogRadius
    G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v
    P.K.a₁v n (P.succ_le_k_chainScales n m)
  obtain ⟨CΓ, hCΓ⟩ := bddAbove_torusGaussForm_image P.isLogRadius G.lieInput_of_compactSpace
    (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n
    (P.succ_le_k_chainScales n m) hg t (GField.expChart B)
  refine ⟨(g ^ 2)⁻¹ * CA + CJ + CΓ / 2, Set.forall_mem_image.2 fun A hA ↦ ?_⟩
  have h₁ := hC g hg.le _ hB A (fluctDomain_mono hta hA)
  have h₂ := hCΓ (Set.mem_image_of_mem _ hA)
  linarith

/-- **The moved exponents of the steps are Borel at the regular configurations** (Core,
`thm:small-field-step`(iii) at the earlier steps, `def:regular-terms`: the old terms are analytic
on the spaces of pairs), in `blockRegime`: there is `α₀ > 0` such that for every regular constant
`0 < α ≤ α₀` there is a threshold `ε > 0` for which, for all couplings `g_j > 0`, all coefficients
`β_j` and all cut-offs `χ_j` of thresholds `t_j ≤ ε`, on every torus of the chain, at every level
`j + 1 ≤ n + 1` and every regular configuration `U` of the level
`j + 1`, the moved exponent `𝐏 + E_j(U_j(A))` is Borel on the set `g_j ‖A(b)‖ ≤ t_j`.

For a connected group the averages of the regular configurations form a chain of data for the
measurability of the old action
(`eventually_isOldActionMeasurableChain_chainRegularData_blockRegime`), along which the moved
exponent is Borel
(`IsOldActionMeasurableChain.measurable_domRestrict_torusMovedExponent`): the old action is a sum
of the logarithms of the step functionals of the earlier levels at the averages, Gaussian integrals
against a Borel family of forms (`Measurable.integral_gaussianOfForm`), Borel by induction on the
levels.

The group is connected, as in the Core (`sec:group`): the moves of the fluctuations keep the
regular configurations regular (`eventually_mapsTo_chainRegularLevel_blockRegime`) and `Γ` is
continuous (`exists_continuousOn_unitRealForm_torus`) for a connected group. -/
theorem eventually_measurable_chainMovedExponent_blockRegime [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.blockRegime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ j, 0 < g j) →
      (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k), ∀ U ∈ P.chainRegularLevel n m α (j + 1) hj,
        Measurable ((fluctDomain G.lieInput_of_compactSpace (g j) (t j)).domRestrict
          (torusMovedExponent P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj (g j)
            (torusOldAction P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v g β χ j)
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U))) := by
  filter_upwards [eventually_isOldActionMeasurableChain_chainRegularData_blockRegime]
    with P ⟨α₀, hα₀, h⟩
  refine ⟨α₀, hα₀, fun α hα hαα₀ ↦ ?_⟩
  obtain ⟨ε, hε, hεa, h⟩ := h α hα hαα₀
  refine ⟨ε, hε, fun g β χ t hg hχ n m j hj U hU ↦ ?_⟩
  exact (h g t (fun j ↦ (hg j).le) (fun j ↦ (hχ j).2) n m).measurable_domRestrict_torusMovedExponent
    (fun j _ ↦ (hg j).le)
    (fun j _ ↦ ⟨(hχ j).1.pos.le, (hχ j).2.trans hεa⟩)
    (fun j _ ↦ (hχ j).1) (hj := hj.trans le_rfl) (P.fieldAverage_mem_chainRegularData hU)

/-- Restrict the block estimate for Core `eq:fluctuation-weight` to `regime`. -/
theorem eventually_measurable_chainMovedExponent [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ j, 0 < g j) →
      (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ,
      ∀ j (hj : j + 1 ≤ (P.chainScales n m).k), ∀ U ∈ P.chainRegularLevel n m α (j + 1) hj,
        Measurable ((fluctDomain G.lieInput_of_compactSpace (g j) (t j)).domRestrict
          (torusMovedExponent P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j hj (g j)
            (torusOldAction P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
              Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v g β χ j)
            (fieldAverage (P.chainScales n m) P.isLogRadius (j + 1) hj U))) :=
  eventually_measurable_chainMovedExponent_blockRegime.filter_mono (regime_le_blockRegime G L)

/-- **The regular configurations of the levels form a chain for the old action** (Core,
`thm:small-field-step`(iii), `def:pair-space`, `prop:space-stability`(ii), `thm:unit-lattice`(i),
`lem:jacobian-factor`), in `blockRegime`: there is `α₀ > 0` such that for every regular constant
`0 < α ≤ α₀` there is a threshold `ε > 0` for which, for all couplings `g_j > 0`, all coefficients
`β_j` and all cut-offs `χ_j` of thresholds `t_j ≤ ε`, on every torus of the chain, the regular
configurations of the levels with the constant `α` (`chainRegularLevel`) form a chain up to the
level `n + 1` (`IsOldActionChain`).

It is `exists_isOldActionChain_torusRegularLevel`, the moves keeping the configurations regular
(`eventually_mapsTo_chainRegularLevel_blockRegime`) and the moved exponents being Borel
(`eventually_measurable_chainMovedExponent_blockRegime`). -/
theorem eventually_isOldActionChain_chainRegularLevel_blockRegime [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.blockRegime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ j, 0 < g j) →
      (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ,
        IsOldActionChain P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
          Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (n + 1) g β χ t
          (P.succ_le_k_chainScales n m)
          fun j ↦ ⋃ hj : j ≤ (P.chainScales n m).k, P.chainRegularLevel n m α j hj := by
  obtain ⟨Mc, hchain⟩ := exists_isOldActionChain_torusRegularLevel G L
  filter_upwards [eventually_le_pow_e_blockRegime G L Mc,
    eventually_mapsTo_chainRegularLevel_blockRegime,
    eventually_measurable_chainMovedExponent_blockRegime]
    with P hMc ⟨α₁, hα₁, hmaps⟩ ⟨α₂, hα₂, hmeas⟩
  obtain ⟨a, ha, ε₀, hε₀, hchain⟩ := hchain P.isLogRadius
  have hM : (0 : ℝ) < ((L ^ P.e : ℕ) : ℝ) := by exact_mod_cast pow_pos P.odd_L.pos _
  refine ⟨min (min α₁ α₂) (a / ((L ^ P.e : ℕ) : ℝ)), lt_min (lt_min hα₁ hα₂) (div_pos ha hM),
    fun α hα hαα₀ ↦ ?_⟩
  -- a regular constant small for the setting
  have hMα : ((L ^ P.e : ℕ) : ℝ) * α ≤ a := (le_div_iff₀' hM).1 (hαα₀.trans (min_le_right _ _))
  obtain ⟨ε₁, hε₁, hmaps⟩ :=
    hmaps α hα (hαα₀.trans ((min_le_left _ _).trans (min_le_left _ _)))
  obtain ⟨ε₂, hε₂, hmeas⟩ :=
    hmeas α hα (hαα₀.trans ((min_le_left _ _).trans (min_le_right _ _)))
  refine ⟨min ε₀ (min ε₁ ε₂), lt_min hε₀ (lt_min hε₁ hε₂), fun g β χ t hg hχ n m ↦ ?_⟩
  have ht (j : ℕ) : t j ≤ ε₀ ∧ t j ≤ ε₁ ∧ t j ≤ ε₂ :=
    ⟨(hχ j).2.trans (min_le_left _ _), (hχ j).2.trans ((min_le_right _ _).trans (min_le_left _ _)),
      (hχ j).2.trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hL : (P.chainScales n m).L = L := rfl
  exact @hchain (P.chainScales n m) hL P.e Scales.le_mT_torusChain P.R _ P.twentySeven_le_R
    hMc P.K.a₀v P.K.a₁v α hα.le hMα (n + 1) (P.succ_le_k_chainScales n m) g β χ t
    (fun j _ ↦ hg j) (fun j _ ↦ ⟨(hχ j).1.pos.le, (ht j).1⟩)
    (fun j hj U hU A hA ↦ hmaps n m j _ (g j) (t j) (hg j).le (ht j).2.1 U hU A hA)
    (fun j hj U hU ↦ hmeas g β χ t hg (fun j ↦ ⟨(hχ j).1, (ht j).2.2⟩) n m j _ U hU)

/-- Restrict the block estimate for Core `def:old-terms` to `regime`. -/
theorem eventually_isOldActionChain_chainRegularLevel [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ α₀ > (0 : ℝ), ∀ α, 0 < α → α ≤ α₀ →
      ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ) (t : ℕ → ℝ), (∀ j, 0 < g j) →
      (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ,
        IsOldActionChain P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
          Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (n + 1) g β χ t
          (P.succ_le_k_chainScales n m)
          fun j ↦ ⋃ hj : j ≤ (P.chainScales n m).k, P.chainRegularLevel n m α j hj :=
  eventually_isOldActionChain_chainRegularLevel_blockRegime.filter_mono (regime_le_blockRegime G L)

/-- **The chains of configurations for the old action exist near the trivial data** (Core,
`thm:small-field-step`(iii), `def:pair-space`, `prop:space-stability`(ii), `thm:unit-lattice`(i),
`lem:jacobian-factor`): in the regime there is a threshold `ε > 0` such that for all couplings
`g_j > 0`, all coefficients `β_j` and all cut-offs `χ_j` of thresholds `t_j ≤ ε`, on every torus of
the chain, at the data `e^{iB}` for `B` near `0`, there is a chain of
configurations up to the level `n + 1` (`IsOldActionChain`) which contains a configuration with the
data `e^{iB}`, necessarily the minimal configuration `U_{n+1}(e^{iB})`
(`IsOldActionChain.torusBackground_fieldAverage`); its moves then contain the moved minimisers
`U_n(A)` of the fluctuations with `g_n ‖A(b)‖ ≤ t_n`.

The chain is that of the regular configurations of the levels with a constant `α` small for the
setting (`eventually_isOldActionChain_chainRegularLevel`), and `U_{n+1}(e^{iB})` is regular
(`eventually_mem_chainRegularLevel_expChart`). -/
theorem eventually_exists_isOldActionChain [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ,
      ∀ᶠ B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
          LieSpace G.lieInput_of_compactSpace in 𝓝 0,
        ∃ 𝒰 : ℕ → Set (GField G (P.chainScales n m).size),
          IsOldActionChain P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
            Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (n + 1) g β χ t
            (P.succ_le_k_chainScales n m) 𝒰 ∧
          ∃ U ∈ 𝒰 (n + 1), fieldAverage (P.chainScales n m) P.isLogRadius (n + 1)
            (P.succ_le_k_chainScales n m) U = GField.expChart B := by
  filter_upwards [eventually_isOldActionChain_chainRegularLevel] with P ⟨α, hα, h⟩
  obtain ⟨ε, hε, h⟩ := h α hα le_rfl
  refine ⟨ε, hε, fun g β χ t hg hχ n m ↦ ?_⟩
  filter_upwards [P.eventually_mem_chainRegularLevel_expChart (n := n) m le_rfl hα] with B hB
  exact ⟨_, h g β χ t hg hχ n m, _, Set.mem_iUnion.2 ⟨_, hB.1⟩, hB.2⟩

/-- **The old action is Borel and bounded above at the moved minimisers of the step** (Core,
`thm:small-field-step`(iii) at the earlier steps: the old terms are the regular terms of the
families `𝐄^{(j)}`, `j ≤ n`, analytic and bounded on the spaces of pairs, `def:regular-terms`), in
the regime, for thresholds `t_j ≤ ε`, at the data `e^{iB}`, `B` near `0`, on every torus of the
chain: `A ↦ E(U_n(A))` is Borel and bounded above on the set
`g_n ‖A(b)‖ ≤ t_n`.  A configuration with the data `e^{iB}` lies in a chain of configurations
(`eventually_exists_isOldActionChain`), so the moved minimisers lie in the chain, along
which the old action of every level is bounded above
(`IsOldActionChain.bddAbove_image_torusOldAction`); the moved exponent `𝐏 + E(U_n(A))` is Borel,
and so is the remainder `𝐏` (`eventually_measurable_bddAbove_stepRemainder`).  The statement is
about these configurations only: the old action is a total function, with junk values off the
small fields, where the Core claims nothing. -/
theorem eventually_measurable_bddAbove_stepMovedOldAction [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
        Measurable ((fluctDomain G.lieInput_of_compactSpace (g n) (t n)).domRestrict
          fun A ↦ P.stepOldAction g β χ n m (P.stepMovedMinimiser (g n) n m B A)) ∧
        BddAbove ((fun A ↦ P.stepOldAction g β χ n m (P.stepMovedMinimiser (g n) n m B A)) ''
          fluctDomain G.lieInput_of_compactSpace (g n) (t n)) := by
  filter_upwards [eventually_exists_isOldActionChain, eventually_measurable_bddAbove_stepRemainder]
    with P ⟨ε₁, hε₁, hU⟩ ⟨ε₂, hε₂, hP⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun g β χ t hg hχ n m ↦ ?_⟩
  have hχ₁ (j : ℕ) : IsStepCutoff (χ j) (t j) ∧ t j ≤ ε₁ :=
    ⟨(hχ j).1, (hχ j).2.trans (min_le_left _ _)⟩
  filter_upwards [hU g β χ t hg hχ₁ n m, hP n m] with B ⟨𝒰, h𝒰, U, hmem, hW'⟩ hB
  have hM := h𝒰.measurable le_rfl hmem
  rw [hW'] at hM
  have hmov (A : P.StepFluct n m) (hA : A ∈ fluctDomain G.lieInput_of_compactSpace (g n) (t n)) :
      P.stepMovedMinimiser (g n) n m B A ∈ 𝒰 n := by
    have h := h𝒰.mapsTo le_rfl hmem hA
    rwa [hW'] at h
  obtain ⟨hPm, -⟩ := hB (g n) (t n) (hg n) (hχ n).1.pos.le ((hχ n).2.trans (min_le_right _ _))
  obtain ⟨C, hC⟩ := h𝒰.bddAbove_image_torusOldAction (fun j _ ↦ (hχ j).1) (fun j _ ↦ hg j) n
    n.le_succ
  refine ⟨?_, C, Set.forall_mem_image.2 fun A hA ↦ hC (Set.mem_image_of_mem _ (hmov A hA))⟩
  convert hM.sub hPm using 1
  funext A
  simp only [Set.domRestrict_apply, Pi.sub_apply, torusMovedExponent_eq, add_sub_cancel_left]

/-- **The fluctuation integrand of the step is integrable at the data `e^{iB}` near `B = 0`**
(Core, `thm:small-field-step`(iii), whose right side is finite, and `thm:fluctuation-integral`, by
which the integral converges): in the regime, there is a threshold `ε > 0` such that for all
couplings `g_j > 0`, all coefficients `β_j` and all cut-offs `χ_j` of thresholds `t_j ≤ ε`
(`IsStepCutoff`), on every torus of the chain, the integrand of the
fluctuation integral of the step is integrable against `μ_Γ` for `B` near `0`.  The cut-off keeps
`g ‖A(b)‖ ≤ t`, a compact set, where the exponent `Σ_Y 𝐕(Y; A) = 𝐏^{(n)}(g; A) + E(U_n(A)) -
E(U_{n+1})` is Borel and bounded above (`integrable_fluctIntegrand_of_bddAbove`): the
remainder by `eventually_measurable_bddAbove_stepRemainder`, the old action at the moved
minimisers by `eventually_measurable_bddAbove_stepMovedOldAction`, and `E(U_{n+1})` is a
constant. -/
theorem eventually_integrable_stepFluctIntegrand [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
        Integrable (P.stepFluctIntegrand g β χ n m B) (gaussianOfForm (P.stepGaussForm n m B)) := by
  filter_upwards [eventually_measurable_bddAbove_stepRemainder,
    eventually_measurable_bddAbove_stepMovedOldAction] with P ⟨ε₁, hε₁, hP⟩ ⟨ε₂, hε₂, hE⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun g β χ t hg hχ n m ↦ ?_⟩
  have hχ₂ (j : ℕ) : IsStepCutoff (χ j) (t j) ∧ t j ≤ ε₂ :=
    ⟨(hχ j).1, (hχ j).2.trans (min_le_right _ _)⟩
  filter_upwards [hP n m, hE g β χ t hg hχ₂ n m] with B hB ⟨hEm, C₂, hC₂⟩
  obtain ⟨hPm, C₁, hC₁⟩ := hB (g n) (t n) (hg n) (hχ n).1.pos.le
    ((hχ n).2.trans (min_le_left _ _))
  refine integrable_fluctIntegrand_of_bddAbove (hχ n).1 (hg n).le
    (measurable_domRestrict_torusExponent P.isLogRadius G.lieInput_of_compactSpace
      (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n
      (P.succ_le_k_chainScales n m) hPm hEm) ⟨C₁ + C₂ - P.stepOldAction g β χ n m
        (torusBackground P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
          Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v (n + 1) (P.succ_le_k_chainScales n m)
          (GField.expChart B)), Set.forall_mem_image.2 fun A hA ↦ ?_⟩
  have h₂ := hC₂ (Set.mem_image_of_mem _ hA)
  have h₁ := hC₁ (Set.mem_image_of_mem _ hA)
  rw [torusExponent_eq]
  linarith

/-- **The fluctuation integral of the step is positive at the data `e^{iB}` near `B = 0`** (Core,
`thm:small-field-step`(iii)), so that the fluctuation part of the step functional is the logarithm
of a positive number: the integral converges (`eventually_integrable_stepFluctIntegrand`), `Γ` is
positive definite (`eventually_isRealUnitAverage_posDef_stepGaussForm`), and the integrand is
positive near `A = 0` (`torusFluctIntegral_pos`). -/
theorem eventually_pos_stepFluctIntegral [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∃ ε > (0 : ℝ), ∀ (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)
      (t : ℕ → ℝ), (∀ j, 0 < g j) → (∀ j, IsStepCutoff (χ j) (t j) ∧ t j ≤ ε) →
      ∀ n m : ℕ, ∀ᶠ B in 𝓝 0,
        0 < P.stepFluctIntegral g β χ n m B := by
  filter_upwards [eventually_integrable_stepFluctIntegrand,
    eventually_isRealUnitAverage_posDef_stepGaussForm] with P ⟨ε, hε, hint⟩ hΓ
  refine ⟨ε, hε, fun g β χ t hg hχ n m ↦ ?_⟩
  filter_upwards [hint g β χ t hg hχ n m, hΓ n m] with B hB hB'
  exact torusFluctIntegral_pos hB'.2 (hχ n).1 (hg n).le hB

end ZeroCouplingSetting

end CoreLean.WilsonLoop
