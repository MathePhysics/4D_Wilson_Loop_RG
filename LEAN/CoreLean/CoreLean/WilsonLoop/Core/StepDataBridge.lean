import CoreLean.RetainedUnitLinearisingStep
import CoreLean.WilsonLoop.Core.TorusProblemBridge
import CoreLean.WilsonLoop.Core.StepUnitFormSetting

/-!
# Our setting of a step as upstream's step — the coordinate setting at the background

Upstream formalises the setting of a step of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`) as `RetainedUnit.IsStepSequence`
and `RetainedUnit.StepData` (`RetainedStepSetting.lean`), on the sequence `S : SeqDom` of domains
of the torus, and proves `prop:unit-linearising`(iv), the step, in those terms
(`RetainedUnit.retained_unit_linearising_step`): the sets `𝖻(𝒪)`, `𝖼(𝒪)`, the data on the layer
`Γ_n` and `V^{(n)} = M^n(U_{n+1})` form a setting of the coordinates.  Ours is
`DomainSeq.IsStepSetting` (`Core/UnitLattice.lean`) with the background `U_{n+1}`
(`DomainSeq.stepBackground`, the minimiser of the torus in the axial gauge of a transport rule).

This file reads our setting of a step in upstream's terms: the sequence `D.toSeqDom` is a step
(`IsStepSetting.isStepSequence`), the background is upstream's regular field with the constant
`B₃ ε₁` and has the data `V` on the layers (`IsStepSetting.regularField_stepBackground`,
`IsStepSetting.layerData_stepBackground`), so upstream's step
(`RetainedUnit.retained_unit_linearising_step_of_regularField`) gives a setting of the coordinates
at the background (`exists_coordSetting_stepBackground`).  With `Core/StepUnitFormSetting.lean` our
form of the unit lattice of the step is upstream's form at that setting
(`exists_coordSetting_unitForm_stepBackgroundData`).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.isStepSequence`: our setting of a step of the order
  `n` makes `D.toSeqDom` upstream's step of the order `n`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.regularField_stepBackground`: the background is
  upstream's regular field with the constant `B₃ ε₁` (`thm:minimiser`(i)).
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.layerData_stepBackground`: upstream's data of the
  background on the bonds of the layers are `V`.
* `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.criticalField_stepBackground`,
  `CoreLean.WilsonLoop.DomainSeq.IsStepSetting.minimalField_stepBackground`: the background is
  upstream's critical field, and upstream's minimal field for `0 ≤ a^v_0 ≤ c₂`.
* `CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_stepBackground_of_le`,
  `CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_stepBackground`: `prop:unit-linearising`(iv)
  at the background of our step, for every transport rule: a setting of the coordinates of radius
  `r₀(r_G/(16L))` with the sets `𝖼(𝒪)`, `𝖻(𝒪)`, the fixed field `V` on `Γ_n`,
  `σ.Vref = V^{(n)}` and `u_c(z_c) = V^{(n)}(γ_c)`.
* `CoreLean.WilsonLoop.DomainSeq.exists_coordSetting_unitForm_stepBackgroundData`: at such a
  setting our form of the unit lattice of the step at the background is the symmetrisation of
  upstream's `unitBil` and, on the diagonal, upstream's `unitForm`, on the functions on `𝖻(𝒪)`.

## Implementation notes

* **Upstream's `StepData`.**  Upstream states `prop:unit-linearising`(iv) for
  `RetainedUnit.StepData`, whose fields are the data `V` and their regularity, the bound
  `ε₁ ≤ ε_BF` of `thm:background-field`, the regularity of `U_{n+1}`, its data, minimality and
  criticality, and its axial gauge for the *mean* transports (`RetainedGaugedBound.AxialOnBlock`,
  upstream's `.mean`, read with upstream's holomorphic averages).  At our background the fields
  of the data and of the regularity, the data, the minimality and the criticality of `U_{n+1}`
  follow from `IsStepSetting`, under `1 ≤ B₃`, `B₃ ε₁ ≤ c₂` (the regularity of the data with
  upstream's averages, and the data of `U_{n+1}`), `0 ≤ a^v_0 ≤ c₂` (the minimality, a bound which
  the numbers of `thm:minimiser` satisfy) and `ε₁ ≤ ε_BF`, a parameter of upstream's structure
  which `IsStepSetting` does not record.  The axial gauge does not follow: our background is in
  the axial gauge of the transport rule `𝔱` of its definition, for every rule (`TransportRule`),
  and the Core's mean rule is not yet an instance of `TransportRule` (`Core/AxialGauge.lean`).
  So this file does not build a `StepData` of our background.  The other route is upstream's
  `RetainedUnit.exists_stepData` (`RetainedStepFamily.lean`), which builds a `StepData` for given
  regular data with upstream's own minimiser in its axial gauge of the mean transports; that
  minimiser is our background only for the mean rule.
* **No `StepData` is needed for the setting of the coordinates.**  Upstream's proof of
  `prop:unit-linearising`(iv) reads only the regularity of `U_{n+1}` and its data, and is stated
  for those (`RetainedUnit.retained_unit_linearising_step_of_regularField`); the setting of the
  coordinates of this file is obtained from that form, for every transport rule.
* **The number.**  The number `α` of `exists_coordSetting_stepBackground_of_le` combines
  upstream's `α_ul` at `h = (L - 1)/2` and `r_M = r_G/(16L)` (`avgHoloRadius`) with `2 c₂`, which
  gives `B₃ ε₁ ≤ c₂` for the data of the background.  The statements are in the forms
  `HoldsAtSteps` and `HoldsAtStepsOfLe` (`Core/UnitLattice.lean`).

## References

* Core, `def:step-setting`, `def:coordinate-setting`, `prop:unit-linearising`(iv),
  `thm:minimiser`(i), `def:regular-fields`, `def:minimal`, `lem:average-domain`(i),
  `def:unit-form`, `eq:unit-form`.
-/

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open MultiscaleAverages Lattices SequenceIndex SequenceAverages RetainedGauge RetainedUnit
  RetainedVariational

/-! ### The setting of a step in upstream's terms -/

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} [NeZero R]
  {hG : G.LieInput} {a₀v a₁v B₃ ε₁ : ℝ} {Mc n : ℕ} {V : Data G S}

omit [NeZero N] in
/-- **Our setting of a step is upstream's step** (Core, `def:step-setting`): in the setting of a
step of the order `n < k`, the sequence `D.toSeqDom` has `n < k`, `Ω_j = ∅` for `j > n + 1`, the
block size `M = L^e ≥ M_c` and the separation `R ≥ 27` (`RetainedUnit.IsStepSequence`). -/
theorem IsStepSetting.isStepSequence (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁)
    (hn : n + 1 ≤ S.k) : IsStepSequence D.toSeqDom n Mc where
  lt_k := hn
  empty _ hj :=
    (congrArg S.toTorus (Finset.subset_empty.1 (hset.Ω_eq_empty ▸ D.Ω_anti hj))).trans
      S.toTorus_empty
  block := hset.blockSize_le
  sep := hset.twentySeven_le_R

/-- **The background of a step is upstream's regular field with the constant `B₃ ε₁`** (Core,
`thm:minimiser`(i): `U_{n+1} ∈ 𝔘(B₃ ε₁)`): for a connected `G`, in the setting of a step with
`L ≤ M_c`, `0 ≤ B₃` and `ε₁ ≤ a^v_1`, for every transport rule
(`IsStepSetting.mem_regularFields_stepBackgroundField`, `restrict_univ_mem_regularFields_iff`). -/
theorem IsStepSetting.regularField_stepBackground
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (𝔱 : TransportRule G S) :
    RegularField D.toSeqDom hG ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0)
      (B₃ * ε₁) :=
  (restrict_univ_mem_regularFields_iff hG (mul_nonneg hB₃ hset.nonneg) _).1
    (hset.mem_regularFields_stepBackgroundField hconn hLMc hε₁ 𝔱)

/-- **The background of a step has the data `V`** (Core, `def:step-setting`(iii), `def:minimal`:
`U_{n+1} ∈ 𝔙(V)`): for a connected `G`, in the setting of a step with `L ≤ M_c`, `0 ≤ B₃`,
`ε₁ ≤ a^v_1` and `B₃ ε₁ ≤ c₂`, for every transport rule, upstream's data `layerData` of the
background on the bonds of the layers of `D.toSeqDom` are `V`.  The constraints of `𝔙(V)` are
read with the Core's averages; on `𝔘(B₃ ε₁)` they are upstream's (`layerData_eq_toLayer_iff`). -/
theorem IsStepSetting.layerData_stepBackground
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hB₃ : 0 ≤ B₃)
    (hε₁ : ε₁ ≤ a₁v) (hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S) :
    layerData D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) =
      V.toLayer D := by
  have hU := hset.mem_regularFields_stepBackgroundField hconn hLMc hε₁ 𝔱
  have hmin := hset.isMinimal_stepBackgroundField hconn hLMc hε₁ 𝔱
  rw [stepBackgroundField, SupportField.restrict_extend] at hU hmin
  rw [stepBackground, ← GField.toConfig_cast, stepBackgroundField, layerData_eq_toLayer_iff hr
    (D.containsLayerBlocks_univ.extend_mem_layerAvgDomain hr (hset.two_mul_L_le hLMc) hG
      (mul_nonneg hB₃ hset.nonneg) hc hU V.background)]
  exact fun j hj b hb ↦ hmin.1.2 j hj b hb (Finset.mem_univ _) (Finset.mem_univ _)

/-- **The background of a step is upstream's critical field** (Core, `def:minimal`(i),
`thm:minimiser`(ii)): for a connected `G`, in the setting of a step with `L ≤ M_c` and
`ε₁ ≤ a^v_1`, for every transport rule, the background is stationary against the real variations
in the kernel of upstream's average (`RetainedVariational.CriticalField`).  The minimal fields are
critical under the minimal orbit of `thm:minimiser` (`MinimalOrbit.isCritical_of_isMinimal`). -/
theorem IsStepSetting.criticalField_stepBackground
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (𝔱 : TransportRule G S) :
    CriticalField D.toSeqDom hG ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) :=
  (hset.minimalOrbit.isCritical_of_isMinimal hset.nonneg hε₁ hset.isRegularData
    (hset.isMinimal_stepBackgroundField hconn hLMc hε₁ 𝔱)).criticalField_cast

/-- **The background of a step is upstream's minimal field** (Core, `def:minimal`(ii),
`def:step-setting`(iii)): for a connected `G`, in the setting of a step with `L ≤ M_c`,
`ε₁ ≤ a^v_1` and `0 ≤ a^v_0 ≤ c₂`, for every transport rule, the background is minimal in
upstream's `DataFibre ∩ RegularField a^v_0` with the data `V` (`RetainedVariational.MinimalField`).
The bound `a^v_0 ≤ c₂` (which the numbers of `thm:minimiser` satisfy,
`MinimiserConstants.Fits.a₀v_le_regAvgSmallConst`) makes the class `𝔘(a^v_0) ∩ 𝔙(V)` read with
the Core's averages upstream's, read with its holomorphic averages
(`isMinimal_restrict_univ_iff`). -/
theorem IsStepSetting.minimalField_stepBackground
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (ha₀ : 0 ≤ a₀v) (hc₀ : a₀v ≤ regAvgSmallConst G r S.L) (𝔱 : TransportRule G S) :
    MinimalField D.toSeqDom hG a₀v (V.toLayer D)
      ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) :=
  (isMinimal_restrict_univ_iff hr (hset.two_mul_L_le hLMc) hG ha₀ hc₀ _).1
    (hset.isMinimal_stepBackgroundField hconn hLMc hε₁ 𝔱)

/-! ### The setting of the coordinates at the background -/

/-- **`prop:unit-linearising`(iv) at the background of a step, the general form** (Core,
`def:coordinate-setting`, `def:step-setting`, `prop:unit-linearising`(iv) and its proof, the
step): for a connected `G` there is a number `α > 0`, depending on `L`, `G` and `r` only, such
that in the setting of a step with `L ≤ M_c`, `0 ≤ B₃`, data regular with a constant
`ε₁ ≤ a^v_1` and `2 B₃ ε₁ ≤ α`, for every transport rule, there is a setting `σ` of the
coordinates of the order `n` (upstream's `CoordSetting`) of radius `r₀(r_G/(16L))` whose coarse
and fine bonds are `𝖼(𝒪)` and `𝖻(𝒪)` of `D.toSeqDom`, whose fixed field is the data `V` on the
bonds of the layer `Γ_n`, whose reference configuration is `V^{(n)} = M^n(U_{n+1})` (with
upstream's holomorphic averages, `averaged`), and with `u_c(z_c) = V^{(n)}(γ_c)`.

Upstream's `retained_unit_linearising_step_of_regularField` at the background, which is regular
with the constant `B₃ ε₁` (`IsStepSetting.regularField_stepBackground`) and has the data `V`
(`IsStepSetting.layerData_stepBackground`).  The Core's form is
`exists_coordSetting_stepBackground`. -/
theorem exists_coordSetting_stepBackground_of_le
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    HoldsAtStepsOfLe hr hG L fun _ _ _ _ D _ 𝔱 n _ V a₀v a₁v _ _ ↦
      ∃ σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
          D.toSeqDom.mT D.toSeqDom.k n,
        (∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bO D.toSeqDom n) ∧
        σ.Vref = averaged D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) n ∧
        σ.fixed = layerConfig D.toSeqDom (V.toLayer D) n ∧
        ∀ c ∈ σ.cset,
          σ.u c (zc (cm (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n c) c.1 (hS D.toSeqDom)) =
            (averaged D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) n).hol
              (LatticePaths.segZ c.1 (cm (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n c)
                (hS D.toSeqDom)) := by
  by_cases hL : 3 ≤ L
  swap
  · exact ⟨1, one_pos, fun S hS ↦ absurd (hS ▸ S.three_le_L) hL⟩
  have hrM : 0 < avgHoloRadius r L := div_pos hr.pos (by positivity)
  obtain ⟨αul, hαul, -, hstep⟩ := retained_unit_linearising_step_of_regularField G G.isClosed_mats
    hG ((L - 1) / 2) (by omega) (avgHoloRadius r L) hrM
  refine ⟨min αul (2 * regAvgSmallConst G r L),
    lt_min hαul (by have := regAvgSmallConst_pos G hr.pos (by omega : 0 < L); positivity),
    fun S hS e he R D _ 𝔱 n hn V a₀v a₁v B₃ ε₁ Mc hset hLMc hB₃ hε₁ hα ↦ ?_⟩
  subst hS
  have h2 : 2 * (B₃ * ε₁) ≤ min αul (2 * regAvgSmallConst G r S.L) := by linarith
  have hc : B₃ * ε₁ ≤ regAvgSmallConst G r S.L := by linarith [h2.trans (min_le_right _ _)]
  exact hstep D.toSeqDom rfl (hset.isStepSequence hn) hLMc _
    (hset.regularField_stepBackground hconn hLMc hB₃ hε₁ 𝔱)
    (mul_nonneg hB₃ hset.nonneg) (h2.trans (min_le_left _ _)) (V.toLayer D) (fun c ↦ (V _ _ _).2)
    (hset.layerData_stepBackground hconn hLMc hB₃ hε₁ hc 𝔱)

/-- **`prop:unit-linearising`(iv) at the background of a step** (Core, `def:coordinate-setting`,
`def:step-setting`, `prop:unit-linearising`(iv) and its proof, the step): the conclusion of
`exists_coordSetting_stepBackground_of_le` in the setting of a step with `L ≤ M_c`, `1 ≤ B₃` and
`2 B₃ a^v_1 ≤ α`: a setting `σ` of the coordinates of radius `r₀(r_G/(16L))` with the sets
`𝖼(𝒪)`, `𝖻(𝒪)`, the fixed field `V` on `Γ_n`, `σ.Vref = V^{(n)}` and
`u_c(z_c) = V^{(n)}(γ_c)`.  The same clause of `prop:unit-linearising`(iv) in our coordinates of
the unit lattice is `exists_isNearTrivialWith_stepBackground`. -/
theorem exists_coordSetting_stepBackground
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    HoldsAtSteps hr hG L fun _ _ _ _ D _ 𝔱 n _ V a₀v a₁v _ _ ↦
      ∃ σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
          D.toSeqDom.mT D.toSeqDom.k n,
        (∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bO D.toSeqDom n) ∧
        σ.Vref = averaged D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) n ∧
        σ.fixed = layerConfig D.toSeqDom (V.toLayer D) n ∧
        ∀ c ∈ σ.cset,
          σ.u c (zc (cm (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n c) c.1 (hS D.toSeqDom)) =
            (averaged D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) n).hol
              (LatticePaths.segZ c.1 (cm (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n c)
                (hS D.toSeqDom)) :=
  (exists_coordSetting_stepBackground_of_le hconn hr hG L).holdsAtSteps

/-- **At the background of a step our form of the unit lattice is upstream's form at a setting
of the step** (Core, `def:unit-form`, `eq:unit-form`, `def:coordinate-setting`,
`prop:unit-linearising`(iv)): for a connected `G` there is a number `α > 0`, depending on `L`,
`G` and `r` only, such that in the setting of a step with `L ≤ M_c`, `1 ≤ B₃` and
`2 B₃ a^v_1 ≤ α`, for every transport rule, there is a setting `σ` of the coordinates of radius
`r₀(r_G/(16L))` with the coarse bonds `𝖼(𝒪)`, the fine bonds `𝖻(𝒪)`, the fixed field `V` on
`Γ_n`, `σ.Vref = V^{(n)} = M^n(U_{n+1})` and `u_c(z_c) = V^{(n)}(γ_c)`
(`exists_coordSetting_stepBackground`), at which our form of the unit lattice of the step at the
background, at two functions on `𝖻(𝒪)`, is the symmetrisation of upstream's `unitBil` of the
torus at the background pair `(U_{n+1}, J(U_{n+1}))`, and on the diagonal upstream's `unitForm`
(`unitForm_stepBackgroundData_eq_unitBil`, `unitForm_stepBackgroundData_eq_unitForm`).
Upstream's statements about `RetainedUnit.unitForm` at the settings of its step are so statements
about our form. -/
theorem exists_coordSetting_unitForm_stepBackgroundData
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    HoldsAtSteps hr hG L fun _ _ _ _ D _ 𝔱 n hn V a₀v a₁v _ _ ↦
      ∃ σ : CoordSetting G (r0 (hS D.toSeqDom) (avgHoloRadius r D.toSeqDom.L)) (hS D.toSeqDom)
          D.toSeqDom.mT D.toSeqDom.k n,
        (∀ c, c ∈ σ.cset ↔ c ∈ cO D.toSeqDom n) ∧ (∀ b, b ∈ σ.bset ↔ b ∈ bO D.toSeqDom n) ∧
        σ.Vref = averaged D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) n ∧
        σ.fixed = layerConfig D.toSeqDom (V.toLayer D) n ∧
        (∀ c ∈ σ.cset,
          σ.u c (zc (cm (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n c) c.1 (hS D.toSeqDom)) =
            (averaged D.toSeqDom ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast D.size_eq_N0) n).hol
              (LatticePaths.segZ c.1 (cm (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n c)
                (hS D.toSeqDom))) ∧
        (∀ X X' : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n),
          (∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) → (∀ b ∉ bO D.toSeqDom n, X' b.1 b.2 = 0) →
          unitForm hG (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V)
              (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X)
              (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X') =
            (2 : ℂ)⁻¹ *
              (unitBil hG D.toSeqDom n Set.univ
                  ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n))
                  (Form1.cast (D.size_eq_N0_oldSeq n) (D.stepCurrent hr hG 𝔱 a₀v a₁v V)) σ X X' +
                unitBil hG D.toSeqDom n Set.univ
                  ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n))
                  (Form1.cast (D.size_eq_N0_oldSeq n) (D.stepCurrent hr hG 𝔱 a₀v a₁v V)) σ X'
                  X)) ∧
        ∀ X : Form1 N (nn (hS D.toSeqDom) D.toSeqDom.mT D.toSeqDom.k n),
          (∀ b ∉ bO D.toSeqDom n, X b.1 b.2 = 0) →
          unitForm hG (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V)
              (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X)
              (Form1.cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X) =
            RetainedUnit.unitForm hG D.toSeqDom n Set.univ
              ((D.stepBackground hr hG 𝔱 a₀v a₁v V).cast (D.size_eq_N0_oldSeq n))
              (Form1.cast (D.size_eq_N0_oldSeq n) (D.stepCurrent hr hG 𝔱 a₀v a₁v V)) σ X :=
  ((exists_coordSetting_stepBackground hconn hr hG L).and
      ((unitForm_stepBackgroundData_eq_unitBil hconn hr hG L).and
        (unitForm_stepBackgroundData_eq_unitForm hconn hr hG L))).mono
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨⟨σ, hc, hb, hV, hf, hu⟩, hBil, hForm⟩ ↦
      ⟨σ, hc, hb, hV, hf, hu, hBil σ hc hV, hForm σ hc hV⟩

end DomainSeq

end WilsonLoop

end CoreLean
