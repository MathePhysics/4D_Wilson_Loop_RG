module

public import CoreLean.WilsonLoop.Core.DeterminingSetBridge
public import CoreLean.WilsonLoop.Core.StepCoordinateSetting
public import CoreLean.WilsonLoop.Core.StepDataBridge
public import CoreLean.WilsonLoop.Core.UnitCovariance
public import CoreLean.WilsonLoop.Core.UnitFormCovariance
public import CoreLean.WilsonLoop.Core.UnitLatticeDecay
public import CoreLean.WilsonLoop.Core.UnitLatticeKernel

/-!
# The covariance of the unit lattice of a step: `thm:unit-lattice`(i), (ii), (iv)

In the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`), the form of the unit lattice `Δ^{(n)}` and its covariance `C^{(n)}(Λ)`
(`def:unit-form`) are the objects of `Core/UnitForm.lean` and `Core/UnitCovariance.lean` at the
data of the step (`DomainSeq.stepData`, `Core/StepUnitData.lean`).  This file states
`thm:unit-lattice`(i) (positivity), (ii) (decay) and (iv) (gauge covariance) at the points of a
step (`StepPoint`, `Core/StepPoint.lean`), and proves from (i) that the covariance is defined.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_isRealUnitAverage_stepData`: at every gauge field with
  small plaquettes the average `M^n(U)` of a step is real and invertible on `𝖼(𝒪)`;
  `CoreLean.WilsonLoop.StepPoint.exists_isRealUnitAverage_background`: so at the background of a
  step, with numbers uniform in the construction.
* `CoreLean.WilsonLoop.DomainSeq.exists_le_unitForm_stepData_of_mem_regularFields`: the proof of
  (i) up to its conclusion: `⟨B, Δ^{(n)} B⟩ ≥ γ₀ Σ_b tr B(b)²` for the functions `B` on `𝖻(𝒪)` with
  `Q̃ B = 0`, at every pair `(U, J(U))`, `U ∈ 𝔘(α)`, `M α ≤ a₉`; proved from the bound of the
  real part and the realness of upstream's form at the setting of the step
  (`Core/UnitLatticeKernel.lean`).
* `CoreLean.WilsonLoop.DomainSeq.exists_unitLattice_positivity_of_mem_regularFields`,
  `CoreLean.WilsonLoop.DomainSeq.exists_unitLattice_posDef_of_mem_regularFields`:
  `thm:unit-lattice`(i) and the positive-definiteness at every field `U ∈ 𝔘(α)` of the torus,
  `M α ≤ a₉`, in place of the background (the Core's proof uses the background only through
  `U_{n+1} ∈ 𝔘(B₃ ε₁)`); `CoreLean.WilsonLoop.posDef_unitRealForm_of_le`: a lower bound
  `γ Σ_b tr B̃(b)²`, `γ > 0`, makes the form positive definite.
* `CoreLean.WilsonLoop.DomainSeq.exists_unitLattice_positivity`,
  `CoreLean.WilsonLoop.DomainSeq.unitLattice_positivity`: `thm:unit-lattice`(i), proved from the
  two statements above and `IsRealUnitAverage.ofReal_mul_fluctPairing_le_unitProj`
  (`Core/UnitCovariance.lean`), the background lying in `𝔘(max(B₃, 0) ε₁)`; the first with the
  numbers explicit, `γ₀` and `M_c` independent of `r` and of the numbers of `thm:minimiser`.
* `CoreLean.WilsonLoop.DomainSeq.exists_unitLattice_posDef`,
  `CoreLean.WilsonLoop.DomainSeq.unitLattice_posDef`: the form of `def:unit-form`(iii) is positive
  definite on the functions on every `T ⊆ 𝖻^*(𝒪)`, in particular on `𝖻^*(Λ)`, so that `C^{(n)}(Λ)`
  and `μ_{C^{(n)}(Λ)}` are defined; proved from (i).
* `CoreLean.WilsonLoop.DomainSeq.exists_blockKernel_decay_stepData_of_mem_regularFields`: the
  bounds of (ii) on the kernels of `Γ` and `C^{(n)}` on `𝖻^*(Λ)`, for every `Λ`, at every pair
  `(U, J(U))`, `U ∈ 𝔘(α)`, `M α ≤ a₉`; proved from upstream's decay of `Γ_R` and `Γ_R⁻¹` at the
  setting of the step (`RetainedUnit.exists_GamR_decay_of_isStepAt`,
  `Core/UnitLatticeDecay.lean`).
* `CoreLean.WilsonLoop.DomainSeq.unitLattice_decay`: `thm:unit-lattice`(ii), proved from the
  statement above, the background lying in `𝔘(max(B₃, 0) ε₁)`; `δ₃, B₇` depend on `L` and `G`
  only, and the bound of the covariance holds on every `Λ`.
* `CoreLean.WilsonLoop.DomainSeq.unitLattice_covariance`: `thm:unit-lattice`(iv), the gauge
  transformations, at every pair at which the transports read by the form are means
  (`UnitFormData.HasMeanTransports`); proved from the covariance of the form of any data
  (`unitForm_gauge`, `unitGamma_gauge`, `unitCovariance_gauge`, `Core/UnitFormCovariance.lean`),
  through `stepData_gauge` and `siteGauge_stepData`.

## Implementation notes

* **The background** is the minimiser of the torus in the axial gauge (`stepBackground`), as in
  `def:step-setting`(iii); the statements hold for every transport rule `𝔱` of the axial gauge, of
  which the Core uses the mean transports.
* **The numbers.**  The numbers `γ₀, δ₃, a₉, B₇` depend on `L` and `G` only, and on the numbers
  `a^v_0, a^v_1, B_3` of `thm:minimiser`, which depend on `L` and `G` only.  The block size `M_c`
  of `def:minimal-sequence` (`eq:layer-condition`), with the condition `M_* ≥ L² M_c` of
  `def:block-size` under which the step is taken, is not formalised and is quantified with them.
  The parts of the theorem are stated separately, each with its own numbers: a smaller `a₉` and a
  larger `M_c` serve all of them.  In (i) the number `γ₀`, and in (ii) the numbers `δ₃, B₇`, are
  independent of `a^v_0, a^v_1, B_3`, and `a₉` depends on `B_3` only, for all values of these
  numbers.
* **The proof of (i).**  The Core proves `⟨B, Δ^{(n)} B⟩ ≥ (γ'/32) ‖B‖²` for the functions `B`
  on `𝖻(𝒪)` with `Q̃ B = 0` at the background, and concludes with `B = C B̃`.  The first part is
  `exists_le_unitForm_stepData_of_mem_regularFields`, stated at every field of `𝔘(α)` with
  `M α ≤ a₉` (the background lies in `𝔘(B₃ ε₁)`).  It is proved from two statements in upstream's
  terms, at the setting of the step at the field (`Core/UnitLatticeKernel.lean`, which imports
  upstream's library only), neither using the other: the bound of the real part of upstream's
  form (`RetainedUnit.exists_le_re_unitForm_of_isStepAt`), which is upstream's assembled proof
  of the Core's steps (`RetainedUnit.unit_lattice_i_bg`, `RetainedUnitLatticeFinal.lean`) at the
  Dirichlet domain the torus and a setting of the step of a fixed radius, and the realness of the
  form on `𝔤` (`RetainedUnit.exists_im_unitForm_eq_zero_of_isStepAt`), proved from the statement
  that the operators of the form preserve `𝔤`
  (`RetainedUnit.exists_unitFormPreservesLie_of_isStepAt`, which rests on
  `RetainedUnit.exists_Qseq_oldSeq_mem_lie_of_regularField` and
  `RetainedUnit.exists_dirichletG1_oldSeq_mem_real_of_regularField`).  The conclusion is
  `IsRealUnitAverage.ofReal_mul_fluctPairing_le_unitProj`.  For the numbers
  `B₃ < 0` or `a^v_1 < ε₁`, which the Core's numbers do not take, the background lies in
  `𝔘(max(B₃, 0) ε₁)` too (`IsStepSetting.mem_regularFields_max_stepBackgroundField`), so that no
  hypothesis on the numbers is needed.
* **The proof of (ii).**  The Core bounds the kernels at the background from the decay of the
  walk expansions of `Γ` and its inverse.  Upstream proves the bounds for the entries of its
  matrices `Γ_R` and `Γ_R⁻¹` in its orthonormal coordinates (`unit_lattice_ii_final`), at the
  Dirichlet domain the torus; `RetainedUnit.exists_GamR_decay_of_isStepAt` takes them at a setting
  of the step of a fixed radius, which is real there
  (`RetainedUnit.exists_isReal_of_isStepAt`).  The entries are the entries of our kernels
  (`IsStepAt.GamR_eq_toMatrix'_unitGamma`, `IsStepAt.toMatrix'_unitCovariance_eq_inv_GamR`,
  `RetainedUnit.toMatrix'_unitCoords_conj_apply`), and the norm of a kernel is at most `dim 𝔤`
  times its largest entry (`RetainedUnit.norm_blockKernel_le_of_abs_toMatrix'_unitCoords_le`).
  The bounds hold on every `Λ`, not only the unions of cubes of `π_{n+1}` in `𝒪`.
* **The domains `Λ`** of the Core are the subsets of `𝒪` which are unions of cubes of `π_{n+1}`,
  the cubes of the grid of the order `e + n + 1` (`M = L^e`), as in `DomainSeq.isUnion`; (ii) is
  stated for every set `Λ` of fine sites.
* **The distance** of the kernels is the supremum distance of the torus `T^{(n)}`, in the unit
  `a_n`; the Core's `|b_- - b'_-| / a_n` is equivalent to it up to a factor `2`, absorbed into
  `δ₃`.
* **Covariance.**  (iv) is stated at every pair of the fine lattice at which the transports read
  by the form are the means of `lem:group-mean` (`UnitFormData.HasMeanTransports`): those of the
  averages `M^j(𝐔)`, `j < n`, read by the operators `Q`, `Q'` and `𝖢^{(2)}` of the old sequence
  on the cones below its layers, and those of `V^{(n)}` at the blocks of `Γ_{n+1}`.  The
  transports are the only objects of the form whose total definitions are not covariant
  otherwise; this is the Core's "pair at which the operators [...] exist" of `def:unit-form`.  The
  proof rests on the covariance of the operators `H_1` and `(Q G_1 Q^*)^{-1} - 𝖺` of the pair
  (`PairConcrete.Data.H1_gauge`, `PairConcrete.Data.blockOperator_gauge`).  The
  covariance under the isometries of the torus is not stated: there is no API of the isometries of
  the torus.
* **The group.**  The lower bounds, the positivity, the positive-definiteness and the decay of the
  unit lattice (`exists_le_unitForm_stepData_of_mem_regularFields`, `exists_unitLattice_positivity`,
  `unitLattice_positivity`, `exists_unitLattice_posDef`, `unitLattice_posDef`,
  `unitLattice_posDef_starBonds`, `exists_blockKernel_decay_stepData_of_mem_regularFields`,
  `unitLattice_decay`) use the connectedness of the Core's group (`sec:group`), the typeclass
  `[ConnectedSpace G.carrier]`, through upstream's unit lattice.  The other statements
  (`exists_isRealUnitAverage_stepData`, `StepPoint.exists_isRealUnitAverage_background`,
  `stepData_gauge`, `siteGauge_stepData`, `unitLattice_covariance`) do not assume the group
  connected.

## References

* Core, `def:step-setting`, `def:minimal-sequence`, `def:block-size`, `def:unit-form`,
  `def:unit-walks`(iii), `thm:unit-lattice`, `thm:minimiser`, `lem:group-mean`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

open scoped ComplexOrder

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open _root_.CoreLean.GaugeGroup Scales

/-! ### `thm:unit-lattice` -/

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The average of a step at a gauge field with small plaquettes is real and invertible**
(Core, `prop:unit-linearising`(iv), the case of a step, with `lem:unit-average-bond`(i), (iv)):
there is a number `β > 0`, depending on `L` and `G` (and `r`) only, such that for every sequence
of domains with the scale factor `L` and `2L ≤ RM`, every order `n < k` and every gauge field `U`
whose plaquettes with corners in `Ω_n` are at most `α (a₀/a_n)²`, `0 ≤ α ≤ β`, the average
`M^n(U)` of the data of the step at `U` is a real invertible average at the bonds of `𝖼(𝒪)`
(`IsRealUnitAverage`), at every current (`exists_isNearTrivialWith_stepData`,
`IsRealUnitAverage.of_isNearTrivialWith`). -/
theorem exists_isRealUnitAverage_stepData (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ β > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e → ∀ {n : ℕ} (hn : n + 1 ≤ S.k)
      (U : GField G S.size) {α : ℝ}, 0 ≤ α → α ≤ β →
      D.HasSmallPlaquettes n U α →
      ∀ J : Form1 N S.size, IsRealUnitAverage G r S.L (D.stepData r n hn U.toConfig J).config
        (D.stepCoordinateSets n hn).coarse := by
  obtain ⟨β, hβ, h⟩ := exists_isNearTrivialWith_stepData (G := G) (N := N) hr L
  exact ⟨β, hβ, fun {S} hS e he R _ D hRM n hn U α hα hαβ hU J ↦
    IsRealUnitAverage.of_isNearTrivialWith hG hr S.odd_L
      (le_trans (by norm_num) (S.three_le_cellNum_succ hn)) unitNearRadius_le_two_mul
      fun c hc ↦ (h hS D hRM hn U hα hαβ hU J c hc).imp fun _ ↦ Exists.imp fun _ h ↦ ⟨h.1, h.2.1⟩⟩

/-- **The average of a step at the background is real and invertible** (Core,
`prop:unit-linearising`(iv) at the background of a step): there is a number
`β > 0`, depending on `L`, `G` and `r` only, such that at every point of a step with the scale
factor `L`, in the setting of a step for a bound `M_c ≥ L`, with `M max(B₃, 0) ε₁ ≤ β`, the average
`V^{(n)}` of the data of the form at the background is a real invertible average at the bonds of
`𝖼(𝒪)`, for all numbers `a^v_0, a^v_1, B₃` and every transport rule: the background lies in
`𝔘(max(B₃, 0) ε₁)` (`IsStepSetting.mem_regularFields_max_stepBackgroundField`), where
`DomainSeq.exists_isRealUnitAverage_stepData` applies. -/
theorem _root_.CoreLean.WilsonLoop.StepPoint.exists_isRealUnitAverage_background
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ β > (0 : ℝ), ∀ p : StepPoint G, p.S.L = L → ∀ {Mc : ℕ}, L ≤ Mc →
      p.IsStepSetting hr hG Mc → (p.blockSize : ℝ) * (max p.B₃ 0 * p.ε₁) ≤ β →
      IsRealUnitAverage G r p.S.L (p.backgroundData hr hG).config
        (p.D.stepCoordinateSets p.n p.succ_le_k).coarse := by
  obtain ⟨β, hβ, hreal⟩ := DomainSeq.exists_isRealUnitAverage_stepData (N := N) hr hG L
  refine ⟨β, hβ, fun p hS Mc hLMc hset hαM ↦ ?_⟩
  have hLMc' : p.S.L ≤ Mc := hS ▸ hLMc
  exact hreal hS p.D (hset.two_mul_L_le hLMc') p.succ_le_k _ hset.max_mul_nonneg
    (p.max_mul_le_of_blockSize_mul_le hset.nonneg hαM)
    (.of_restrict_mem_regularFields_univ hG hset.max_mul_nonneg
      (hset.mem_regularFields_max_stepBackgroundField hLMc' p.𝔱) p.n_le_k)
    (p.current hr hG)

/-- **`thm:unit-lattice`(i) on the kernel of `Q̃`, at the fields of `𝔘(α)`** (Core, the proof of
`thm:unit-lattice`(i) up to its last sentence): for a connected `G` there are numbers `γ₀ > 0`
and `M_c ≥ L`, depending on `L` and `G` only, and for every logarithm radius `r` a number
`a₉ > 0`, depending on `L`, `G` and `r` only, such that for every sequence of domains of a step
(the scale factor `L`, `R ≥ 27`, the block size `M = L^e ≥ M_c`, `Ω_j = ∅` for `j > n + 1`),
every gauge field `U ∈ 𝔘(α)` of the torus with `M α ≤ a₉`, and every function `B`
on `𝖻(𝒪)` (`(stepCoordinateSets n hn).fine`) with values in `𝔤` and `Q̃ B = 0` on `𝖼(𝒪)`, `Q̃` at
`V^{(n)} = M^n(U)`, the form of the unit lattice of the step at the pair `(U, J(U))` satisfies
`⟨B, Δ^{(n)} B⟩ ≥ γ₀ Σ_b tr B(b)²`, in the order of `ℂ` (so the form is real there).

This is the Core's final display `⟨B, Δ^{(n)} B⟩ ≥ (γ'/32) ‖B‖²` (`γ₀ = γ'/32`), which its proof
derives for every `B` with `Q̃ B = 0` from `U ∈ 𝔘(ε)`, `ε = B₃ ε₁` (`lem:plaquette-fields`,
`thm:propagators`, `thm:landau-operators` for the old sequence regarded with the block size
`M₁`), the axial gauge of the mean transports, and the steps `eq:unit-poincare`,
`eq:unit-circulations`, `eq:unit-pairs`, the first term as a minimum and the bound of the term of
the current.  Upstream proves these steps in its own terms (`RetainedUnit.first_bound_at`,
`RetainedUnit.landau_first_identity`, `RetainedUnit.Pcirc_wnorm`, `RetainedUnit.vertex_l2_le`,
`RetainedUnit.unit_current_le`, `UnitLatticeArith.unit_positivity_conclusion`) and assembles them
in `RetainedUnit.unit_lattice_i_bg`.

The proof: at every field of `𝔘(α)`, `α` small, our form and our `Q̃` are upstream's
`RetainedUnit.unitForm` and `σ.Qt` at the setting `σ` of the step at the field
(`exists_coordSetting_of_mem_regularFields_of_mul_le`,
`CoordSetting.IsStepAt.unitForm_stepData_eq_unitForm`,
`IsStepAt.unitQ_stepData_eq_Qt`), at the forms `lieForm B` of the functions `B` on `𝖻(𝒪)`
(`exists_lieForm_fine_stepCoordinateSets_eq_cast`), and our norm is upstream's `Σ_b hs2 (B b)`
(`fluctPairing_self_eq_sum_hs2_lieForm`); the real part is bounded by
`RetainedUnit.exists_le_re_unitForm_of_isStepAt` and the imaginary part vanishes by
`RetainedUnit.exists_im_unitForm_eq_zero_of_isStepAt`, statements in upstream's terms
(`Core/UnitLatticeKernel.lean`; the real part is upstream's `RetainedUnit.unit_lattice_i_bg`, the
imaginary part rests on `RetainedUnit.exists_Qseq_oldSeq_mem_lie_of_regularField`,
`RetainedUnit.exists_dirichletG1_oldSeq_mem_real_of_regularField`: `Q(U)` and `G₁` of the old
sequence are real, from which the operators of the form preserve `𝔤`).

The statement is at every field of `𝔘(α)`, not only at the background, and in any gauge (in
particular at the background of every transport rule).  The Core's proof uses the background only
through `U ∈ 𝔘(B₃ ε₁)`: `lem:plaquette-fields` gives the hypotheses of `thm:propagators` and
`thm:landau-operators` at every field of `𝔘(α₀)`, so that the criticality of the background is
not used.  The axial gauge of the mean transports is a choice of the proof: the form, `Q̃` and the
norm are covariant (`thm:unit-lattice`(iv), `unitLattice_covariance`, at the pairs with mean
transports, `UnitFormData.HasMeanTransports`, which small plaquettes give:
`hasMeanTransports_pairData`, `hasBlockMeanTransports_of_plaqBoundHS`) and `𝔘(α)` is gauge
invariant (`gauge_mem_regularFields`).  The inequality, in the order of `ℂ`, also states that the
form is real at the functions with values in `𝔤`: an algebraic fact, separable from the estimate,
which the Core uses without stating it.  The trivial field (`α = 0`) is
`lem:unit-form-trivial`(iii).  That `γ₀` and `M_c` do not depend on the radius `r`, which upstream's
statements give (they hold at the settings of every radius), is used for the statements uniform in
the numbers of the construction (`exists_unitLattice_positivity`). -/
theorem exists_le_unitForm_stepData_of_mem_regularFields
    [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ γ₀ > (0 : ℝ), ∃ Mc ≥ L, ∀ {r : ℝ}, G.IsLogRadius r → ∃ a₉ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ}
        (hn : n + 1 ≤ S.k), 27 ≤ R → Mc ≤ S.L ^ e → D.Ω (n + 2) = ∅ →
      ∀ {α : ℝ}, 0 ≤ α → ((S.L ^ e : ℕ) : ℝ) * α ≤ a₉ →
      ∀ U : GField G S.size, SupportField.restrict univ U ∈ regularFields D univ hG α →
      ∀ B : (D.stepCoordinateSets n hn).fine → LieSpace hG,
        (∀ c ∈ (D.stepCoordinateSets n hn).coarse,
          unitQ r S.L
              (D.stepData r n hn U.toConfig (current (S.spacing 0 : ℂ) hG U.toConfig)).config
              (lieForm hG _ B) c.1 c.2 = 0) →
        ((γ₀ * fluctPairing _ (LieSpace hG) B B : ℝ) : ℂ) ≤
          unitForm hG (D.stepData r n hn U.toConfig (current (S.spacing 0 : ℂ) hG U.toConfig))
            (lieForm hG _ B) (lieForm hG _ B) := by
  obtain ⟨γ₀, hγ₀, a₁, ha₁, M₁, hLM₁, hre⟩ :=
    RetainedUnit.exists_le_re_unitForm_of_isStepAt hG L
  obtain ⟨a₂, ha₂, M₂, -, him⟩ :=
    RetainedUnit.exists_im_unitForm_eq_zero_of_isStepAt hG L
  refine ⟨γ₀, hγ₀, max M₁ M₂, hLM₁.trans (le_max_left _ _), fun {r} hr ↦ ?_⟩
  obtain ⟨a₃, ha₃, hset⟩ := exists_coordSetting_of_mem_regularFields_of_mul_le hr hG L
  refine ⟨min (min a₁ a₂) a₃, lt_min (lt_min ha₁ ha₂) ha₃,
    fun {S} hSL e he R _ D n hn hR hMc hΩ α hα hMα U hU B hQ ↦ ?_⟩
  subst hSL
  -- the setting of the step at `U`, and `B` as a form of upstream's `T^{(n)}`
  have hLe : S.L ≤ S.L ^ e := hLM₁.trans ((le_max_left _ _).trans hMc)
  have hRM := S.two_mul_L_le_mul_pow (R := R) (by omega) hLe
  obtain ⟨hc, hplaq, σ, hσ⟩ :=
    hset rfl D hn hR hLe hΩ hα (hMα.trans (min_le_right _ _)) U hU
  obtain ⟨X, hX0, hBX⟩ := D.exists_lieForm_fine_stepCoordinateSets_eq_cast hG B
  have hXlie : ∀ μ x, X μ x ∈ G.lie := fun μ x ↦ by
    rw [← Form1.cast_apply_cast (D.nn_toSeqDom_eq_L_mul_cellNum hn) X, ← hBX]
    exact lieForm_apply_mem B _ _
  have hQt : ∀ c ∈ RetainedUnit.cO D.toSeqDom n, σ.Qt X c = 0 := fun ⟨μ, y⟩ hcσ ↦ by
    obtain ⟨y, rfl⟩ := Site.cast_surjective (D.cellNum_eq_nn hn) y
    have hcO : (μ, y) ∈ (D.stepCoordinateSets n hn).coarse :=
      (D.cast_mem_cO_iff hn (μ, y)).1 hcσ
    rw [← hσ.unitQ_stepData_eq_Qt hr hRM hα hc (hplaq n le_rfl) hn _ X hcO, ← hBX]
    exact hQ _ hcO
  -- upstream's statements at `D.toSeqDom`, the field `U` and the setting `σ`
  have hreg := (restrict_univ_mem_regularFields_iff hG hα U).1 hU
  have hre' := hre D.toSeqDom rfl
    (D.isStepSequence_toSeqDom hn hΩ ((le_max_left _ _).trans hMc) hR) _ hα
    (hMα.trans ((min_le_left _ _).trans (min_le_left _ _))) hreg σ hσ X hXlie hX0 hQt
  have him' := him D.toSeqDom rfl
    (D.isStepSequence_toSeqDom hn hΩ ((le_max_right _ _).trans hMc) hR) _ hα
    (hMα.trans ((min_le_left _ _).trans (min_le_right _ _))) hreg σ hσ X hXlie
  rw [hBX, hσ.unitForm_stepData_eq_unitForm hr hG hRM hα hc hplaq hn _ hX0,
    D.cast_current_spacing_zero,
    fluctPairing_self_eq_sum_hs2_lieForm, hBX, Form1.sum_cast_apply]
  refine Complex.le_def.2 ⟨?_, ?_⟩
  · rw [Complex.ofReal_re]
    exact hre'
  · rw [Complex.ofReal_im]
    exact him'.symm

/-- **`thm:unit-lattice`(i), positivity, at the fields of `𝔘(α)`** (Core, `thm:unit-lattice`(i)
and its proof, which uses the background only through `U_{n+1} ∈ 𝔘(B₃ ε₁)`): for a connected `G`
there are numbers `γ₀ > 0` and `M_c ≥ L`, depending on `L` and `G` only, and for every logarithm
radius `r` a number `a₉ > 0`, depending on `L`, `G` and `r` only, such that for every sequence of
domains of a step (the scale factor `L`, `R ≥ 27`, the block size `M = L^e ≥ M_c`, `Ω_j = ∅` for
`j > n + 1`) and every gauge field `U ∈ 𝔘(α)` of the torus with `0 ≤ α`, `M α ≤ a₉`, the form of
the unit lattice of the step at the pair `(U, J(U))` satisfies
`⟨C B̃, Δ^{(n)} C B̃⟩ ≥ γ₀ Σ_b tr B̃(b)²` for the functions `B̃` with values in `𝔤` on every set
`T ⊆ 𝖻^*(𝒪)`, in the order of `ℂ` (the form is real there).

The bound on the kernel of `Q̃` (`exists_le_unitForm_stepData_of_mem_regularFields`) at a real
invertible average `V^{(n)} = M^n(U)` (`exists_isRealUnitAverage_stepData`, the plaquettes of a
field of `𝔘(α)` being small) gives the bound at `C B̃`
(`IsRealUnitAverage.ofReal_mul_fluctPairing_le_unitProj`).  At the background of a point of a
step this is `exists_unitLattice_positivity`. -/
theorem exists_unitLattice_positivity_of_mem_regularFields
    [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ γ₀ > (0 : ℝ), ∃ Mc ≥ L, ∀ {r : ℝ}, G.IsLogRadius r → ∃ a₉ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ}
        (hn : n + 1 ≤ S.k), 27 ≤ R → Mc ≤ S.L ^ e → D.Ω (n + 2) = ∅ →
      ∀ {α : ℝ}, 0 ≤ α → ((S.L ^ e : ℕ) : ℝ) * α ≤ a₉ →
      ∀ U : GField G S.size, SupportField.restrict univ U ∈ regularFields D univ hG α →
      ∀ T ⊆ S.unitStarBonds n hn (D.Ω (n + 1)), ∀ B : T → LieSpace hG,
        ((γ₀ * fluctPairing T (LieSpace hG) B B : ℝ) : ℂ) ≤
          unitForm hG (D.stepData r n hn U.toConfig (current (S.spacing 0 : ℂ) hG U.toConfig))
            ((D.stepData r n hn U.toConfig (current (S.spacing 0 : ℂ) hG U.toConfig)).proj
              (lieForm hG T B))
            ((D.stepData r n hn U.toConfig (current (S.spacing 0 : ℂ) hG U.toConfig)).proj
              (lieForm hG T B)) := by
  obtain ⟨γ₀, hγ₀, Mc, hLMc, hpos⟩ := exists_le_unitForm_stepData_of_mem_regularFields hG L
  refine ⟨γ₀, hγ₀, Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a₉, ha₉, hpos⟩ := hpos hr
  obtain ⟨β, hβ, hreal⟩ := exists_isRealUnitAverage_stepData (N := N) hr hG L
  refine ⟨min a₉ β, lt_min ha₉ hβ,
    fun {S} hS e he R _ D n hn hR hMc hΩ α hα hMα U hU T hT B ↦ ?_⟩
  -- the bound on the kernel of `Q̃` at `U`, and its conclusion at `C B̃`, the average `V^{(n)}`
  -- being real and invertible on `𝖼(𝒪)`
  have hK := hpos hS D hn hR hMc hΩ hα (hMα.trans (min_le_left _ _)) U hU
  have hαβ : α ≤ β :=
    (le_mul_of_one_le_left hα (by exact_mod_cast Nat.one_le_pow _ _ S.L_pos)).trans
      (hMα.trans (min_le_right _ _))
  have hRM := S.two_mul_L_le_mul_pow (R := R) (by omega) ((hS ▸ hLMc).trans hMc)
  rw [← D.starBonds_stepCoordinateSets] at hT
  rw [UnitFormData.proj_apply, stepData_r, stepData_sets]
  have hV := hreal hS D hRM hn U hα hαβ (.of_restrict_mem_regularFields_univ hG hα hU (by omega))
    (current (S.spacing 0 : ℂ) hG U.toConfig)
  exact hV.ofReal_mul_fluctPairing_le_unitProj S.odd_L (S.three_le_cellNum_succ hn) hγ₀.le hK hT B

omit [CompactSpace G.carrier] in
/-- **A lower bound `γ Σ_b tr B̃(b)²` of the form of the unit lattice, in the order of `ℂ`, bounds
the real form `unitRealForm` below** (Core, `thm:unit-lattice`(i)): `γ Σ_b ‖B̃(b)‖² ≤ Γ(B̃)` for
the functions `B̃` on `T`, the coercivity of `Γ = C^* Δ^{(n)} C`. -/
theorem _root_.CoreLean.WilsonLoop.mul_sum_norm_sq_le_unitRealForm_of_le {L m : ℕ}
    [NeZero (L * m)] {hG : G.LieInput} {d : UnitFormData N L m}
    {T : Finset (Fin 4 × Site (L * m))} {γ : ℝ}
    (h : ∀ B : T → LieSpace hG, ((γ * fluctPairing T (LieSpace hG) B B : ℝ) : ℂ) ≤
      unitForm hG d (d.proj (lieForm hG T B)) (d.proj (lieForm hG T B)))
    (B : T → LieSpace hG) : γ * ∑ b, ‖B b‖ ^ 2 ≤ unitRealForm hG d T B := by
  have hle := (Complex.le_def.1 (h B)).1
  rw [Complex.ofReal_re] at hle
  rw [unitRealForm_apply, ← fluctPairing_self_eq_sum_norm_sq]
  exact hle

omit [CompactSpace G.carrier] in
/-- **A lower bound `γ Σ_b tr B̃(b)²` of the form of the unit lattice, `γ > 0`, makes the form on
the functions on `T` positive definite** (Core, `def:unit-form`(iii): the covariance `C^{(n)}(Λ)` is
defined by `thm:unit-lattice`(i)): the bound, in the order of `ℂ`, bounds the real form
`unitRealForm` below (`mul_sum_norm_sq_le_unitRealForm_of_le`). -/
theorem _root_.CoreLean.WilsonLoop.posDef_unitRealForm_of_le {L m : ℕ} [NeZero (L * m)]
    {hG : G.LieInput} {d : UnitFormData N L m} {T : Finset (Fin 4 × Site (L * m))} {γ : ℝ}
    (hγ : 0 < γ)
    (h : ∀ B : T → LieSpace hG, ((γ * fluctPairing T (LieSpace hG) B B : ℝ) : ℂ) ≤
      unitForm hG d (d.proj (lieForm hG T B)) (d.proj (lieForm hG T B))) :
    (unitRealForm hG d T).PosDef := fun B hB ↦ by
  have hpos := mul_pos hγ (fluctPairing_self_pos hB)
  rw [fluctPairing_self_eq_sum_norm_sq] at hpos
  exact hpos.trans_le (mul_sum_norm_sq_le_unitRealForm_of_le h B)

/-- **The covariance of the unit lattice is defined at the fields of `𝔘(α)`** (Core,
`def:unit-form`(iii), from `thm:unit-lattice`(i)): in the setting of
`exists_unitLattice_positivity_of_mem_regularFields`, the form `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` at the
pair `(U, J(U))` is positive definite on the functions on every set `T ⊆ 𝖻^*(𝒪)`. -/
theorem exists_unitLattice_posDef_of_mem_regularFields
    [ConnectedSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ Mc ≥ L, ∀ {r : ℝ}, G.IsLogRadius r → ∃ a₉ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ}
        (hn : n + 1 ≤ S.k), 27 ≤ R → Mc ≤ S.L ^ e → D.Ω (n + 2) = ∅ →
      ∀ {α : ℝ}, 0 ≤ α → ((S.L ^ e : ℕ) : ℝ) * α ≤ a₉ →
      ∀ U : GField G S.size, SupportField.restrict univ U ∈ regularFields D univ hG α →
      ∀ T ⊆ S.unitStarBonds n hn (D.Ω (n + 1)),
        (unitRealForm hG (D.stepData r n hn U.toConfig (current (S.spacing 0 : ℂ) hG U.toConfig))
          T).PosDef := by
  obtain ⟨γ₀, hγ₀, Mc, hLMc, h⟩ := exists_unitLattice_positivity_of_mem_regularFields hG L
  refine ⟨Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a₉, ha₉, h⟩ := h hr
  exact ⟨a₉, ha₉, fun {S} hS e he R _ D n hn hR hMc hΩ α hα hMα U hU T hT ↦
    posDef_unitRealForm_of_le hγ₀ (h hS D hn hR hMc hΩ hα hMα U hU T hT)⟩

/-- **`thm:unit-lattice`(i), positivity, with numbers uniform in the construction**: for a
connected `G` there are numbers `γ₀ > 0` and `M_c ≥ L`, depending on `L` and `G` only, and for
every logarithm radius `r` a number `a₉ > 0`, depending on `L`, `G` and `r` only, such that at every
point of a step with the scale factor `L`, in the setting of a step for `M_c`, with
`M max(B₃, 0) ε₁ ≤ a₉`, at the background, `⟨C B̃, Δ^{(n)} C B̃⟩ ≥ γ₀ Σ_b tr B̃(b)²` for the
functions `B̃` with values in `𝔤` on every set `T` of bonds of `𝖻^*(𝒪)` (the functions on `𝖻^*(𝒪)`
which vanish off `T`), in particular on `𝖻^*(Λ)`.  The inequality is in the order of `ℂ`: the form
is real there.

The numbers do not depend on the numbers `a^v_0, a^v_1, B₃` of `thm:minimiser`, for every value of
these numbers, and `γ₀`, `M_c` not on `r` either: stronger than the Core's statement, whose numbers
are those of `thm:minimiser`.  The background lies in `𝔘(max(B₃, 0) ε₁)`
(`IsStepSetting.mem_regularFields_max_stepBackgroundField`), where
`exists_unitLattice_positivity_of_mem_regularFields` applies. -/
theorem exists_unitLattice_positivity
    [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ γ₀ > (0 : ℝ), ∃ Mc ≥ L, ∀ {r : ℝ} (hr : G.IsLogRadius r), ∃ a₉ > (0 : ℝ),
      ∀ p : StepPoint G, p.S.L = L → p.IsStepSetting hr hG Mc →
      (p.blockSize : ℝ) * (max p.B₃ 0 * p.ε₁) ≤ a₉ →
      ∀ T ⊆ p.S.unitStarBonds p.n p.succ_le_k (p.D.Ω (p.n + 1)), ∀ B : T → LieSpace hG,
        ((γ₀ * fluctPairing T (LieSpace hG) B B : ℝ) : ℂ) ≤
          unitForm hG (p.backgroundData hr hG) ((p.backgroundData hr hG).proj (lieForm hG T B))
            ((p.backgroundData hr hG).proj (lieForm hG T B)) := by
  obtain ⟨γ₀, hγ₀, Mc, hLMc, hpos⟩ := exists_unitLattice_positivity_of_mem_regularFields hG L
  refine ⟨γ₀, hγ₀, Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a₉, ha₉, hpos⟩ := hpos hr
  refine ⟨a₉, ha₉, fun p hS hset hαM ↦ ?_⟩
  rw [StepPoint.backgroundData_eq]
  exact hpos hS p.D p.succ_le_k hset.twentySeven_le_R hset.blockSize_le hset.Ω_eq_empty
    hset.max_mul_nonneg hαM _ (hset.mem_regularFields_max_stepBackgroundField (hS ▸ hLMc) p.𝔱)

/-- **`thm:unit-lattice`(i), positivity**: there are numbers `γ₀ > 0` and `a₉ > 0` (and the block
size `M_c ≥ L`), depending on `L` and `G` only, such that in the setting of a step with data
regular with a constant `ε₁`, `M ε₁ ≤ a₉` (`StepPoint.blockSmallSteps`), at the background,
`⟨C B̃, Δ^{(n)} C B̃⟩ ≥ γ₀ Σ_b tr B̃(b)²` for the functions `B̃` with values in `𝔤` on every set `T`
of bonds of `𝖻^*(𝒪)` (the functions on `𝖻^*(𝒪)` which vanish off `T`), in particular on
`𝖻^*(Λ)`.  The inequality is in the order of `ℂ`: the form is real there.

The number `γ₀` does not depend on the numbers `a^v_0, a^v_1, B₃` of `thm:minimiser`, and `a₉`
depends on `B₃` only, for every value of these numbers: stronger than the Core's statement, whose
numbers are those of `thm:minimiser`.  The form with the numbers explicit, uniform in `B₃` and with
`γ₀`, `M_c` uniform in `r`, is `exists_unitLattice_positivity`. -/
theorem unitLattice_positivity
    [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ γ₀ > (0 : ℝ), ∀ B₃ : ℝ, ∀ᶠ p : StepPoint G in StepPoint.blockSmallSteps hr hG L,
      p.B₃ = B₃ →
      ∀ T ⊆ p.S.unitStarBonds p.n p.succ_le_k (p.D.Ω (p.n + 1)), ∀ B : T → LieSpace hG,
        ((γ₀ * fluctPairing T (LieSpace hG) B B : ℝ) : ℂ) ≤
          unitForm hG (p.backgroundData hr hG) ((p.backgroundData hr hG).proj (lieForm hG T B))
            ((p.backgroundData hr hG).proj (lieForm hG T B)) := by
  obtain ⟨γ₀, hγ₀, Mc, hLMc, h⟩ := exists_unitLattice_positivity hG L
  obtain ⟨a₉, ha₉, h⟩ := h hr
  exact ⟨γ₀, hγ₀, StepPoint.eventually_blockSmallSteps_of_forall hLMc ha₉ h⟩

/-- **The covariance of the unit lattice is defined, with numbers uniform in the construction**
(Core, `def:unit-form`(iii), from `thm:unit-lattice`(i)): in the setting of
`exists_unitLattice_positivity`, the form `B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` at the background is positive
definite on the functions on every set `T ⊆ 𝖻^*(𝒪)`; `M_c` depends on `L` and `G` only, and `a₉`
on `L`, `G` and `r` only. -/
theorem exists_unitLattice_posDef
    [ConnectedSpace G.carrier] (hG : G.LieInput)
    (L : ℕ) :
    ∃ Mc ≥ L, ∀ {r : ℝ} (hr : G.IsLogRadius r), ∃ a₉ > (0 : ℝ),
      ∀ p : StepPoint G, p.S.L = L → p.IsStepSetting hr hG Mc →
      (p.blockSize : ℝ) * (max p.B₃ 0 * p.ε₁) ≤ a₉ →
      ∀ T ⊆ p.S.unitStarBonds p.n p.succ_le_k (p.D.Ω (p.n + 1)),
        (unitRealForm hG (p.backgroundData hr hG) T).PosDef := by
  obtain ⟨γ₀, hγ₀, Mc, hLMc, h⟩ := exists_unitLattice_positivity hG L
  refine ⟨Mc, hLMc, fun {r} hr ↦ ?_⟩
  obtain ⟨a₉, ha₉, h⟩ := h hr
  exact ⟨a₉, ha₉, fun p hS hset hαM T hT ↦
    posDef_unitRealForm_of_le hγ₀ (h p hS hset hαM T hT)⟩

/-- **The covariance of the unit lattice is defined** (Core, `def:unit-form`(iii), from
`thm:unit-lattice`(i)): in the setting of `unitLattice_positivity`, the form
`B̃ ↦ ⟨C B̃, Δ^{(n)} C B̃⟩` at the background is positive definite on the functions on every set
`T ⊆ 𝖻^*(𝒪)`, in particular on `𝖻^*(Λ)`; so `C^{(n)}(Λ)` is its inverse and `μ_{C^{(n)}(Λ)}` is a
probability measure (`unitGamma_mul_unitCovariance`, `isProbabilityMeasure_unitGaussian`).  The
form with the numbers explicit is `exists_unitLattice_posDef`. -/
theorem unitLattice_posDef
    [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (B₃ : ℝ) :
    ∀ᶠ p : StepPoint G in StepPoint.blockSmallSteps hr hG L, p.B₃ = B₃ →
      ∀ T ⊆ p.S.unitStarBonds p.n p.succ_le_k (p.D.Ω (p.n + 1)),
        (unitRealForm hG (p.backgroundData hr hG) T).PosDef := by
  obtain ⟨Mc, hLMc, h⟩ := exists_unitLattice_posDef hG L
  obtain ⟨a₉, ha₉, h⟩ := h hr
  exact StepPoint.eventually_blockSmallSteps_of_forall hLMc ha₉ h B₃

/-- **`Γ = C^* Δ^{(n)} C` is positive definite on the functions on `𝖻^*(𝒪)`** at the background of
a step (Core, `thm:unit-lattice`(i), the case `T = 𝖻^*(𝒪)` of `unitLattice_posDef`): the form on
the bonds `𝖻'^*` of the data of the step (`starBonds_stepCoordinateSets`).  On the torus setting
of `thm:small-field-step` this is the form `Γ` of `eq:step-torus-identity`. -/
theorem unitLattice_posDef_starBonds
    [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (B₃ : ℝ) :
    ∀ᶠ p : StepPoint G in StepPoint.blockSmallSteps hr hG L, p.B₃ = B₃ →
      (unitRealForm hG (p.backgroundData hr hG) (p.backgroundData hr hG).sets.starBonds).PosDef :=
  (unitLattice_posDef hr hG L B₃).mono fun p h h₃ ↦
    h h₃ _ (p.D.starBonds_stepCoordinateSets p.n p.succ_le_k).subset

/-- **`thm:unit-lattice`(ii) at the fields of `𝔘(α)`** (Core, `thm:unit-lattice`(ii) and its proof,
with `lem:kernel-inverse`): for a connected `G` there are numbers `δ₃ > 0`, `B₇ ≥ 0`, `a₉ > 0` and
`M_c ≥ L`, depending on `L` and `G` (and `r`) only, such that for every sequence of domains of a
step (the scale factor `L`, `R ≥ 27`, the block size `M = L^e ≥ M_c`, `Ω_j = ∅` for `j > n + 1`),
every gauge field `U ∈ 𝔘(α)` of the torus with `0 ≤ α`, `M α ≤ a₉`, and every set `Λ` of fine
sites, the kernels of `Γ = C^* Δ^{(n)} C` and of its inverse `C^{(n)}` on the functions on
`𝖻^*(𝒪) ∩ Λ^{(n)}_b` (`Scales.unitStarBondsIn`), at the pair `(U, J(U))`, satisfy
`‖𝒦(b, b')‖ ≤ B₇ e^{-δ₃ |b - b'|_∞}`, the distance on `T^{(n)}`.

The Core proves the bounds at the background, which lies in `𝔘(B₃ ε₁)`, and uses of it only that,
as in (i).  The proof: at a setting `σ` of the step at `U` of the radius `r₀(r_M)`,
`r_M = r_G/(16L)` (`exists_coordSetting_of_mem_regularFields_of_mul_le`), our bonds are
upstream's `𝖻^*(Λ)` for the image of `Λ` in the torus (`map_unitStarBondsIn_eq_bStarLUnit`), and
the kernels are invariant under the transport to upstream's lattice (`blockKernel_unitGamma_cast`,
`blockKernel_unitCovariance_cast`).  The matrices of `Γ` and `C^{(n)}` in upstream's coordinates
are upstream's `Γ_R` and `Γ_R⁻¹` (`IsStepAt.GamR_eq_toMatrix'_unitGamma`,
`IsStepAt.toMatrix'_unitCovariance_eq_inv_GamR`), whose entries are at most
`κ e^{-θ |b_i - b_j|_∞}` (`RetainedUnit.exists_GamR_decay_of_isStepAt`, upstream's
`unit_lattice_ii_final`).  The norm of a kernel is at most `dim 𝔤` times the largest of these
entries (`RetainedUnit.norm_blockKernel_le_of_abs_toMatrix'_unitCoords_le`), so `B₇ = κ dim 𝔤`,
`δ₃ = θ`. -/
theorem exists_blockKernel_decay_stepData_of_mem_regularFields
    [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ δ₃ > (0 : ℝ), ∃ B₇ ≥ (0 : ℝ), ∃ a₉ > (0 : ℝ), ∃ Mc ≥ L, ∀ {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) {n : ℕ}
        (hn : n + 1 ≤ S.k), 27 ≤ R → Mc ≤ S.L ^ e → D.Ω (n + 2) = ∅ →
      ∀ {α : ℝ}, 0 ≤ α → ((S.L ^ e : ℕ) : ℝ) * α ≤ a₉ →
      ∀ U : GField G S.size, SupportField.restrict univ U ∈ regularFields D univ hG α →
      ∀ (Λ : Finset (Site S.size)) (b b' : S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ),
        ‖(blockKernel (unitGamma hG
            (D.stepData r n hn U.toConfig (current (S.spacing 0 : ℂ) hG U.toConfig))
            (S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ)) b b').toContinuousLinearMap‖ ≤
          B₇ * Real.exp (-δ₃ * Blocks.dinf b.1.2 b'.1.2) ∧
        ‖(blockKernel (unitCovariance hG
            (D.stepData r n hn U.toConfig (current (S.spacing 0 : ℂ) hG U.toConfig))
            (S.unitStarBondsIn n hn (D.Ω (n + 1)) Λ)) b b').toContinuousLinearMap‖ ≤
          B₇ * Real.exp (-δ₃ * Blocks.dinf b.1.2 b'.1.2) := by
  -- without a positive scale factor the statement is empty
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, 0, le_rfl, 1, one_pos, 0, le_rfl, fun {S} hSL ↦ absurd hSL S.L_pos.ne'⟩
  obtain ⟨κ, hκ, θ, hθ, a₁, ha₁, Mc, hLMc, H⟩ :=
    RetainedUnit.exists_GamR_decay_of_isStepAt hG L (rM := avgHoloRadius r L)
      (div_pos hr.pos (by positivity))
  obtain ⟨a₂, ha₂, hset⟩ := exists_coordSetting_of_mem_regularFields_of_mul_le hr hG L
  refine ⟨θ, hθ, Module.finrank ℝ (LieSpace hG) * κ, by positivity, min a₁ a₂, lt_min ha₁ ha₂,
    Mc, hLMc, fun {S} hSL e he R _ D n hn hR hMc hΩ α hα hMα U hU Λ b b' ↦ ?_⟩
  subst hSL
  have hLe : S.L ≤ S.L ^ e := hLMc.trans hMc
  have hRM := S.two_mul_L_le_mul_pow (R := R) (by omega) hLe
  obtain ⟨hc, hplaq, σ, hσ⟩ := hset rfl D hn hR hLe hΩ hα (hMα.trans (min_le_right _ _)) U hU
  -- upstream's bounds of the entries of `Γ_R` and `Γ_R⁻¹` at `σ`, on `𝖻^*` of the image of `Λ`
  have Hent := H D.toSeqDom rfl (D.isStepSequence_toSeqDom hn hΩ hMc hR) _ hα
    (hMα.trans (min_le_left _ _)) ((restrict_univ_mem_regularFields_iff hG hα U).1 hU) hr.pos
    (fun W hW hWr ↦ hr.smul_logM_mem_lie hW hWr)
    (le_of_eq (by rw [RetainedUnit.Lr, ← SequenceAverages.L_eq, D.toSeqDom_L]; rfl)) σ hσ
    (S.emb '' (Λ : Set (Site S.size)))
  -- they are the matrices of our operators in upstream's coordinates
  have hΓ := hσ.GamR_eq_toMatrix'_unitGamma hG hr hRM hα hc hplaq hn
    (current (S.spacing 0 : ℂ) hG U.toConfig) (Λ := S.emb '' (Λ : Set (Site S.size)))
  have hC := hσ.toMatrix'_unitCovariance_eq_inv_GamR hG hr hRM hα hc hplaq hn
    (current (S.spacing 0 : ℂ) hG U.toConfig) (Λ := S.emb '' (Λ : Set (Site S.size)))
  rw [D.cast_current_spacing_zero] at hΓ hC
  -- our bonds and kernels are upstream's, transported
  have h := congrArg₂ (· * ·) D.toSeqDom_L.symm (D.cellNum_eq_nn hn)
  have hT := (D.map_unitStarBondsIn_eq_bStarLUnit hn hσ.mem_cset_iff hσ.mem_bset_iff Λ h).symm
  set c : RetainedUnit.bStarLUnit D.toSeqDom n hn σ (S.emb '' (Λ : Set (Site S.size))) :=
    ⟨Site.bondCastEquiv h b.1, hT ▸ Finset.mem_map_of_mem _ b.2⟩
  set c' : RetainedUnit.bStarLUnit D.toSeqDom n hn σ (S.emb '' (Λ : Set (Site S.size))) :=
    ⟨Site.bondCastEquiv h b'.1, hT ▸ Finset.mem_map_of_mem _ b'.2⟩
  rw [mul_assoc, neg_mul,
    ← blockKernel_unitGamma_cast hG _ D.toSeqDom_L.symm (D.cellNum_eq_nn hn) h hT
      (c := c) (c' := c') rfl rfl,
    ← blockKernel_unitCovariance_cast hG _ D.toSeqDom_L.symm (D.cellNum_eq_nn hn) h hT
      (c := c) (c' := c') rfl rfl]
  -- a bound on the entries at `c, c'` bounds the kernels there
  have hd : Blocks.dinf ((RetainedUnit.bStarLEquiv D.toSeqDom n hn σ _).symm c).1.2
      ((RetainedUnit.bStarLEquiv D.toSeqDom n hn σ _).symm c').1.2 = Blocks.dinf b.1.2 b'.1.2 :=
    (RetainedUnit.dinf_bStarLEquiv_symm c c').trans (Blocks.dinf_cast h _ _)
  refine ⟨RetainedUnit.norm_blockKernel_le_of_abs_toMatrix'_unitCoords_le _ c c' fun a a' ↦ ?_,
    RetainedUnit.norm_blockKernel_le_of_abs_toMatrix'_unitCoords_le _ c c' fun a a' ↦ ?_⟩
  · rw [← hΓ]
    exact hd ▸ (Hent _ _).1
  · rw [hC]
    exact hd ▸ (Hent _ _).2

/-- **`thm:unit-lattice`(ii), decay** (Core, `thm:unit-lattice`(ii)): for a connected `G` there are
numbers `δ₃ > 0` and `B₇ ≥ 0`, depending on `L` and `G` (and `r`) only, such that for every number
`B₃` of `thm:minimiser`, in the setting of a step with data regular with a constant `ε₁` and
`M ε₁` small, depending on `B₃` (`StepPoint.blockSmallSteps`), at the background, the kernels of
`C^* Δ^{(n)} C` on `𝖻^*(𝒪)` and of the covariance `C^{(n)}(Λ)` on `𝖻^*(Λ)`, for every set `Λ` of
fine sites, satisfy `‖𝒦(b, b')‖ ≤ B₇ e^{-δ₃ |b_- - b'_-| / a_n}`, the distance taken in the
supremum norm of `T^{(n)}`.

The Core takes `Λ ⊆ 𝒪` a union of cubes of `π_{n+1}`; the bound holds for every `Λ`.  The numbers
`δ₃, B₇` do not depend on `a^v_0, a^v_1, B₃`; the smallness of `M ε₁` depends on `B₃` only.  The
background lies in `𝔘(max(B₃, 0) ε₁)`, and the statement is that of
`exists_blockKernel_decay_stepData_of_mem_regularFields` there, `𝖻^*(𝒪)` being `𝖻^*` of the
whole torus (`Scales.unitStarBondsIn_univ`). -/
theorem unitLattice_decay
    [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ δ₃ > (0 : ℝ), ∃ B₇ ≥ (0 : ℝ), ∀ B₃ : ℝ,
      ∀ᶠ p : StepPoint G in StepPoint.blockSmallSteps hr hG L, p.B₃ = B₃ →
      (∀ b b' : p.S.unitStarBonds p.n p.succ_le_k (p.D.Ω (p.n + 1)),
        ‖(blockKernel (unitGamma hG (p.backgroundData hr hG)
            (p.S.unitStarBonds p.n p.succ_le_k (p.D.Ω (p.n + 1)))) b b').toContinuousLinearMap‖ ≤
          B₇ * Real.exp (-δ₃ * Blocks.dinf b.1.2 b'.1.2)) ∧
      ∀ (Λ : Finset (Site p.S.size))
        (b b' : p.S.unitStarBondsIn p.n p.succ_le_k (p.D.Ω (p.n + 1)) Λ),
        ‖(blockKernel (unitCovariance hG (p.backgroundData hr hG)
            (p.S.unitStarBondsIn p.n p.succ_le_k (p.D.Ω (p.n + 1)) Λ))
            b b').toContinuousLinearMap‖ ≤
          B₇ * Real.exp (-δ₃ * Blocks.dinf b.1.2 b'.1.2) := by
  obtain ⟨δ₃, hδ₃, B₇, hB₇, a₉, ha₉, Mc, hLMc, hdec⟩ :=
    exists_blockKernel_decay_stepData_of_mem_regularFields hr hG L
  refine ⟨δ₃, hδ₃, B₇, hB₇, StepPoint.eventually_blockSmallSteps_of_forall hLMc ha₉
    fun p hS hset hε₁ ↦ ?_⟩
  -- the background lies in `𝔘(α)`, `α = max(B₃, 0) ε₁`, with `M α ≤ a₉`
  have hK := hdec hS p.D p.succ_le_k hset.twentySeven_le_R hset.blockSize_le hset.Ω_eq_empty
    hset.max_mul_nonneg hε₁ _ (hset.mem_regularFields_max_stepBackgroundField (hS ▸ hLMc) p.𝔱)
  rw [StepPoint.backgroundData_eq, ← p.S.unitStarBondsIn_univ]
  exact ⟨fun b b' ↦ (hK univ b b').1, fun Λ b b' ↦ (hK Λ b b').2⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The data of a step at the transformed pair** are the transformed data, `u` read on upstream's
fine lattice of the old sequence. -/
theorem stepData_gauge {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
    [NeZero R] (r : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k) (U : Config N S.size) (J : Form1 N S.size)
    (u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    D.stepData r n hn (U.gauge u) (AdF1 u J) =
      (D.stepData r n hn U J).gauge fun y ↦ u (y.cast (D.size_eq_N0_oldSeq n).symm) := by
  simp only [stepData, UnitFormData.gauge, Config.cast_gauge, Form1.cast_adF1]

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The values of `u` at the sites of `T^{(n)}` of the data of a step are the values of `u` at
the centres of the cells of the order `n`** (`Scales.unitGauge`): upstream's site `L^n y` of the
fine lattice is the centre of the cell of `y` (`ups_crd_emb_centre`, `crd_emb_centre`). -/
theorem siteGauge_stepData {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
    [NeZero R] (r : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k) (U : Config N S.size) (J : Form1 N S.size)
    (u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    (D.stepData r n hn U J).siteGauge (fun y ↦ u (y.cast (D.size_eq_N0_oldSeq n).symm)) =
      S.unitGauge n hn u := by
  funext x
  obtain ⟨y, rfl⟩ := Site.cast_surjective (S.L_mul_cellNum_succ (by omega : n < S.mT + S.k)).symm x
  rw [unitGauge_apply, UnitFormData.siteGauge_apply, Site.cast_cast]
  have hy := D.ups_crd_emb_centre (by omega : n ≤ S.k) y
  rw [D.crd_emb_centre] at hy
  exact congrArg u ((congrArg (Site.cast D.size_eq_N0.symm) hy).trans
    (by rw [Site.cast_cast, Site.cast_rfl]))

omit [CompactSpace G.carrier] in
/-- **`thm:unit-lattice`(iv), gauge covariance**: at every pair `(U, J)` of the fine lattice at
which the transports read by the form are the means of `lem:group-mean`
(`UnitFormData.HasMeanTransports`: those of the averages `M^j(U)` read by the operators of the old
sequence, and those of `V^{(n)} = M^n(U)` at the blocks of `Γ_{n+1}`), under a gauge
transformation `u` of `T^{(0)}` with values
in `G` applied to the pair, `(U, J) ↦ (U^u, Ad_u J)`, the form `Δ^{(n)}` at the transformed pair is
that at the pair conjugated by the values `v` of `u` at the sites of `T^{(n)}`,
`Δ^{(n)}_{(U^u, Ad_u J)}(Ad_v B, Ad_v B') = Δ^{(n)}_{(U, J)}(B, B')`, and the operator `Γ_T` and
the covariance `C^{(n)}` on the functions on every set `T` of bonds (`C^{(n)}(Λ)` for
`T = 𝖻^*(Λ)`) at the transformed pair are those at the pair conjugated by `v`:
`Γ'_T Ad_v = Ad_v Γ_T`, `C'^{(n)} Ad_v = Ad_v C^{(n)}`, which is the conjugation of their
kernels. -/
theorem unitLattice_covariance (hG : G.LieInput) {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) [NeZero R] (r : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)
    (U : Config N S.size) (J : Form1 N S.size)
    (hU : (D.stepData r n hn U J).HasMeanTransports)
    (u : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hu : ∀ x, u x ∈ G.carrier) :
    (∀ B B' : Form1 N (S.L * S.cellNum (n + 1)),
      unitForm hG (D.stepData r n hn (U.gauge u) (AdF1 u J))
          (AdF1 (S.unitGauge n hn u) B) (AdF1 (S.unitGauge n hn u) B') =
        unitForm hG (D.stepData r n hn U J) B B') ∧
    ∀ (T : Finset (Fin 4 × Site (S.L * S.cellNum (n + 1)))) (B B' : T → LieSpace hG),
      lieForm hG T B' = AdF1 (S.unitGauge n hn u) (lieForm hG T B) →
        lieForm hG T (unitGamma hG (D.stepData r n hn (U.gauge u) (AdF1 u J)) T B') =
            AdF1 (S.unitGauge n hn u) (lieForm hG T (unitGamma hG (D.stepData r n hn U J) T B)) ∧
          lieForm hG T (unitCovariance hG (D.stepData r n hn (U.gauge u) (AdF1 u J)) T B') =
            AdF1 (S.unitGauge n hn u)
              (lieForm hG T (unitCovariance hG (D.stepData r n hn U J) T B)) := by
  have hu' : ∀ y : Site (SequenceAverages.N0 (D.stepData r n hn U J).S),
      u (y.cast (D.size_eq_N0_oldSeq n).symm) ∈ G.carrier := fun _ ↦ hu _
  have hk : (D.stepData r n hn U J).n ≤ (D.stepData r n hn U J).S.k := by
    change n ≤ S.k
    omega
  rw [stepData_gauge, ← siteGauge_stepData D r n hn U J]
  refine ⟨unitForm_gauge hG hU hu' hk, fun T B B' hB' ↦ ?_⟩
  obtain rfl : B' = lieAd hG T (UnitFormData.siteGauge_mem hu') B :=
    lieForm_injective hG T (hB'.trans (lieForm_lieAd B).symm)
  rw [unitGamma_gauge hG hU hu' hk, unitCovariance_gauge hG hU hu' hk, lieForm_lieAd,
    lieForm_lieAd]
  exact ⟨rfl, rfl⟩

end DomainSeq

end WilsonLoop

end CoreLean
