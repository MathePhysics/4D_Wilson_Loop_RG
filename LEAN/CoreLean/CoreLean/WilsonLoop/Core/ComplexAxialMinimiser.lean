module

public import CoreLean.WilsonLoop.Core.AxialMinimiserBase
public import CoreLean.WilsonLoop.Core.GaugedMove
public import CoreLean.WilsonLoop.Core.SupportBackgroundBase
public import CoreLean.WilsonLoop.Core.SupportFieldRestrict
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiser
public import CoreLean.WilsonLoop.Core.SupportedFibreBridge

/-!
# The minimiser in the axial gauge at complex data

For data `𝖣` of a sequence of domains with values in `G^c`, and regular data `𝖣^r` with the
minimal configuration `U^r` in the axial gauge, the Core puts
`U^{ax}(𝖣) = 𝒢(𝓗(𝔟); U^r)` with the constraint field `𝔟 = 𝖻(𝖣, 𝖣^r)` (`def:chain-pair`(ii)): the
gauged move of `U^r` by the background field at the rows `(1/i) log(𝖣 (𝖣^r)⁻¹)`.  The configurations
of the chain at a pair, and those of the recursion for the data of the label (`def:label-data`),
are of this form.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.complexAxialForm`: the form `𝓗(𝔟)` by which `U^r` is moved.
* `CoreLean.WilsonLoop.DomainSeq.complexAxialMinimiser`: `U^{ax}(𝖣)` on a support, if the base is
  in the axial gauge.
* `CoreLean.WilsonLoop.MinimiserCentre`: the real objects at which it is formed, the regular data
  `𝖣^r`, the field `U^r` and the numbers of the polydisc.
* `CoreLean.WilsonLoop.DomainSeq.IsComplexAxialMinimiserDefined`: "the functions which enter it are
  defined at their arguments".

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.complexAxialMinimiser_base`: at the data `𝖣^r` it is `U^r`.
* `CoreLean.WilsonLoop.DomainSeq.complexAxialMinimiser_toLayer`: at data with values in `G` it is
  the minimiser `axialMinimiser` on the support; so it does not depend on `𝖣^r` there.
* `CoreLean.WilsonLoop.DomainSeq.complexAxialMinimiser_toLayer_apply_of_notMem_Ω_one`: on a bond
  with no end in `Ω₁` it is the moved configuration.
* `CoreLean.WilsonLoop.DomainSeq.IsSupportBackgroundBase.moveGauge_complexAxialForm_mem`,
  `DomainSeq.moveGauge_eq_one_of_notMem_Ω_one`: at data in `G` the transformation of the gauged
  move has values in `G`, and it is trivial off `Ω₁`.
* `CoreLean.WilsonLoop.DomainSeq.IsComplexAxialMinimiserDefined.analyticAt`: it is a holomorphic
  function of the data.

## Implementation notes

* Data with values in `G^c` are given on the bonds of the layers, as upstream has them
  (`LBond D.toSeqDom → GL_N(ℂ)`); data `Data G S` are such data by `Data.toLayer`.
* The Core takes for `U^r` the minimal configuration, which is given on the support.  The operators
  read its continuation to the fine lattice, so here `U₀` is a field of the fine lattice
  (`DomainSeq.IsSupportBackgroundBase`), whose restriction to the support is the minimiser where
  this is used.
* The Core's `U^r` is in the axial gauge.  `complexAxialMinimiser` is defined for every base `U₀`,
  and its value is the Core's `U^{ax}` if `U₀` is in the axial gauge
  (`complexAxialMinimiser_toLayer` has this as a hypothesis).
* The definition is a total function.  Outside `IsComplexAxialMinimiserDefined` its values have no
  meaning.

## References

* Core, `def:chain-pair`(ii) and the remark after the definition, `cor:chain-gauged`,
  `def:gauged-move`, `thm:background-field`(ii), (iii), `lem:axial-representative`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex PairConcrete RetainedGauge RetainedGaugedBound Set

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  [NeZero R]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The rows are holomorphic in the data near `V₀`. -/
theorem analyticAt_layerRows {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {V : E → ι → GLN} {V₀ : ι → GLN} {e₀ : E} {c : ι}
    (hV : AnalyticAt ℂ (fun e ↦ (V e c : Mat)) e₀)
    (h : ‖((V e₀ c * (V₀ c)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    AnalyticAt ℂ (fun e ↦ WilsonLoop.layerRows (V e) V₀ c) e₀ := by
  have h₁ : AnalyticAt ℂ (fun e ↦ ((V e c * (V₀ c)⁻¹ : GLN) : Mat)) e₀ := by
    simp only [Units.val_mul]
    exact hV.fun_mul analyticAt_const
  exact ((analyticOnNhd_LogM _ h).comp_of_eq h₁ rfl).fun_const_smul

/-- **The centre of a minimiser in the axial gauge at complex data** (Core, `def:chain-pair`(ii)):
the regular data `𝖣^r`, a continuation of their minimal configuration `U^r` to the torus, and the
radius of the polydisc and the bound of `thm:background-field`(ii), at which `U^{ax}(𝖣)`
(`DomainSeq.complexAxialMinimiser`) is formed.

The fields are unconstrained: any data, any gauge field and any two numbers form a centre.  That
the data are regular, that the field continues their minimal configuration and that the two are a
base of the background field is a hypothesis of the statements which need it
(`DomainSeq.IsSupportBackgroundBase`, `DomainSeq.IsRegularCentre`).  The centres of the
configurations of the chain and of the stages of the data of the label are such objects, derived
from the values of the text at the real part of the pair (`Label.AreSmallOld.firstLink`,
`Label.IsSmallOld.stageCentre`). -/
structure MinimiserCentre (G : GaugeGroup N) (S : Scales) where
  /-- The regular data `𝖣^r`. -/
  data : Data G S
  /-- The continuation of the minimal configuration `U^r`. -/
  field : GField G S.size
  /-- The radius of the polydisc of `thm:background-field`(ii). -/
  radius : ℝ
  /-- The bound `B₆` of `thm:background-field`(ii). -/
  bound : ℝ

namespace DomainSeq

variable (D : DomainSeq S e he R)

/-- **The background field at complex data** `𝓗(𝔟)`, `𝔟 = 𝖻(V, V₀)` (Core, `def:chain-pair`(ii)):
the background field on the support `W` at the rows of `V` against the regular data `V₀`, on the
polydisc of radius `r` with the bound `B₆` of `thm:background-field`(ii), as a form on the fine
lattice of the scales. -/
def complexAxialForm [NeZero N] (hG : G.LieInput) (W : Finset (Site S.size)) (V₀ : Data G S)
    (U₀ : GField G S.size) (r B₆ : ℝ) (V : LBond D.toSeqDom → GLN) : Form1 N S.size :=
  Form1.cast D.size_eq_N0.symm
    (D.supportBackgroundField hG W V₀ U₀ r B₆ (WilsonLoop.layerRows V (V₀.toLayer D)))

/-- **The minimiser in the axial gauge at complex data** `U^{ax}(V) = 𝒢(𝓗(𝔟); U₀)` (Core,
`def:chain-pair`(ii)): the gauged move of the base `U₀` by the background field at the rows of `V`
against the regular data `V₀` (`complexAxialForm`).  The gauged move is upstream's
(`DomainSeq.gaugedMove`).  The value is the Core's `U^{ax}(V)` if `U₀` is the minimal configuration
for `V₀` in the axial gauge; for another base it is the gauged move of that base. -/
def complexAxialMinimiser [NeZero N] (hG : G.LieInput) (W : Finset (Site S.size)) (V₀ : Data G S)
    (U₀ : GField G S.size) (r B₆ : ℝ) (V : LBond D.toSeqDom → GLN) : Config N S.size :=
  D.gaugedMove (D.complexAxialForm hG W V₀ U₀ r B₆ V) U₀.toConfig

variable [NeZero N]

variable {D} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ} {V₀ V : Data G S}
  {U₀ : GField G S.size} {ρ B₆ : ℝ}

theorem cast_complexAxialForm (V : LBond D.toSeqDom → GLN) :
    Form1.cast D.size_eq_N0 (D.complexAxialForm hG W V₀ U₀ ρ B₆ V) =
      D.supportBackgroundField hG W V₀ U₀ ρ B₆ (WilsonLoop.layerRows V (V₀.toLayer D)) := by
  rw [complexAxialForm, Form1.cast_cast, Form1.cast_rfl]

/-- At the regular data of the base the background field vanishes. -/
theorem complexAxialForm_base (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) :
    D.complexAxialForm hG W V₀ U₀ ρ B₆ (V₀.toLayer D) = 0 := by
  rw [complexAxialForm, layerRows_self, DomainSeq.supportBackgroundField,
    backgroundFieldOn_zero h.exists_isLandauFamilyOn]
  exact map_zero (Form1.castₗ D.size_eq_N0.symm)

/-- **The background field is a holomorphic function of the data** (Core,
`thm:background-field`(ii)), where the logarithms of the rows are defined and the rows lie in the
polydisc. -/
theorem IsSupportBackgroundBase.analyticAt_complexAxialForm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    {V : E → LBond D.toSeqDom → GLN} {e₀ : E}
    (hVV₀ : ∀ c, ‖((V e₀ c * (V₀.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hB : WilsonLoop.layerRows (V e₀) (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ)
    (hV : ∀ c, AnalyticAt ℂ (fun e ↦ (V e c : Mat)) e₀) :
    AnalyticAt ℂ (fun e ↦ D.complexAxialForm hG W V₀ U₀ ρ B₆ (V e)) e₀ := by
  have hrows : AnalyticAt ℂ (fun e ↦ WilsonLoop.layerRows (V e) (V₀.toLayer D)) e₀ :=
    analyticAt_pi_iff.2 fun c ↦ analyticAt_layerRows (hV c) (hVV₀ c)
  exact ((Form1.castL (N := N) D.size_eq_N0.symm).analyticAt _).comp_of_eq
    ((h.isLandauFamilyOn_supportBackgroundField.analyticOnNhd _ hB).comp_of_eq hrows rfl) rfl

theorem cast_complexAxialMinimiser (V : LBond D.toSeqDom → GLN) :
    (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ V).cast D.size_eq_N0 =
      constraintChartMove D.toSeqDom (U₀.toConfig.cast D.size_eq_N0)
        (D.supportBackgroundField hG W V₀ U₀ ρ B₆ (WilsonLoop.layerRows V (V₀.toLayer D))) := by
  rw [complexAxialMinimiser, cast_gaugedMove, cast_complexAxialForm]

/-- **At the regular data of the base the minimiser is the base.** -/
theorem complexAxialMinimiser_base (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) :
    D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V₀.toLayer D) = U₀.toConfig := by
  rw [complexAxialMinimiser, complexAxialForm_base h, gaugedMove_zero]

/-- **At data with values in `G` the gauged move is a minimal configuration** for the data, and in
the axial gauge of the base (Core, the proof of `cor:chain-gauged`): on the bonds of the support it
is a field `U` with values in `G`, minimal for `V`. -/
theorem IsSupportBackgroundBase.exists_isMinimal_complexAxialMinimiser [CompactSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (hRM : 2 * S.L ≤ R * S.L ^ e) (ha₀ : 0 ≤ a₀v)
    (hc : a₀v ≤ regAvgSmallConst G r S.L) (hW : D.HasCollar W)
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (hB : D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) ρ)
    (hVV₀ : ∀ c, ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    ∃ U : SupportField G W, IsMinimal hr D W hG a₀v V U ∧
      (∀ b (hb : b ∈ bondsIn W),
        (U ⟨b, hb⟩ : GLN) = D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V.toLayer D) b.1 b.2) ∧
      InAxialGauge D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
        ((D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V.toLayer D)).cast D.size_eq_N0) := by
  obtain ⟨hmin, hax⟩ := h.supportedMinimalField_dataRows hB hVV₀
  rw [← layerRows_toLayer, ← cast_complexAxialMinimiser] at hmin hax
  obtain ⟨U, hU⟩ : restrictSupport D.toSeqDom (Site.cast D.size_eq_N0 '' (W : Set (Site S.size)))
      ((D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V.toLayer D)).cast D.size_eq_N0) ∈
        range (SupportField.toSupported (G := G) (D := W) D.toSeqDom D.size_eq_N0) := by
    rw [SupportField.range_toSupported D.toSeqDom D.size_eq_N0]
    exact hmin.2.1.1
  rw [← hU] at hmin
  refine ⟨U, (supportedMinimalField_toSupported_iff hr hRM (supportCollar_iff.2 hW) hG ha₀ hc).1
    hmin, fun b hb ↦ ?_, hax⟩
  have := SupportField.eqOnBondsIn_of_toSupported_eq hU 1 b hb
  rwa [Config.cast_cast, Config.cast_rfl, GField.toConfig_apply,
    SupportField.extend_of_mem 1 U hb] at this

/-- **At data with values in `G` it is the minimiser in the axial gauge** (Core, the remark after
`def:chain-pair`: "for data with values in `G` the configuration of (ii) is the minimal
configuration for `𝖣` which is in the axial gauge, … and it does not depend on `𝖣^r`"; the argument
of `cor:chain-gauged`).  It is `MinimiserUniquenessHyp.axialMinimiser_apply_eq_gauge_axialRep` at a
base in the axial gauge.  The regular data `V₀` have the minimal configuration `U₀` in the axial
gauge on `W`, and the rows of `V` lie in the real polydisc of the background field.

This is the case of data in `G` and of the frame `g = id` of `eq:complex-minimisers`. -/
theorem complexAxialMinimiser_toLayer [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW : D.HasCollar W)
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) (hV₀ : IsRegularData hr D W V₀ a₁v)
    (hU₀ : SupportField.restrict W U₀ =
      axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V₀)
    (hV : IsRegularData hr D W V a₁v)
    (hB : D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) ρ)
    (hVV₀ : ∀ c, ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ < 1)
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W) :
    D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V.toLayer D) b.1 b.2 =
      (axialMinimiser hr D W hG (TransportRule.mean S hr hG) a₀v a₁v V ⟨b, hb⟩ : GLN) := by
  have hΩ : D.Ω 1 ⊆ W := hW.Ω_one_subset
  obtain ⟨U, hminU, hUK, hax⟩ :=
    h.exists_isMinimal_complexAxialMinimiser hr H.two_mul_L_le H.a₀v_nonneg H.a₀v_le hW hB hVV₀
  -- the continuation of `U` by the base is minimal, in the axial gauge of the base
  have hres : SupportField.restrict W (U.extend U₀) = U := SupportField.restrict_extend _ _
  have hmin₀ := H.isMinimal_axialMinimiser (TransportRule.mean S hr hG) hV₀
  have hF := isAxialGaugeOf_of_inAxialGauge (hr := hr) (hG := hG) (F := U.extend U₀) hΩ
    (meanChains_of_restrict_mem_regularFields hΩ H.a₀v_nonneg H.a₀v_le (hU₀ ▸ hmin₀.1.1))
    (meanChains_of_restrict_mem_regularFields hΩ H.a₀v_nonneg H.a₀v_le (hres.symm ▸ hminU.1.1))
    hax fun c hc ↦ (congrArg Subtype.val (SupportField.extend_of_mem U₀ U hc)).trans (hUK c hc)
  -- the base is in the axial gauge
  have hax₀ : D.IsAxialGauge (TransportRule.mean S hr hG) hr U₀ :=
    (isAxialGauge_congr hΩ (show EqOnBondsIn W
        ((SupportField.restrict W U₀).extend V₀.background) U₀ from fun c hc ↦
          SupportField.extend_of_mem _ _ hc)).1
      (hU₀ ▸ H.isAxialGaugeOn_axialMinimiser (TransportRule.mean S hr hG) hV₀)
  rw [H.axialMinimiser_apply_eq_gauge_axialRep hV (hres.symm ▸ hminU) hF hb, axialRep_eq_one hax₀,
    GaugeTransform.coe_one, GField.gauge_one, SupportField.extend_of_mem U₀ U hb, hUK b hb]

omit [NeZero N] in
/-- **The transformation of a gauged move is trivial off `Ω₁`** (Core, `eq:gauged-move`): there the
chains of the axial gauge are empty (`admissibleTransformationWith_eq_one_of_not_mem`). -/
theorem moveGauge_eq_one_of_notMem_Ω_one {A : Form1 N S.size} {U : Config N S.size}
    {x : Site S.size} (hx : x ∉ D.Ω 1) : D.moveGauge A U x = 1 :=
  admissibleTransformationWith_eq_one_of_not_mem _ _ _ _ _
    (by rwa [ef_mem_toSeqDom_Ω, Site.cast_symm_cast])

/-- **The transformation of the minimiser has values in `G` at data in `G`** (Core,
`thm:background-field`(iii): "with values in `G` for `B` with values in `𝔤`"): the transformation
`g` of the gauged move `U^{ax}(V)`, where the rows of `V` lie in the real polydisc. -/
theorem IsSupportBackgroundBase.moveGauge_complexAxialForm_mem
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (hB : D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) ρ) (x : Site S.size) :
    D.moveGauge (D.complexAxialForm hG W V₀ U₀ ρ B₆ (V.toLayer D)) U₀.toConfig x ∈ G.carrier := by
  rw [moveGauge, cast_complexAxialForm, layerRows_toLayer]
  exact h.principalAdmissibleTransformation_mem _ h.isLandauFamilyOn_supportBackgroundField _ hB _

/-- **On a bond with no end in `Ω₁` the gauged move is the move** (Core, `def:gauged-move`): there
the gauge transformation is trivial (`admissibleTransformationWith_eq_one_of_not_mem`), so that
`U^{ax}(V)` is the moved configuration `e^{ia₀𝓗(𝔟)}U₀` (`DomainSeq.supportMovedConfig`). -/
theorem complexAxialMinimiser_toLayer_apply_of_notMem_Ω_one {μ : Fin 4} {y : Site S.size}
    (hy : y ∉ D.Ω 1) (hye : y + unit _ μ ∉ D.Ω 1) :
    D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V.toLayer D) μ y =
      D.supportMovedConfig hG W V V₀ U₀ ρ B₆ μ (y.cast D.size_eq_N0) := by
  rw [complexAxialMinimiser, gaugedMove_eq_gauge, Config.gauge, moveGauge_eq_one_of_notMem_Ω_one hy,
    moveGauge_eq_one_of_notMem_Ω_one hye, one_mul, inv_one, mul_one, supportMovedConfig,
    ← layerRows_toLayer, ← cast_complexAxialForm]
  simp only [AverageHolo.moveC, Config.cast_apply_cast, Pi.smul_apply, Form1.cast_apply_cast, aC,
    D.a0_toSeqDom]

variable (D) in
/-- **The minimiser in the axial gauge is defined at the data `V`** (Core, `def:chain-pair`: "the
functions which enter it are defined at their arguments"; the value is the Core's `U^{ax}(V)` if the
base `U₀` is in the axial gauge, which is not asked here): `(V₀, U₀)` is a base of the background
field, the logarithms of the rows are those of the series about `1` and the rows lie in the complex
polydisc of the background field, and on the blocks in `W` the averages, transports and logarithms
of the gauged move are in their open charts. -/
structure IsComplexAxialMinimiserDefined (hG : G.LieInput) (W : Finset (Site S.size)) (a₀v : ℝ)
    (V₀ : Data G S) (U₀ : GField G S.size) (ρ B₆ : ℝ) (V : LBond D.toSeqDom → GLN) : Prop where
  /-- The regular data and their minimal configuration are a base of the background field. -/
  isSupportBackgroundBase : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆
  /-- The logarithms of the rows are defined. -/
  norm_mul_inv_sub_one_lt : ∀ c, ‖((V c * (V₀.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ < 1
  /-- The rows lie in the polydisc of the background field. -/
  layerRows_mem : WilsonLoop.layerRows V (V₀.toLayer D) ∈ rowPolydiscC G (LBond D.toSeqDom) ρ
  /-- The averages, transports and logarithms of the gauged move are in their charts. -/
  chart : ∀ p : BPt D.toSeqDom,
    (∃ x ∈ W, D.toSeqDom.ef (x.cast D.size_eq_N0) ∈ D.toSeqDom.Δy p.val) →
      PrincipalAdmissibleTransformationAnalyticChart D.toSeqDom .mean
        (U₀.toConfig.cast D.size_eq_N0)
        (AverageHolo.moveC (U₀.toConfig.cast D.size_eq_N0) (aC D.toSeqDom •
          D.supportBackgroundField hG W V₀ U₀ ρ B₆ (WilsonLoop.layerRows V (V₀.toLayer D)))) p

/-- **The minimiser is a holomorphic function of the data** (Core, the remark after
`def:chain-pair`: "in general it is the continuation of this configuration as a holomorphic function
of the data"), on the bonds of the support, wherever it is defined. -/
theorem IsComplexAxialMinimiserDefined.analyticAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {V : E → LBond D.toSeqDom → GLN} {e₀ : E}
    (h : D.IsComplexAxialMinimiserDefined hG W a₀v V₀ U₀ ρ B₆ (V e₀)) (hΩ : D.Ω 1 ⊆ W)
    (hV : ∀ c, AnalyticAt ℂ (fun e ↦ (V e c : Mat)) e₀)
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn W) :
    AnalyticAt ℂ (fun e ↦ (D.complexAxialMinimiser hG W V₀ U₀ ρ B₆ (V e) b.1 b.2 : Mat)) e₀ := by
  have hH := h.isSupportBackgroundBase.analyticAt_complexAxialForm h.norm_mul_inv_sub_one_lt
    h.layerRows_mem hV
  refine D.analyticAt_gaugedMove (isBlockUnion_of_Ω_one_subset hΩ) (fun _ _ ↦ analyticAt_const)
    (fun c _ ↦ ?_) (fun p hp ↦ ?_) hb
  · exact analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hH c.1) c.2
  · rw [cast_complexAxialForm]
    exact h.chart p hp

end DomainSeq

end CoreLean.WilsonLoop
