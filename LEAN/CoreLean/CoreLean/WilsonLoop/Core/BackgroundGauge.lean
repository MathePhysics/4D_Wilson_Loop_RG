module

public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiser
public import CoreLean.WilsonLoop.Core.MoveGaugeBound

/-!
# The gauge transformation of the background field, without a choice of numbers

The gauged move `𝒢(𝓗(𝔟); U₀) = (e^{ia₀𝓗(𝔟)}U₀)^g` of a base `(V₀, U₀)` of the background field
(Core, `def:gauged-move`, `eq:moved-minimiser`) is formed with the gauge transformation
`g = DomainSeq.moveGauge (𝓗(𝔟)) U₀`.  The background field `𝓗(𝔟)` of data `V` is defined on a
polydisc, by its radius `ρ` and the constant `B₆` of `eq:background-bounds`
(`DomainSeq.complexAxialForm`).  By the uniqueness of `thm:critical`(ii) it does not depend on these
two numbers, so that `g` is a function of the data `V` alone.  This file defines this function on
all the data and shows that it is a Borel function with values in `G`.

The Core uses it at the trivial base `V₀ = 1`, `U₀ = 1` for the gauge transformation `u₀ = g⁻¹` of
the box (`prop:box-general`(iii), `def:box-fluctuation`(i)), which enters a density and is
integrated over the fields.

## Main definitions

* `CoreLean.WilsonLoop.DomainSeq.IsChartedBackgroundBase`: a base of the background field such that
  the averages, the transports and the logarithms of the gauged move are in their charts at the real
  rows of the polydisc.
* `CoreLean.WilsonLoop.DomainSeq.backgroundGauge`: the gauge transformation `g` at data `V`.

## Main statements

* `IsSupportBackgroundBase.supportBackgroundField_eq`: the background fields of two bases with other
  numbers are equal at the rows in both polydiscs; `IsSupportBackgroundBase.mono`: a base is one on
  every smaller polydisc.
* `IsChartedBackgroundBase.coe_backgroundGauge_apply`: at every charted base whose polydisc contains
  the rows of `V`, `backgroundGauge` is the transformation of the gauged move.
* `exists_coe_backgroundGauge_apply_eq`: so it is at every base, if `B₆` times the norm of the rows
  is small in terms of `G` and `L`.
* `measurable_backgroundGauge`: it is a Borel function of the data.

## Implementation notes

* **Off its domain** (the logarithms of the data are not defined, or there is no charted base whose
  polydisc contains them) `backgroundGauge` is `1`, a junk value.
* **The charts.**  Upstream's group mean (`CoreLean.MeanTransports.meanV`) is a choice off the ball
  on which it is unique, so nothing is known on its measurability there.  The charts put the
  transports into this ball.  They hold for small rows (`exists_isChartedBackgroundBase`,
  `lem:admissible-explicit`).
* **Measurability.**  The domain is a union of polydiscs in the real rows.  Every point of it has a
  neighbourhood in it which lies in one polydisc, where the background field is analytic; so the
  transformation is continuous on the domain, and the domain is a Borel set.

## References

* Core, `def:background-field`, `thm:background-field`(ii), (iii), `eq:moved-minimiser`,
  `thm:critical`(ii), `def:gauged-move`, `lem:admissible-explicit`, `prop:box-general`(iii).
-/

@[expose] public section

open Set Filter

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open RetainedVariational SequenceIndex PairConcrete RetainedGauge WalkLocal

variable {N : ℕ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [NeZero N] {G : GaugeGroup N}

variable {D : DomainSeq S e he R} {hG : G.LieInput} {W : Finset (Site S.size)} {a₀v : ℝ}
  {V₀ V : Data G S} {U₀ : GField G S.size} {ρ ρ' B₆ B₆' : ℝ}

/-! ### Two bases with other numbers -/

/-- **The background fields of two bases with other numbers are equal** at a real row in both
polydiscs (Core, the uniqueness of `thm:critical`(ii)). -/
theorem IsSupportBackgroundBase.supportBackgroundField_eq
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (h' : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ' B₆') {B : LBond D.toSeqDom → Mat}
    (hB : B ∈ rowPolydisc G (LBond D.toSeqDom) ρ) (hB' : B ∈ rowPolydisc G (LBond D.toSeqDom) ρ') :
    D.supportBackgroundField hG W V₀ U₀ ρ B₆ B = D.supportBackgroundField hG W V₀ U₀ ρ' B₆' B := by
  wlog hle : B₆ ≤ B₆' generalizing ρ ρ' B₆ B₆'
  · exact (this h' h hB' hB (le_of_not_ge hle)).symm
  have hf := h.isLandauFamilyOn_supportBackgroundField
  have hf' := h'.isLandauFamilyOn_supportBackgroundField
  have hb := hf.complex B (rowPolydisc_subset_rowPolydiscC hB)
  exact h'.isLandauUniqueOn B hB'
    ⟨⟨hb.piF1_eq, hb.inLandauGauge, hb.backgroundFieldNorm_le.trans
      (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩, hf.real B hB⟩
    ⟨hf'.complex B (rowPolydisc_subset_rowPolydiscC hB'), hf'.real B hB'⟩

/-- **A base of the background field is one on every smaller polydisc.** -/
theorem IsSupportBackgroundBase.mono (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (hρ : ρ' ≤ ρ) : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ' B₆ := by
  have hf := h.isLandauFamilyOn_supportBackgroundField.mono hρ (fun _ _ _ ↦ id) fun _ _ _ ↦ id
  have hu := h.isLandauUniqueOn.mono hρ
  refine ⟨⟨_, hf⟩, hu, fun φ hφ B hB ↦ ?_, fun φ hφ B hB ↦ ?_⟩ <;>
    rw [hφ.eqOn_rowPolydisc hf hu hB]
  · exact h.supportedMinimalField _ h.isLandauFamilyOn_supportBackgroundField _
      (rowPolydisc_mono hρ hB)
  · exact h.principalAdmissibleTransformation_mem _ h.isLandauFamilyOn_supportBackgroundField _
      (rowPolydisc_mono hρ hB)

/-! ### Bases with the charts of the gauged move -/

variable (D hG W V₀ U₀) in
/-- **The background field at the rows `B`** `𝓗(𝔟_B)` (Core, `thm:background-field`(ii)), as a form
on the fine lattice of the scales; `complexAxialForm` is its value at the rows of data. -/
def backgroundForm (ρ B₆ : ℝ) (B : LBond D.toSeqDom → Mat) : Form1 N S.size :=
  Form1.cast D.size_eq_N0.symm (D.supportBackgroundField hG W V₀ U₀ ρ B₆ B)

theorem cast_backgroundForm (B : LBond D.toSeqDom → Mat) :
    Form1.cast D.size_eq_N0 (D.backgroundForm hG W V₀ U₀ ρ B₆ B) =
      D.supportBackgroundField hG W V₀ U₀ ρ B₆ B := by
  rw [backgroundForm, Form1.cast_cast, Form1.cast_rfl]

/-- The transformation of the gauged move has its values in `G` at the real rows (Core,
`thm:background-field`(iii)). -/
theorem IsSupportBackgroundBase.moveGauge_backgroundForm_mem
    (h : D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆) {B : LBond D.toSeqDom → Mat}
    (hB : B ∈ rowPolydisc G (LBond D.toSeqDom) ρ) (x : Site S.size) :
    D.moveGauge (D.backgroundForm hG W V₀ U₀ ρ B₆ B) U₀.toConfig x ∈ G.carrier := by
  rw [moveGauge, cast_backgroundForm]
  exact h.principalAdmissibleTransformation_mem _ h.isLandauFamilyOn_supportBackgroundField _ hB _

variable (D) in
/-- **A base of the background field at which the gauged move is defined** (Core,
`thm:background-field`(ii), (iii), `lem:admissible-explicit`): a base on the polydisc of radius `ρ`
with the bound `B₆` such that, at the real rows of the polydisc, the averages, the transports and
the logarithms which enter the gauged move of `U₀` by the background field are in their charts. -/
structure IsChartedBackgroundBase (hG : G.LieInput) (W : Finset (Site S.size)) (a₀v : ℝ)
    (V₀ : Data G S) (U₀ : GField G S.size) (ρ B₆ : ℝ) : Prop
    extends D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆ where
  /-- The averages, transports and logarithms of the gauged move are in their charts. -/
  chart : ∀ B ∈ rowPolydisc G (LBond D.toSeqDom) ρ, ∀ p,
    PrincipalAdmissibleTransformationAnalyticChart D.toSeqDom .mean (U₀.toConfig.cast D.size_eq_N0)
      (AverageHolo.moveC (U₀.toConfig.cast D.size_eq_N0)
        (aC D.toSeqDom • Form1.cast D.size_eq_N0 (D.backgroundForm hG W V₀ U₀ ρ B₆ B))) p

/-- **The gauged move is defined at small rows** (Core, `lem:admissible-explicit`): there is
`c > 0`, depending on `G` and `L` only, such that a base `(V₀, U₀)` of the background field on `W`
with `U₀ ∈ 𝔘_W(α)`, `α ≤ c`, is charted on the polydisc of every radius `ρ' ≤ ρ` with
`B₆ ρ' ≤ c`. -/
theorem exists_isChartedBackgroundBase [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e → ∀ (W : Finset (Site S.size)),
      D.HasCollar W → ∀ (a₀v ρ B₆ : ℝ) (V₀ : Data G S) (U₀ : GField G S.size),
      D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆ → ∀ α : ℝ, 0 ≤ α → α ≤ c →
      SupportField.restrict W U₀ ∈ regularFields D W hG α → 0 ≤ B₆ → ∀ ρ' ≤ ρ, B₆ * ρ' ≤ c →
      D.IsChartedBackgroundBase hG W a₀v V₀ U₀ ρ' B₆ := by
  obtain ⟨c, hc, H⟩ := exists_moveGauge_chart (G := G) hG L
  refine ⟨c, hc, ?_⟩
  intro S hS e he R _ D hRM W hW a₀v ρ B₆ V₀ U₀ h α hα hαc hU hB₆ ρ' hρ hρc
  have h' := h.mono hρ
  refine ⟨h', fun B hB p ↦ (H hS D hRM W hW U₀ α hα hαc hU _ fun μ x ↦ ?_).1 p⟩
  rw [← Form1.cast_apply_cast D.size_eq_N0 (D.backgroundForm hG W V₀ U₀ ρ' B₆ B),
    cast_backgroundForm]
  exact (mul_norm_le_backgroundFieldNorm (V := U₀.toConfig.cast D.size_eq_N0) le_rfl μ).trans
    ((h'.isLandauFamilyOn_supportBackgroundField.complex B
      (rowPolydisc_subset_rowPolydiscC hB)).backgroundFieldNorm_le.trans
        ((mul_le_mul_of_nonneg_left hB.2 hB₆).trans hρc))

/-- The transformation of the gauged move is a holomorphic function of the rows. -/
theorem IsChartedBackgroundBase.analyticAt_moveGauge
    (h : D.IsChartedBackgroundBase hG W a₀v V₀ U₀ ρ B₆) {B : LBond D.toSeqDom → Mat}
    (hB : B ∈ rowPolydisc G (LBond D.toSeqDom) ρ) (x : Site S.size) :
    AnalyticAt ℂ
      (fun B ↦ (D.moveGauge (D.backgroundForm hG W V₀ U₀ ρ B₆ B) U₀.toConfig x : Mat)) B := by
  have hH : AnalyticAt ℂ (D.backgroundForm hG W V₀ U₀ ρ B₆) B :=
    ((Form1.castL (N := N) D.size_eq_N0.symm).analyticAt _).comp_of_eq
      (h.isLandauFamilyOn_supportBackgroundField.analyticOnNhd _
        (rowPolydisc_subset_rowPolydiscC hB)) rfl
  exact DomainSeq.analyticAt_moveGauge (isBlockUnion_of_Ω_one_subset (Finset.subset_univ _))
    (fun b _ ↦ analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hH b.1) b.2)
    (fun p _ ↦ h.chart B hB p) (Finset.mem_univ x)

/-- The transformation of the gauged move is a continuous function of the rows. -/
theorem IsChartedBackgroundBase.continuousAt_moveGauge
    (h : D.IsChartedBackgroundBase hG W a₀v V₀ U₀ ρ B₆) {B : LBond D.toSeqDom → Mat}
    (hB : B ∈ rowPolydisc G (LBond D.toSeqDom) ρ) (x : Site S.size) :
    ContinuousAt (fun B ↦ D.moveGauge (D.backgroundForm hG W V₀ U₀ ρ B₆ B) U₀.toConfig x) B :=
  Matrix.isEmbedding_units_val.continuousAt_iff.2 (h.analyticAt_moveGauge hB x).continuousAt

/-! ### The gauge transformation as a function of the rows -/

variable (D hG W a₀v V₀ U₀) in
/-- The real rows in the polydisc of a charted base: the domain of `rowsGauge`. -/
def chartedRows : Set (LBond D.toSeqDom → Mat) :=
  {B | ∃ ρ B₆, D.IsChartedBackgroundBase hG W a₀v V₀ U₀ ρ B₆ ∧
    B ∈ rowPolydisc G (LBond D.toSeqDom) ρ}

open Classical in
variable (D hG W a₀v V₀ U₀) in
/-- **The transformation of the gauged move of `U₀` by the background field, at the rows `B`**
(Core, `eq:gauged-move`, `eq:moved-minimiser`): formed at the numbers of any charted base whose
polydisc contains `B` (`IsChartedBackgroundBase.coe_rowsGauge_apply`); `1` if there is none. -/
def rowsGauge (B : LBond D.toSeqDom → Mat) : GaugeTransform G.carrier S.size :=
  GaugeTransform.ofFun fun x ↦
    if h : B ∈ D.chartedRows hG W a₀v V₀ U₀ then
      ⟨D.moveGauge (D.backgroundForm hG W V₀ U₀ h.choose h.choose_spec.choose B) U₀.toConfig x,
        h.choose_spec.choose_spec.1.moveGauge_backgroundForm_mem h.choose_spec.choose_spec.2 x⟩
    else 1

/-- `rowsGauge` does not depend on the charted base. -/
theorem IsChartedBackgroundBase.coe_rowsGauge_apply
    (h : D.IsChartedBackgroundBase hG W a₀v V₀ U₀ ρ B₆) {B : LBond D.toSeqDom → Mat}
    (hB : B ∈ rowPolydisc G (LBond D.toSeqDom) ρ) (x : Site S.size) :
    (D.rowsGauge hG W a₀v V₀ U₀ B x : GLN) =
      D.moveGauge (D.backgroundForm hG W V₀ U₀ ρ B₆ B) U₀.toConfig x := by
  have hd : B ∈ D.chartedRows hG W a₀v V₀ U₀ := ⟨ρ, B₆, h, hB⟩
  rw [rowsGauge, GaugeTransform.ofFun_apply, dite_eq_left hd]
  obtain ⟨h', hB'⟩ := hd.choose_spec.choose_spec
  simp only [backgroundForm]
  rw [h'.supportBackgroundField_eq h.toIsSupportBackgroundBase hB' hB]

theorem rowsGauge_of_notMem {B : LBond D.toSeqDom → Mat} (h : B ∉ D.chartedRows hG W a₀v V₀ U₀) :
    D.rowsGauge hG W a₀v V₀ U₀ B = 1 := by
  funext x
  exact dite_eq_right h

/-- The domain of `rowsGauge` is a Borel set: the rows with values in the closed set `𝔤` whose norm
lies in a lower set of real numbers. -/
theorem measurableSet_chartedRows : MeasurableSet (D.chartedRows hG W a₀v V₀ U₀) := by
  have e : D.chartedRows hG W a₀v V₀ U₀ = (⋂ c, {B | B c ∈ G.lie}) ∩
      norm ⁻¹' {t | ∃ ρ, (∃ B₆, D.IsChartedBackgroundBase hG W a₀v V₀ U₀ ρ B₆) ∧ t ≤ ρ} := by
    ext B
    simp only [chartedRows, rowPolydisc, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    exact ⟨fun ⟨ρ, B₆, h, hB, hn⟩ ↦ ⟨hB, ρ, ⟨B₆, h⟩, hn⟩,
      fun ⟨hB, ρ, ⟨B₆, h⟩, hn⟩ ↦ ⟨ρ, B₆, h, hB, hn⟩⟩
  have ho : OrdConnected {t : ℝ | ∃ ρ,
      (∃ B₆, D.IsChartedBackgroundBase hG W a₀v V₀ U₀ ρ B₆) ∧ t ≤ ρ} := by
    refine ⟨fun _ _ _ hy _ hz ↦ ?_⟩
    obtain ⟨ρ, h, hy⟩ := hy
    exact ⟨ρ, h, hz.2.trans hy⟩
  rw [e]
  exact .inter (.iInter fun c ↦ (hG.isClosed_lie.preimage (continuous_apply c)).measurableSet)
    (measurable_norm ho.measurableSet)

/-- Near a point of the domain of `rowsGauge` the domain lies in the polydisc of one charted
base. -/
theorem exists_rowPolydisc_mem_nhdsWithin {B : LBond D.toSeqDom → Mat}
    (hB : B ∈ D.chartedRows hG W a₀v V₀ U₀) :
    ∃ ρ B₆, D.IsChartedBackgroundBase hG W a₀v V₀ U₀ ρ B₆ ∧
      B ∈ rowPolydisc G (LBond D.toSeqDom) ρ ∧
      rowPolydisc G (LBond D.toSeqDom) ρ ∈ 𝓝[D.chartedRows hG W a₀v V₀ U₀] B := by
  by_cases H : ∃ ρ B₆, D.IsChartedBackgroundBase hG W a₀v V₀ U₀ ρ B₆ ∧ ‖B‖ < ρ
  · obtain ⟨ρ, B₆, h, hlt⟩ := H
    obtain ⟨_, _, _, hB'⟩ := hB
    refine ⟨ρ, B₆, h, ⟨hB'.1, hlt.le⟩, ?_⟩
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (continuous_norm.continuousAt.eventually_lt_const hlt)]
      with B' ⟨_, _, _, h₁⟩ h₂ using ⟨h₁.1, h₂.le⟩
  · push Not at H
    obtain ⟨ρ, B₆, h, hB'⟩ := hB
    refine ⟨ρ, B₆, h, hB', ?_⟩
    filter_upwards [self_mem_nhdsWithin] with B' ⟨ρ', B₆', h₁, h₂⟩
    exact ⟨h₂.1, h₂.2.trans ((H ρ' B₆' h₁).trans hB'.2)⟩

theorem continuousOn_rowsGauge (x : Site S.size) :
    ContinuousOn (fun B ↦ (D.rowsGauge hG W a₀v V₀ U₀ B x : GLN))
      (D.chartedRows hG W a₀v V₀ U₀) := by
  intro B hB
  obtain ⟨ρ, B₆, h, hBρ, hs⟩ := exists_rowPolydisc_mem_nhdsWithin hB
  refine ((h.continuousAt_moveGauge hBρ x).continuousWithinAt).congr_of_eventuallyEq ?_
    (h.coe_rowsGauge_apply hBρ x)
  filter_upwards [hs] with B' hB' using h.coe_rowsGauge_apply hB' x

theorem measurable_rowsGauge : Measurable (D.rowsGauge hG W a₀v V₀ U₀) := by
  classical
  refine measurable_pi_iff.2 fun x ↦ ?_
  have e : (fun B ↦ (D.rowsGauge hG W a₀v V₀ U₀ B x : GLN)) =
      (D.chartedRows hG W a₀v V₀ U₀).piecewise
        (fun B ↦ (D.rowsGauge hG W a₀v V₀ U₀ B x : GLN)) fun _ ↦ 1 := by
    funext B
    by_cases hB : B ∈ D.chartedRows hG W a₀v V₀ U₀
    · rw [piecewise_eq_of_mem _ _ _ hB]
    · rw [piecewise_eq_of_notMem _ _ _ hB, rowsGauge_of_notMem hB]
      rfl
  have hm : Measurable fun B ↦ (D.rowsGauge hG W a₀v V₀ U₀ B x : GLN) := by
    rw [e]
    exact (continuousOn_rowsGauge x).measurable_piecewise continuousOn_const
      measurableSet_chartedRows
  exact hm.subtype_mk (h := fun B ↦ (D.rowsGauge hG W a₀v V₀ U₀ B x).2)

/-! ### The gauge transformation as a function of the data -/

open Classical in
variable (D hG W a₀v V₀ U₀) in
/-- **The gauge transformation of the background field at the data `V`** (Core, `eq:gauged-move`,
`eq:moved-minimiser`): the `g` with `𝒢(𝓗(𝔟); U₀) = (e^{ia₀𝓗(𝔟)}U₀)^g`, `𝔟 = 𝖻(V, V₀)`, on the
support `W`.  It is defined where the logarithms `(1/i) log(V V₀⁻¹)` are and lie in the polydisc of
a charted base; elsewhere it is `1`, a junk value. -/
def backgroundGauge (V : Data G S) : GaugeTransform G.carrier S.size :=
  if ∀ c, ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ < 1 then
    D.rowsGauge hG W a₀v V₀ U₀ (D.dataRows V V₀) else 1

/-- **At a charted base the gauge transformation is that of the gauged move**, whatever the numbers
`ρ` and `B₆` of the base are. -/
theorem IsChartedBackgroundBase.coe_backgroundGauge_apply
    (h : D.IsChartedBackgroundBase hG W a₀v V₀ U₀ ρ B₆)
    (hB : D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) ρ)
    (hV : ∀ c, ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ < 1) (x : Site S.size) :
    (D.backgroundGauge hG W a₀v V₀ U₀ V x : GLN) =
      D.moveGauge (D.complexAxialForm hG W V₀ U₀ ρ B₆ (V.toLayer D)) U₀.toConfig x := by
  rw [backgroundGauge, ite_eq_left hV, h.coe_rowsGauge_apply hB]
  rfl

/-- **At small data the gauge transformation is that of the gauged move** (Core,
`eq:moved-minimiser`, `lem:admissible-explicit`): there is `c > 0`, depending on `G` and `L` only,
such that this holds at every base `(V₀, U₀)` with `U₀ ∈ 𝔘_W(α)`, `α ≤ c`, and all data `V` whose
rows against `V₀` lie in the polydisc of the base and are, times `B₆`, at most `c`.
The polydisc hypothesis only identifies the form `complexAxialForm … ρ B₆` for this base. -/
theorem exists_coe_backgroundGauge_apply_eq [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e → ∀ (W : Finset (Site S.size)),
      D.HasCollar W → ∀ (a₀v ρ B₆ : ℝ) (V₀ : Data G S) (U₀ : GField G S.size),
      D.IsSupportBackgroundBase hG W a₀v V₀ U₀ ρ B₆ → ∀ α : ℝ, 0 ≤ α → α ≤ c →
      SupportField.restrict W U₀ ∈ regularFields D W hG α → 0 ≤ B₆ → ∀ V : Data G S,
      D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) ρ →
      (∀ c, ‖((V.toLayer D c * (V₀.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ < 1) →
      B₆ * ‖D.dataRows V V₀‖ ≤ c → ∀ x,
      (D.backgroundGauge hG W a₀v V₀ U₀ V x : GLN) =
        D.moveGauge (D.complexAxialForm hG W V₀ U₀ ρ B₆ (V.toLayer D)) U₀.toConfig x := by
  obtain ⟨c, hc, H⟩ := exists_isChartedBackgroundBase hG L
  refine ⟨c, hc, ?_⟩
  intro S hS e he R _ D hRM W hW a₀v ρ B₆ V₀ U₀ h α hα hαc hU hB₆ V hB hV hVc x
  have h' := H hS D hRM W hW a₀v ρ B₆ V₀ U₀ h α hα hαc hU hB₆ _ hB.2 hVc
  have hB' : D.dataRows V V₀ ∈ rowPolydisc G (LBond D.toSeqDom) ‖D.dataRows V V₀‖ :=
    ⟨hB.1, le_rfl⟩
  rw [h'.coe_backgroundGauge_apply hB' hV, complexAxialForm, complexAxialForm, layerRows_toLayer,
    h'.supportBackgroundField_eq h hB' hB]

/-- The gauge transformation is `1` off `Ω₁` (Core, `eq:gauged-move`). -/
theorem backgroundGauge_eq_one_of_notMem_Ω_one {x : Site S.size} (hx : x ∉ D.Ω 1) :
    D.backgroundGauge hG W a₀v V₀ U₀ V x = 1 := by
  rw [backgroundGauge]
  split_ifs
  · by_cases hB : D.dataRows V V₀ ∈ D.chartedRows hG W a₀v V₀ U₀
    · obtain ⟨ρ, B₆, h, hB⟩ := hB
      exact Subtype.ext ((h.coe_rowsGauge_apply hB x).trans (moveGauge_eq_one_of_notMem_Ω_one hx))
    · rw [rowsGauge_of_notMem hB]
      rfl
  · rfl

omit [NeZero N] in
/-- The value of the data at a bond of a layer is a Borel function of the data. -/
@[fun_prop]
theorem measurable_toLayer (c : LBond D.toSeqDom) :
    Measurable fun V : Data G S ↦ V.toLayer D c :=
  measurable_subtype_coe.comp ((measurable_pi_apply (D.lbondSite c)).comp
    ((measurable_pi_apply c.1.2.2).comp (measurable_pi_apply c.scale)))

omit [NeZero N] in
/-- The rows of the data against `V₀` are a Borel function of the data. -/
@[fun_prop]
theorem measurable_dataRows : Measurable fun V : Data G S ↦ D.dataRows V V₀ := by
  refine measurable_pi_iff.2 fun c ↦ ?_
  have h : Measurable fun V : Data G S ↦ Average.logU (V.toLayer D c * (V₀.toLayer D c)⁻¹) :=
    Average.measurable_logU.comp ((measurable_toLayer c).mul_const _)
  exact h.const_smul (-Complex.I)

/-- **The gauge transformation of the background field is a Borel function of the data** (implicit
in the Core, where it enters the tests of `def:box-fluctuation` and is integrated). -/
@[fun_prop]
theorem measurable_backgroundGauge : Measurable (D.backgroundGauge hG W a₀v V₀ U₀) := by
  classical
  refine Measurable.ite ?_ (measurable_rowsGauge.comp measurable_dataRows) measurable_const
  rw [ofPred_forall]
  exact .iInter fun c ↦ measurableSet_lt (((Units.continuous_val.measurable.comp
    ((measurable_toLayer c).mul_const _)).sub_const _).norm) measurable_const

end CoreLean.WilsonLoop.DomainSeq
