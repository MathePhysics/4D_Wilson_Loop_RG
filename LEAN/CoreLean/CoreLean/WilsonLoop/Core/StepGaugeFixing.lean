module

public import CoreLean.WilsonLoop.Core.AxialTransport
public import CoreLean.WilsonLoop.Core.StepWeights
public import CoreLean.WilsonLoop.Core.VariationalCovariance
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Group.Averaging
public import CoreLean.WilsonLoop.Lattice.Glue

/-!
# The gauge fixing of a step

The proof of the identity of a step (Balaban Core, `thm:step-identity`) fixes the gauge in the
blocks `B¹(y)`, `y ∈ 𝖯¹`, before it changes the variables.  Let `𝒰` be the group of the gauge
transformations `u` of `T^{(n)}` which are `id` outside `𝖯'¹ = ⋃_{y ∈ 𝖯¹} B¹(y) \ {y}`.  For an
integrand `F` which is invariant under `𝒰`,
`∫ F dV_n = z_n^{-(L⁴-1)#𝖯¹} ∫∫ F(V_n) χ_Ax(𝖯¹, V^u_n) e^{-g_n^{-2}𝐆(𝖯¹, V^u_n)} du dV_n
= z_n^{-(L⁴-1)#𝖯¹} ∫ F χ_Ax(𝖯¹, V_n) e^{-g_n^{-2}𝐆(𝖯¹, V_n)} dV_n`,
by `lem:gauge-fixing`, the invariance of `F`, the invariance of the product of the Haar measures
under `V_n ↦ V^u_n` and Fubini's theorem.  One of the factors of `F` is `f(M(V_n))`, a function of
the average of the field, which is invariant because `u` is `id` at the points of `T^{(n+1)}`
(`lem:average`(iii)).

## Main statements

* `CoreLean.WilsonLoop.stepAverage_gauge_of_eq_one`: `M(V^u) = M(V)` if `u = id` at the points
  of `T^{(n+1)}`, from the covariance `CoreLean.WilsonLoop.stepAverage_gauge_scaleSite`
  (`lem:average`(iii)); `stepAverage_gauge_extendOne`: so for every `u ∈ 𝒰`;
  `isGaugeInvariantOn_comp_stepAverage`: a function of `M(V_n)` is invariant under `𝒰`.
* `CoreLean.WilsonLoop.TransportRule.integral_eq_integral_gaugeFixingWeight_smul`: the gauge
  fixing in the integral of an invariant function, with the normalised weight
  `z(g, ε)^{-(L⁴-1)#𝖯} χ_Ax(𝖯, V_n) e^{-g^{-2}𝐆(𝖯, V_n)}` (`TransportRule.gaugeFixingWeight`);
  `integral_eq_integral_gaugeFixingWeight_smul_of_pos` for `ε > 0`.

## Implementation notes

* The integral `∫ · dV_n` runs over the values `v : B → G` of the field on a set `B` of bonds with
  the product of the Haar measures, the field off `B` being a fixed field `V`
  (`CoreLean.WilsonLoop.GField.glue`): this is the measure `dV_n` of `def:density`(iv), with the
  fields on the bonds with an end in a relic region among the fixed ones.  The Core's remark that
  `𝒰` and the change of variables "do not touch the bonds with an end in a relic region" is the
  hypothesis that `B` contains the bonds at `𝖯'` (`CoreLean.WilsonLoop.GField.ContainsBondsAt`):
  then `𝒰` acts on the values on `B` (`CoreLean.WilsonLoop.GField.glue_smul`).
* The invariance of the integrand is a hypothesis, asked of the extensions of `V` into `B` only, and
  there almost everywhere, which is all that Fubini's theorem uses.
  The Core proves it factor by factor (`f(M(V_n))` here, `Φ` by its hypothesis, `χ_n(Ω_n)` by the
  covariance of the minimisation problem).
* The integrand takes values in a real normed space `E`; [WL] applies the step to the complex
  dressed Wilson loop.
* The average over `𝒰` is that of `MeasureTheory.integral_eq_integral_smul_of_integral_comp_eq_one`,
  with the family `u ↦ (v ↦ extendOne u • v)` of maps of `B → G`, the gauge action on the values
  on `B` (`CoreLean.WilsonLoop.GaugeTransform.instMulActionBonds`), each of which preserves the
  product of the Haar measures (`CoreLean.WilsonLoop.measurePreserving_smul_bonds`).

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `thm:step-identity` (proof, the
  paragraph on the gauge fixing), `lem:gauge-fixing`, `lem:average`(iii), `def:density`(iv).
-/

@[expose] public section

open MeasureTheory Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### The average is invariant under the gauge transformations in the blocks -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (S : Scales)
  {n : ℕ} (hn : n + 1 ≤ S.k)

/-- **`M(V^u) = M(V)` if `u = id` at the points of `T^{(n+1)}`**, the centres of the blocks of
order one (Core, `thm:step-identity`, proof, from `lem:average`(iii)). -/
theorem stepAverage_gauge_of_eq_one (V : GField G (S.cellNum n))
    {u : Site (S.cellNum n) → G.carrier} (hu : ∀ y, u (S.centreChild n hn y) = 1) :
    stepAverage S hr n hn (V.gauge u) = stepAverage S hr n hn V := by
  rw [stepAverage_gauge_scaleSite]
  convert GField.gauge_one _ with y
  exact (congrArg u (Scales.centreChild_eq_cast_scaleSite hn y)).symm.trans (hu y)

/-- The average `M` is invariant under the gauge transformations which are `id` outside `𝖯'`
(`Scales.extendOne`): they are `id` at the centres of the blocks. -/
theorem stepAverage_gauge_extendOne (V : GField G (S.cellNum n))
    {P : Finset (S.cells (n + 1) hn).Idx} (u : S.offCentrePoints n hn P → G.carrier) :
    stepAverage S hr n hn (V.gauge (S.extendOne n hn P u)) = stepAverage S hr n hn V :=
  stepAverage_gauge_of_eq_one hr S hn V (Scales.extendOne_centreChild u)

/-- **A function of the average `M(V_n)` is invariant under the gauge transformations which are
`id` outside `𝖯'`** (Core, `thm:step-identity`, proof, for `f(M(V_n))`; `lem:average`(iii)), on
every set of fields: they are `id` at the centres of the blocks. -/
theorem isGaugeInvariantOn_comp_stepAverage {α : Type*} (f : GField G (S.cellNum (n + 1)) → α)
    (P : Finset (S.cells (n + 1) hn).Idx) (s : Set (GField G (S.cellNum n))) :
    GField.IsGaugeInvariantOn (S.offCentrePoints n hn P : Set (Site (S.cellNum n))) s
      fun V ↦ f (stepAverage S hr n hn V) := by
  refine fun u hu V _ ↦ congrArg f (stepAverage_gauge_of_eq_one hr S hn V fun y ↦
    GaugeTransform.mem_trivialOff.1 hu _ fun hy ↦ ?_)
  rw [mem_coe, ← Scales.parent_centreChild hn y, ← Scales.blockCentre_eq_centreChild] at hy
  exact Scales.blockCentre_notMem_offCentrePoints _ _ hy

/-! ### The insertion of the gauge fixing into the integral of an invariant function -/

namespace TransportRule

variable {S} (𝔱 : TransportRule G S) {hn} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The gauge fixing in the integral of an invariant function** (Core, `thm:step-identity`,
proof, the paragraph on the gauge fixing): let `B` be a set of bonds of `T^{(n)}` such that no
bond off `B` has an end in `𝖯'`, and let `Φ` be invariant under the gauge transformations which are
`id` outside `𝖯'`, on the extensions of `V` into `B`: at almost every extension, under almost every
transformation.  Then, with the product `dv` of the Haar
measures over `B`,
`∫ Φ(glue B v V) dv = ∫ z(g, ε)^{-(L⁴-1)#𝖯} χ_Ax(𝖯, ·) e^{-g^{-2}𝐆(𝖯, ·)} Φ (glue B v V) dv`,
where the normalisation `z(g, ε)^{(L⁴-1)#𝖯}` does not vanish. -/
theorem integral_eq_integral_gaugeFixingWeight_smul {g ε : ℝ}
    {P : Finset (S.cells (n + 1) hn).Idx}
    (hz : gaugeNormalisation G g ε ^ ((S.L ^ 4 - 1) * #P) ≠ 0)
    {B : Finset (Fin 4 × Site (S.cellNum n))}
    (hB : GField.ContainsBondsAt B (S.offCentrePoints n hn P : Set (Site (S.cellNum n))))
    (V : GField G (S.cellNum n)) {Φ : GField G (S.cellNum n) → E}
    (hΦ : ∀ᵐ v ∂(Measure.pi fun _ : B ↦ haar G),
      ∀ᵐ u ∂(Measure.pi fun _ : S.offCentrePoints n hn P ↦ haar G),
        Φ ((GField.glue B v V).gauge (S.extendOne n hn P u)) = Φ (GField.glue B v V))
    (hint : Integrable (fun v ↦ Φ (GField.glue B v V)) (Measure.pi fun _ ↦ haar G)) :
    ∫ v, Φ (GField.glue B v V) ∂(Measure.pi fun _ ↦ haar G) =
      ∫ v, 𝔱.gaugeFixingWeight n hn g ε P (GField.glue B v V) • Φ (GField.glue B v V)
        ∂(Measure.pi fun _ ↦ haar G) := by
  have hT : ∀ (u : S.offCentrePoints n hn P → G.carrier) (v : B → G.carrier),
      GField.glue B (GaugeTransform.ofFun (S.extendOne n hn P u) • v) V =
        (GField.glue B v V).gauge (S.extendOne n hn P u) :=
    fun u v ↦ GField.glue_smul (Scales.ofFun_extendOne_mem_trivialOff P u) hB v V
  have hm : Measurable fun v : B → G.carrier ↦ 𝔱.gaugeFixingWeight n hn g ε P (GField.glue B v V) :=
    (𝔱.measurable_gaugeFixingWeight g ε P).comp (GField.continuous_glue_left B V).measurable
  refine integral_eq_integral_smul_of_integral_comp_eq_one (ν := Measure.pi fun _ ↦ haar G)
    (T := fun u v ↦ GaugeTransform.ofFun (S.extendOne n hn P u) • v)
    (((GaugeTransform.measurable_ofFun.comp (Scales.measurable_extendOne P)).comp
      measurable_fst).smul measurable_snd)
    (.of_forall fun u ↦ (measurePreserving_smul_bonds B _).map_eq)
    (.of_forall fun v ↦ ?_) (hΦ.mono fun v hv ↦ hv.mono fun u hu ↦ ?_)
    (hint.smul_of_mem_Icc hm.aestronglyMeasurable
      (.of_forall fun v ↦ ⟨𝔱.gaugeFixingWeight_nonneg .., 𝔱.gaugeFixingWeight_le ..⟩))
  · simp_rw [hT]
    exact 𝔱.integral_gaugeFixingWeight_gauge_extendOne hz _
  · rwa [hT]

/-- **The gauge fixing in the integral of an invariant function**, for `ε > 0`
(`gaugeNormalisation_pos`), the case of the Core, where `0 < ε_n`. -/
theorem integral_eq_integral_gaugeFixingWeight_smul_of_pos (g : ℝ) {ε : ℝ} (hε : 0 < ε)
    (P : Finset (S.cells (n + 1) hn).Idx) {B : Finset (Fin 4 × Site (S.cellNum n))}
    (hB : GField.ContainsBondsAt B (S.offCentrePoints n hn P : Set (Site (S.cellNum n))))
    (V : GField G (S.cellNum n)) {Φ : GField G (S.cellNum n) → E}
    (hΦ : ∀ᵐ v ∂(Measure.pi fun _ : B ↦ haar G),
      ∀ᵐ u ∂(Measure.pi fun _ : S.offCentrePoints n hn P ↦ haar G),
        Φ ((GField.glue B v V).gauge (S.extendOne n hn P u)) = Φ (GField.glue B v V))
    (hint : Integrable (fun v ↦ Φ (GField.glue B v V)) (Measure.pi fun _ ↦ haar G)) :
    ∫ v, Φ (GField.glue B v V) ∂(Measure.pi fun _ ↦ haar G) =
      ∫ v, 𝔱.gaugeFixingWeight n hn g ε P (GField.glue B v V) • Φ (GField.glue B v V)
        ∂(Measure.pi fun _ ↦ haar G) :=
  𝔱.integral_eq_integral_gaugeFixingWeight_smul
    (pow_ne_zero _ (gaugeNormalisation_pos G g hε).ne') hB V hΦ hint

end TransportRule

end WilsonLoop

end CoreLean
