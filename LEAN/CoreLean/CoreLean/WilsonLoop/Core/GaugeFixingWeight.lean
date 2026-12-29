module

public import CoreLean.WilsonLoop.Core.StepGaugeFixing
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.Gaussian.NormSq
public import CoreLean.WilsonLoop.GaugeGroup.HaarChartVolume

/-!
# The weight of the gauge fixing near a failed deviation test

A failed test of the deviation of a step gives its small factor through the action of the
background together with the weight `exp(-𝐆(𝖯_N, V_n)/g_n²)` of the gauge fixing near the cube
(Core, `lem:deviation-test-action`).  Where this weight has been used, what is left of it is its
normalisation `z_n^{-(L⁴-1)}` at every point of a block and the volume of the neighbourhood of `id`
which its indicator admits; elsewhere it costs nothing against a function which does not see the
gauge transformations of the blocks.  This is `lem:gauge-fixing-weight` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, §14.6), which the bound of the factor of a component
after a step uses (`lem:step-component-factor`).

## Main definitions

* `CoreLean.WilsonLoop.gaugeBallVolume`: the Haar measure `v(ε)` of the neighbourhood
  `gaugeBall G ε = {v ∈ G | ‖v - id‖ < ε}` of `id` (`GaugeGroup/HaarChartVolume.lean`).
* `CoreLean.WilsonLoop.IsHaarDensityRadius`: a number `r_σ ∈ (0, log 2)` with
  `σ₀/2 ≤ σ(X) ≤ 2σ₀` for `‖X‖ ≤ r_σ` (`lem:gauge-fixing-weight`, after `lem:haar-density`).

## Main statements

* `CoreLean.WilsonLoop.TransportRule.integral_axialCutoff_gauge_extendOne`: the average of the
  cutoff `χ_Ax(𝖯, V^u)` over the gauge transformations of the points of `𝖯'` is
  `v(ε)^{(L⁴-1)#𝖯}`.
* `CoreLean.WilsonLoop.TransportRule.lintegral_mul_gaugeFixingWeight_mul_axialCutoff`:
  `lem:gauge-fixing-weight`(ii), `eq:gauge-fixing-weight`.
* `CoreLean.WilsonLoop.exists_isHaarDensityRadius`: the radius `r_σ` exists.
* `CoreLean.WilsonLoop.gaugeNormalisation_ge`, `CoreLean.WilsonLoop.gaugeNormalisation_le`:
  the two bounds of `z(g, ε)` of `lem:gauge-fixing-weight`(i), and
  `CoreLean.WilsonLoop.gaugeBallVolume_le`: the bound `v(ε) ≤ 2σ₀ω_d(πε/2)^d` of its proof;
  `CoreLean.WilsonLoop.gaugeNormalisation_ge_of_le`: the lower bound for `0 < g ≤ ε`,
  `g ≤ r_σ`.
* `CoreLean.WilsonLoop.gaugeBallVolume_div_gaugeNormalisation_le`: `v(ε)/z(g, ε) ≤ C_v (ε/g)^d`,
  `lem:gauge-fixing-weight`(i), from the two bounds.
* `CoreLean.WilsonLoop.TransportRule.lintegral_gaugeFixingWeight_mul_axialCutoff_le`: the step
  "the field of the layer `n` and the gauge fixing" of the proof of `lem:step-component-factor`,
  from both parts of `lem:gauge-fixing-weight`.

## Implementation notes

* As in `TransportRule.integral_eq_integral_gaugeFixingWeight_smul`, the Haar measure of the bonds
  is the product `dv` of the Haar measures of the values `v : B → G` on a finite set `B` of bonds,
  the field off `B` being a fixed field `V` (`GField.glue`), and `B` contains the bonds at the
  points of `𝖯'` (`GField.ContainsBondsAt`); the Core's `H` is a Borel function of the fields on a
  finite set of bonds which contains those of the blocks, and the identity is one of integrals of
  functions with values in `[0, ∞]` (Tonelli), with no integrability hypothesis.
* The product `∏_{y ∈ 𝖯 \ 𝖯₀} θ_y(V)` is the normalised weight `TransportRule.gaugeFixingWeight` of
  the set `𝖯 \ 𝖯₀`: both are `z^{-(L⁴-1)#(𝖯 \ 𝖯₀)} χ_Ax(𝖯 \ 𝖯₀, V) exp(-𝐆(𝖯 \ 𝖯₀, V)/g²)`
  (`TransportRule.gaugeFixingWeight_union` is the multiplicativity).
* `ε > 0` is asked in (ii): `z(g, ε)` is the normalisation of the gauge fixing of
  `def:gauge-fixing`, which takes `ε > 0`; for `ε ≤ 0` both `z(g, ε)` and the cutoff vanish.
* The bounds of (i) are stated for `N ≥ 1` (`[NeZero N]`), the Core's groups `G ⊂ U(N)`: for
  `N = 0` the normalised trace of `1` is `0` and `z(g, ε) = e^{-1/g²}`.
* The facts on `Scales.extendOne`, the cutoff `axialCutoff` and the gauge-fixing function under the
  gauge transformations of the blocks (the second section) belong next to their definitions in
  `Core/StepWeights.lean`; they are here because that module is imported by much of the tree.
  `gaugeBall` should likewise be used in the definitions of `axialCutoff` and `gaugeNormalisation`;
  `axialCutoff` reads it by definition, and `gaugeNormalisation_eq_integral` rewrites
  `gaugeNormalisation` with it.
* The bounds of (i) compare the Haar measure with the Lebesgue measure of `𝔤` in the exponential
  chart, through the API of `GaugeGroup/HaarChartVolume.lean` (`gaugeBall_subset_image_expChart`,
  `haar_image_expChart_le`, `le_haar_image_expChart`, `one_sub_re_ntr_expChart_le` and the volumes
  of the operator-norm balls of `𝔤`), and the Gaussian integral of `(𝔤, |·|)`
  (`GaussianFourier.lintegral_ofReal_rexp_neg_mul_sq_norm`).
* `tr` is the normalised trace, `|X|` the norm of `LieSpace hG` (`|X|² = tr X²`), `‖·‖` the operator
  norm, and `dX` the Lebesgue measure `volume` of `LieSpace hG`, the measure of `lem:haar-density`.

## References

* Core, `lem:gauge-fixing-weight`, `eq:gauge-fixing-weight`, `def:gauge-fixing`,
  `eq:gauge-normalisation`, `lem:gauge-fixing`, `lem:haar-density`, `lem:logarithm`(ii).
-/

@[expose] public section

open MeasureTheory Finset

open scoped ENNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The volume of the neighbourhood `{‖v - id‖ < ε}` of `id` -/

section Volume

variable (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **The Haar measure `v(ε)` of `{v ∈ G | ‖v - id‖ < ε}`** (Core, `lem:gauge-fixing-weight`(i)),
for the normalised Haar measure and the operator norm. -/
def gaugeBallVolume (ε : ℝ) : ℝ := (haar G).real (gaugeBall G ε)

theorem gaugeBallVolume_nonneg (ε : ℝ) : 0 ≤ gaugeBallVolume G ε :=
  measureReal_nonneg

/-- `v(ε)` is the integral of the indicator of the neighbourhood. -/
theorem integral_indicator_gaugeBall (ε : ℝ) :
    ∫ v, (gaugeBall G ε).indicator 1 v ∂haar G = gaugeBallVolume G ε :=
  integral_indicator_one (measurableSet_gaugeBall G ε)

/-- `z(g, ε)` is the integral of `exp(-(1 - re tr v)/g²)` over the neighbourhood `{‖v - id‖ < ε}`
(`gaugeNormalisation`, `eq:gauge-normalisation`). -/
theorem gaugeNormalisation_eq_integral (g ε : ℝ) :
    gaugeNormalisation G g ε = ∫ v, (gaugeBall G ε).indicator
      (fun v ↦ Real.exp (-(1 / g ^ 2) * (1 - (ntr ((v : GLN) : Mat)).re))) v ∂haar G :=
  rfl

/-- **The integrand of `z(g, ε)` is integrable**, for all `g` and `ε`: it is continuous on the
neighbourhood `{‖v - id‖ < ε}`, zero outside, and the group is compact. -/
theorem integrable_gaugeNormalisation_integrand (g ε : ℝ) :
    Integrable ((gaugeBall G ε).indicator
      fun v ↦ Real.exp (-(1 / g ^ 2) * (1 - (ntr ((v : GLN) : Mat)).re))) (haar G) := by
  have hc : Continuous fun v : G.carrier ↦
      Real.exp (-(1 / g ^ 2) * (1 - (ntr ((v : GLN) : Mat)).re)) := by
    unfold ntr
    fun_prop
  exact (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator
    (measurableSet_gaugeBall G ε)

end Volume

/-! ### The cutoff and the weight under the gauge transformations of the blocks -/

namespace Scales

variable {S : Scales} {n : ℕ} {hn : n + 1 ≤ S.k} {α : Type*} [One α]

/-- **The extension from a smaller set of blocks**: for `𝖰 ⊆ 𝖯` the gauge transformation of the
points of `𝖰'` given by its values `u` on `𝖰'` is that of the points of `𝖯'` given by its values on
`𝖯'`. -/
theorem extendOne_extendOne_of_subset {P Q : Finset (S.cells (n + 1) hn).Idx} (hQP : Q ⊆ P)
    (u : S.offCentrePoints n hn Q → α) :
    S.extendOne n hn P (fun x ↦ S.extendOne n hn Q u x) = S.extendOne n hn Q u := by
  funext x
  by_cases hx : x ∈ S.offCentrePoints n hn P
  · exact extendOne_apply_coe (P := P) _ ⟨x, hx⟩
  · rw [extendOne_apply_of_notMem _ hx,
      extendOne_apply_of_notMem _ fun hx' ↦ hx (offCentrePoints_mono hQP hx')]

/-- The gauge transform `V^u` of a field by the gauge transformation of the points of `𝖯'` given by
its values `u` on `𝖯'` is a Borel function of `u`. -/
theorem measurable_gauge_extendOne {G : GaugeGroup N} (P : Finset (S.cells (n + 1) hn).Idx)
    (V : GField G (S.cellNum n)) :
    Measurable fun u : S.offCentrePoints n hn P → G.carrier ↦ V.gauge (S.extendOne n hn P u) :=
  GField.measurable_gauge.comp (f := fun u ↦ (S.extendOne n hn P u, V))
    ((measurable_extendOne (α := G.carrier) P).prodMk measurable_const)

end Scales

namespace TransportRule

variable {G : GaugeGroup N} {S : Scales} (𝔱 : TransportRule G S) {n : ℕ} {hn : n + 1 ≤ S.k}

/-- The cutoff of the axial gauge is the product of the indicators of the neighbourhood
`{‖v - id‖ < ε}` (`gaugeBall`) at the transports to the points of `𝖯'`. -/
theorem axialCutoff_eq_prod_indicator_gaugeBall (ε : ℝ) (P : Finset (S.cells (n + 1) hn).Idx)
    (V : GField G (S.cellNum n)) :
    𝔱.axialCutoff n hn ε P V =
      ∏ z ∈ S.offCentrePoints n hn P, (gaugeBall G ε).indicator 1 (𝔱.transport n hn V z) :=
  rfl

/-- A gauge transformation which is `id` at the points of `𝖯'` and at the centres of the blocks
leaves the transports to the points of `𝖯'` unchanged. -/
theorem transport_gauge_of_eq_one {P : Finset (S.cells (n + 1) hn).Idx}
    {u : Site (S.cellNum n) → G.carrier} (hc : ∀ z, u (S.blockCentre n hn z) = 1)
    (hu : ∀ z ∈ S.offCentrePoints n hn P, u z = 1) (V : GField G (S.cellNum n))
    {z : Site (S.cellNum n)} (hz : z ∈ S.offCentrePoints n hn P) :
    𝔱.transport n hn (V.gauge u) z = 𝔱.transport n hn V z := by
  rw [𝔱.transport_gauge, hc, hu z hz, one_mul, inv_one, mul_one]

/-- The cutoff of the axial gauge of `𝖯` does not see a gauge transformation which is `id` at the
points of `𝖯'` and at the centres of the blocks. -/
theorem axialCutoff_gauge_of_eq_one (ε : ℝ) {P : Finset (S.cells (n + 1) hn).Idx}
    {u : Site (S.cellNum n) → G.carrier} (hc : ∀ z, u (S.blockCentre n hn z) = 1)
    (hu : ∀ z ∈ S.offCentrePoints n hn P, u z = 1) (V : GField G (S.cellNum n)) :
    𝔱.axialCutoff n hn ε P (V.gauge u) = 𝔱.axialCutoff n hn ε P V :=
  prod_congr rfl fun z hz ↦ by rw [𝔱.transport_gauge_of_eq_one hc hu V hz]

/-- The gauge-fixing function of `𝖯` does not see a gauge transformation which is `id` at the
points of `𝖯'` and at the centres of the blocks. -/
theorem gaugeFixingFunction_gauge_of_eq_one {P : Finset (S.cells (n + 1) hn).Idx}
    {u : Site (S.cellNum n) → G.carrier} (hc : ∀ z, u (S.blockCentre n hn z) = 1)
    (hu : ∀ z ∈ S.offCentrePoints n hn P, u z = 1) (V : GField G (S.cellNum n)) :
    𝔱.gaugeFixingFunction n hn P (V.gauge u) = 𝔱.gaugeFixingFunction n hn P V :=
  sum_congr rfl fun z hz ↦ by rw [𝔱.transport_gauge_of_eq_one hc hu V hz]

variable [CompactSpace G.carrier]

/-- **The weight of the gauge fixing of `𝖯` does not see a gauge transformation which is `id` at the
points of `𝖯'` and at the centres of the blocks.** -/
theorem gaugeFixingWeight_gauge_of_eq_one (g ε : ℝ) {P : Finset (S.cells (n + 1) hn).Idx}
    {u : Site (S.cellNum n) → G.carrier} (hc : ∀ z, u (S.blockCentre n hn z) = 1)
    (hu : ∀ z ∈ S.offCentrePoints n hn P, u z = 1) (V : GField G (S.cellNum n)) :
    𝔱.gaugeFixingWeight n hn g ε P (V.gauge u) = 𝔱.gaugeFixingWeight n hn g ε P V := by
  rw [gaugeFixingWeight, gaugeFixingWeight, 𝔱.axialCutoff_gauge_of_eq_one ε hc hu,
    𝔱.gaugeFixingFunction_gauge_of_eq_one hc hu]

/-- **The average of the cutoff of the axial gauge** over the gauge transformations which are `id`
outside `𝖯'` (`Scales.extendOne`), with the normalised Haar measure of their values on `𝖯'`:
`∫ χ_Ax(𝖯, V^u) du = v(ε)^{(L⁴-1)#𝖯}` (Core, the proof of `lem:gauge-fixing-weight`(ii)). -/
theorem integral_axialCutoff_gauge_extendOne (ε : ℝ) (P : Finset (S.cells (n + 1) hn).Idx)
    (V : GField G (S.cellNum n)) :
    ∫ u : S.offCentrePoints n hn P → G.carrier,
        𝔱.axialCutoff n hn ε P (V.gauge (S.extendOne n hn P u)) ∂(Measure.pi fun _ ↦ haar G) =
      gaugeBallVolume G ε ^ ((S.L ^ 4 - 1) * #P) := by
  rw [← Scales.card_offCentrePoints P, ← Fintype.card_coe, ← integral_indicator_gaugeBall,
    ← GaugeFixing.integral_prod_mul_inv (haar G) _ fun x : S.offCentrePoints n hn P ↦
      𝔱.transport n hn V x]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  dsimp only
  rw [axialCutoff_eq_prod_indicator_gaugeBall, ← prod_coe_sort]
  exact prod_congr rfl fun x _ ↦ by rw [transport_gauge_extendOne]

/-- The integral of the cutoff of the axial gauge, as a lower integral. -/
theorem lintegral_ofReal_axialCutoff_gauge_extendOne (ε : ℝ) (P : Finset (S.cells (n + 1) hn).Idx)
    (V : GField G (S.cellNum n)) :
    ∫⁻ u : S.offCentrePoints n hn P → G.carrier,
        ENNReal.ofReal (𝔱.axialCutoff n hn ε P (V.gauge (S.extendOne n hn P u)))
        ∂(Measure.pi fun _ ↦ haar G) =
      ENNReal.ofReal (gaugeBallVolume G ε ^ ((S.L ^ 4 - 1) * #P)) := by
  have hm : Measurable fun u : S.offCentrePoints n hn P → G.carrier ↦
      𝔱.axialCutoff n hn ε P (V.gauge (S.extendOne n hn P u)) :=
    (𝔱.measurable_axialCutoff n hn ε P).comp (Scales.measurable_gauge_extendOne P V)
  rw [← 𝔱.integral_axialCutoff_gauge_extendOne ε P V, ofReal_integral_eq_lintegral_ofReal]
  · refine Integrable.of_bound hm.aestronglyMeasurable 1 (.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (𝔱.axialCutoff_nonneg ..)]
    exact 𝔱.axialCutoff_le_one ..
  · exact .of_forall fun u ↦ 𝔱.axialCutoff_nonneg ..

/-- The average of the weight of the gauge fixing is one, as a lower integral, for `ε > 0`. -/
theorem lintegral_ofReal_gaugeFixingWeight_gauge_extendOne (g : ℝ) {ε : ℝ} (hε : 0 < ε)
    (P : Finset (S.cells (n + 1) hn).Idx) (V : GField G (S.cellNum n)) :
    ∫⁻ u : S.offCentrePoints n hn P → G.carrier,
        ENNReal.ofReal (𝔱.gaugeFixingWeight n hn g ε P (V.gauge (S.extendOne n hn P u)))
        ∂(Measure.pi fun _ ↦ haar G) = 1 := by
  have hm : Measurable fun u : S.offCentrePoints n hn P → G.carrier ↦
      𝔱.gaugeFixingWeight n hn g ε P (V.gauge (S.extendOne n hn P u)) :=
    (𝔱.measurable_gaugeFixingWeight g ε P).comp (Scales.measurable_gauge_extendOne P V)
  rw [← ENNReal.ofReal_one, ← 𝔱.integral_gaugeFixingWeight_gauge_extendOne_of_pos g hε P V,
    ofReal_integral_eq_lintegral_ofReal]
  · refine Integrable.of_bound hm.aestronglyMeasurable
      (gaugeNormalisation G g ε ^ ((S.L ^ 4 - 1) * #P))⁻¹
      (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (𝔱.gaugeFixingWeight_nonneg ..)]
    exact 𝔱.gaugeFixingWeight_le ..
  · exact Filter.Eventually.of_forall fun u ↦ 𝔱.gaugeFixingWeight_nonneg ..

/-- **The weight of the gauge fixing against a function which does not see the gauge
transformations of the blocks** (Core, `lem:gauge-fixing-weight`(ii), `eq:gauge-fixing-weight`):
let `𝖯₀ ⊆ 𝖯` be sets of points of `T^{(n+1)}`, `ε > 0`, `z = z(g, ε)`, let `B` be a set of bonds of
`T^{(n)}` which contains the bonds at the points of `𝖯'`, and let `H ≥ 0` be a Borel function of the
fields which is invariant, on the extensions of `V` into `B`, under the gauge transformations which
are `id` outside `𝖯'`.  Then, with the product `dv` of the Haar measures over `B`,
`∫ H ∏_{y ∈ 𝖯 \ 𝖯₀} θ_y · z^{-(L⁴-1)#𝖯₀} χ_Ax(𝖯₀, ·) dv = (v(ε)/z)^{(L⁴-1)#𝖯₀} ∫ H dv`,
where `∏_{y ∈ 𝖯 \ 𝖯₀} θ_y` is the normalised weight of the gauge fixing of `𝖯 \ 𝖯₀`. -/
theorem lintegral_mul_gaugeFixingWeight_mul_axialCutoff (g : ℝ) {ε : ℝ} (hε : 0 < ε)
    {P P₀ : Finset (S.cells (n + 1) hn).Idx} (hP₀ : P₀ ⊆ P)
    {B : Finset (Fin 4 × Site (S.cellNum n))}
    (hB : GField.ContainsBondsAt B (S.offCentrePoints n hn P : Set (Site (S.cellNum n))))
    (V : GField G (S.cellNum n)) {H : GField G (S.cellNum n) → ℝ≥0∞} (hH : Measurable H)
    (hHinv : ∀ (u : S.offCentrePoints n hn P → G.carrier), ∀ W ∈ GField.extensions B V,
      H (W.gauge (S.extendOne n hn P u)) = H W) :
    ∫⁻ v, H (GField.glue B v V) *
        ENNReal.ofReal (𝔱.gaugeFixingWeight n hn g ε (P \ P₀) (GField.glue B v V) *
          ((gaugeNormalisation G g ε ^ ((S.L ^ 4 - 1) * #P₀))⁻¹ *
            𝔱.axialCutoff n hn ε P₀ (GField.glue B v V)))
        ∂(Measure.pi fun _ ↦ haar G) =
      ENNReal.ofReal ((gaugeBallVolume G ε / gaugeNormalisation G g ε) ^ ((S.L ^ 4 - 1) * #P₀)) *
        ∫⁻ v, H (GField.glue B v V) ∂(Measure.pi fun _ ↦ haar G) := by
  set z := gaugeNormalisation G g ε
  set k := (S.L ^ 4 - 1) * #P₀
  have hz : 0 < z := gaugeNormalisation_pos G g hε
  set W : (B → G.carrier) → GField G (S.cellNum n) := fun v ↦ GField.glue B v V
  have hW : Measurable W := (GField.continuous_glue_left B V).measurable
  -- the gauge transformations of the points of `Q'`, `Q ⊆ 𝖯`, act on the values on `B`
  have hT (Q : Finset (S.cells (n + 1) hn).Idx) (hQ : Q ⊆ P)
      (u : S.offCentrePoints n hn Q → G.carrier) (v : B → G.carrier) :
      W (GaugeTransform.ofFun (S.extendOne n hn Q u) • v) = (W v).gauge (S.extendOne n hn Q u) :=
    GField.glue_smul (Scales.ofFun_extendOne_mem_trivialOff Q u)
      (hB.mono subset_rfl (coe_subset.2 (Scales.offCentrePoints_mono hQ))) v V
  have hTm (Q : Finset (S.cells (n + 1) hn).Idx) :
      Measurable (Function.uncurry fun (u : S.offCentrePoints n hn Q → G.carrier)
        (v : B → G.carrier) ↦ GaugeTransform.ofFun (S.extendOne n hn Q u) • v) :=
    ((GaugeTransform.measurable_ofFun.comp (Scales.measurable_extendOne Q)).comp
      measurable_fst).smul measurable_snd
  have hTμ (Q : Finset (S.cells (n + 1) hn).Idx) :
      ∀ᵐ u ∂(Measure.pi fun _ : S.offCentrePoints n hn Q ↦ haar G),
        Measure.map (fun v : B → G.carrier ↦ GaugeTransform.ofFun (S.extendOne n hn Q u) • v)
          (Measure.pi fun _ ↦ haar G) = Measure.pi fun _ ↦ haar G :=
    .of_forall fun u ↦ (measurePreserving_smul_bonds B _).map_eq
  -- `H` is invariant under the gauge transformations of the points of `Q'`, `Q ⊆ 𝖯`
  have hHQ (Q : Finset (S.cells (n + 1) hn).Idx) (hQ : Q ⊆ P)
      (u : S.offCentrePoints n hn Q → G.carrier) (v : B → G.carrier) :
      H ((W v).gauge (S.extendOne n hn Q u)) = H (W v) := by
    rw [← Scales.extendOne_extendOne_of_subset hQ]
    exact hHinv _ _ (GField.glue_mem_extensions B v V)
  -- the weight of `𝖯 \ 𝖯₀` does not see the gauge transformations of the points of `𝖯₀'`
  have hwP (u : S.offCentrePoints n hn P₀ → G.carrier) (v : B → G.carrier) :
      𝔱.gaugeFixingWeight n hn g ε (P \ P₀) ((W v).gauge (S.extendOne n hn P₀ u)) =
        𝔱.gaugeFixingWeight n hn g ε (P \ P₀) (W v) :=
    𝔱.gaugeFixingWeight_gauge_of_eq_one g ε (Scales.extendOne_blockCentre u)
      (fun z hz ↦ Scales.extendOne_apply_of_notMem u fun hz' ↦
        disjoint_left.1 (Scales.disjoint_offCentrePoints disjoint_sdiff_self_left) hz hz') _
  have hmH : Measurable fun v ↦ H (W v) := hH.comp hW
  have hma : Measurable fun v ↦ 𝔱.gaugeFixingWeight n hn g ε (P \ P₀) (W v) :=
    (𝔱.measurable_gaugeFixingWeight g ε _).comp hW
  have hmb : Measurable fun v ↦ (z ^ k)⁻¹ * 𝔱.axialCutoff n hn ε P₀ (W v) :=
    measurable_const.mul ((𝔱.measurable_axialCutoff n hn ε P₀).comp hW)
  -- the weight of `𝖯₀` is replaced by its average `z^{-k} v(ε)^k` along the gauge orbits
  have h₁ : ∫⁻ v, H (W v) * ENNReal.ofReal (𝔱.gaugeFixingWeight n hn g ε (P \ P₀) (W v) *
        ((z ^ k)⁻¹ * 𝔱.axialCutoff n hn ε P₀ (W v))) ∂(Measure.pi fun _ ↦ haar G) =
      ∫⁻ v, ENNReal.ofReal ((z ^ k)⁻¹ * 𝔱.axialCutoff n hn ε P₀ (W v)) *
        (H (W v) * ENNReal.ofReal (𝔱.gaugeFixingWeight n hn g ε (P \ P₀) (W v)))
        ∂(Measure.pi fun _ ↦ haar G) := by
    refine lintegral_congr fun v ↦ ?_
    rw [ENNReal.ofReal_mul (𝔱.gaugeFixingWeight_nonneg ..)]
    ring
  rw [h₁, lintegral_mul_eq_lintegral_lintegral_comp_mul (hTm P₀) (hTμ P₀)
    (w := fun v ↦ ENNReal.ofReal ((z ^ k)⁻¹ * 𝔱.axialCutoff n hn ε P₀ (W v)))
    (F := fun v ↦ H (W v) * ENNReal.ofReal (𝔱.gaugeFixingWeight n hn g ε (P \ P₀) (W v)))
    (ENNReal.measurable_ofReal.comp hmb) (hmH.mul (ENNReal.measurable_ofReal.comp hma))
    (.of_forall fun v ↦ .of_forall fun u ↦ by simp only [hT P₀ hP₀, hHQ P₀ hP₀, hwP])]
  have hav (V' : GField G (S.cellNum n)) :
      ∫⁻ u, ENNReal.ofReal ((z ^ k)⁻¹ *
          𝔱.axialCutoff n hn ε P₀ (V'.gauge (S.extendOne n hn P₀ u)))
        ∂(Measure.pi fun _ ↦ haar G) =
        ENNReal.ofReal ((z ^ k)⁻¹ * gaugeBallVolume G ε ^ k) := by
    have hzk : 0 ≤ (z ^ k)⁻¹ := inv_nonneg.2 (pow_nonneg hz.le _)
    simp_rw [ENNReal.ofReal_mul hzk]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      𝔱.lintegral_ofReal_axialCutoff_gauge_extendOne]
  simp_rw [hT P₀ hP₀, hav]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, div_pow, div_eq_inv_mul]
  congr 1
  -- the weight of `𝖯 \ 𝖯₀` has average one along the gauge orbits
  symm
  rw [lintegral_eq_lintegral_mul_of_lintegral_comp_eq_one (hTm (P \ P₀)) (hTμ (P \ P₀))
    (w := fun v ↦ ENNReal.ofReal (𝔱.gaugeFixingWeight n hn g ε (P \ P₀) (W v)))
    (F := fun v ↦ H (W v))
    (ENNReal.measurable_ofReal.comp hma) hmH
    (.of_forall fun v ↦ by
      simp_rw [hT (P \ P₀) sdiff_subset]
      exact 𝔱.lintegral_ofReal_gaugeFixingWeight_gauge_extendOne g hε _ _)
    (.of_forall fun v ↦ .of_forall fun u ↦ by rw [hT (P \ P₀) sdiff_subset, hHQ _ sdiff_subset])]
  exact lintegral_congr fun v ↦ mul_comm _ _

end TransportRule

/-! ### The normalisation of the gauge fixing near `id` -/

section Normalisation

variable {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput)

/-- **A radius of the comparison of the Haar density with its value at `0`** (Core,
`lem:gauge-fixing-weight`(i)): a number `r_σ ∈ (0, log 2)` with `σ₀/2 ≤ σ(X) ≤ 2σ₀` for
`‖X‖ ≤ r_σ` (operator norm), `σ` being the density of the Haar measure in the exponential
coordinates and `σ₀ = σ(0)` (`lem:haar-density`).  Such a number exists
(`exists_isHaarDensityRadius`), by the continuity of `σ` at `0` and `σ₀ > 0`. -/
structure IsHaarDensityRadius (r : ℝ) : Prop where
  /-- `r_σ > 0`. -/
  pos : 0 < r
  /-- `r_σ < log 2`: the ball `‖X‖ ≤ r_σ` lies in the ball `chartBall` of the exponential chart. -/
  lt_log_two : r < Real.log 2
  /-- `σ(X) ≥ σ₀/2` for `‖X‖ ≤ r_σ`. -/
  half_le : ∀ X : GaugeGroup.LieSpace hG, ‖GaugeGroup.LieSpace.val X‖ ≤ r →
    haarDensityZero hG / 2 ≤ haarDensity hG X
  /-- `σ(X) ≤ 2σ₀` for `‖X‖ ≤ r_σ`. -/
  le_two_mul : ∀ X : GaugeGroup.LieSpace hG, ‖GaugeGroup.LieSpace.val X‖ ≤ r →
    haarDensity hG X ≤ 2 * haarDensityZero hG

/-- **A radius `r_σ` of the comparison of the Haar density exists** (Core,
`lem:gauge-fixing-weight`(i), "a number, depending on `G` only"): `σ` is continuous at `0`
(`continuousOn_haarDensity`), `σ₀ > 0` (`haarDensityZero_pos`), and `|X| ≤ ‖X‖`
(`LieSpace.norm_le_norm_val`). -/
theorem exists_isHaarDensityRadius : ∃ r, IsHaarDensityRadius hG r := by
  have hσ₀ := haarDensityZero_pos hG
  have hlog := Real.log_pos one_lt_two
  have hc : ContinuousAt (haarDensity hG) 0 := (continuousOn_haarDensity hG).continuousAt
    ((isOpen_chartBall hG).mem_nhds (zero_mem_chartBall hG))
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc _ (half_pos hσ₀)
  have hX (X : GaugeGroup.LieSpace hG)
      (hX : ‖GaugeGroup.LieSpace.val X‖ ≤ min (δ / 2) (Real.log 2 / 2)) :
      |haarDensity hG X - haarDensityZero hG| < haarDensityZero hG / 2 := by
    rw [haarDensityZero_def, ← Real.dist_eq]
    refine h ?_
    rw [dist_zero_right]
    exact ((GaugeGroup.LieSpace.norm_le_norm_val X).trans (hX.trans (min_le_left _ _))).trans_lt
      (half_lt_self hδ)
  refine ⟨min (δ / 2) (Real.log 2 / 2), lt_min (half_pos hδ) (half_pos hlog),
    (min_le_right _ _).trans_lt (half_lt_self hlog), fun X h' ↦ ?_, fun X h' ↦ ?_⟩ <;>
  · have := abs_lt.1 (hX X h')
    linarith

namespace IsHaarDensityRadius

variable {hG} {r : ℝ}

/-- The ball `‖X‖ ≤ r_σ` lies in the ball `‖X‖ < log 2` of the exponential chart. -/
theorem mem_chartBall (hr : IsHaarDensityRadius hG r) {X : GaugeGroup.LieSpace hG}
    (hX : ‖GaugeGroup.LieSpace.val X‖ ≤ r) : X ∈ chartBall hG :=
  hX.trans_lt hr.lt_log_two

/-- On the ball `‖X‖ ≤ r_σ`, `‖X‖ ≤ π`. -/
theorem norm_val_le_pi (hr : IsHaarDensityRadius hG r) {X : GaugeGroup.LieSpace hG}
    (hX : ‖GaugeGroup.LieSpace.val X‖ ≤ r) : ‖GaugeGroup.LieSpace.val X‖ ≤ Real.pi :=
  (norm_val_lt_pi_of_mem_chartBall (hr.mem_chartBall hX)).le

end IsHaarDensityRadius

variable {hG} {rG rσ g ε : ℝ}

/-- `πε/2 ≤ r ↔ ε ≤ 2r/π`: for `ε ≤ 2r_σ/π` the operator-norm ball `‖X‖ < πε/2` lies in the
ball `‖X‖ ≤ r_σ` where the density of the Haar measure is compared with `σ₀`. -/
theorem pi_mul_div_two_le_iff {r ε : ℝ} : Real.pi * ε / 2 ≤ r ↔ ε ≤ 2 * r / Real.pi := by
  rw [le_div_iff₀ Real.pi_pos, div_le_iff₀ two_pos]
  constructor <;> intro h <;> linarith

/-- **The lower bound of `z(g, ε)` for `g ≤ r_σ`** (Core, the proof of
`lem:gauge-fixing-weight`(i)): for `0 < g ≤ ε` and `g ≤ r_σ`,
`z(g, ε) ≥ ½ e^{-1/2} σ₀ ω_d N^{-d/2} g^d`, with `d = dim 𝔤` and the volume `ω_d` of the unit ball
of `(𝔤, |·|)`.  The set `{|X| < g/√N}` lies in `{‖X‖ < g}`, whose image `e^{iX}` lies in
`{‖v - id‖ < ε}`; there the integrand of `z(g, ε)` is at least `e^{-1/2}`, since
`1 - re tr e^{iX} ≤ |X|²/2`, and the density of the Haar measure at least `σ₀/2`. -/
theorem gaugeNormalisation_ge_of_le [NeZero N] (hrσ : IsHaarDensityRadius hG rσ) (hg : 0 < g)
    (hgε : g ≤ ε) (hgr : g ≤ rσ) :
    1 / 2 * Real.exp (-(1 / 2)) * haarDensityZero hG *
        (volume (Metric.ball (0 : GaugeGroup.LieSpace hG) 1)).toReal *
        (Real.sqrt N ^ Module.finrank ℝ (GaugeGroup.LieSpace hG))⁻¹ *
        g ^ Module.finrank ℝ (GaugeGroup.LieSpace hG) ≤
      gaugeNormalisation G g ε := by
  set S := GaugeGroup.LieSpace.opBall hG g
  have hSr (X) (hX : X ∈ S) : ‖GaugeGroup.LieSpace.val X‖ ≤ rσ := hX.le.trans hgr
  have hSB : S ⊆ chartBall hG := fun X hX ↦ hrσ.mem_chartBall (hSr X hX)
  have hS : MeasurableSet S := GaugeGroup.LieSpace.measurableSet_opBall
  have hT := measurableSet_image_expChart hS hSB
  -- on `e^{iS}` the integrand of `z(g, ε)` is at least `e^{-1/2}`
  have hlow : (GaugeGroup.LieSpace.expChart '' S).indicator (fun _ ↦ Real.exp (-(1 / 2))) ≤
      (gaugeBall G ε).indicator
        fun v ↦ Real.exp (-(1 / g ^ 2) * (1 - (ntr ((v : GLN) : Mat)).re)) := by
    intro v
    by_cases hv : v ∈ GaugeGroup.LieSpace.expChart '' S
    · obtain ⟨X, hX, rfl⟩ := hv
      rw [Set.indicator_of_mem (Set.mem_image_of_mem _ hX), Set.indicator_of_mem
        (image_expChart_subset_gaugeBall ε (Set.mem_image_of_mem _ (hX.trans_le hgε)))]
      have h₁ := one_sub_re_ntr_expChart_le (hrσ.norm_val_le_pi (hSr X hX))
      have h₂ := (GaugeGroup.LieSpace.norm_le_norm_val X).trans hX.le
      refine Real.exp_le_exp.2 ?_
      rw [neg_mul, neg_le_neg_iff, one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg X]
    · rw [Set.indicator_of_notMem hv]
      exact Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _
  rw [gaugeNormalisation_eq_integral]
  refine le_trans ?_ (integral_mono ((integrable_const _).indicator hT)
    (integrable_gaugeNormalisation_integrand G g ε) hlow)
  rw [integral_indicator_const _ hT, smul_eq_mul, measureReal_def]
  -- the Haar measure of `e^{iS}` is at least `σ₀/2` times the volume of `S`
  have hH := (mul_le_mul_right (GaugeGroup.LieSpace.le_volume_opBall hg) _).trans
    (le_haar_image_expChart hS hSB (c := haarDensityZero hG / 2) fun X hX ↦
      hrσ.half_le X (hSr X hX))
  have hσ₀ := haarDensityZero_pos hG
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  have hH' := ENNReal.toReal_mono (measure_ne_top _ _) hH
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), div_pow] at hH'
  calc 1 / 2 * Real.exp (-(1 / 2)) * haarDensityZero hG *
          (volume (Metric.ball (0 : GaugeGroup.LieSpace hG) 1)).toReal *
          (Real.sqrt N ^ Module.finrank ℝ (GaugeGroup.LieSpace hG))⁻¹ *
          g ^ Module.finrank ℝ (GaugeGroup.LieSpace hG) =
        Real.exp (-(1 / 2)) * (haarDensityZero hG / 2 *
          (g ^ Module.finrank ℝ (GaugeGroup.LieSpace hG) /
            Real.sqrt N ^ Module.finrank ℝ (GaugeGroup.LieSpace hG) *
          (volume (Metric.ball (0 : GaugeGroup.LieSpace hG) 1)).toReal)) := by ring
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hH' (Real.exp_pos _).le

/-- **The lower bound of `z(g, ε)`** (Core, `lem:gauge-fixing-weight`(i)): for `0 < g ≤ ε ≤ ε_z`,
`ε_z = min {r_G, 2r_σ/π}`, `z(g, ε) ≥ ½ e^{-1/2} σ₀ ω_d N^{-d/2} g^d`, with `d = dim 𝔤` and the
volume `ω_d` of the unit ball of `(𝔤, |·|)`: `gaugeNormalisation_ge_of_le`, since
`g ≤ 2r_σ/π ≤ r_σ`.  The number `r_G` plays no role in this bound, and `rG` is any real number
here. -/
theorem gaugeNormalisation_ge [NeZero N] (hrσ : IsHaarDensityRadius hG rσ) (hg : 0 < g)
    (hgε : g ≤ ε) (hε : ε ≤ min rG (2 * rσ / Real.pi)) :
    1 / 2 * Real.exp (-(1 / 2)) * haarDensityZero hG *
        (volume (Metric.ball (0 : GaugeGroup.LieSpace hG) 1)).toReal *
        (Real.sqrt N ^ Module.finrank ℝ (GaugeGroup.LieSpace hG))⁻¹ *
        g ^ Module.finrank ℝ (GaugeGroup.LieSpace hG) ≤
      gaugeNormalisation G g ε := by
  refine gaugeNormalisation_ge_of_le hrσ hg hgε ?_
  have h := hgε.trans (hε.trans (min_le_right _ _))
  rw [le_div_iff₀ Real.pi_pos] at h
  nlinarith [Real.pi_gt_three, hrσ.pos]

/-- **The upper bound of `z(g, ε)`** (Core, `lem:gauge-fixing-weight`(i)): for `0 < g` and
`ε ≤ ε_z`, `z(g, ε) ≤ 2σ₀ (π³/2)^{d/2} g^d`, `d = dim 𝔤` (the source assumes `g ≤ ε` as well,
which this bound does not use): the neighbourhood `{‖v - id‖ < ε}` lies in the image
of `{‖X‖ < πε/2}`, where the density of the Haar measure is at most `2σ₀` and the integrand of
`z(g, ε)` at most `e^{-2|X|²/(πg)²}` (`1 - re tr e^{iX} ≥ (2/π²)|X|²`), and the Gaussian integral
is `∫ e^{-2|X|²/(πg)²} dX = (π³g²/2)^{d/2}`. -/
theorem gaugeNormalisation_le [NeZero N] (hrG : G.IsLogRadius rG) (hrσ : IsHaarDensityRadius hG rσ)
    (hg : 0 < g) (hε : ε ≤ min rG (2 * rσ / Real.pi)) :
    gaugeNormalisation G g ε ≤
      2 * haarDensityZero hG *
        Real.sqrt (Real.pi ^ 3 / 2) ^ Module.finrank ℝ (GaugeGroup.LieSpace hG) *
        g ^ Module.finrank ℝ (GaugeGroup.LieSpace hG) := by
  have hσ₀ := haarDensityZero_pos hG
  set S := GaugeGroup.LieSpace.opBall hG (Real.pi * ε / 2)
  have hSr (X) (hX : X ∈ S) : ‖GaugeGroup.LieSpace.val X‖ ≤ rσ :=
    GaugeGroup.LieSpace.norm_val_le_of_mem_opBall
      (pi_mul_div_two_le_iff.2 (hε.trans (min_le_right _ _))) hX
  have hSB : S ⊆ chartBall hG := fun X hX ↦ hrσ.mem_chartBall (hSr X hX)
  have hS : MeasurableSet S := GaugeGroup.LieSpace.measurableSet_opBall
  set b := 2 / (Real.pi * g) ^ 2
  have hb : 0 < b := by positivity
  set h : G.carrier → ℝ := fun v ↦ Real.exp (-(1 / g ^ 2) * (1 - (ntr ((v : GLN) : Mat)).re))
  -- on `e^{iS}`, `σ(X) ≤ 2σ₀` and the integrand is at most `e^{-2|X|²/(πg)²}`
  have hpt (X) (hX : X ∈ S) : ENNReal.ofReal (haarDensity hG X) *
      ENNReal.ofReal (h (GaugeGroup.LieSpace.expChart X)) ≤
      ENNReal.ofReal (2 * haarDensityZero hG) * ENNReal.ofReal (Real.exp (-b * ‖X‖ ^ 2)) := by
    have h₁ := le_one_sub_re_ntr_expChart (hrσ.norm_val_le_pi (hSr X hX))
    have hbX : b * ‖X‖ ^ 2 = 1 / g ^ 2 * (2 / Real.pi ^ 2 * ‖X‖ ^ 2) := by
      simp only [b]
      ring
    gcongr
    · exact hrσ.le_two_mul X (hSr X hX)
    · refine Real.exp_le_exp.2 ?_
      rw [neg_mul, neg_mul, neg_le_neg_iff, hbX]
      exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  -- the lower integral of the integrand of `z(g, ε)`
  have hz : ENNReal.ofReal (gaugeNormalisation G g ε) ≤
      ENNReal.ofReal (2 * haarDensityZero hG) *
        ENNReal.ofReal (Real.sqrt (Real.pi / b) ^ Module.finrank ℝ (GaugeGroup.LieSpace hG)) := by
    rw [gaugeNormalisation_eq_integral, ofReal_integral_eq_lintegral_ofReal
      (integrable_gaugeNormalisation_integrand G g ε)
      (.of_forall fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ (Real.exp_pos _).le) _)]
    calc ∫⁻ v, ENNReal.ofReal ((gaugeBall G ε).indicator h v) ∂haar G
        ≤ ∫⁻ v in GaugeGroup.LieSpace.expChart '' S, ENNReal.ofReal (h v) ∂haar G := by
          rw [← lintegral_indicator (measurableSet_image_expChart hS hSB)]
          refine lintegral_mono fun v ↦ ?_
          by_cases hv : v ∈ gaugeBall G ε
          · rw [Set.indicator_of_mem hv, Set.indicator_of_mem
              (gaugeBall_subset_image_expChart hrG (hε.trans (min_le_left _ _)) hv)]
          · rw [Set.indicator_of_notMem hv, ENNReal.ofReal_zero]
            exact zero_le
      _ = ∫⁻ X in S, ENNReal.ofReal (haarDensity hG X) *
            ENNReal.ofReal (h (GaugeGroup.LieSpace.expChart X)) :=
          setLIntegral_image_expChart hS hSB _
      _ ≤ ∫⁻ X in S, ENNReal.ofReal (2 * haarDensityZero hG) *
            ENNReal.ofReal (Real.exp (-b * ‖X‖ ^ 2)) := setLIntegral_mono' hS hpt
      _ ≤ ∫⁻ X, ENNReal.ofReal (2 * haarDensityZero hG) *
            ENNReal.ofReal (Real.exp (-b * ‖X‖ ^ 2)) := setLIntegral_le_lintegral _ _
      _ = _ := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            GaussianFourier.lintegral_ofReal_rexp_neg_mul_sq_norm hb]
  rw [← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hz
  refine hz.trans_eq ?_
  -- `√(π/b) = √(π³/2) g`
  have hπb : Real.pi / b = Real.pi ^ 3 / 2 * g ^ 2 := by
    simp only [b]
    field_simp
  rw [hπb, Real.sqrt_mul (by positivity), Real.sqrt_sq hg.le, mul_pow]
  ring

/-- **The volume of the neighbourhood of `id`** (Core, the proof of `lem:gauge-fixing-weight`(i)):
for `0 ≤ ε ≤ ε_z`, `ε_z = min {r_G, 2r_σ/π}`, `v(ε) ≤ 2σ₀ ω_d (πε/2)^d`, with `d = dim 𝔤` and the
volume `ω_d` of the unit ball of `(𝔤, |·|)`: an element `v` with `‖v - id‖ < ε` is `e^{iX}` with
`‖X‖ < πε/2 ≤ r_σ`, where the density of the Haar measure is at most `2σ₀`, and `|X| ≤ ‖X‖`.
Unlike its neighbours it needs no `N ≥ 1`: for `N = 0` the group and its Lie algebra are trivial. -/
theorem gaugeBallVolume_le (hrG : G.IsLogRadius rG) (hrσ : IsHaarDensityRadius hG rσ)
    (hε₀ : 0 ≤ ε) (hε : ε ≤ min rG (2 * rσ / Real.pi)) :
    gaugeBallVolume G ε ≤
      2 * haarDensityZero hG * (volume (Metric.ball (0 : GaugeGroup.LieSpace hG) 1)).toReal *
        (Real.pi * ε / 2) ^ Module.finrank ℝ (GaugeGroup.LieSpace hG) := by
  set S := GaugeGroup.LieSpace.opBall hG (Real.pi * ε / 2)
  have hSr (X) (hX : X ∈ S) : ‖GaugeGroup.LieSpace.val X‖ ≤ rσ :=
    GaugeGroup.LieSpace.norm_val_le_of_mem_opBall
      (pi_mul_div_two_le_iff.2 (hε.trans (min_le_right _ _))) hX
  have hSB : S ⊆ chartBall hG := fun X hX ↦ hrσ.mem_chartBall (hSr X hX)
  -- `{‖v - id‖ < ε} ⊆ e^{iS}`, on which the density is at most `2σ₀`
  have h := (measure_mono (gaugeBall_subset_image_expChart (hG := hG) hrG
    (hε.trans (min_le_left _ _)))).trans ((haar_image_expChart_le
      GaugeGroup.LieSpace.measurableSet_opBall hSB
      fun X hX ↦ hrσ.le_two_mul X (hSr X hX)).trans
    (mul_le_mul_right (GaugeGroup.LieSpace.volume_opBall_le _) _))
  have hσ₀ := haarDensityZero_pos hG
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_ball_lt_top.ne)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h'
  rw [gaugeBallVolume, measureReal_def]
  exact h'.trans_eq (by ring)

/-- **The volume of the neighbourhood of `id` against `z(g, ε)`** (Core,
`lem:gauge-fixing-weight`(i)): for `0 < g ≤ ε ≤ ε_z`, `v(ε)/z(g, ε) ≤ C_v (ε/g)^d` with
`C_v = 4e^{1/2} (π√N/2)^d`, `d = dim 𝔤`: the bound `v(ε) ≤ 2σ₀ ω_d (πε/2)^d`
(`gaugeBallVolume_le`) divided by `z(g, ε) ≥ ½ e^{-1/2} σ₀ ω_d N^{-d/2} g^d`
(`gaugeNormalisation_ge`). -/
theorem gaugeBallVolume_div_gaugeNormalisation_le [NeZero N] (hrG : G.IsLogRadius rG)
    (hrσ : IsHaarDensityRadius hG rσ) (hg : 0 < g) (hgε : g ≤ ε)
    (hε : ε ≤ min rG (2 * rσ / Real.pi)) :
    gaugeBallVolume G ε / gaugeNormalisation G g ε ≤
      4 * Real.exp (1 / 2) *
        (Real.pi * Real.sqrt N / 2) ^ Module.finrank ℝ (GaugeGroup.LieSpace hG) *
        (ε / g) ^ Module.finrank ℝ (GaugeGroup.LieSpace hG) := by
  have hω : 0 < (volume (Metric.ball (0 : GaugeGroup.LieSpace hG) 1)).toReal :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' measure_ball_lt_top.ne
  have hσ₀ := haarDensityZero_pos hG
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  have hε₀ : 0 < ε := hg.trans_le hgε
  have hz := gaugeNormalisation_ge hrσ hg hgε hε
  rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hz)]
  refine (gaugeBallVolume_le hrG hrσ hε₀.le hε).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left hz (mul_nonneg (by positivity)
      (pow_nonneg (div_nonneg hε₀.le hg.le) _))))
  simp only [div_pow, mul_pow, Real.exp_neg]
  field_simp
  ring

end Normalisation

/-! ### The factor of the gauge fixing in a step -/

namespace TransportRule

variable {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {S : Scales}
  (𝔱 : TransportRule G S) {n : ℕ} {hn : n + 1 ≤ S.k} {rG rσ g ε : ℝ}

/-- **The factor of the gauge fixing at the points of a failed test** (Core, the proof of
`lem:step-component-factor`, "the field of the layer `n` and the gauge fixing"): for
`0 < g ≤ ε ≤ ε_z`, sets `𝖯₀ ⊆ 𝖯` of points of `T^{(n+1)}` and a set `B` of bonds of `T^{(n)}`
which contains the bonds at the points of `𝖯'`, the integral over the field on `B` of the weight
`∏_{y ∈ 𝖯 \ 𝖯₀} θ_y` of the gauge fixing times `z^{-(L⁴-1)#𝖯₀} χ_Ax(𝖯₀, ·)` is at most
`(C_v (ε/g)^d)^{(L⁴-1)#𝖯₀}`, `C_v = 4e^{1/2} (π√N/2)^d`, `d = dim 𝔤`:
`lem:gauge-fixing-weight`(ii) with `H = 1`, and its part (i). -/
theorem lintegral_gaugeFixingWeight_mul_axialCutoff_le [NeZero N] (hrG : G.IsLogRadius rG)
    (hrσ : IsHaarDensityRadius hG rσ) (hg : 0 < g) (hgε : g ≤ ε)
    (hε : ε ≤ min rG (2 * rσ / Real.pi)) {P P₀ : Finset (S.cells (n + 1) hn).Idx} (hP₀ : P₀ ⊆ P)
    {B : Finset (Fin 4 × Site (S.cellNum n))}
    (hB : GField.ContainsBondsAt B (S.offCentrePoints n hn P : Set (Site (S.cellNum n))))
    (V : GField G (S.cellNum n)) :
    ∫⁻ v, ENNReal.ofReal (𝔱.gaugeFixingWeight n hn g ε (P \ P₀) (GField.glue B v V) *
        ((gaugeNormalisation G g ε ^ ((S.L ^ 4 - 1) * #P₀))⁻¹ *
          𝔱.axialCutoff n hn ε P₀ (GField.glue B v V)))
        ∂(Measure.pi fun _ ↦ haar G) ≤
      ENNReal.ofReal ((4 * Real.exp (1 / 2) *
        (Real.pi * Real.sqrt N / 2) ^ Module.finrank ℝ (GaugeGroup.LieSpace hG) *
        (ε / g) ^ Module.finrank ℝ (GaugeGroup.LieSpace hG)) ^ ((S.L ^ 4 - 1) * #P₀)) := by
  have h := 𝔱.lintegral_mul_gaugeFixingWeight_mul_axialCutoff g (hg.trans_le hgε) hP₀ hB V
    (H := fun _ ↦ 1) measurable_const fun _ _ _ ↦ rfl
  simp only [one_mul, lintegral_const, measure_univ, mul_one] at h
  rw [h]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (div_nonneg (gaugeBallVolume_nonneg G ε)
    (gaugeNormalisation_nonneg G g ε)) (gaugeBallVolume_div_gaugeNormalisation_le hrG hrσ hg hgε hε)
    _)

end TransportRule

end WilsonLoop

end CoreLean
