module

public import CoreLean.WilsonLoop.Core.FlowCurrent
public import CoreLean.WilsonLoop.Core.FlowStep
public import CoreLean.WilsonLoop.Core.MinimiserDataGauge
public import CoreLean.WilsonLoop.Core.MinimiserDerivative
public import CoreLean.WilsonLoop.Core.MinimiserSecondOrder
public import CoreLean.WilsonLoop.Core.ProductFormDifference

/-!
# The finite steps of the collar flow

Core, `lem:collar-flow`.  The data `𝖣_s = e^{isE}M(e^{isa₀𝒜}W₀)` join the averages of the base `W₀` to
the data of the lemma.  The gauge transformation `g_s` with `W_s = U_{Y'}(𝖣_s)^{g_s}` near `W₀` is
found in `n` steps of the length `h = 1/n`, in the place of the differential equation
`eq:flow-gauge-equation`.  In one step the data are transformed at the points of the blocks by
`e^{-ihν'}`, which transforms the minimiser by the continuation which is constant on the blocks, and
the gauge function `κ` of the derivative of the minimiser is removed by `e^{-ihκ}`.

## Main definitions

* `CoreLean.WilsonLoop.logForm`: the form `A` with `W = e^{ia₀A}U`.
* `CoreLean.WilsonLoop.FlowArgument.dataAt`: the data `𝖣_s`.
* `CoreLean.WilsonLoop.LocalisedSetting.flowConfig`: the configuration `W_s`.
* `CoreLean.WilsonLoop.LocalisedSetting.baseData`: the averages of a configuration in `Y'`.
* `CoreLean.WilsonLoop.LocalisedSetting.stepForm`: the form `δ_s` of a step.
* `CoreLean.WilsonLoop.LocalisedSetting.stepGauge`, `flowGauge`: one step, and the steps from `g₀`.
* `CoreLean.WilsonLoop.LocalisedSetting.IsFlowState`: the bounds which hold after every step.

## References

* Core `lem:collar-flow`, `eq:flow-datum`, `eq:flow-equation`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Blocks Lattices SequenceAverages SequenceIndex SequenceOperators PairConcrete
  RetainedVariational SmallFieldBlocks WalkLocal BlockFormDirichlet

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  {R R' : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The form of a configuration relative to another**: `A = (1/(ia₀)) log(WU⁻¹)`, so that
`W = e^{ia₀A}U` where `WU⁻¹` is near `1`. -/
def logForm (U W : Config N S.size) : Form1 N S.size := fun μ x ↦
  (S.spacing 0 : ℂ)⁻¹ • (-Complex.I) • LogM ((W μ x * (U μ x)⁻¹ : (Mat)ˣ) : Mat)

/-- **The data `𝖣_s(c) = e^{isE(c)}M^i(e^{isa₀𝒜}W₀)(c)`** on the path of the flow (Core,
`lem:collar-flow`). -/
def FlowArgument.dataAt (I : FlowArgument N S) (s : ℂ) : ComplexData N S := fun i μ y ↦
  expU (s • Complex.I • I.exponent i μ y) *
    S.complexAverages (expMul (S.spacing 0 : ℂ) (s • I.move) I.config) i μ y

/-- At `s = 1` these are the data of the lemma. -/
theorem FlowArgument.dataAt_one (I : FlowArgument N S) : I.dataAt 1 = I.data := by
  funext i μ y
  rw [dataAt, one_smul, one_smul, data]

namespace LocalisedSetting

variable [NeZero N] [NeZero R'] (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput)

/-- **The configuration `W_s`** of the flow (Core, `lem:collar-flow`): the transform `U_{Y'}(𝖣_s)^g` on
the bonds of `Y'`, and `e^{isa₀𝒜}W₀` elsewhere. -/
def flowConfig (Z : MinimiserCentre G S) (I : FlowArgument N S) (s : ℂ)
    (g : Site S.size → (Mat)ˣ) : Config N S.size := fun μ x ↦
  if (μ, x) ∈ bondsIn 𝔖.Y then ((𝔖.D'.minimiserAt hG 𝔖.Y Z (I.dataAt s)).gauge g) μ x
  else expMul (S.spacing 0 : ℂ) (s • I.move) I.config μ x

/-- The function `E` on the bonds of the layers of the localised sequence. -/
def layerExponent {e₁ : ℕ} (he₁ : e₁ ≤ e') (I : FlowArgument N S) :
    LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → Mat :=
  fun c ↦ I.exponent c.scale c.1.2.2 ((𝔖.D'.reblock e₁ he₁).lbondSite c)

/-- The data which are the averages of the configuration `W` on the bonds in `Y'` and the data of the
centre on the other bonds of the layers. -/
def baseData {e₁ : ℕ} (he₁ : e₁ ≤ e') (Z : MinimiserCentre G S) (W : Config N S.size) :
    LBond (𝔖.D'.reblock e₁ he₁).toSeqDom → (Mat)ˣ :=
  (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi 𝔖.Y) (S.complexAverages W)
    Z.data.toComplex).toLayer (𝔖.D'.reblock e₁ he₁)

/-- **The form `δ_s`** of the step at the parameter `s` (Core, `eq:flow-equation`), at the base `W_s` over
`U` and with the transformation `g` in the place of `θ`, which it equals at the points of the
blocks. -/
def stepForm {e₁ : ℕ} (he₁ : e₁ ≤ e') (U : Config N S.size) (Z : MinimiserCentre G S)
    (I : FlowArgument N S) (s : ℂ) (g : Site S.size → (Mat)ˣ) : Form1 N S.size :=
  𝔖.flowForm hG he₁ U (logForm U (𝔖.flowConfig hG Z I s g))
    (logForm U (expMul (S.spacing 0 : ℂ) (s • I.move) I.config)) (𝔖.flowConfig hG Z I s g) I.move
    (𝔖.baseData he₁ Z (𝔖.flowConfig hG Z I s g)) g
    (𝔖.layerExponent he₁ I) s

/-- The function `ν'` with `e^{-ihν'}` the transformation of the data in a step: `Ad_{g}⁻¹` of the
derivative `Λ_{W_s}𝒜` of the axial gauge, with the sign of `flowCurve`. -/
def stepPoint {e₁ : ℕ} (he₁ : e₁ ≤ e') (U : Config N S.size) (Z : MinimiserCentre G S)
    (I : FlowArgument N S) (s : ℂ) (g : Site S.size → (Mat)ˣ) (x : Site S.size) : Mat :=
  Ad (g x)⁻¹ (-moveGaugeDeriv (𝔖.D'.reblock e₁ he₁).toSeqDom
    ((𝔖.cutConfig U (logForm U (𝔖.flowConfig hG Z I s g))).cast (𝔖.D'.reblock e₁ he₁).size_eq_N0)
    (I.move.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0) (x.cast (𝔖.D'.reblock e₁ he₁).size_eq_N0))

/-- **One step of the flow**, `g ↦ e^{-ihκ} g \overline{e^{-ihν'}}`, with the gauge function `𝔨` of the
derivative of the minimiser, which reads `δ_s` on the bonds of `Y'`. -/
def stepGauge {e₁ : ℕ} (he₁ : e₁ ≤ e') (U : Config N S.size) (Z : MinimiserCentre G S)
    (𝔨 : ComplexData N S → (Site S.size → (Mat)ˣ) → Form1 N S.size → Site S.size → Mat)
    (I : FlowArgument N S) (h s : ℂ) (g : Site S.size → (Mat)ˣ) : Site S.size → (Mat)ˣ := fun x ↦
  expU (h • (-Complex.I) • 𝔨 (I.dataAt s) g
      (Form1.restrictOn (· ∈ 𝔖.Y) (𝔖.stepForm hG he₁ U Z I s g)) x) * g x *
    expU (h • (-Complex.I) • 𝔖.stepPoint hG he₁ U Z I s g (bc 𝔖.D'.toDomSeq x))

/-- **The transformations `g_{k/n}`** of the flow in `n` steps, from `g₀`. -/
def flowGauge {e₁ : ℕ} (he₁ : e₁ ≤ e') (U : Config N S.size) (Z : MinimiserCentre G S)
    (𝔨 : ComplexData N S → (Site S.size → (Mat)ˣ) → Form1 N S.size → Site S.size → Mat)
    (I : FlowArgument N S) (n : ℕ) : ℕ → Site S.size → (Mat)ˣ
  | 0 => I.gauge
  | k + 1 => 𝔖.stepGauge hG he₁ U Z 𝔨 I (n : ℂ)⁻¹ ((k : ℂ) / n) (flowGauge he₁ U Z 𝔨 I n k)

/-- **The bounds of the flow at the parameter `s`** (Core, `lem:collar-flow`, the conditions which define
`s^*`), with the numbers `C` and `c`, for the field `𝔶_s` with `W_s = e^{ia₀𝔶_s}W₀` and the
transformation `θ_s = g_sg₀⁻¹`, where `n̄ = n_𝒜 + e_E`. -/
structure IsFlowState (δ βd C c : ℝ) (U : Config N S.size) (Z : MinimiserCentre G S)
    (I : FlowArgument N S) (s : ℝ) (g : Site S.size → (Mat)ˣ) : Prop where
  /-- `W_s = e^{ia₀𝔶_s}W₀` on the bonds of `X`. -/
  eq_expMul : EqOnBondsIn 𝔖.X (𝔖.flowConfig hG Z I s g)
    (expMul (S.spacing 0 : ℂ) (logForm I.config (𝔖.flowConfig hG Z I s g)) I.config)
  form_mem : ∀ b ∈ bondsIn 𝔖.X, logForm I.config (𝔖.flowConfig hG Z I s g) b.1 b.2 ∈ G.lieC
  /-- The bounds of `𝔶_s`. -/
  isFormBoundAt : ∀ x ∈ 𝔖.Y, 𝔖.IsFormBoundAt βd U (logForm I.config (𝔖.flowConfig hG Z I s g)) x x
    (C * s * (𝔖.weightedUnitNorm δ U I.move x + 𝔖.dataNorm δ I.exponent x))
  gauge_mem : ∀ x ∈ 𝔖.Y, g x ∈ G.complexified
  /-- The bound of `θ_s`. -/
  norm_gauge_sub_one_le : ∀ x ∈ 𝔖.Y, ∀ m : ℝ,
    (∀ z ∈ 𝔖.Y, bc 𝔖.D'.toDomSeq z = bc 𝔖.D'.toDomSeq x →
      𝔖.weightedUnitNorm δ U I.move z + 𝔖.dataNorm δ I.exponent z ≤ m) →
    ‖((g x * (I.gauge x)⁻¹ : (Mat)ˣ) : Mat) - 1‖ ≤ c * s *
      (𝔖.D'.spacingAt (bc 𝔖.D'.toDomSeq x) / 𝔖.D.spacingAt (bc 𝔖.D'.toDomSeq x)) * m

end LocalisedSetting

end CoreLean.WilsonLoop
