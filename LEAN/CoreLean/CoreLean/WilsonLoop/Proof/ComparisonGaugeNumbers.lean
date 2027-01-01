module

public import CoreLean.WilsonLoop.Proof.ComparisonGaugeConstants
public import CoreLean.WilsonLoop.Proof.RunInsertionDeviation
import CoreLean.WilsonLoop.Proof.RunCauchyRadius

/-!
# Numbers of the comparison gauge for an insertion — [WL] `prop:new-deviation`

## Main definitions

* `ComparisonGaugeNumbers` records the constants of the minimal orbit on a support at a
  given log radius. The record is independent of the block size and the run.
* `ComparisonGaugeNumbers.Fits` tests a block size at one order.
* `ComparisonGaugeNumbers.IsCauchyRadius` tests a radius at one field, with a separate
  multiplier `H` for the bound on the gauge.

## Main statements

* `exists_comparisonGaugeNumbers` selects the numbers and a common lower bound on the
  block exponent for all positive orders.
* `ComparisonGaugeNumbers.isCauchyRadius_of_le` tests the radius of `eq:cauchy-constants`
  when the step radius is sufficiently small.
* `ParameterConstants.ChainRunSetting.TermField.perInsertion_le_of_comparisonGauge`
  applies the estimate of `eq:new-per-insertion` at a field of a term without large fields.

## Implementation notes

The support theorem and the run may have different minimiser constants. The former bounds
the gauge and enters the coefficient of the insertion. The latter multiplies the regularity
constant of the data of the run in the test against the cutoff `a₀`.

## References

* [WL] `eq:step-radius`, `eq:space-of-step`, `lem:background-gauge`, `eq:cauchy-constants`,
  `prop:new-deviation`, `app:constants`, `app:conditions`.
* Core `thm:minimiser`, `thm:support`, `prop:regular-averages`.
-/

public section

open CoreLean.RetainedVariational

open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

namespace CoreLean.WilsonLoop

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The fixed data of [WL] `lem:background-gauge` at log radius `r`. The grid is `L ^ m`,
the separation is `R₂`, and the upper cutoff is bounded by the constant of Core
`prop:regular-averages`. The local estimate allows `B₃ ≥ 0`. The application to a run
uses `B₃ ≥ 1`. -/
@[ext]
structure ComparisonGaugeNumbers (hG : G.LieInput) (L : ℕ) (r : ℝ) where
  m : ℕ
  R₂ : ℕ
  a₀ : ℝ
  a₁ : ℝ
  B₃ : ℝ
  orbit : RetainedSupportOrbitAtCutoffs hG L m R₂ a₀ a₁ B₃
  cap : a₀ ≤ regAvgSmallConst G r L
  cutoff_le : a₁ ≤ a₀
  nonneg : 0 ≤ B₃
  grid : 2 ≤ m
  separation : 1 ≤ R₂

namespace ComparisonGaugeNumbers

variable {hG : G.LieInput} {r : ℝ} (Q : ComparisonGaugeNumbers hG L r)

/-- The block bound of [WL] `lem:background-gauge` used for the support and the collar
of the dependence set at order `n` in `prop:new-deviation`. -/
structure Fits (M n : ℕ) : Prop where
  block : L * Q.R₂ * L ^ Q.m ≤ M
  collar : 2 * (L ^ n + 8 * M) ≤ M * L ^ n

/-- The two block conditions of [WL] `lem:background-gauge` and `prop:new-deviation`. -/
theorem fits_iff {M n : ℕ} :
    Q.Fits M n ↔ L * Q.R₂ * L ^ Q.m ≤ M ∧ 2 * (L ^ n + 8 * M) ≤ M * L ^ n := by
  exact ⟨fun h ↦ ⟨h.block, h.collar⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Bounds on the disc for the Schwarz estimate of [WL] `prop:new-deviation`, with
step radius `a` (`eq:step-radius`) and curvature constant `cF` (`eq:space-of-step`).
The cap uses the multiplier `H` of the gauge estimate. Only `R` has to meet the cap. -/
structure IsCauchyRadius (H cF a R : ℝ) : Prop where
  pos : 0 < R
  le_step : R ≤ a
  small : R ≤ 1 / 512
  curvature : 10 * R ≤ cF * a
  cap : R ≤ H * Q.a₁ * Q.R₂ * (L ^ Q.m : ℕ)

/-- The five radius tests for [WL] `prop:new-deviation`. -/
theorem isCauchyRadius_iff {H cF a R : ℝ} :
    Q.IsCauchyRadius H cF a R ↔
      0 < R ∧ R ≤ a ∧ R ≤ 1 / 512 ∧ 10 * R ≤ cF * a ∧
        R ≤ H * Q.a₁ * Q.R₂ * (L ^ Q.m : ℕ) := by
  constructor
  · exact fun h ↦ ⟨h.pos, h.le_step, h.small, h.curvature, h.cap⟩
  · rintro ⟨hR, hRa, hsmall, hcurv, hcap⟩
    exact ⟨hR, hRa, hsmall, hcurv, hcap⟩

end ComparisonGaugeNumbers

/-- Choose the numbers of [WL] `lem:background-gauge` at `r` before the block size
(`app:constants`, `app:conditions`). For every sufficiently large block exponent the
same choice satisfies both block conditions simultaneously at all positive orders. -/
theorem exists_comparisonGaugeNumbers [ConnectedSpace G.carrier] (hG : G.LieInput)
    {r ε : ℝ} (hr : G.IsLogRadius r) (hε : 0 < ε) (hodd : Odd L) (hL : 49 ≤ L) :
    ∃ (Q : ComparisonGaugeNumbers hG L r) (e₀ : ℕ), 21 * L ≤ Q.R₂ ∧
      0 < Q.a₁ ∧ Q.a₁ ≤ ε ∧ 1 ≤ Q.B₃ ∧ 2 * Q.B₃ * Q.a₁ ≤ Q.a₀ ∧
      ∀ e ≥ e₀, ∀ n : ℕ, 1 ≤ n → Q.Fits (L ^ e) n := by
  obtain ⟨m, R₂, e₀, a₀, a₁, B₃, hm, hR₂, ha₁, hε₁, hB₃, hBa, hcut, hcap, horbit, hblock⟩ :=
    exists_comparisonGaugeConstants hG hr hε L hodd hL
  let Q : ComparisonGaugeNumbers hG L r :=
    { m, R₂, a₀, a₁, B₃
      orbit := horbit
      cap := hcap
      cutoff_le := hcut
      nonneg := zero_le_one.trans hB₃
      grid := hm
      separation := by omega }
  refine ⟨Q, e₀, hR₂, ha₁, hε₁, hB₃, hBa, fun e he n hn ↦ ?_⟩
  obtain ⟨hM, hcollar⟩ := hblock e he
  exact Q.fits_iff.mpr ⟨hM, hcollar n hn⟩

/-- A sufficient test for the radius of [WL] `eq:cauchy-constants`. Assume here that the
whole step radius meets both caps (expected for small coupling from `app:constants`).
Take `cG ≥ 5` for the bound `10 R ≤ cF a` in the operator norm estimate. -/
theorem ComparisonGaugeNumbers.isCauchyRadius_of_le {hG : G.LieInput} {r : ℝ}
    (Q : ComparisonGaugeNumbers hG L r) (a cF cG H : ℝ)
    (hcF : 0 < cF) (hcG : 5 ≤ cG) (ha : 0 < a)
    (hle : a ≤ min (1 / 512) (H * Q.a₁ * Q.R₂ * (L ^ Q.m : ℕ))) :
    Q.IsCauchyRadius H cF a (min (3 / 4) (cF / (2 * cG)) * a) := by
  have hRa := cauchyRadius_le (cF := cF) (cG := cG) ha.le
  obtain ⟨hsmall, hcap⟩ := le_min_iff.mp (hRa.trans hle)
  exact Q.isCauchyRadius_iff.mpr
    ⟨cauchyRadius_pos hcF (lt_of_lt_of_le (by norm_num) hcG) ha, hRa, hsmall,
      ten_mul_cauchyRadius_le hcF hcG ha, hcap⟩

namespace ParameterConstants.ChainRunSetting.TermField

variable {P : ZeroCouplingSetting G L} {PC : ParameterConstants L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  {Z : PC.ChainRunSetting G P eMc O Hc} (z : Z.TermField)
  [ConnectedSpace G.carrier] {κ : Type*} [DecidableEq κ] [Finite κ] {d : κ → ℕ}
  {γ : κ → List (Bond Z.setting.cubeSystem.size)} {Λ : ℝ}

/-- [WL] `eq:per-insertion` for a deviation group made at the step of a flat term, at a
traversal of that step. The coefficient of `prop:new-deviation` uses `Q.B₃` in the operator
norm convention and any radius satisfying the five tests.

The block and regularity bounds, the radius bounds and membership of the background pair
on the dependence set are assumed here (expected from `app:conditions`, `eq:cauchy-constants`
and `sec:carried-complex`). The step loops, real configurations and the hypotheses on this
group and its insertion are assumed here (expected from `sec:count`, `def:dressed-loop`,
`lem:group-covering` and `lem:new-insertions`), including the recorded size and the choice
of coefficient of `eq:new-per-insertion`. -/
theorem perInsertion_le_of_comparisonGauge
    (π : ∀ i, UnitaryRep G (d i)) (F : FullDressedLoopForm z.term γ (d := d))
    (b : DressedLoopConstants Λ) (bs : ℕ → DressedLoopBounds)
    (Q : ComparisonGaugeNumbers G.lieInput_of_compactSpace L P.r)
    {l : ℕ} [NeZero l] {h : L ^ z.n * l = Z.setting.cubeSystem.size}
    (ℓ : κ → Loop l) (s : ℕ) (R : ℝ) (hB₃ : 1 ≤ Q.B₃)
    (hfit : Q.Fits Z.setting.cubeSystem.M z.n)
    (hδ : Z.runData.δ z.n ≤ Z.runData.c.a₁v)
    (hδa : Z.runData.c.minimiser.B₃ * Z.runData.δ z.n ≤ Q.a₀)
    (hR : Q.IsCauchyRadius Q.B₃ b.cF (bs z.n).stepRadius R)
    (hZ : z.term.label.NoLargeFields) (hγ : IsStepLoops γ (L ^ z.n) l h ℓ Λ s)
    (hreal : z.term.realPoints ⊆ F.realConf z.n)
    (W : TermGroup Z.setting.cubeSystem γ z.term.label.ord_le) (p : κ × ℕ)
    (hpair : PairOn.ofCurrent (Z.scales.spacing 0) Z.runData.c.hG
        (W.2.dependenceSet (8 * Z.setting.cubeSystem.M)) z.backgroundConfig ∈
      W.productionNbhd b bs (z.term.backgroundField z.y))
    (hWn : (W.1 : ℕ) + 1 = z.n) (hW : F.IsDeviationSpecies W)
    (hp : p ∈ W.2.traversals Z.setting.cubeSystem.M) (hconn : Cubes.IsTouchConn W.2.domain)
    (hD : ∀ q ∈ F.productionSpace b bs W, q.1 ∈ F.domain W)
    (hhol : PairOn.HolomorphicOn G (W.productionNbhd b bs (1 : GField G Z.scales.size))
      (fun q ↦ F.insertion W q 0))
    (hcov : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) W.2.intervals (F.domain W)
      (fun q ↦ F.insertion W q 0))
    (hzero : F.insertion W PairOn.trivial 0 = 0)
    (hsize : F.productionSup b bs W + ‖F.subtracted W‖ₑ ≤ F.madeSize W) (hfin : F.madeSize W ≠ ⊤)
    (hcoeff : F.perInsertionCoeff W =
      Q.B₃ * (4 * (boxConstant : ℝ) + 3) * Z.setting.cubeSystem.M / R *
        Real.exp (F.θ W) * (F.madeSize W).toReal) :
    Real.exp (F.θ W) * ‖F.toDressedLoopForm.insertionAt
        (Z.scales.spacing 0) Z.runData.c.hG z.y W‖ ≤
      F.perInsertionCoeff W * W.insertionDeviation p (z.term.backgroundField z.y) := by
  rw [W.mem_productionNbhd_iff hWn, ← z.backgroundConfig_eq] at hpair
  exact z.perInsertion_le_of_madeSize π F b bs ℓ s Q.a₀ Q.a₁ Q.B₃ R
    Q.orbit Q.cap Q.cutoff_le hB₃ Q.grid Q.separation hfit.block hfit.collar hδ hδa
    hR.pos hR.le_step hR.small hR.curvature hR.cap hZ hγ hreal W p hpair hWn hW hp hconn
    hD hhol hcov hzero hsize hfin hcoeff

end ParameterConstants.ChainRunSetting.TermField

end CoreLean.WilsonLoop
