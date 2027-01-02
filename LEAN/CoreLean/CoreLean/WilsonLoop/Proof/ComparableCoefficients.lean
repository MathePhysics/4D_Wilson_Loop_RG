module

public import CoreLean.WilsonLoop.Proof.ComparisonWeights
public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.FlowCoefficientDifference
public import CoreLean.WilsonLoop.Proof.HistoryPairRates
public import CoreLean.WilsonLoop.Proof.RunDensities

/-!
# The coefficients `β^c` at adjacent cutoffs — Supplement `eq:affine-two-runs`

The comparison of two runs of [WL] needs the coefficients `β^c` of the second family of the runs
with targets `(K, g)` and `(K + 1, g)` to be close. In the source this is a result (Supplement
`eq:affine-two-runs` with `lem:young-constants`), since both runs belong to one construction whose
regular terms are determined. The properties `HasDensities` and `HasFixedRunNumbers` of a
construction do not give it: they are conditions at each cutoff separately. This file states the
comparison as a property of a construction, and proves that the two properties are kept when two
constructions are alternated by the parity of the cutoff.

## Main definitions

* `ZeroCouplingSetting.WLConstruction.HasCoefficientComparisonAt`: the comparison of the
  coefficients `β^c` at the cutoffs `K` and `K + 1`, with given constants and weights.
* `CoefficientComparisonConstants`: the scales and constants, fixed before the couplings.
* `ZeroCouplingSetting.WLConstruction.HasComparableCoefficients`: with these constants, it holds for
  every coupling `g` and all large `K`.
* `ZeroCouplingSetting.WLConstruction.HasTwoRunPremise`: the premise of the two-run estimates, the
  densities, the fixed numbers and radii, and the comparison of the coefficients.
* `RGConstruction.EqAtCutoff`: two sets of data of a construction are equal at one cutoff.

## Main statements

* `HasCoefficientComparisonAt.abs_flowCoeff_succ_sub_le`: with a bound on the coefficients of the
  first family, a bound of the summands of [WL] `eq:coupling-differences`, each family with its own
  constant.
* `HasComparableCoefficients.tendsto_last`: the last coefficients of adjacent cutoffs approach each
  other.
* `HasTwoRunPremise.hasDensities_hasFixedNumbers`: the premise of the two-run estimates gives that
  of the estimates of one run.
* `RGConstruction.isWLConstruction_of_eqAtCutoff`: data which at every cutoff are equal to those of
  some construction of [WL] are those of a construction of [WL].
* `exists_alternate`: two constructions with the same constants can be alternated along any set of
  cutoffs, and the result keeps the densities and the fixed numbers.

## Implementation notes

`exists_alternate` alone does not show that a statement with the premise
`HasDensities ∧ HasFixedRunNumbers` is false: for this one needs two constructions with the premise
and with different coefficients, and their existence is not proved here.

## References

* [WL] `def:construction`, `thm:densities`, `eq:beta-definition`, `eq:coupling-differences`.
* Supplement `lem:affine-two-runs`, `eq:affine-two-runs`, `eq:comparison-scales`,
  `lem:young-constants`.
-/

@[expose] public section

noncomputable section

open Filter Finset

open scoped Topology

namespace CoreLean.WilsonLoop

variable {N L : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants}

/-! ### The comparison of the coefficients -/

/-- **The constants of the comparison of the coefficients `β^c`** of two runs (Supplement
`eq:affine-two-runs`, `eq:comparison-scales`, `lem:young-constants`), for the constants `T` of the
terms. In the source they are fixed before the bound on the couplings. -/
structure CoefficientComparisonConstants (T : TermConstants) where
  /-- The exponents of the comparison, with `a_* = (κ₀ - 4) / 2`. -/
  scales : ComparisonScales
  /-- The exponent `κ₀` is that of the `𝐑`-terms of the construction. -/
  scales_κ₀ : scales.κ₀ = T.κ₀
  /-- This gives `K^{1 - a_*} ≤ w_K`, which the sum over the orders below `J` needs. -/
  logPower_nonneg : 0 ≤ scales.logPower
  /-- The constant of `u_i ≤ Cu ĝ_i^{a_*}`. -/
  Cu : ℝ
  /-- The constant of `z_i ≤ Cz ĝ_i^{a_*}` below the order `J`. -/
  Cz : ℝ
  /-- The constant `C_δ` of Supplement `eq:affine-two-runs` for the second family. -/
  Cδ : ℝ
  /-- The constant of `z_i ≤ Z w_K` from the order `J` on. -/
  Z : ℝ
  /-- `0 ≤ Cu`. -/
  Cu_nonneg : 0 ≤ Cu
  /-- `0 ≤ Cz`. -/
  Cz_nonneg : 0 ≤ Cz
  /-- `0 ≤ Cδ`. -/
  Cδ_nonneg : 0 ≤ Cδ
  /-- `0 ≤ Z`. -/
  Z_nonneg : 0 ≤ Z

/-- There are exponents of Supplement `eq:comparison-scales` for every `κ₀ ≥ 13`, with
`α = 1 - 1 / (2 a_*)`. -/
instance : Nonempty (CoefficientComparisonConstants T) := by
  have hκ := T.thirteen_le_κ₀
  have hα : (T.κ₀ - 4)⁻¹ ≤ 9⁻¹ := inv_anti₀ (by norm_num) (by linarith)
  have hα₀ : 0 < (T.κ₀ - 4)⁻¹ := inv_pos.2 (by linarith)
  have hmul : (T.κ₀ - 4)⁻¹ * (T.κ₀ - 4) = 1 := inv_mul_cancel₀ (by linarith)
  exact ⟨{
    scales :=
      { κ₀ := T.κ₀
        α := 1 - (T.κ₀ - 4)⁻¹
        logPower := 0
        α_pos := by linarith
        α_lt_one := by linarith
        sub_one_lt_mul := by linarith
        one_sub_add_two_mul_lt := by linarith }
    scales_κ₀ := rfl
    logPower_nonneg := le_rfl
    Cu := 0, Cz := 0, Cδ := 0, Z := 0
    Cu_nonneg := le_rfl, Cz_nonneg := le_rfl, Cδ_nonneg := le_rfl, Z_nonneg := le_rfl }⟩

namespace ZeroCouplingSetting.WLConstruction

/-- **The comparison of the coefficients `β^c` at the cutoffs `K` and `K + 1`** (Supplement
`eq:affine-two-runs` for the second family, with the bounds of `lem:young-constants`), for the
coupling `g`, the scales `S`, the constants `Cu`, `Cz`, `Cδ`, `Z`, the order `J` and the weights
`u`, `z` (the `z^pol` of the source). The couplings `ĝ_i = ĝ(K - i)` are the reference couplings of
the tube of the target, and `w_K = Λ K^{1 - a_*}` is `S.comparisonRate K` (`eq:comparison-scales`).
-/
structure HasCoefficientComparisonAt (w : P.WLConstruction T) {g : ℝ} (hg : 0 < g)
    (hle : g ≤ w.PC.γ₀) (S : ComparisonScales) (Cu Cz Cδ Z : ℝ) (K J : ℕ) (u z : ℕ → ℝ) :
    Prop where
  /-- The order `J` is in the first half of the run. -/
  two_mul_le : 2 * J ≤ K
  /-- `0 ≤ u_i ≤ Cu ĝ_i^{a_*}` through order `K`, and `0 ≤ z_i ≤ Cz ĝ_i^{a_*}` below `J`. -/
  secondBounds : HasSecondComparisonBounds
    (fun i ↦ (ConstructionConstants.tube hg hle).ref (K - i)) J K S.aStar Cu Cz u z
  /-- The errors on the fixed tests are nonnegative from `J` on. -/
  late_nonneg : ∀ i ∈ Icc J K, 0 ≤ z i
  /-- `z_i ≤ Z w_K` from `J` on (`lem:young-constants`). -/
  late_le : ∀ i ∈ Icc J K, z i ≤ Z * S.comparisonRate K
  /-- The coefficient of step `i + 1` of run B and that of step `i` of run A, each on its own
  history. -/
  abs_sub_le : ∀ i ∈ Ioc 0 K,
    |w.βc (K + 1) g i (w.rg.invSq (K + 1) g) - w.βc K g (i - 1) (w.rg.invSq K g)| ≤
      Cδ * (u i * z i)

/-- **The coefficients `β^c` at adjacent cutoffs are close**, at the rate of Supplement
`eq:affine-two-runs` and `lem:young-constants`: for every coupling `g` of a target the comparison
`HasCoefficientComparisonAt` holds with the constants `cβ` for all large `K`. How large may depend
on `g`; the order `J` and the weights may depend on `g` and `K`. The constants are an argument, so
that a statement can fix them before `γ_♯`, `γ`, the construction and `g`, as the source does.

In the source this is a result, proved by the induction which compares the two runs. Here it is a
property of a construction: a premise of the two-run estimates
(`exists_eventually_hasStoppedComparisons_of_hasDensities`) and a part of the open existence
statement `exists_isWLConstruction_hasDensities_of_window`. It does not follow from the clauses of
`HasDensities` and `HasFixedRunNumbers` by themselves: these are conditions at each cutoff
separately, and `exists_alternate` alternates two constructions which have them by the parity of the
cutoff. By `HasComparableCoefficients.tendsto_last` the alternation has the present property only if
the last coefficients of the two constructions approach each other.

`HasSecondCoeffComparison` is a different form of the same comparison: it holds at every cutoff, and
asks of the weights only that their sums are summable in `K`. Here `K` is large, and the rate is
fixed. -/
def HasComparableCoefficients (w : P.WLConstruction T) (cβ : CoefficientComparisonConstants T) :
    Prop :=
  ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.PC.γ₀), ∀ᶠ K : ℕ in atTop, ∃ (J : ℕ) (u z : ℕ → ℝ),
    w.HasCoefficientComparisonAt hg hle cβ.scales cβ.Cu cβ.Cz cβ.Cδ cβ.Z K J u z

/-- **The premise of the estimates which compare the runs at two cutoffs** ([WL] `thm:densities`,
`lem:shared-parameters`(i), `sec:cauchy-proof`; Supplement `eq:affine-two-runs`): the construction
has the densities of the Core at the constants `K` and the numbers `p.core` (`HasDensities`), the
numbers and radii `p` on every tube setting (`HasFixedRunNumbers`), and comparable coefficients
`β^c` at adjacent cutoffs with the constants `cβ` (`HasComparableCoefficients`).

The two-run estimates assume it for every `cβ`, under `ForallWLConstructionsBelow`, and the open
existence statement `exists_isWLConstruction_hasDensities_of_window` supplies it. The estimates of
one run assume only a part of it (`HasTwoRunPremise.hasDensities_hasFixedNumbers`). -/
def HasTwoRunPremise (w : P.WLConstruction T) (K : DensityConstructionConstants)
    (p : FixedNumbers G L) (cβ : CoefficientComparisonConstants T) : Prop :=
  (w.HasDensities K p.core ∧ w.HasFixedRunNumbers K p) ∧ w.HasComparableCoefficients cβ

variable {w : P.WLConstruction T} {g : ℝ}

namespace HasTwoRunPremise

variable {K : DensityConstructionConstants} {p : FixedNumbers G L}
  {cβ : CoefficientComparisonConstants T}

theorem hasDensities (h : w.HasTwoRunPremise K p cβ) : w.HasDensities K p.core := h.1.1

theorem hasFixedRunNumbers (h : w.HasTwoRunPremise K p cβ) : w.HasFixedRunNumbers K p := h.1.2

theorem hasComparableCoefficients (h : w.HasTwoRunPremise K p cβ) :
    w.HasComparableCoefficients cβ :=
  h.2

/-- The premise of the two-run estimates gives that of the estimates of one run: the densities and
the numbers `K_m`, `a_⋆`, `s`, `M₀`, without the radii and the comparison of the coefficients. -/
theorem hasDensities_hasFixedNumbers (h : w.HasTwoRunPremise K p cβ) :
    w.HasDensities K p.core ∧ w.HasFixedNumbers p :=
  ⟨h.hasDensities, h.hasFixedRunNumbers.hasFixedNumbers⟩

end HasTwoRunPremise

namespace HasCoefficientComparisonAt

variable {S : ComparisonScales} {Cu Cz Cδ Z : ℝ} {K J : ℕ} {u z : ℕ → ℝ}

/-- **Supplement `eq:affine-two-runs` for the sum of the two families**: the bounds of the two
families add up, each with its own constant. The comparison `h₁` of the coefficients of the first
family on the two histories, at the thresholds of the two runs, is assumed here (expected from
Supplement `eq:affine-two-runs` with `F_i = C_δ E₀ e_i`).

The constant `Cδ` of the clause bounds the second family only. The constant which
`eq:coupling-smallness` makes small is that of the first family, here inside `F` (`C_δ E₀` in the
source, where one `C_δ` multiplies both families). With `HasSecondComparisonBounds.const_mul` the
constant `Cδ` goes into the weights `u_i`, and the bound has the form which
`exists_abs_invSq_succ_sub_le_of_secondBounds` assumes. -/
theorem abs_flowCoeff_succ_sub_le {hg : 0 < g} (hle : g ≤ w.rg.constants.γ₀)
    (h : w.HasCoefficientComparisonAt hg (w.le_γ₀ hle) S Cu Cz Cδ Z K J u z) {F : ℕ → ℝ}
    (h₁ : ∀ i ∈ Ioc 0 K,
      |P.historyStepBeta
          (w.PC.tubeThreshold (ConstructionConstants.tube hg (w.le_γ₀ hle)) (K + 1)) i
          (w.rg.invSq (K + 1) g) -
        P.historyStepBeta (w.PC.tubeThreshold (ConstructionConstants.tube hg (w.le_γ₀ hle)) K)
          (i - 1) (w.rg.invSq K g)| ≤ F i) :
    ∀ i ∈ Ioc 0 K,
      |w.flowCoeff hg hle (K + 1) i (w.rg.invSq (K + 1) g) -
        w.flowCoeff hg hle K (i - 1) (w.rg.invSq K g)| ≤ F i + Cδ * (u i * z i) :=
  fun i hi ↦ w.abs_flowCoeff_succ_sub_le_add hg hle (h₁ i hi) (h.abs_sub_le i hi)

/-- The last coefficients `β^c` of the cutoffs `K` and `K + 1` differ by at most a multiple of
`w_K` (Supplement `eq:affine-two-runs`, `lem:young-constants` at the order `K`). -/
theorem abs_last_sub_le {hg : 0 < g} {hle : g ≤ w.PC.γ₀}
    (h : w.HasCoefficientComparisonAt hg hle S Cu Cz Cδ Z K J u z) (hCu : 0 ≤ Cu) (hCδ : 0 ≤ Cδ)
    (hK : 0 < K) :
    |w.βc (K + 1) g K (w.rg.invSq (K + 1) g) - w.βc K g (K - 1) (w.rg.invSq K g)| ≤
      Cδ * (Cu * (ConstructionConstants.tube hg hle).ref 0 ^ S.aStar * Z) * S.comparisonRate K := by
  have hJK : K ∈ Icc J K := mem_Icc.2 ⟨by have := h.two_mul_le; omega, le_rfl⟩
  have hu := h.secondBounds.second_le K le_rfl
  rw [Nat.sub_self] at hu
  have href := Real.rpow_nonneg ((ConstructionConstants.tube hg hle).ref_pos 0).le S.aStar
  calc _ ≤ Cδ * (u K * z K) := h.abs_sub_le K (mem_Ioc.2 ⟨hK, le_rfl⟩)
    _ ≤ Cδ * ((Cu * (ConstructionConstants.tube hg hle).ref 0 ^ S.aStar) *
          (Z * S.comparisonRate K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hu (h.late_le K hJK) (h.late_nonneg K hJK)
          (mul_nonneg hCu href)) hCδ
    _ = _ := by ring

end HasCoefficientComparisonAt

/-- **The last coefficients `β^c` of adjacent cutoffs approach each other** (Supplement
`eq:affine-two-runs`, `lem:young-constants` at the order `K`). So the alternation of two
constructions by the parity of the cutoff (`exists_alternate`) does not have comparable coefficients
if their last coefficients stay apart. -/
theorem HasComparableCoefficients.tendsto_last {cβ : CoefficientComparisonConstants T}
    (h : w.HasComparableCoefficients cβ) (hg : 0 < g) (hle : g ≤ w.PC.γ₀) :
    Tendsto (fun K ↦ w.βc (K + 1) g K (w.rg.invSq (K + 1) g) -
      w.βc K g (K - 1) (w.rg.invSq K g)) atTop (𝓝 0) := by
  have h₀ := cβ.scales.tendsto_comparisonRate.const_mul
    (cβ.Cδ * (cβ.Cu * (ConstructionConstants.tube hg hle).ref 0 ^ cβ.scales.aStar * cβ.Z))
  rw [mul_zero] at h₀
  refine squeeze_zero_norm' ?_ h₀
  filter_upwards [h g hg hle, eventually_gt_atTop 0] with K ⟨_, _, _, hX⟩ hK0
  exact hX.abs_last_sub_le cβ.Cu_nonneg cβ.Cδ_nonneg hK0

end ZeroCouplingSetting.WLConstruction

/-! ### A construction is a condition at each cutoff separately -/

namespace RGConstruction

variable {PC : ParameterConstants L}

/-- **The data of two constructions of [WL] are equal at the cutoff `K`** ([WL]
`def:construction`): the running couplings, the step coefficients, the coefficients `β^c` and the
run data on the tube settings of this cutoff. -/
structure EqAtCutoff (rg rg₀ : RGConstruction G L) (βc β₀ : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ)
    (𝔇 𝔇₀ : PC.RunFamily G) (K : ℕ) : Prop where
  /-- The running couplings are equal. -/
  runningCoupling_eq : rg.runningCoupling K = rg₀.runningCoupling K
  /-- The step coefficients per traversal are equal. -/
  stepMass_eq : rg.stepMass K = rg₀.stepMass K
  /-- The step coefficients per corner are equal. -/
  stepCorner_eq : rg.stepCorner K = rg₀.stepCorner K
  /-- The coefficients of the second family are equal. -/
  βc_eq : βc K = β₀ K
  /-- The run data on the tube settings of the cutoff are equal. -/
  runData_eq : ∀ S : PC.TubeSetting, S.K = K → 𝔇.runData S = 𝔇₀.runData S

variable {rg rg₀ : RGConstruction G L} {βc β₀ : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ} {𝔇 𝔇₀ : PC.RunFamily G}
  {K : ℕ}

namespace EqAtCutoff

omit [NeZero L] in
/-- The inverse squared couplings of [WL] `def:construction` are equal. -/
theorem invSq_eq (h : EqAtCutoff rg rg₀ βc β₀ 𝔇 𝔇₀ K) : rg.invSq K = rg₀.invSq K := by
  funext g k
  simp only [invSq, h.runningCoupling_eq]

omit [NeZero L] in
/-- The coefficients of the flow of [WL] `def:construction` are equal. -/
theorem flowCoeff_eq (h : EqAtCutoff rg rg₀ βc β₀ 𝔇 𝔇₀ K) (P : ZeroCouplingSetting G L)
    (tube : Tube PC.toTubeClass) : PC.flowCoeff P βc tube K = PC.flowCoeff P β₀ tube K := by
  funext k x
  simp only [ParameterConstants.flowCoeff, h.βc_eq]

omit [NeZero L] in
/-- The runs of a tube at the cutoff are equal, for the same coefficients and history. -/
theorem chainRun_eq (h : EqAtCutoff rg rg₀ βc β₀ 𝔇 𝔇₀ K) (tube : Tube PC.toTubeClass)
    (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : 𝔇.chainRun tube K β x = 𝔇₀.chainRun tube K β x := by
  simp only [ParameterConstants.RunFamily.chainRun, ParameterConstants.ChainRun.mk.injEq, true_and]
  exact funext fun S ↦ h.runData_eq S.1 S.2.2

/-- **The recovery of the step factors** ([WL] `eq:recover-step`) passes between constructions with
the same stopping index and equal data at the cutoff. -/
theorem hasRunRecoveredStepFactorsAt (h : EqAtCutoff rg rg₀ βc β₀ 𝔇 𝔇₀ K)
    (hj : rg.stoppingIndex = rg₀.stoppingIndex) {tube : Tube PC.toTubeClass}
    {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {q n : ℕ} [NeZero n] {C : Loop n} {π : Irrep G}
    (H : rg₀.HasRunRecoveredStepFactorsAt (𝔇₀.chainRun tube K β x) q C π) :
    rg.HasRunRecoveredStepFactorsAt (𝔇.chainRun tube K β x) q C π := by
  rw [h.chainRun_eq, hasRunRecoveredStepFactorsAt_iff, hj]
  intro hl j hjK
  have hl' : rg₀.IsLevelChainLoopAt tube K q n :=
    ⟨by simpa only [IsChainLoopAt, hj] using hl.isChainLoopAt, hl.two_lt⟩
  simpa only [stepFactor, fineStepMass, h.stepMass_eq, h.stepCorner_eq] using
    H.stepFactor_eq hl' hjK

end EqAtCutoff

/-- **The conditions of a construction of [WL] are conditions at each cutoff separately** ([WL]
`def:construction`): if at every cutoff the data are equal to those of some construction of [WL],
which may change with the cutoff, they are the data of a construction. Common to all cutoffs are
only the constants (with the bound `γ_♯`, on which the threshold `q_♯` of `eq:level-threshold`
depends), the stopping index and the numbers `M_c` and `O` of the run data. -/
theorem isWLConstruction_of_eqAtCutoff
    (hj : rg.stoppingIndex = PC.stoppingData.stoppingIndex)
    (hO : ∃ (eMc : ℕ) (O : OldTestsConstants), ∀ S : PC.TubeSetting,
      (𝔇.runData S).HasPreCouplingNumbers P.K eMc O)
    (h : ∀ K, ∃ (rg₀ : RGConstruction G L) (β₀ : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ) (𝔇₀ : PC.RunFamily G),
      rg₀.IsWLConstruction PC T P β₀ 𝔇₀ ∧ rg.constants = rg₀.constants ∧
        EqAtCutoff rg rg₀ βc β₀ 𝔇 𝔇₀ K) :
    rg.IsWLConstruction PC T P βc 𝔇 := by
  -- A property of the run data on each tube setting passes from the given constructions.
  have run {p : ∀ S : PC.TubeSetting, RunData S.cubeSystem G → Prop}
      (hp : ∀ (𝔇₀ : PC.RunFamily G), 𝔇₀.HasTermBounds T → 𝔇₀.IsWLRun P → ∀ S, p S (𝔇₀.runData S))
      (S : PC.TubeSetting) : p S (𝔇.runData S) := by
    obtain ⟨_, _, 𝔇₀, h₀, -, e⟩ := h S.K
    rw [e.runData_eq S rfl]
    exact hp 𝔇₀ h₀.hasTermBounds h₀.isWLRun S
  obtain ⟨_, _, _, h₀, hc, -⟩ := h 0
  exact
    { exists_constants_eq := hc ▸ h₀.exists_constants_eq
      stoppingIndex_eq := hj
      A_eq := h₀.A_eq
      e_eq := h₀.e_eq
      κs_eq := h₀.κs_eq
      oneLoopWindow := h₀.oneLoopWindow
      Ec_γ_le_E₀ := h₀.Ec_γ_le_E₀
      exists_hasPreCouplingNumbers := hO
      isCollectedCoeff :=
        { isCausal := fun K g ↦ by
            obtain ⟨_, _, _, h, -, e⟩ := h K
            exact e.βc_eq ▸ h.isCollectedCoeff.isCausal K g
          continuousOn := fun K g hg hle k hk ↦ by
            obtain ⟨_, _, _, h, -, e⟩ := h K
            exact e.βc_eq ▸ h.isCollectedCoeff.continuousOn K g hg hle k hk
          abs_le := fun K g hg hle k hk ↦ by
            obtain ⟨_, _, _, h, -, e⟩ := h K
            exact e.βc_eq ▸ h.isCollectedCoeff.abs_le K g hg hle k hk }
      hasTermBounds :=
        { E₀_eq := run (p := fun _ d ↦ d.c.E₀ = T.E₀) fun _ a _ ↦ a.E₀_eq
          ᾱ₀_eq := run (p := fun _ d ↦ d.c.ᾱ₀ = T.ᾱ₀) fun _ a _ ↦ a.ᾱ₀_eq
          ᾱ₁_eq := run (p := fun _ d ↦ d.c.ᾱ₁ = T.ᾱ₁) fun _ a _ ↦ a.ᾱ₁_eq
          B₀_eq := run (p := fun _ d ↦ d.c.B₀ = T.B₀) fun _ a _ ↦ a.B₀_eq
          Ec_eq := run (p := fun S d ↦ ∀ j, d.c.Ec j = T.Ec (S.ref j)) fun _ a _ ↦ a.Ec_eq
          ϱ_eq := run (p := fun S d ↦ ∀ j, d.c.ϱ j = S.ref j ^ T.κ₀) fun _ a _ ↦ a.ϱ_eq }
      isWLRun :=
        { minimiser_eq := run (p := fun _ d ↦ (⟨d.c.r, d.c.minimiser⟩ :
              Σ r, MinimiserConstants G r L) = ⟨P.r, P.K⟩) fun _ _ a ↦ a.minimiser_eq
          usesMeanTransports := run (p := fun _ d ↦ d.c.historyTests.UsesMeanTransports)
            fun _ _ a ↦ a.usesMeanTransports
          isStepNumbers := run (p := fun S d ↦ ∀ x : ℕ → ℝ, S.tube.IsHistory S.K S.k x →
              ∀ n < S.k, d.IsStepNumbers (S.parameterSystem x).coupling n)
            fun _ _ a ↦ a.isStepNumbers
          width_eq := run (p := fun S d ↦ ∀ j, (d.op j).width = S.cubeSystem.freshWidth j)
            fun _ _ a ↦ a.width_eq
          hasCoreNumbers := run (p := fun _ d ↦ d.HasCoreNumbers) fun _ _ a ↦ a.hasCoreNumbers
          hasRegularHistories := run (p := fun S d ↦ S.HasRegularHistories d)
            fun _ _ a ↦ a.hasRegularHistories
          isOperationNumbers := run (p := fun S d ↦ S.Admits → S.IsOperationNumbers d)
            fun _ _ a ↦ a.isOperationNumbers
          isStageRoomNumbers := run (p := fun S d ↦ S.IsStageRoomNumbers d)
            fun _ _ a ↦ a.isStageRoomNumbers }
      runningCoupling_pos := fun g hg hle K k hk ↦ by
        obtain ⟨_, _, _, h, -, e⟩ := h K
        exact e.runningCoupling_eq ▸ h.runningCoupling_pos g hg hle K k hk
      runningCoupling_self := fun g hg hle K ↦ by
        obtain ⟨_, _, _, h, -, e⟩ := h K
        exact e.runningCoupling_eq ▸ h.runningCoupling_self g hg hle K
      isHistory := fun g hg hle K ↦ by
        obtain ⟨_, _, _, h, -, e⟩ := h K
        exact e.invSq_eq ▸ h.isHistory g hg hle K
      invSq_succ := fun g hg hle K k hk ↦ by
        obtain ⟨_, _, _, h, -, e⟩ := h K
        rw [e.invSq_eq, e.flowCoeff_eq]
        exact h.invSq_succ g hg hle K k hk
      hasRunRecoveredStepFactorsAt := fun g hg hle Λ hΛ hL K q n _ C π hC hq ↦ by
        obtain ⟨_, _, _, h, hc, e⟩ := h K
        rw [e.invSq_eq, e.flowCoeff_eq]
        exact e.hasRunRecoveredStepFactorsAt (hj.trans h.stoppingIndex_eq.symm)
          (h.hasRunRecoveredStepFactorsAt g hg hle Λ hΛ hL K q n C π hC (hc ▸ hq)) }

end RGConstruction

/-! ### The alternation of two constructions -/

namespace ZeroCouplingSetting.WLConstruction

/-- **Two constructions of [WL] with the same constants can be alternated along any set `A` of
cutoffs** ([WL] `def:construction`, `thm:densities`), for instance by the parity of the cutoff:
there is a construction with the coefficients `β^c` and the running couplings of `w` at the cutoffs
in `A` and with those of `w'` at the others. If `w` and `w'` have the densities of the Core and the
fixed numbers, so has the alternation: these are conditions at each cutoff separately. So they do
not compare the coefficients of adjacent cutoffs, and the comparison of two runs needs a clause
such as `HasComparableCoefficients`. -/
theorem exists_alternate (A : ℕ → Prop) (w w' : P.WLConstruction T) (hPC : w'.PC = w.PC)
    (hγ : w'.γsharp = w.γsharp) (heM : w'.eMc = w.eMc) (hO : w'.O = w.O) (hHc : w'.Hc = w.Hc) :
    ∃ v : P.WLConstruction T, v.PC = w.PC ∧ v.γsharp = w.γsharp ∧ v.eMc = w.eMc ∧
      v.O = w.O ∧ v.Hc = w.Hc ∧
      (∀ K, A K → v.βc K = w.βc K ∧ v.rg.runningCoupling K = w.rg.runningCoupling K) ∧
      (∀ K, ¬ A K → v.βc K = w'.βc K ∧ v.rg.runningCoupling K = w'.rg.runningCoupling K) ∧
      ∀ (K : DensityConstructionConstants) (p : FixedNumbers G L),
        w.HasDensities K p.core ∧ w.HasFixedRunNumbers K p →
        w'.HasDensities K p.core ∧ w'.HasFixedRunNumbers K p →
        v.HasDensities K p.core ∧ v.HasFixedRunNumbers K p := by
  classical
  obtain ⟨PC, βc, 𝔇, rg, hw, γs, hc, eMc, O, hpre, Hc, hpl⟩ := w
  obtain ⟨PC', βc', 𝔇', rg', hw', γs', hc', eMc', O', hpre', Hc', hpl'⟩ := w'
  dsimp only at hPC hγ heM hO hHc
  subst hPC hγ heM hO hHc
  -- The data of `w` at the cutoffs in `A`, and those of `w'` at the others.
  let D : PC'.RunFamily G :=
    { runData := fun S ↦ if A S.K then 𝔇.runData S else 𝔇'.runData S
      isRunData := fun S ↦ by split_ifs; exacts [𝔇.isRunData S, 𝔇'.isRunData S] }
  let b : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ := fun K ↦ if A K then βc K else βc' K
  let r : RGConstruction G L :=
    { rg with
      runningCoupling := fun K ↦ if A K then rg.runningCoupling K else rg'.runningCoupling K
      stepMass := fun K ↦ if A K then rg.stepMass K else rg'.stepMass K
      stepCorner := fun K ↦ if A K then rg.stepCorner K else rg'.stepCorner K }
  have eq_left (K : ℕ) (h : A K) : RGConstruction.EqAtCutoff r rg b βc D 𝔇 K :=
    ⟨ite_eq_left h, ite_eq_left h, ite_eq_left h, ite_eq_left h,
      fun S hS ↦ ite_eq_left (hS ▸ h)⟩
  have eq_right (K : ℕ) (h : ¬ A K) : RGConstruction.EqAtCutoff r rg' b βc' D 𝔇' K :=
    ⟨ite_eq_right h, ite_eq_right h, ite_eq_right h, ite_eq_right h,
      fun S hS ↦ ite_eq_right (hS ▸ h)⟩
  have all {p : ∀ S : PC'.TubeSetting, RunData S.cubeSystem G → Prop}
      (h : ∀ S, p S (𝔇.runData S)) (h' : ∀ S, p S (𝔇'.runData S)) (S) : p S (D.runData S) := by
    by_cases hS : A S.K
    · exact (eq_left _ hS).runData_eq S rfl ▸ h S
    · exact (eq_right _ hS).runData_eq S rfl ▸ h' S
  have hpreD := all (p := fun _ d ↦ d.HasPreCouplingNumbers P.K eMc' O') hpre hpre'
  have hW : r.IsWLConstruction PC' T P b D :=
    RGConstruction.isWLConstruction_of_eqAtCutoff hw.stoppingIndex_eq ⟨eMc', O', hpreD⟩
      fun K ↦ by
        by_cases h : A K
        · exact ⟨rg, βc, 𝔇, hw, rfl, eq_left K h⟩
        · exact ⟨rg', βc', 𝔇', hw', hc.trans hc'.symm, eq_right K h⟩
  refine ⟨⟨PC', b, D, r, hW, γs', hc, eMc', O', hpreD, Hc',
      all (p := fun S d ↦ S.HasPlaquetteHistories d Hc') hpl hpl'⟩, rfl, rfl, rfl, rfl, rfl,
    fun K h ↦ ⟨(eq_left K h).βc_eq, (eq_left K h).runningCoupling_eq⟩,
    fun K h ↦ ⟨(eq_right K h).βc_eq, (eq_right K h).runningCoupling_eq⟩, ?_⟩
  rintro K p ⟨h, hn⟩ ⟨h', hn'⟩
  refine ⟨⟨all (p := fun S d ↦ d.c.IsConstructionConstants K S.ref) h.isConstructionConstants
      h'.isConstructionConstants, fun g hg hle S hS hA x hx ↦ ?_⟩,
    ⟨all (p := fun _ d ↦ d.HasFixedNumbers p) hn.hasFixedNumbers hn'.hasFixedNumbers,
      all (p := fun S d ↦ S.HasFixedRadii d K p) hn.hasFixedRadii hn'.hasFixedRadii⟩⟩
  by_cases hK : A S.K
  · simpa only [IsCoreRun, (eq_left _ hK).βc_eq, (eq_left _ hK).runData_eq S rfl] using
      h.exists_isCoreRun g hg hle S hS hA x hx
  · simpa only [IsCoreRun, (eq_right _ hK).βc_eq, (eq_right _ hK).runData_eq S rfl] using
      h'.exists_isCoreRun g hg hle S hS hA x hx

end ZeroCouplingSetting.WLConstruction

end CoreLean.WilsonLoop
