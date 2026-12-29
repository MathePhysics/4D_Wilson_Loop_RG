module

public import CoreLean.WilsonLoop.Core.GaussianNormalisationReparam
public import CoreLean.WilsonLoop.Core.MeanTransport
public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.WilsonLoop.Core.Polarisation
public import CoreLean.WilsonLoop.Core.TorusBackgroundSetting
public import CoreLean.WilsonLoop.Core.TorusChain

/-!
# The coefficients `b_{k+1}` at zero coupling

[WL] splits the coefficient `β_{k+1}` of the step `k + 1` into the part `b_{k+1}` of order zero in
the couplings and the part of the fluctuation integral proper (`eq:beta-split`):
`b_{k+1} = lim_m β(𝐄^{(k+1)}_{0,m})`, the limit along the chain `𝔗_∞` of the tori of the periods
`2L^m u` of the polarisation coefficients (`eq:polarisation-coefficient`) of the family of order
zero.  By [WL] `lem:zero-coupling-family` the moment of that family on a torus is the coefficient
of the function

`F_m(B) = log Z^{(k)}_{𝕋_m}(U_{k+1}(e^{iB}))`

of the unit fields `B` of `T^{(k+1)}` near `0`, with the Gaussian normalisation `Z^{(k)}` of
`eq:gaussian-normalisation` and the minimal configuration `U_{k+1}(e^{iB})` of the data `e^{iB}` in
the axial gauge (Core `eq:moved-minimiser` at the trivial base, `def:polarisation`).  This file
*defines* `b_{k+1}` that way, from `gaussianNormalisation`, `DomainSeq.stepBackground` and
`polarisationBeta`, and states the results of [WL] about it.

## Main definitions

* `CoreLean.WilsonLoop.Data.expMul hG B V₀`: the data `V_B = e^{iB} V₀` of Core
  `thm:background-field`; `Data.expLayer hG j B`: the data `e^{iB}` on the layer `j` alone.
* `CoreLean.WilsonLoop.DomainSeq.movedMinimiser`: the minimal configuration `U(B)` for the data
  `V_B` in the axial gauge (Core `eq:moved-minimiser`), for any sequence of domains and base data.
* `CoreLean.WilsonLoop.torusMovedMinimiser`: its case `U_{n+1}(e^{iB})` at the trivial base on the
  torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{n+1}`, for the mean transports (Core `def:polarisation`).
* `CoreLean.WilsonLoop.zeroCouplingFunction`: `B ↦ log Z^{(n)}(U_{n+1}(e^{iB}))`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting G L`: the numbers of the construction which the
  objects above take (`r_G`, the numbers of `thm:minimiser`, `M = L^e`, `R`), with the conditions
  of the setting of a step; `ZeroCouplingSetting.regime G L`: the filter of the settings with
  `a^v_1` small and `M` large.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelTorus`: the torus sequence
  `𝕋 = Ω_1 = ⋯ = Ω_{j+1}` of the level `j + 1 ≤ n + 1` on the torus `𝕋_m` of the chain for the step
  `n + 1`; `chainTorus` is that of the last level.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelMinimiser`,
  `CoreLean.WilsonLoop.ZeroCouplingSetting.levelNormalisation`,
  `CoreLean.WilsonLoop.ZeroCouplingSetting.levelUnitData`,
  `CoreLean.WilsonLoop.ZeroCouplingSetting.levelSets`: on the torus `𝕋_m` of the chain for the step
  `n + 1`, at every level `j + 1 ≤ n + 1`, the moved minimiser `U_{j+1}(e^{iB})`, the normalisation
  `Z^{(j)}`, the data of the form of the step at a configuration, and their sets `𝖼(𝕋)`, `𝖻^*(𝕋)`,
  which do not depend on the configuration (`levelUnitData_sets`); `chainMinimiser` is the moved
  minimiser of the last level `j = n`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelMinimiserField`: `U_{j+1}(e^{iB})` as a gauge field
  (`toConfig_levelMinimiserField`); `chainMinimiserField` is that of the last level.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelFunction`: the functional
  `B ↦ log Z^{(j)}(U_{j+1}(e^{iB}))` of the level `j + 1`; `chainFunction` (`F_m`) is the last.
* `CoreLean.WilsonLoop.zeroCouplingMoment P n m`: `β(F_m)`, the polarisation coefficient of the
  function on `𝕋_m`.
* `CoreLean.WilsonLoop.zeroCouplingCoeff P n`: **`b_{n+1}`**, the limit of the moments.

## Main statements

* `CoreLean.WilsonLoop.ZeroCouplingSetting.eventually_regime_iff`,
  `CoreLean.WilsonLoop.ZeroCouplingSetting.regime_neBot`: what `∀ᶠ P in regime G L` says, and the
  existence of settings (`exists_isMinimalOrbit`).
* `CoreLean.WilsonLoop.ZeroCouplingSetting.exists_minimiserThresholds_regime`: the existence of
  settings whose numbers of `thm:minimiser` are beyond given thresholds.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.admitsStep_chainScales`: every torus of the chain of a
  setting admits the step.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.fitsBlock_chainScales`: on every torus of the chain,
  the sequences of domains fit the numbers of `thm:minimiser` of the setting.
* `CoreLean.WilsonLoop.DomainSeq.movedMinimiser_one_zero`,
  `CoreLean.WilsonLoop.torusMovedMinimiser_zero`,
  `CoreLean.WilsonLoop.ZeroCouplingSetting.levelMinimiserField_zero`,
  `CoreLean.WilsonLoop.ZeroCouplingSetting.levelMinimiser_zero`: `U(0) = U_0 = 1` at the trivial
  base (Core `eq:moved-minimiser`, `def:polarisation`).
* `CoreLean.WilsonLoop.DomainSeq.coarse_stepCoordinateSets_torus`: on the torus sequence the bonds
  `𝖼(𝕋)` of the step are all the bonds of `T^{(n+1)}`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelNormalisation_eq`: the closed form
  `Z^{(j)} = ∏_c |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA` on the tori of the chain, in a real setting.
* `CoreLean.WilsonLoop.zeroCouplingFunction_congr_params`, `zeroCouplingMoment_congr`,
  `zeroCouplingCoeff_congr`: `F_m`, its moments and `b` do not depend on the block size `L^e` and
  the separation `R` of the setting ([WL] `eq:beta-split`).
* `CoreLean.WilsonLoop.zeroCouplingMoment_eq`, `zeroCouplingCoeff_eq`,
  `eventuallyConst_zeroCouplingCoeff`: for a connected group the moments and `b` do not depend on
  the setting at all ([WL] `eq:beta-split`).

The statements below are proved at every level `j + 1 ≤ n + 1` of the torus of the step `n + 1`,
those about `F_m` being their last level.  That `Z^{(j)}(U_{j+1}(e^{iB})) > 0` for `B` near `0`
(`eventually_pos_gaussianNormalisation_torusMovedMinimiser`), so that the logarithm in the
functional of the level is that of a positive number, is in `Core/ZeroCouplingStep.lean`; that the
functionals of the levels are analytic at `0` (`analyticAt_levelFunction`,
`analyticAt_zeroCouplingFunction`), in `Core/ZeroCouplingAnalytic.lean`; their symmetries (the
constant gauge transformations and the lattice symmetries of `T^{(j+1)}`,
`levelFunction_comp_adField`, `levelFunction_comp_latticeSymm`), in
`Core/ZeroCouplingCovariance.lean`; the limit of the moments and its rate ([WL]
`lem:infinite-volume`(iii), `exists_abs_levelMoment_sub_zeroCouplingCoeff_le`,
`tendsto_zeroCouplingMoment`), in `Core/ZeroCouplingLimit.lean`; the one-loop window ([WL]
`thm:one-loop-window`, `exists_abs_sum_zeroCouplingCoeff_sub_le`), in `Core/OneLoopWindow.lean`.

## Implementation notes

* **The chain.**  The tori of the chain are `Scales.torusChain` (`Core/TorusChain.lean`): the
  scales of `𝕋_m` with `k = n + 1` steps, shifted in `m`, which does not change the limit.
* **The levels.**  The objects of the steps `j + 1 ≤ n + 1` live on the torus `𝕋_m` of the step
  `n + 1`, as in the proof of Supplement `S-prop:gaussian-total`, which reads the polarisations of
  all the levels on the same torus; the objects of the step `n + 1` are the last level.  The
  objects (`levelMinimiser`, `levelNormalisation`, `levelUnitData`, `levelSets`) take the level as
  `(j : ℕ) (hj : j ≤ n)`, as the general objects (`torusMovedMinimiser`, `gaussianNormalisation`)
  do, so that the last level is `n le_rfl` on the nose; the functional `levelFunction` takes
  `j : Fin (n + 1)`, the index of the sums over the levels (`gaussianTotal`).
* **The axial gauge.**  The Core takes `U(B)` in the axial gauge of the base configuration `U_0`;
  here it is the minimiser in the axial gauge of a transport rule (`DomainSeq.stepBackground`).  The
  two agree at the trivial base `U_0 = 1` with the mean rule, the case of `def:polarisation` used
  here.
* **The setting.**  The Lean objects take the numbers of the construction, which [WL] fixes once:
  the radius `r_G`, the numbers of `thm:minimiser` (`MinimiserConstants`), the block size `L^e`
  and the separation `R`; the transport rule is the mean rule of the step
  (`TransportRule.mean`).  [WL] says that `b_{k+1}` is determined by `L`, `G`, the averages and
  `k`; that it does not depend on the setting is `eventuallyConst_zeroCouplingCoeff`.  The
  statements hold for the settings with `a^v_1` small and `M` large (`regime`), in the form of the
  statements about the steps (`StepPoint.blockSmallSteps`).
* **Total definitions.**  `F` is total: the minimiser is `1` off regular data, `Z = 0` off the
  regime where it is a Gaussian integral, and `log 0 = 0`.  The polarisation reads the germ of `F`
  at `0` only (`polarisation_congr`), so the statements about `F` are germs at `0`
  (`=ᶠ[𝓝 0]`, `AnalyticAt`).
* **The group.**  The statements at the trivial base (`DomainSeq.movedMinimiser_one_zero`,
  `torusMovedMinimiser_zero`, `ZeroCouplingSetting.levelMinimiser_zero`) do not assume the group
  connected.  The regime (`ZeroCouplingSetting.regime_neBot`) and
  `eventuallyConst_zeroCouplingCoeff` keep the Core's compact connected group (`sec:group`), as the
  typeclass `[ConnectedSpace G.carrier]`.

## References

* [WL] `def:construction`, `eq:beta-definition`, `eq:gaussian-normalisation`, `eq:beta-split`,
  `lem:zero-coupling-family`, `lem:infinite-volume`(iii), Section 4.1 (the chain `𝔗_∞`).
* Core, `eq:moved-minimiser`, `thm:background-field`, `def:polarisation`,
  `cor:infinite-volume-coefficient`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The data `e^{iB} V₀` and the moved minimiser -/

namespace Data

variable {G : GaugeGroup N} {S : Scales} (hG : G.LieInput)

/-- **The data `V_B = e^{iB} V₀`** (Core, `thm:background-field`: `V_B(c) = e^{iB(c)} V₀(c)`), for
a function `B` on the positive bonds of the lattices `T^{(j)}` with values in `𝔤`. -/
def expMul (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) (V₀ : Data G S) : Data G S :=
  fun j μ x ↦ LieSpace.expChart (B j (μ, x)) * V₀ j μ x

@[simp]
theorem expMul_apply (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) (V₀ : Data G S)
    (j : ℕ) (μ : Fin 4) (x : Site (S.cellNum j)) :
    expMul hG B V₀ j μ x = LieSpace.expChart (B j (μ, x)) * V₀ j μ x :=
  rfl

/-- The data of `B = 0` are the base data. -/
@[simp]
theorem expMul_zero (V₀ : Data G S) : expMul hG 0 V₀ = V₀ := by
  funext j μ x
  simp [expMul]

/-- **The data `e^{iB}` on the layer `j`** at the trivial base: `V_B` for `V₀ = 1` and `B`
carried by the bonds of `T^{(j)}` (Core, `def:polarisation`). -/
def expLayer (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) : Data G S :=
  expMul hG (Pi.single j B) 1

/-- The data `e^{iB}` on the layer `j` carry `e^{iB}` on that layer and are trivial on the
others. -/
theorem expLayer_eq_ofLayer (j : ℕ) (B : Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    expLayer (S := S) hG j B = ofLayer j fun μ x ↦ LieSpace.expChart (B (μ, x)) := by
  funext i μ x
  rcases eq_or_ne i j with rfl | hi
  · simp [expLayer]
  · simp [expLayer, hi]

/-- The data of `B = 0` are trivial. -/
@[simp]
theorem expLayer_zero (j : ℕ) : expLayer (S := S) hG j 0 = 1 := by
  simp [expLayer]

end Data

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) [NeZero R]
  (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ)

/-- **The moved minimiser `U(B)`** (Core, `eq:moved-minimiser`, `thm:background-field`(iii)): the
minimal configuration of the torus for the data `V_B = e^{iB} V₀` in the axial gauge of the rule
`𝔱` (`stepBackground`, `Data.expMul`), with the numbers `a^v_0`, `a^v_1` of `thm:minimiser`.  By
`thm:background-field`(iii) it is the configuration of `thm:minimiser` for `V_B` in the axial
gauge; the Core takes the axial gauge of the base configuration `U_0`, which is the axial gauge
of the mean rule at the trivial base (`torusMovedMinimiser`). -/
def movedMinimiser (V₀ : Data G S) (B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG) :
    Config N S.size :=
  D.stepBackground hr hG 𝔱 a₀v a₁v (V₀.expMul hG B)

omit [NeZero N] [NeZero R] in
/-- At `B = 0` the moved minimiser is the minimiser of the base data. -/
@[simp]
theorem movedMinimiser_zero (V₀ : Data G S) :
    D.movedMinimiser hr hG 𝔱 a₀v a₁v V₀ 0 = D.stepBackground hr hG 𝔱 a₀v a₁v V₀ := by
  rw [movedMinimiser, Data.expMul_zero]

/-- **At `B = 0` and the trivial base the moved minimiser is trivial**, `U(0) = U_0 = 1` (Core,
`eq:moved-minimiser` at the trivial base `V₀ = U_0 = 1`, `def:polarisation`), for `2L ≤ RM`, the
minimal orbit of the torus, `a^v_0, a^v_1 ≥ 0`, and a rule which transports the trivial field
trivially, such as the mean rule (`TransportRule.mean_transportsOne`):
`DomainSeq.stepBackground_one`. -/
theorem movedMinimiser_one_zero (hRM : 2 * S.L ≤ R * S.L ^ e) {B₃ : ℝ}
    (H : MinimalOrbit hr D Finset.univ hG a₀v a₁v B₃) (ha₀ : 0 ≤ a₀v) (ha₁ : 0 ≤ a₁v)
    (h𝔱 : 𝔱.TransportsOne) :
    D.movedMinimiser hr hG 𝔱 a₀v a₁v 1 0 = 1 := by
  rw [movedMinimiser_zero]
  exact D.stepBackground_one hr hG 𝔱 a₀v a₁v hRM H ha₀ ha₁ h𝔱

end DomainSeq

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}

/-- **On the torus sequence the bonds `𝖼(𝕋)` of a step are all the bonds of `T^{(n+1)}`**: the
domain `Ω_{n+1}` of the torus sequence of an order `p ≥ n + 1` is the torus
(`DomainSeq.torus_Ω_of_le`), and every bond meets it (`Scales.bondsMeeting_univ`). -/
@[simp]
theorem coarse_stepCoordinateSets_torus {p : ℕ} {hp : p ≤ S.k} {n : ℕ} (hn : n + 1 ≤ S.k)
    (h : n + 1 ≤ p) : ((torus S e he R p hp).stepCoordinateSets n hn).coarse = Finset.univ := by
  rw [coarse_stepCoordinateSets, torus_Ω_of_le h, Scales.bondsMeeting_univ]

end DomainSeq

section Moved

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)
  (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **The moved minimiser `U_{n+1}(e^{iB})` at the trivial base on the torus** (Core,
`def:polarisation`; `eq:moved-minimiser` with `V₀ = 1`, `U_0 = 1`): `DomainSeq.movedMinimiser`
on the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{n+1}` (`DomainSeq.torus`) with the mean transports
(`TransportRule.mean`), for `B` on the bonds of the layer `Γ_{n+1} = T^{(n+1)}`. -/
def torusMovedMinimiser (B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) : Config N S.size :=
  (DomainSeq.torus S e he R (n + 1) hn).movedMinimiser hr hG (TransportRule.mean S hr hG) a₀v a₁v 1
    (Pi.single (n + 1) B)

omit [NeZero N] [NeZero R] in
/-- The moved minimiser at the trivial base is the minimiser of the torus for the data `e^{iB}`
of the layer `n + 1` (`Data.expLayer`). -/
theorem torusMovedMinimiser_eq (B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) :
    torusMovedMinimiser hr hG S e he R a₀v a₁v n hn B =
      (DomainSeq.torus S e he R (n + 1) hn).stepBackground hr hG (TransportRule.mean S hr hG)
        a₀v a₁v (Data.expLayer hG (n + 1) B) :=
  rfl

/-- **`U_{n+1}(e^{i0}) = 1`** (Core, `def:polarisation`, `eq:moved-minimiser` at `B = 0`, with `U_0
= id`): the moved minimiser of the torus at the trivial base is trivial at `B = 0`, for `2L ≤ RM`,
the minimal orbit of the torus and `a^v_0, a^v_1 ≥ 0` (`DomainSeq.movedMinimiser_one_zero` for the
mean rule). -/
theorem torusMovedMinimiser_zero (hRM : 2 * S.L ≤ R * S.L ^ e) {B₃ : ℝ}
    (H : MinimalOrbit hr (DomainSeq.torus S e he R (n + 1) hn) Finset.univ hG a₀v a₁v B₃)
    (ha₀ : 0 ≤ a₀v) (ha₁ : 0 ≤ a₁v) : torusMovedMinimiser hr hG S e he R a₀v a₁v n hn 0 = 1 := by
  rw [torusMovedMinimiser, Pi.single_zero]
  exact DomainSeq.movedMinimiser_one_zero hr _ hG _ a₀v a₁v hRM H ha₀ ha₁
    (TransportRule.mean_transportsOne hr hG)

/-- **The function `B ↦ log Z^{(n)}(U_{n+1}(e^{iB}))`** of the unit fields `B` of `T^{(n+1)}`
([WL] `lem:zero-coupling-family`, `eq:gaussian-normalisation`): its polarisation coefficient on a
torus is the moment `β(𝐄^{(n+1)}_0)` of the family of order zero.  It is the real logarithm of the
Gaussian normalisation (`gaussianNormalisation`), which is positive near `B = 0`
(`eventually_pos_gaussianNormalisation_torusMovedMinimiser`). -/
def zeroCouplingFunction (B : Fin 4 × Site (S.cellNum (n + 1)) → LieSpace hG) : ℝ :=
  Real.log (gaussianNormalisation hG S e he R r n hn
    (torusMovedMinimiser hr hG S e he R a₀v a₁v n hn B))

/-- **`B ↦ log Z^{(n)}(U_{n+1}(e^{iB}))` does not depend on the block size and the separation of
the torus sequence** (Core `def:polarisation`: the domains are the full torus): neither the
minimiser `U_{n+1}(e^{iB})` nor `Z^{(n)}` does (`gaussianNormalisation_congr_params`). -/
theorem zeroCouplingFunction_congr_params {e' R' : ℕ} [NeZero R'] (he' : e' ≤ S.mT) :
    zeroCouplingFunction hr hG S e he R a₀v a₁v n hn =
      zeroCouplingFunction hr hG S e' he' R' a₀v a₁v n hn := by
  funext B
  exact congrArg Real.log (gaussianNormalisation_congr_params hG S he he' (R' := R') r n hn _)

variable {S e R} in
/-- **The polarisation coefficient of `B ↦ log Z^{(n)}(U_{n+1}(e^{iB}))` on equal scales with
equal radii**: a congruence for the dependent arguments, the scales and the radius of the
logarithm. -/
theorem polarisationBeta_zeroCouplingFunction_congr {S' : Scales} (hS : S = S') {r' : ℝ}
    (hr' : G.IsLogRadius r') (hrr : r = r') (he' : e ≤ S'.mT) (hn' : n + 1 ≤ S'.k) :
    polarisationBeta (d := 2) (zeroCouplingFunction hr hG S e he R a₀v a₁v n hn) =
      polarisationBeta (d := 2) (zeroCouplingFunction hr' hG S' e he' R a₀v a₁v n hn') := by
  subst hS hrr
  rfl

end Moved

/-! ### The setting -/

variable [NeZero N]

/-- **The numbers of the construction which enter `b_{k+1}`** in Lean: an odd blocking factor
`L ≥ 49`, a logarithm radius `r_G`, numbers `K` of `thm:minimiser` (`MinimiserConstants`) at which
its conclusion holds (`IsMinimalOrbit`), and a block size `M = L^e` and a separation `R` of the
sequences of domains which fit `K` (`MinimiserConstants.Fits`, except the size of the torus, which
the chain makes large) with `R ≥ 27` (Core, `def:step-setting`).  The transport rule is the mean
rule.  [WL] fixes these numbers once for the construction; `b` does not depend on them
(`zeroCouplingCoeff_eq`).

The bound `L ≥ 49` is the Core's from `sec:cluster-expansion` on (`lem:activity-sum`), under
which it states `lem:pair-terms`; the Core assumes `L ≥ 28` from `sec:small-field` on, where the
walks are defined (`def:walk-cubes`, `lem:unit-local-field`); [WL]'s
`eq:blocking-factor-condition` takes `L ≥ 2^52`.  The Core's standing `L ≥ 3` (`def:lattices`)
follows (`three_le_L`). -/
structure ZeroCouplingSetting (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) where
  /-- The blocking factor is odd (Core, `def:lattices`). -/
  odd_L : Odd L
  /-- The blocking factor is at least `49` (Core, `lem:activity-sum`, from `sec:cluster-expansion`
  on). -/
  fortyNine_le_L : 49 ≤ L
  /-- The logarithm radius `r_G` of `lem:logarithm`, the radius of the averages. -/
  r : ℝ
  /-- `r` is a logarithm radius of `G` (`lem:logarithm`(ii)). -/
  isLogRadius : G.IsLogRadius r
  /-- The numbers `M₁`, `R₂`, `a^v_0`, `a^v_1`, `B₃` of `thm:minimiser`. -/
  K : MinimiserConstants G r L
  /-- The conclusion of `thm:minimiser` holds at the numbers `K` (`exists_isMinimalOrbit`). -/
  isMinimalOrbit : K.IsMinimalOrbit isLogRadius G.lieInput_of_compactSpace
  /-- The exponent of the block size `M = L^e` of the sequences of domains. -/
  e : ℕ
  /-- The separation `R` of the sequences of domains. -/
  R : ℕ
  /-- `R ≥ 27` (Core, `def:step-setting`). -/
  twentySeven_le_R : 27 ≤ R
  /-- The block size is at least `M₁` (`DomainSeq.FitsBlock`). -/
  eM₁_le : K.eM₁ ≤ e
  /-- `R M ≥ R₂ M₁` (`DomainSeq.FitsBlock`). -/
  R₂_mul_le : K.R₂ * L ^ K.eM₁ ≤ R * L ^ e

namespace ZeroCouplingSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L)

instance : NeZero P.R := ⟨by have := P.twentySeven_le_R; omega⟩

include P in
/-- The blocking factor is at least `28`, the bound of the walks (Core, `def:walk-cubes`,
`lem:unit-local-field`), which the proof of `lem:pair-terms`(i) uses. -/
theorem twentyEight_le_L : 28 ≤ L :=
  le_trans (by norm_num) P.fortyNine_le_L

include P in
/-- The blocking factor is at least `3` (Core, `def:lattices`). -/
theorem three_le_L : 3 ≤ L :=
  le_trans (by norm_num) P.fortyNine_le_L

/-- The scales of the torus `𝕋_m` of the chain for the step `n + 1` (`Scales.torusChain`). -/
abbrev chainScales (n m : ℕ) : Scales :=
  Scales.torusChain L P.odd_L P.three_le_L n P.e m

/-- **The torus sequence of the level `j + 1 ≤ n + 1`** on the torus `𝕋_m` of the chain for the
step `n + 1`: the sequence `𝕋 = Ω_1 = ⋯ = Ω_{j+1}`, `Ω_i = ∅` for `i > j + 1`, with the single
layer `Γ_{j+1} = T^{(j+1)}` (`DomainSeq.torus`), the block size `L^e` and the separation `R` of the
setting.  The moved minimiser `levelMinimiser` and the configuration in the Landau gauge of the
level are read on it; at `j = n` it is `chainTorus`. -/
abbrev levelTorus (n m j : ℕ) (hj : j ≤ n) :
    DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R :=
  DomainSeq.torus (P.chainScales n m) P.e Scales.le_mT_torusChain P.R (j + 1) (Nat.succ_le_succ hj)

/-- **The torus sequence of the step `n + 1`** on the torus `𝕋_m` of the chain: the sequence of the
last level (`levelTorus`), `𝕋 = Ω_1 = ⋯ = Ω_{n+1}` with the single layer `Γ_{n+1} = T^{(n+1)}`. -/
abbrev chainTorus (n m : ℕ) : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R :=
  P.levelTorus n m n le_rfl

/-- **`U_{j+1}(e^{iB})` at the level `j + 1 ≤ n + 1`** on the torus `𝕋_m` of the chain for the step
`n + 1` (`torusMovedMinimiser` with the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{j+1}`), at the numbers of
the setting, for the unit fields `B` of `T^{(j+1)}`.  At `j = n` it is `chainMinimiser`. -/
abbrev levelMinimiser (n m j : ℕ) (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Config N (P.chainScales n m).size :=
  torusMovedMinimiser P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ hj) B

/-- `U_{n+1}(e^{iB})` on the torus `𝕋_m` of the chain (`torusMovedMinimiser`), at the numbers of
the setting: the moved minimiser of the last level (`levelMinimiser`). -/
abbrev chainMinimiser (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Config N (P.chainScales n m).size :=
  P.levelMinimiser n m n le_rfl B

/-- **`U_{j+1}(e^{iB})` as a gauge field** of the fine lattice of the torus `𝕋_m` of the chain for
the step `n + 1`, at the level `j + 1 ≤ n + 1` (Core `def:polarisation`, `eq:moved-minimiser` at
the trivial base): `stepBackgroundField` of the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{j+1}` with the
mean rule, at the numbers of the setting and the data `e^{iB}` of the layer `j + 1`
(`Data.expLayer`).  Its configuration is `levelMinimiser` (`toConfig_levelMinimiserField`); the
statements about fields (their plaquettes, averages and logarithms) are read on it. -/
def levelMinimiserField (n m j : ℕ) (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    GField G (P.chainScales n m).size :=
  stepBackgroundField P.isLogRadius
    (P.levelTorus n m j hj) Finset.univ G.lieInput_of_compactSpace
    (TransportRule.mean (P.chainScales n m) P.isLogRadius G.lieInput_of_compactSpace)
    P.K.a₀v P.K.a₁v (Data.expLayer G.lieInput_of_compactSpace (j + 1) B)

/-- The configuration of `levelMinimiserField` is `levelMinimiser`. -/
@[simp]
theorem toConfig_levelMinimiserField (n m j : ℕ) (hj : j ≤ n)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    (P.levelMinimiserField n m j hj B).toConfig = P.levelMinimiser n m j hj B :=
  rfl

/-- **`U_{n+1}(e^{iB})` as a gauge field** on the torus `𝕋_m` of the chain for the step `n + 1`: the
field of the last level (`levelMinimiserField`), whose configuration is `chainMinimiser`. -/
abbrev chainMinimiserField (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    GField G (P.chainScales n m).size :=
  P.levelMinimiserField n m n le_rfl B

/-- The configuration of `chainMinimiserField` is `chainMinimiser`. -/
theorem toConfig_chainMinimiserField (n m : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    (P.chainMinimiserField n m B).toConfig = P.chainMinimiser n m B :=
  rfl

/-- **`Z^{(j)}` for `j ≤ n`** on the torus `𝕋_m` of the chain for the step `n + 1`
(`gaussianNormalisation`, [WL] `eq:gaussian-normalisation`), at the numbers of the setting: the
normalisation of the step from the scale `j` to `j + 1`, at a configuration of the fine lattice of
the torus.  At `j = n` it is the normalisation `Z^{(n)}` of `F_m` (`chainFunction`). -/
abbrev levelNormalisation (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) : ℝ :=
  gaussianNormalisation G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain
    P.R P.r j (Nat.succ_le_succ hj) U

/-- The data of the form of the unit lattice of the step `j ≤ n` on the torus `𝕋_m` of the chain at
a configuration `U` (`torusUnitData`), at the numbers of the setting: `Z^{(j)}(U)` is the Gaussian
normalisation of these data (`levelNormalisation`). -/
abbrev levelUnitData (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    UnitFormData N (P.chainScales n m).L ((P.chainScales n m).cellNum (j + 1)) :=
  torusUnitData G.lieInput_of_compactSpace (P.chainScales n m) P.e Scales.le_mT_torusChain P.R P.r
    j (Nat.succ_le_succ hj) U

/-- The sets of the coordinates of the step `j ≤ n` on the torus `𝕋_m` of the chain
(`DomainSeq.stepCoordinateSets`): the bonds `𝖼(𝕋)` of `T^{(j+1)}` and the star bonds `𝖻^*(𝕋)`.
They are the sets of the data of the form at every configuration (`levelUnitData_sets`). -/
abbrev levelSets (n m j : ℕ) (hj : j ≤ n) :
    CoordinateSets (P.chainScales n m).L ((P.chainScales n m).cellNum (j + 1)) :=
  (P.levelTorus n m j hj).stepCoordinateSets j (Nat.succ_le_succ hj)

/-- The sets of the data of the form do not depend on the configuration. -/
@[simp]
theorem levelUnitData_sets (n m j : ℕ) (hj : j ≤ n) (U : Config N (P.chainScales n m).size) :
    (P.levelUnitData n m j hj U).sets = P.levelSets n m j hj :=
  rfl

/-- **The closed form of `Z^{(j)}` on the torus `𝕋_m` of the chain** ([WL], the proof of
`lem:zero-coupling-family`; `gaussianNormalisation_eq`): in a real setting,
`Z^{(j)}(U) = ∏_{c ∈ 𝖼(𝕋)} |det(L q_c)|⁻¹ ∫ e^{-⟨A, Γ A⟩/2} dA`, with `Γ = C^* Δ^{(j)}(U) C` on the
functions on `𝖻^*(𝕋)` (the sets `levelSets`, `levelUnitData_sets`). -/
theorem levelNormalisation_eq {n m j : ℕ} {hj : j ≤ n} {U : Config N (P.chainScales n m).size}
    (hV : IsRealUnitAverage G P.r (P.chainScales n m).L (P.levelUnitData n m j hj U).config
      (P.levelSets n m j hj).coarse) :
    P.levelNormalisation n m j hj U =
      centralFactor G.lieInput_of_compactSpace P.r (P.chainScales n m).L
          (P.levelUnitData n m j hj U).config (P.levelSets n m j hj).coarse *
        ∫ x, Real.exp (-unitRealForm G.lieInput_of_compactSpace (P.levelUnitData n m j hj U)
          (P.levelSets n m j hj).starBonds x / 2) := by
  -- With the abbreviations folded, the unifier compares the two integrals by unfolding the sets
  -- of bonds and exceeds the recursion depth; on the unfolded terms the match is syntactic.
  rw [← levelUnitData_sets P n m j hj U]
  unfold levelNormalisation levelUnitData
  exact gaussianNormalisation_eq hV

/-- **`F_m`**: the function `B ↦ log Z^{(n)}(U_{n+1}(e^{iB}))` on the torus `𝕋_m` of the chain
(`zeroCouplingFunction`), at the numbers of the setting: the functional of the last level
(`levelFunction_last`). -/
abbrev chainFunction (n m : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      ℝ :=
  zeroCouplingFunction P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v n le_rfl

/-- **The functional of the level `j + 1`** on the torus `𝕋_m` of the chain for the step `n + 1`:
`f_{j+1}(B') = log Z^{(j)}(U_{j+1}(e^{iB'}))` for the unit fields `B'` of `T^{(j+1)}`
(`zeroCouplingFunction` on the same torus; Supplement `S-lem:level-lift`(iv) with
`F = log Z^{(j)}`).  It is `B' ↦ log Z^{(j)}(U_{j+1}(e^{iB'}))` with the objects of the level
(`levelFunction_apply`), and at `j = n` it is `F_m = chainFunction` (`levelFunction_last`).

As in the source (the proof of `S-prop:gaussian-total`: "`Π_j` the polarisation of the family
`𝐄^{(j)}_0` on `𝕋`"), the functional of the level `j + 1` lives on the torus `𝕋 = 𝕋_m` of the step
`n + 1`, whose top lattice is `T^{(n+1)}`; its symmetries and its analyticity are proved there at
every level (`levelFunction_comp_latticeSymm`, `analyticAt_levelFunction`).  Only the coefficient
`b_{j+1} = zeroCouplingCoeff P j` is defined on the chain of the step `j + 1`; the moments of the
levels are compared with it on every torus of every chain, with the rate of [WL]
`lem:infinite-volume`(iii), by `exists_abs_levelMoment_sub_zeroCouplingCoeff_le`. -/
def levelFunction (n m : ℕ) (j : Fin (n + 1)) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) →
      ℝ :=
  zeroCouplingFunction P.isLogRadius G.lieInput_of_compactSpace (P.chainScales n m) P.e
    Scales.le_mT_torusChain P.R P.K.a₀v P.K.a₁v j (Nat.succ_le_succ j.is_le)

theorem levelFunction_apply (n m : ℕ) (j : Fin (n + 1))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (j + 1)) → LieSpace G.lieInput_of_compactSpace) :
    P.levelFunction n m j B =
      Real.log (P.levelNormalisation n m j j.is_le (P.levelMinimiser n m j j.is_le B)) :=
  rfl

theorem levelFunction_last (n m : ℕ) : P.levelFunction n m (Fin.last n) = P.chainFunction n m :=
  rfl

/-- `2 B₃ a^v_1 > 0`. -/
theorem two_mul_B₃_mul_a₁v_pos : 0 < 2 * P.K.B₃ * P.K.a₁v :=
  mul_pos (mul_pos two_pos P.K.B₃_pos) P.K.a₁v_pos

/-- **Every torus of the chain of a setting admits the step**: `64 L^e ≤ 2L^{e+m+1}`, the number of
points per side of `T^{(n+1)}` on `𝕋_m`, because `L ≥ 49` and the chain is shifted by `e + 1`
(`Scales.torusChain`).  This is the bound used in the proof of [WL] `lem:infinite-volume`. -/
theorem admitsStep_chainScales (n m : ℕ) : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) := by
  have h49 := P.fortyNine_le_L
  rw [Scales.AdmitsStep, chainScales, Scales.cellNum_succ_torusChain]
  calc 64 * L ^ P.e = 2 * (L ^ P.e * 32) := by ring
    _ ≤ 2 * (L ^ P.e * L ^ (m + 1)) := by
      gcongr
      exact (by omega : 32 ≤ L).trans (Nat.le_self_pow m.succ_ne_zero L)
    _ = 2 * L ^ (P.e + m + 1) := by ring

/-- **The sequences of domains of a torus of the chain fit the numbers of `thm:minimiser`** of
the setting (`DomainSeq.FitsBlock`, `MinimiserConstants.Fits`).
`64 L^e ≤ 2L^{m_𝕋}` gives the condition `10 M₁ < L^{m_𝕋}` on the size of the torus, and the other
conditions are those of the setting. -/
theorem fitsBlock_chainScales {n m : ℕ}
    (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R) :
    D.FitsBlock L P.K.eM₁ P.K.R₂ := by
  have h32 := (P.admitsStep_chainScales n m).thirtyTwo_mul_le
  simp only [chainScales, Scales.torusChain_L, Scales.torusChain_k, Scales.torusChain_mT,
    Nat.add_sub_cancel] at h32
  have hL : 0 < L := by have := P.three_le_L; omega
  have hle : L ^ P.K.eM₁ ≤ L ^ P.e := Nat.pow_le_pow_right hL P.eM₁_le
  have hpos : 0 < L ^ P.K.eM₁ := pow_pos hL _
  exact
    { L_eq := rfl
      eM₁_le := P.eM₁_le
      R₂_mul_le := P.R₂_mul_le
      ten_mul_lt := by
        change 10 * L ^ P.K.eM₁ < L ^ (P.e + m + 1)
        omega }

/-- **Every torus of the chain of a setting admits the step**: `64 L^e ≤ 2L^{e+m+1}`, the number of
points per side of `T^{(n+1)}` on `𝕋_m`, because `L ≥ 49` and the chain is shifted by `e + 1`
(`Scales.torusChain`).  This is the bound used in the proof of [WL] `lem:infinite-volume`. -/
theorem admitsStep_chainScales (n m : ℕ) : (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) := by
  have h49 := P.fortyNine_le_L
  rw [Scales.AdmitsStep, chainScales, Scales.cellNum_succ_torusChain]
  calc 64 * L ^ P.e = 2 * (L ^ P.e * 32) := by ring
    _ ≤ 2 * (L ^ P.e * L ^ (m + 1)) := by
      gcongr
      exact (by omega : 32 ≤ L).trans (Nat.le_self_pow m.succ_ne_zero L)
    _ = 2 * L ^ (P.e + m + 1) := by ring

/-- **The sequences of domains of a torus of the chain fit the numbers of `thm:minimiser`** of
the setting (`DomainSeq.FitsBlock`, `MinimiserConstants.Fits`).
`64 L^e ≤ 2L^{m_𝕋}` gives the condition `10 M₁ < L^{m_𝕋}` on the size of the torus, and the other
conditions are those of the setting. -/
theorem fitsBlock_chainScales {n m : ℕ}
    (D : DomainSeq (P.chainScales n m) P.e Scales.le_mT_torusChain P.R) :
    D.FitsBlock L P.K.eM₁ P.K.R₂ := by
  have h32 := (P.admitsStep_chainScales n m).thirtyTwo_mul_le
  simp only [chainScales, Scales.torusChain_L, Scales.torusChain_k, Scales.torusChain_mT,
    Nat.add_sub_cancel] at h32
  have hL : 0 < L := by have := P.three_le_L; omega
  have hle : L ^ P.K.eM₁ ≤ L ^ P.e := Nat.pow_le_pow_right hL P.eM₁_le
  have hpos : 0 < L ^ P.K.eM₁ := pow_pos hL _
  exact
    { L_eq := rfl
      eM₁_le := P.eM₁_le
      R₂_mul_le := P.R₂_mul_le
      ten_mul_lt := by
        change 10 * L ^ P.K.eM₁ < L ^ (P.e + m + 1)
        omega }

variable (G L)

/-- **The settings with `a^v_1` small and `M` large**: `2 B₃ a^v_1 → 0` and `M = L^e → ∞`, the
infimum of the two comaps.  Its sets are generated by the sets of the settings with
`2 B₃ a^v_1 ≤ α` and `M_c ≤ L^e`, for the numbers `α > 0` and `M_c` (`hasBasis_regime`,
`eventually_regime_iff`).  It is the regime of the statements about the steps
(`StepPoint.smallSteps`, `StepPoint.blockSmallSteps`). -/
def regime : Filter (ZeroCouplingSetting G L) :=
  comap (fun P ↦ 2 * P.K.B₃ * P.K.a₁v) (𝓝 0) ⊓ comap (fun P ↦ L ^ P.e) atTop

/-- The basis of `regime`: the sets of the settings with `2 B₃ a^v_1 ≤ α` and `M_c ≤ L^e`, for
`α > 0`. -/
theorem hasBasis_regime :
    (regime G L).HasBasis (fun i : ℝ × ℕ ↦ 0 < i.1)
      fun i ↦ {P | 2 * P.K.B₃ * P.K.a₁v ≤ i.1 ∧ i.2 ≤ L ^ P.e} := by
  refine ((Metric.nhds_basis_closedBall.comap _).inf (atTop_basis.comap _)).congr
    (fun _ ↦ and_iff_left trivial) fun i _ ↦ Set.ext fun P ↦ ?_
  simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq, sub_zero,
    abs_of_pos P.two_mul_B₃_mul_a₁v_pos, Set.mem_Ici, Set.mem_ofPred_eq]

variable {G L}

/-- A property holds in the regime iff for some `α > 0` and `M_c` it holds at every setting with
`2 B₃ a^v_1 ≤ α` and `M_c ≤ L^e`. -/
theorem eventually_regime_iff {Q : ZeroCouplingSetting G L → Prop} :
    (∀ᶠ P in regime G L, Q P) ↔ ∃ α > (0 : ℝ), ∃ Mc : ℕ,
      ∀ P : ZeroCouplingSetting G L, 2 * P.K.B₃ * P.K.a₁v ≤ α → Mc ≤ L ^ P.e → Q P :=
  (hasBasis_regime G L).eventually_iff.trans
    ⟨fun ⟨i, hi, h⟩ ↦ ⟨i.1, hi, i.2, fun _ h₁ h₂ ↦ h ⟨h₁, h₂⟩⟩,
      fun ⟨α, hα, Mc, h⟩ ↦ ⟨(α, Mc), hα, fun P ⟨h₁, h₂⟩ ↦ h P h₁ h₂⟩⟩

variable (G L) in
/-- **In the regime the block size is eventually large**: `M_c ≤ L^e` for every `M_c`. -/
theorem eventually_le_pow_e (Mc : ℕ) : ∀ᶠ P in regime G L, Mc ≤ L ^ P.e :=
  eventually_regime_iff.2 ⟨1, one_pos, Mc, fun _ _ h ↦ h⟩

variable (G) in
/-- **There are settings beyond given thresholds**, for a compact connected group and an odd
`L ≥ 49`: with `eM₁`, `R₂`, `a^v_0` beyond thresholds which may depend on the log radius
(`MinimiserThresholds`), and then with `2 B₃ a^v_1 ≤ α` and `M_c ≤ L^e`.  The numbers of
`thm:minimiser` are those of `exists_isMinimalOrbit` for these thresholds, with `a^v_1` made small
(`IsMinimalOrbit.mono`), a large block size and a large separation. -/
theorem exists_minimiserThresholds_regime [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L)
    (T : ℝ → MinimiserThresholds) {α : ℝ} (hα : 0 < α) (Mc : ℕ) :
    ∃ P : ZeroCouplingSetting G L,
      (T P.r).Holds P.K ∧ 2 * P.K.B₃ * P.K.a₁v ≤ α ∧ Mc ≤ L ^ P.e := by
  have h3 : 3 ≤ L := by omega
  obtain ⟨r, hr⟩ := G.exists_isLogRadius
  obtain ⟨K, hT, hK⟩ := exists_isMinimalOrbit hr G.lieInput_of_compactSpace h3 (T r)
  have hB : 0 < K.B₃ := K.B₃_pos
  set a := min K.a₁v (α / (2 * K.B₃))
  have ha : a ≤ K.a₁v := min_le_left _ _
  have hBa : K.B₃ * a ≤ K.B₃ * K.a₁v := mul_le_mul_of_nonneg_left ha hB.le
  let K' : MinimiserConstants G r L :=
    { K with
      a₁v := a
      a₁v_pos := lt_min K.a₁v_pos (div_pos hα (by positivity))
      two_mul_B₃_mul_a₁v_le := by linarith [K.two_mul_B₃_mul_a₁v_le]
      B₃_mul_a₁v_le_criticalMarginConst := hBa.trans K.B₃_mul_a₁v_le_criticalMarginConst }
  have hpow : Mc ≤ L ^ (K.eM₁ + Mc) :=
    (Nat.lt_pow_self (by omega)).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
  refine ⟨⟨hL, h49, r, hr, K', hK.mono le_rfl le_rfl rfl ha le_rfl, K.eM₁ + Mc, 27 + K.R₂,
    by omega, Nat.le_add_right _ _, ?_⟩, ⟨hT.e₀_le, hT.R₀_le, hT.a₀v_le⟩, ?_, hpow⟩
  · exact Nat.mul_le_mul (Nat.le_add_left _ _) (Nat.pow_le_pow_right (by omega)
      (Nat.le_add_right _ _))
  · calc 2 * K.B₃ * a ≤ 2 * K.B₃ * (α / (2 * K.B₃)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = α := mul_div_cancel₀ _ (by positivity)

variable (G) in
/-- **There are settings in the regime** for a compact connected group and an odd `L ≥ 49`
(`exists_minimiserThresholds_regime`, without thresholds on `eM₁`, `R₂`, `a^v_0`). -/
theorem regime_neBot [ConnectedSpace G.carrier] (hL : Odd L) (h49 : 49 ≤ L) :
    (regime G L).NeBot :=
  (hasBasis_regime G L).neBot_iff.2 fun {i} hi ↦
    let ⟨P, _, hP⟩ := exists_minimiserThresholds_regime G hL h49 default hi i.2
    ⟨P, hP⟩

/-- **`U_{j+1}(e^{i0}) = 1` at every level of the tori of the chain**
(Core, `def:polarisation`, `eq:moved-minimiser` at `B = 0` with `U_0 = id`;
`torusMovedMinimiser_zero`): the sequences of the torus fit the numbers of the setting
(`fitsBlock_chainScales`), which gives the minimal orbit of the torus and `4L ≤ RM`. -/
theorem levelMinimiser_zero {n j : ℕ} (m : ℕ)
    (hj : j ≤ n) : P.levelMinimiser n m j hj 0 = 1 := by
  have hK : P.K.Fits (P.levelTorus n m j hj) := P.fitsBlock_chainScales _
  exact torusMovedMinimiser_zero _ _ _ _ _ _ _ _ _ _ hK.two_mul_L_le
    (P.isMinimalOrbit.minimalOrbit_univ hK) P.K.a₀v_pos.le P.K.a₁v_pos.le

/-- **`U_{j+1}(e^{i0}) = 1` at every level of the tori of the chain**, as a
gauge field (`levelMinimiser_zero`). -/
theorem levelMinimiserField_zero {n j : ℕ} (m : ℕ)
    (hj : j ≤ n) :
    P.levelMinimiserField n m j hj 0 = 1 :=
  GField.toConfig_injective <| by
    rw [toConfig_levelMinimiserField, P.levelMinimiser_zero m hj, GField.toConfig_one]

/-- **`U_{n+1}(e^{i0}) = 1`** on a torus of the chain, as a gauge field: the
last level of `levelMinimiserField_zero`. -/
theorem chainMinimiserField_zero (n m : ℕ) : P.chainMinimiserField n m 0 = 1 :=
  P.levelMinimiserField_zero (n := n) m le_rfl

end ZeroCouplingSetting

/-! ### The coefficients at zero coupling -/

variable {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- **The polarisation coefficient of `F_m`**, `β(F_m) = Σ_x Π_{12}(x) x₁ x₂`
([WL] `eq:polarisation-coefficient`, `polarisationBeta`) of the function
`B ↦ log Z^{(n)}(U_{n+1}(e^{iB}))` on the torus `𝕋_m` of the chain, in the units of `a_{n+1}`:
by [WL] `lem:zero-coupling-family`, the moment `β(𝐄^{(n+1)}_{0,m})` of the family of order zero
of the step `n + 1`. -/
def zeroCouplingMoment (P : ZeroCouplingSetting G L) (n m : ℕ) : ℝ :=
  polarisationBeta (d := 2) (P.chainFunction n m)

/-- **The coefficient `b_{n+1}` at zero coupling** ([WL] `eq:beta-split`, read through
`lem:zero-coupling-family`): the limit along the chain `𝔗_∞` of the polarisation coefficients of
`B ↦ log Z^{(n)}(U_{n+1}(e^{iB}))` (`zeroCouplingMoment`).  The index is shifted: `n` stands for
the step `n + 1`.  The limit exists (`exists_tendsto_zeroCouplingMoment`, in
`Core/ZeroCouplingLimit.lean`); `limUnder` makes the definition total. -/
def zeroCouplingCoeff (P : ZeroCouplingSetting G L) (n : ℕ) : ℝ :=
  limUnder atTop (zeroCouplingMoment P n)

/-- `b_{n+1}` is the limit of the moments when they converge. -/
theorem zeroCouplingCoeff_eq_of_tendsto {P : ZeroCouplingSetting G L} {n : ℕ} {b : ℝ}
    (h : Tendsto (zeroCouplingMoment P n) atTop (𝓝 b)) : zeroCouplingCoeff P n = b :=
  h.limUnder_eq

/-! ### The block size and the separation of a setting -/

namespace ZeroCouplingSetting

/-- The tori of the chains of two settings have the same scales when `e + m = e' + m'`: the torus
`𝕋_m` of the chain has the side `2 L^{e + m + 1}` (`Scales.torusChain`). -/
theorem chainScales_congr {P P' : ZeroCouplingSetting G L} {n m m' : ℕ}
    (hm : P.e + m = P'.e + m') : P.chainScales n m = P'.chainScales n m' := by
  simp only [chainScales, Scales.torusChain, hm]

end ZeroCouplingSetting

/-- **The moments `β(F_m)` of two settings with the same radius `r_G` and the same numbers
`a^v_0`, `a^v_1` agree on the tori of the same size**: on the torus `𝕋_m` of the chain of `P` and
`𝕋_{m'}` of `P'`, `e + m = e' + m'`, the functions `F_m` agree, whatever the block sizes `L^e`,
`L^{e'}` and the separations `R`, `R'` (`zeroCouplingFunction_congr_params`). -/
theorem zeroCouplingMoment_congr {P P' : ZeroCouplingSetting G L} (hr : P.r = P'.r)
    (ha₀ : P.K.a₀v = P'.K.a₀v) (ha₁ : P.K.a₁v = P'.K.a₁v) {n m m' : ℕ}
    (hm : P.e + m = P'.e + m') : zeroCouplingMoment P n m = zeroCouplingMoment P' n m' := by
  have he' : P'.e ≤ (P.chainScales n m).mT := by simp only [Scales.torusChain_mT]; omega
  calc zeroCouplingMoment P n m
      = polarisationBeta (d := 2) (zeroCouplingFunction P.isLogRadius G.lieInput_of_compactSpace
          (P.chainScales n m) P'.e he' P'.R P'.K.a₀v P'.K.a₁v n le_rfl) := by
        rw [← ha₀, ← ha₁]
        exact congrArg (polarisationBeta (d := 2))
          (zeroCouplingFunction_congr_params _ _ _ _ _ _ _ _ _ _ he')
    _ = zeroCouplingMoment P' n m' :=
        polarisationBeta_zeroCouplingFunction_congr _ _ _ _ _ _ _
          (ZeroCouplingSetting.chainScales_congr hm) P'.isLogRadius hr _ _

/-- **Two settings with the same moments on the tori of the same size have the same `b`**: the
moments agree along the chains up to a shift of the tori, which does not change the limit. -/
theorem zeroCouplingCoeff_eq_of_moment_eq {P P' : ZeroCouplingSetting G L}
    (h : ∀ {n m m' : ℕ}, P.e + m = P'.e + m' →
      zeroCouplingMoment P n m = zeroCouplingMoment P' n m') :
    zeroCouplingCoeff P = zeroCouplingCoeff P' := by
  funext n
  -- Each chain, shifted by the exponent of the block size of the other setting.
  have hm : zeroCouplingMoment P n ∘ (· + P'.e) = zeroCouplingMoment P' n ∘ (· + P.e) :=
    funext fun m ↦ h (by dsimp only; omega)
  have hmap := congrArg (fun f ↦ map f atTop) hm
  simp only [← map_map, map_add_atTop_eq_nat] at hmap
  exact congrArg lim hmap

/-- **`b` does not depend on the block size and the separation of a setting** ([WL]
`eq:beta-split`, for the numbers `M = L^e` and `R`): two settings with the same radius `r_G` and
the same numbers `a^v_0`, `a^v_1` of `thm:minimiser` have the same coefficients at zero coupling
(`zeroCouplingMoment_congr`). -/
theorem zeroCouplingCoeff_congr {P P' : ZeroCouplingSetting G L} (hr : P.r = P'.r)
    (ha₀ : P.K.a₀v = P'.K.a₀v) (ha₁ : P.K.a₁v = P'.K.a₁v) :
    zeroCouplingCoeff P = zeroCouplingCoeff P' :=
  zeroCouplingCoeff_eq_of_moment_eq (zeroCouplingMoment_congr hr ha₀ ha₁)

/-! ### All the numbers of a setting -/

/-- **The moments `β(F_m)` of any two settings agree on the tori of the same size** ([WL]
`eq:beta-split`, `lem:zero-coupling-family`), for a connected group.  The functions `F_m` of the
two settings have the same germ at `0`: near the trivial data the two minimisers are one orbit, and
`Z^{(n)}` is gauge invariant and depends neither on `M`, `R` nor on `r_G` there
(`polarisationBeta_log_gaussianNormalisation_stepBackground_eq`).  For settings with the same
`r_G`, `a^v_0`, `a^v_1` the functions agree everywhere, and the group need not be connected
(`zeroCouplingMoment_congr`). -/
theorem zeroCouplingMoment_eq [ConnectedSpace G.carrier] {P P' : ZeroCouplingSetting G L}
    {n m m' : ℕ} (hm : P.e + m = P'.e + m') :
    zeroCouplingMoment P n m = zeroCouplingMoment P' n m' := by
  have hP : P.K.Fits (P.chainTorus n m) :=
    P.fitsBlock_chainScales _
  have hP' : P'.K.Fits (P'.chainTorus n m') :=
    P'.fitsBlock_chainScales _
  have h := polarisationBeta_log_gaussianNormalisation_stepBackground_eq
    (ZeroCouplingSetting.chainScales_congr hm) (n := n)
    (e := P.e) (e' := P'.e) (he := Scales.le_mT_torusChain) (he' := Scales.le_mT_torusChain)
    (R := P.R) (R' := P'.R) (hn := le_rfl) (hn' := le_rfl) P.isMinimalOrbit P'.isMinimalOrbit hP hP'
    (TransportRule.mean _ P.isLogRadius G.lieInput_of_compactSpace)
    (TransportRule.mean _ P'.isLogRadius G.lieInput_of_compactSpace)
  simp only [← Data.expLayer_eq_ofLayer] at h
  exact h

/-- **`b` is the same at all settings** ([WL] `eq:beta-split`), for a connected group. -/
theorem zeroCouplingCoeff_eq [ConnectedSpace G.carrier] (P P' : ZeroCouplingSetting G L) :
    zeroCouplingCoeff P = zeroCouplingCoeff P' :=
  zeroCouplingCoeff_eq_of_moment_eq zeroCouplingMoment_eq

/-! ### The results of [WL] about the coefficients -/

/-- **`b` does not depend on the setting** ([WL] `eq:beta-split`: the coefficients at zero coupling
are "determined by `L`, `G`, the averaging operations, and `k`, and they involve no coupling,
threshold, tube, or torus"): in the regime, `b = (b_1, b_2, …)` is the same at all settings, that
is it does not depend on the numbers `r_G`, `a^v_0`, `a^v_1`, `B₃`, `M₁`, `R₂`, `M = L^e`, `R`.
This holds at every setting (`zeroCouplingCoeff_eq`). -/
theorem eventuallyConst_zeroCouplingCoeff [ConnectedSpace G.carrier] :
    (ZeroCouplingSetting.regime G L).EventuallyConst zeroCouplingCoeff :=
  (ZeroCouplingSetting.hasBasis_regime G L).eventuallyConst_iff.2
    ⟨(1, 0), one_pos, fun P _ P' _ ↦ zeroCouplingCoeff_eq P P'⟩

end CoreLean.WilsonLoop
