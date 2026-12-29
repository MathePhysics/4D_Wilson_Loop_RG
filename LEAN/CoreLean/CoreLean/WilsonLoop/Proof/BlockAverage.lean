module

public import CoreLean.AverageCanonical
public import CoreLean.ChartLocal
public import CoreLean.WilsonLoop.GaugeGroup.Logarithm
public import CoreLean.WilsonLoop.Proof.Expectation
public import CoreLean.WilsonLoop.Lattice.ConfigHol
public import CoreLean.WilsonLoop.Lattice.GFieldConfig
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# The average of a gauge field and the renormalisation transformation

A step of the renormalisation group replaces a gauge field on a lattice by its *average* on the
lattice whose spacing is `L` times larger, and a density by its image under the average.  This
file defines the average `M` as a map between the gauge fields with values in `G`, following
Definition `def:average` of `Continuum Limit Drafts/BALABAN_CORE.tex` ("the Core"), and the
renormalisation transformation `T` on measures, which is the image under `M`
(Core, `thm:step-density`: "Let `Tϱ_n` be the image of `ϱ_n` under the average
`V_n ↦ M(V_n)`"; Core, `thm:inductive`: "`Tϱ_n` has the total mass of `ϱ_n`, being its image
under a map").  It proves that `T` preserves the total mass, also of complex measures, which is
what Section 5.1 of [WL] (`sec:two-integrals`) uses for the two integrals `Z_K` and `Z_K(𝒞)`.

## The average of the Core

For a bond `c = (c₋, c₊)` of the coarse lattice, a point `x` of the block `B¹(c₋)`, and paths
`Γ ∈ 𝐆(c₋, x)`, `Γ' ∈ 𝐆(c₊, x + c)` (`def:block-paths`), the loop `ℓ_c(x, Γ, Γ')` runs along
`Γ`, the straight path `[x, x + c]`, `Γ'⁻¹`, and `[c]⁻¹`.  With the number `r_G` of
`lem:logarithm`(ii), `𝒪_c` is the set of the fields with `‖U(ℓ) - 1‖ ≤ r_G` for all loops of
`c`, and (`eq:average-exponent`, `eq:average`)

`M(U)(c) = exp (i β_c(U)) U([c])` on `𝒪_c`, `M(U)(c) = U([c])` otherwise,

where `β_c(U)` is the mean of `i⁻¹ log U(ℓ)` over the loops of `c`.  The Core remarks that
"the second line of `eq:average` makes the average a map on all gauge fields, which the
definition of the renormalisation transformation requires".

`CoreLean` has the algebra of this definition for an arbitrary domain and logarithm
(`CoreLean.Average.avg`) and its form on the lattice for the paths of `def:block-paths`
(`CoreLean.AverageHolo.avgG`).  The average here is `avgG` with the domain
`{W | ‖W - 1‖ ≤ r}` and the logarithm `CoreLean.LogM`, where `r` is a number with the property
of `lem:logarithm`(ii) (`CoreLean.GaugeGroup.IsLogRadius`); such a number exists
(`CoreLean.GaugeGroup.exists_isLogRadius`).

## Main definitions

* `CoreLean.Config.blockAverage`: the average `M(U)` of a configuration (`def:average`).
* `CoreLean.WilsonLoop.blockAverage`: the average as a map `GField G (L * n) → GField G n`.
* `CoreLean.WilsonLoop.renorm`: the renormalisation transformation `T` on measures.
* `CoreLean.WilsonLoop.renormComplex`: the transformation `T` on complex measures.
* `CoreLean.WilsonLoop.bareMeasure`, `CoreLean.WilsonLoop.bareComplexMeasure`,
  `CoreLean.WilsonLoop.numerator`: the measure `ϱ₀ dU`, the complex measure `N₀ dU = f ϱ₀ dU`,
  and the integral `Z_K(𝒞)` of [WL] `eq:two-integrals`.

## Main results

* `CoreLean.GaugeGroup.avg_logU_mem`, `CoreLean.Config.blockAverage_mem_of_isGField`,
  `CoreLean.WilsonLoop.blockAverage_mem`: the average of a gauge field with values in `G` has
  values in `G` (`lem:average`(i) of the Core).
* `CoreLean.Average.measurable_logU`: the logarithm of the invertible matrices is a Borel
  function (`CoreLean.measurable_LogM`).
* `CoreLean.Average.measurable_avg_inBall`, `CoreLean.WilsonLoop.measurable_blockAverage`: the
  average is measurable: it is continuous on the closed set `⋂_ℓ {‖U(ℓ) - 1‖ ≤ r}` and equal
  to the continuous map `U ↦ U([c])` off it.
* `CoreLean.Config.blockAverage_eq_avgG_chart`: on that set the average is the one formed with
  the chart, which the estimates of `CoreLean` concern.
* `CoreLean.Config.blockAverage_one`, `CoreLean.WilsonLoop.blockAverage_one`: the average of
  the trivial field is trivial.
* `CoreLean.WilsonLoop.blockAverage_cast`: the average commutes with the transport
  `CoreLean.WilsonLoop.GField.cast` along an equality of sizes.
* `CoreLean.WilsonLoop.renorm_apply_univ`, `CoreLean.WilsonLoop.renormComplex_apply_univ`:
  `T` preserves the total mass.
* `CoreLean.WilsonLoop.integral_renorm`: `∫ F d(Tϱ) = ∫ F(M(U)) dϱ(U)`.
* `CoreLean.WilsonLoop.expect_eq_numerator_div`: [WL] `eq:two-integrals`.
* `CoreLean.WilsonLoop.expect_eq_renormComplex_div_renorm`: the expectation is the quotient of
  the total masses of `T N₀` and `T ϱ₀`.

## Implementation notes

* The Core takes `L` odd, and the block of a point has `(L - 1) / 2` points on each side of it
  in each direction.  Here the block has `L / 2` points on each side, for every `L`; for even
  `L` the map is defined and measurable, and it is not an object of the Core.
* The number `r_G` of `lem:logarithm`(ii) is not unique, and the average depends on it.  It is
  a parameter `r` here, with the hypothesis `G.IsLogRadius r`.
* The averages which the estimates of `CoreLean` concern (`CoreLean.RegularAverages.avgB`,
  `CoreLean.AverageHolo.avgB_eq_avgZ`) are formed with the chart domain
  `CoreLean.GaugeGroup.inChart` (`def:chart` of an earlier revision of the Core, cited in
  `CoreLean.ChartAverage`) in the place of the ball of radius `r_G`, and off their domain both
  are `U([c])`.  The two averages agree on the fields whose
  loops are all within `r` of `1` (`CoreLean.Config.blockAverage_eq_avgG_chart`), which are the
  fields that the estimates concern.
* The transformation `T` is a map of measures.  The densities of [WL] with respect to the Haar
  measure are not used: the image of `ϱ dU` under the average is a measure, and that it has a
  density with respect to `dV` is not needed for the total mass.  The identity
  `∫ δ(Ū(c) V(c)⁻¹) dV(c) = 1` of [WL] `sec:two-integrals` is the statement that the image of a
  measure under a map has the same total mass.
* Only one step is formalised.  The iterate requires the identification of the lattices with
  `L ^ (k + 1) * n` and `L * (L ^ k * n)` sites per side.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The logarithm is continuous on the matrices `W` with `‖W - 1‖ ≤ r`, for `r < 1`. -/
theorem continuousOn_LogM {r : ℝ} (hr : r < 1) :
    ContinuousOn (LogM (N := N)) {W | ‖W - 1‖ ≤ r} :=
  (analyticOnNhd_LogM (N := N)).continuousOn.mono fun _ hW ↦ lt_of_le_of_lt hW hr

/-! ### The average with the logarithm on a ball -/

namespace Average

variable {ι : Type*} [Fintype ι] {P P' : ι → Type*} [∀ x, Fintype (P x)] [∀ x, Fintype (P' x)]

/-- The domain `{W | ‖W - 1‖ ≤ r}` of the logarithm in the average of the Core
(`def:average`: `𝒪_c` asks `‖U(ℓ) - 1‖ ≤ r_G` of every loop `ℓ` of `c`). -/
def InBall (r : ℝ) (W : GLN) : Prop := ‖(W : Mat) - 1‖ ≤ r

/-- The logarithm `log W = - Σ_{m ≥ 1} (1 - W)^m / m` of the Core (`def:logarithm`), the series
`CoreLean.LogM`; the Core uses it on the ball `‖W - 1‖ ≤ r_G < 1`, where the series converges. -/
def logU (W : GLN) : Mat := LogM (W : Mat)

@[simp]
theorem logU_one : logU (1 : GLN) = 0 := by
  simp [logU, LogM_one]

/-- The logarithm `logU W = log W` of the invertible matrices is a Borel function
(`measurable_LogM`). -/
@[fun_prop]
theorem measurable_logU : Measurable (logU (N := N)) :=
  measurable_LogM.comp Units.continuous_val.measurable

/-- Two averages agree when their domains contain all the loops and their logarithms agree on
the loops. -/
theorem avg_congr {inN inN' : GLN → Prop} {log log' : GLN → Mat} (g : ∀ x, P x → GLN)
    (h : ι → GLN) (g' : ∀ x, P' x → GLN) (k : GLN)
    (hN : ∀ x Γ Γ', inN (loop g h g' k x Γ Γ')) (hN' : ∀ x Γ Γ', inN' (loop g h g' k x Γ Γ'))
    (hlog : ∀ x Γ Γ', log (loop g h g' k x Γ Γ') = log' (loop g h g' k x Γ Γ')) :
    avg inN log g h g' k = avg inN' log' g h g' k := by
  unfold avg beta
  simp only [hN, hN', hlog, implies_true, ↓reduceIte]

/-- **The average is a function of the loops and of the straight transport**: two families with
the same loops and the same straight transport have the same average. -/
theorem avg_congr_of_loop_eq {inN : GLN → Prop} {log : GLN → Mat} {g g₂ : ∀ x, P x → GLN}
    {h h₂ : ι → GLN} {g' g₂' : ∀ x, P' x → GLN} {k k₂ : GLN}
    (hl : ∀ x Γ Γ', loop g h g' k x Γ Γ' = loop g₂ h₂ g₂' k₂ x Γ Γ') (hk : k = k₂) :
    avg inN log g h g' k = avg inN log g₂ h₂ g₂' k₂ := by
  have e : loop g h g' k = loop g₂ h₂ g₂' k₂ := funext fun x ↦ funext fun Γ ↦ funext (hl x Γ)
  unfold avg beta
  rw [e, hk]

/-- The average of transports all of whose loops are `1` is the transport `k` along `[c]`, for
every domain and every logarithm which vanishes at `1`: on the first branch of `eq:average`
`β_c = 0` (`eq:average-exponent`), and the second branch is `k`. -/
theorem avg_of_forall_loop_eq_one {inN : GLN → Prop} {log : GLN → Mat} (hlog : log 1 = 0)
    {g : ∀ x, P x → GLN} {h : ι → GLN} {g' : ∀ x, P' x → GLN} {k : GLN}
    (hl : ∀ x Γ Γ', loop g h g' k x Γ Γ' = 1) : avg inN log g h g' k = k := by
  simp [avg, beta, hl, hlog]

/-- The average with the logarithm on a ball of radius `r < 1` depends measurably on the
transports, if they depend continuously on a parameter: it is continuous on the closed set
of the parameters at which every loop lies in the ball, and equal to the continuous function
`U([c])` off it. -/
theorem measurable_avg_inBall {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {r : ℝ} (hr : r < 1) {g : α → ∀ x, P x → GLN} {h : α → ι → GLN}
    {g' : α → ∀ x, P' x → GLN} {k : α → GLN} (hg : ∀ x Γ, Continuous fun a ↦ g a x Γ)
    (hh : ∀ x, Continuous fun a ↦ h a x) (hg' : ∀ x Γ', Continuous fun a ↦ g' a x Γ')
    (hk : Continuous k) :
    Measurable fun a ↦ avg (InBall r) logU (g a) (h a) (g' a) (k a) := by
  classical
  have hl : ∀ x Γ Γ', Continuous fun a ↦ ((loop (g a) (h a) (g' a) (k a) x Γ Γ' : GLN) : Mat) :=
    fun x Γ Γ' ↦ Units.continuous_val.comp
      ((((hg x Γ).mul (hh x)).mul (hg' x Γ').inv).mul hk.inv)
  set S : Set α := {a | ∀ x Γ Γ', InBall r (loop (g a) (h a) (g' a) (k a) x Γ Γ')} with hSdef
  have hS : IsClosed S := by
    simp only [hSdef, InBall, Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun Γ ↦ isClosed_iInter fun Γ' ↦
      isClosed_le ((hl x Γ Γ').sub continuous_const).norm continuous_const
  have hlog : ∀ x Γ Γ', ContinuousOn
      (fun a ↦ LogM ((loop (g a) (h a) (g' a) (k a) x Γ Γ' : GLN) : Mat)) S :=
    fun x Γ Γ' ↦ (continuousOn_LogM hr).comp (hl x Γ Γ').continuousOn fun a ha ↦ ha x Γ Γ'
  have hβ' : ContinuousOn (fun a ↦ ∑ x, ∑ Γ, ∑ Γ', wt P P' x • ((1 / Complex.I : ℂ) •
      LogM ((loop (g a) (h a) (g' a) (k a) x Γ Γ' : GLN) : Mat))) S := by
    refine continuousOn_finsetSum _ fun x _ ↦ ?_
    refine continuousOn_finsetSum _ fun Γ _ ↦ ?_
    refine continuousOn_finsetSum _ fun Γ' _ ↦ ?_
    exact ((hlog x Γ Γ').const_smul (1 / Complex.I : ℂ)).const_smul (wt P P' x)
  have hβ : ContinuousOn (fun a ↦ beta logU (g a) (h a) (g' a) (k a)) S := hβ'
  have hE : ContinuousOn (fun a ↦ expU (Complex.I • beta logU (g a) (h a) (g' a) (k a))) S :=
    continuous_expU.comp_continuousOn (hβ.const_smul Complex.I)
  have hf : ContinuousOn (fun a ↦ expU (Complex.I • beta logU (g a) (h a) (g' a) (k a)) * k a)
      S :=
    hE.mul hk.continuousOn
  have he : (fun a ↦ avg (InBall r) logU (g a) (h a) (g' a) (k a)) =
      S.piecewise (fun a ↦ expU (Complex.I • beta logU (g a) (h a) (g' a) (k a)) * k a) k := by
    funext a
    simp only [avg, Set.piecewise]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl
  rw [he]
  exact hf.measurable_piecewise hk.continuousOn hS.measurableSet

end Average

namespace GaugeGroup

variable {G : GaugeGroup N}

variable {ι : Type*} [Fintype ι] {P P' : ι → Type*} [∀ x, Fintype (P x)] [∀ x, Fintype (P' x)]

/-- `β_c(U) ∈ 𝔤` for transports in `G` whose loops lie in the ball of radius `r_G` (the last
clause of `lem:average`(i) of the Core).  The sum of the elements `(1/i) log U(ℓ) ∈ 𝔤` of the
chart lies in `𝔤` by the first sentence of `lem:lie-algebra` (`GaugeGroup.LieInput`), which holds
for a closed group (`GaugeGroup.lieInput_of_isClosed`). -/
theorem beta_logU_mem_lie (hG : G.LieInput) {r : ℝ} (hr : G.IsLogRadius r)
    (g : ∀ x, P x → GLN) (h : ι → GLN) (g' : ∀ x, P' x → GLN) (k : GLN)
    (hmem : ∀ x Γ Γ', Average.loop g h g' k x Γ Γ' ∈ G.carrier)
    (hN : ∀ x Γ Γ', Average.InBall r (Average.loop g h g' k x Γ Γ')) :
    Average.beta Average.logU g h g' k ∈ G.lie := by
  refine hG.sum_mem _ fun x _ ↦ hG.sum_mem _ fun Γ _ ↦ hG.sum_mem _ fun Γ' _ ↦ ?_
  rw [wt_eq]
  exact G.smul_mem_lie (hr.smul_logM_mem_lie (hmem x Γ Γ') (hN x Γ Γ')) _

/-- The average of transports in `G` lies in `G` (`lem:average`(i) of the Core), under the first
sentence of `lem:lie-algebra` (`GaugeGroup.LieInput`). -/
theorem avg_logU_mem (hG : G.LieInput) {r : ℝ} (hr : G.IsLogRadius r)
    (g : ∀ x, P x → GLN) (h : ι → GLN) (g' : ∀ x, P' x → GLN) (k : GLN)
    (hg : ∀ x Γ, g x Γ ∈ G.carrier) (hh : ∀ x, h x ∈ G.carrier)
    (hg' : ∀ x Γ', g' x Γ' ∈ G.carrier) (hk : k ∈ G.carrier) :
    Average.avg (Average.InBall r) Average.logU g h g' k ∈ G.carrier := by
  have hmem : ∀ x Γ Γ', Average.loop g h g' k x Γ Γ' ∈ G.carrier := fun x Γ Γ' ↦
    G.carrier.mul_mem (G.carrier.mul_mem (G.carrier.mul_mem (hg x Γ) (hh x))
      (G.carrier.inv_mem (hg' x Γ'))) (G.carrier.inv_mem hk)
  unfold Average.avg
  split_ifs with hN
  · refine G.carrier.mul_mem ?_ hk
    simpa using (beta_logU_mem_lie hG hr g h g' k hmem hN).2 1
  · exact hk

/-- On the transports in `G` whose loops lie in the ball of radius `r_G`, the average agrees
with the average formed with the chart (`CoreLean.GaugeGroup.inChart`,
`CoreLean.GaugeGroup.chartLog`), which is the one the estimates of `CoreLean` concern. -/
theorem avg_logU_eq_avg_chart {r : ℝ} (hr : G.IsLogRadius r)
    (g : ∀ x, P x → GLN) (h : ι → GLN) (g' : ∀ x, P' x → GLN) (k : GLN)
    (hmem : ∀ x Γ Γ', Average.loop g h g' k x Γ Γ' ∈ G.carrier)
    (hN : ∀ x Γ Γ', Average.InBall r (Average.loop g h g' k x Γ Γ')) :
    Average.avg (Average.InBall r) Average.logU g h g' k =
      Average.avg G.inChart G.chartLog g h g' k := by
  have key : ∀ x Γ Γ', G.inChart (Average.loop g h g' k x Γ Γ') ∧
      Average.logU (Average.loop g h g' k x Γ Γ') =
        G.chartLog (Average.loop g h g' k x Γ Γ') := fun x Γ Γ' ↦ by
    obtain ⟨A, hA, hn, he, hlog, -⟩ := hr.chart _ (hmem x Γ Γ') (hN x Γ Γ')
    obtain ⟨hin, hc⟩ := chartLog_eq hA hn he.symm
    exact ⟨hin, by rw [Average.logU, hlog, hc]⟩
  exact Average.avg_congr g h g' k hN (fun x Γ Γ' ↦ (key x Γ Γ').1) fun x Γ Γ' ↦ (key x Γ Γ').2

end GaugeGroup

/-! ### The average of a configuration -/

open LatticePaths BlockPaths

/-- The average `M(U)` of a configuration `U` of the lattice with `L * n` sites per side, a
configuration of the lattice with `n` sites per side (`def:average` of the Core).  At the
positive bond `c` of the coarse lattice from `y` in the direction `μ`, the fine path `[c]` is
the straight path of `L` bonds from the image `L y` of `y`, the blocks have the points with
offsets in `[-L / 2, L / 2]⁴`, the paths are those of `def:block-paths`, and the logarithm is
taken on the ball of radius `r` (`CoreLean.AverageHolo.avgG`). -/
def Config.blockAverage (r : ℝ) (L : ℕ) [NeZero (L * n)] (U : Config N (L * n)) :
    Config N n :=
  fun μ y ↦ AverageHolo.avgG (Average.InBall r) Average.logU U (WilsonLoop.scaleSite L y) μ
    (L / 2) L

/-- The average at a positive bond is upstream's average `AverageHolo.avgG` at the image of its
first end, with the ball of radius `r` and the logarithm series (`def:average`). -/
theorem Config.blockAverage_eq_avgG (r : ℝ) (L : ℕ) [NeZero (L * n)] (U : Config N (L * n))
    (μ : Fin 4) (y : Site n) :
    U.blockAverage r L μ y =
      AverageHolo.avgG (Average.InBall r) Average.logU U (WilsonLoop.scaleSite L y) μ (L / 2) L :=
  rfl

/-- **The average of the trivial configuration is trivial** (Core, `def:average`): its loops are
`1` and `log 1 = 0` (`Average.avg_of_forall_loop_eq_one`). -/
@[simp]
theorem Config.blockAverage_one (r : ℝ) (L : ℕ) [NeZero (L * n)] :
    (1 : Config N (L * n)).blockAverage r L = 1 := by
  funext μ y
  unfold Config.blockAverage AverageHolo.avgG AverageHolo.avgZ
  simp only [Config.hol_one, Pi.one_apply]
  apply Average.avg_of_forall_loop_eq_one Average.logU_one
  simp [Average.loop]

/-- At the configurations whose loops at a bond lie in the ball of radius `r_G`, the average of
this file is the average formed with the chart, as in `CoreLean.AverageHolo.avgB_eq_avgZ`. -/
theorem Config.blockAverage_eq_avgG_chart {G : GaugeGroup N} {r : ℝ} (hr : G.IsLogRadius r)
    (L : ℕ) [NeZero (L * n)] {U : Config N (L * n)} (hU : LatticeKappa.IsGField G U)
    (μ : Fin 4) (y : Site n)
    (hN : ∀ x Γ Γ', Average.InBall r (U.hol (AverageHolo.lpathZ (WilsonLoop.scaleSite L y)
      μ L (offP (L / 2)) (ordG (L / 2)) x Γ Γ'))) :
    U.blockAverage r L μ y =
      AverageHolo.avgG G.inChart G.chartLog U (WilsonLoop.scaleSite L y) μ (L / 2) L := by
  unfold Config.blockAverage AverageHolo.avgG AverageHolo.avgZ
  refine GaugeGroup.avg_logU_eq_avg_chart hr _ _ _ _ (fun x Γ Γ' ↦ ?_) fun x Γ Γ' ↦ ?_
  · rw [AverageHolo.loop_eq_holZ]
    exact hU.hol_mem _
  · rw [AverageHolo.loop_eq_holZ]
    exact hN x Γ Γ'

/-- **The average of a configuration with values in `G` lies in `G`** (`lem:average`(i) of the
Core), under the first sentence of `lem:lie-algebra` (`GaugeGroup.LieInput`). -/
theorem Config.blockAverage_mem_of_isGField {G : GaugeGroup N} (hG : G.LieInput) {r : ℝ}
    (hr : G.IsLogRadius r) (L : ℕ) [NeZero (L * n)] {U : Config N (L * n)}
    (hU : LatticeKappa.IsGField G U) (μ : Fin 4) (y : Site n) :
    U.blockAverage r L μ y ∈ G.carrier :=
  GaugeGroup.avg_logU_mem hG hr _ _ _ _ (fun _ _ ↦ hU.hol_mem _) (fun _ ↦ hU.hol_mem _)
    (fun _ _ ↦ hU.hol_mem _) (hU.hol_mem _)

namespace WilsonLoop

variable (G : GaugeGroup N) [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)

include hr in
/-- The average of a gauge field with values in `G` has values in `G`
(`lem:average`(i) of the Core). -/
theorem blockAverage_mem [NeZero (L * n)] (V : GField G (L * n)) (μ : Fin 4) (y : Site n) :
    V.toConfig.blockAverage r L μ y ∈ G.carrier :=
  Config.blockAverage_mem_of_isGField G.lieInput_of_compactSpace hr L
    V.isGField_toConfig μ y

/-- The average `M : GField G (L * n) → GField G n` of the gauge fields with values in `G`
(`def:average` of the Core), with the number `r_G` given by `hr`. -/
def blockAverage [NeZero (L * n)] (V : GField G (L * n)) : GField G n :=
  fun μ y ↦ ⟨V.toConfig.blockAverage r L μ y, blockAverage_mem G hr L V μ y⟩

/-- The value of the average of a gauge field is the average of its configuration. -/
@[simp]
theorem coe_blockAverage_apply [NeZero (L * n)] (V : GField G (L * n)) (μ : Fin 4)
    (y : Site n) :
    ((blockAverage G hr L V μ y : G.carrier) : GLN) = V.toConfig.blockAverage r L μ y := rfl

/-- **The average of the trivial gauge field is trivial** (Core, `def:average`;
`Config.blockAverage_one`). -/
@[simp]
theorem blockAverage_one [NeZero (L * n)] : blockAverage G hr L (1 : GField G (L * n)) = 1 :=
  GField.toConfig_injective <| funext fun μ ↦ funext fun y ↦ by simp

/-- The average is a measurable map. -/
theorem measurable_blockAverage [NeZero (L * n)] :
    Measurable (blockAverage G hr L : GField G (L * n) → GField G n) := by
  refine measurable_pi_iff.2 fun μ ↦ measurable_pi_iff.2 fun y ↦ ?_
  refine Measurable.subtype_mk ?_
  have hc : ∀ γ : List (Bond (L * n)), Continuous fun V : GField G (L * n) ↦ V.toConfig.hol γ :=
    fun γ ↦ continuous_subtype_val.comp (GField.continuous_hol γ)
  exact Average.measurable_avg_inBall hr.lt_one (fun _ _ ↦ hc _) (fun _ ↦ hc _)
    (fun _ _ ↦ hc _) (hc _)

/-! ### The renormalisation transformation -/

section Renorm

variable [NeZero (L * n)]

/-- The renormalisation transformation `T`: the image `Tϱ` of a measure `ϱ` on the gauge fields
of the lattice with `L * n` sites per side under the average `U ↦ M(U)`
(Core, `thm:step-density`, `thm:inductive`). -/
def renorm (ϱ : Measure (GField G (L * n))) : Measure (GField G n) :=
  ϱ.map (blockAverage G hr L)

/-- `(Tϱ)(s) = ϱ(M⁻¹(s))`. -/
theorem renorm_apply (ϱ : Measure (GField G (L * n))) {s : Set (GField G n)}
    (hs : MeasurableSet s) : renorm G hr L ϱ s = ϱ (blockAverage G hr L ⁻¹' s) :=
  Measure.map_apply (measurable_blockAverage G hr L) hs

/-- `T` preserves the total mass (Core, proof of `thm:inductive`(i); [WL] `sec:two-integrals`). -/
@[simp]
theorem renorm_apply_univ (ϱ : Measure (GField G (L * n))) :
    renorm G hr L ϱ Set.univ = ϱ Set.univ := by
  rw [renorm_apply G hr L ϱ MeasurableSet.univ, Set.preimage_univ]

instance (ϱ : Measure (GField G (L * n))) [IsFiniteMeasure ϱ] :
    IsFiniteMeasure (renorm G hr L ϱ) := by
  unfold renorm; infer_instance

instance (ϱ : Measure (GField G (L * n))) [IsProbabilityMeasure ϱ] :
    IsProbabilityMeasure (renorm G hr L ϱ) :=
  ⟨by rw [renorm_apply_univ, measure_univ]⟩

/-- `T0 = 0`. -/
@[simp]
theorem renorm_zero : renorm G hr L (0 : Measure (GField G (L * n))) = 0 :=
  Measure.map_zero _

/-- `T` is additive. -/
theorem renorm_add (ϱ ϱ' : Measure (GField G (L * n))) :
    renorm G hr L (ϱ + ϱ') = renorm G hr L ϱ + renorm G hr L ϱ' :=
  Measure.map_add _ _ (measurable_blockAverage G hr L)

/-- `T` commutes with the multiplication by a constant. -/
theorem renorm_smul (c : ℝ≥0∞) (ϱ : Measure (GField G (L * n))) :
    renorm G hr L (c • ϱ) = c • renorm G hr L ϱ :=
  Measure.map_smul c (measurable_blockAverage G hr L).aemeasurable

/-- `∫⁻ F d(Tϱ) = ∫⁻ F(M(U)) dϱ(U)`. -/
theorem lintegral_renorm (ϱ : Measure (GField G (L * n))) {F : GField G n → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ V, F V ∂renorm G hr L ϱ = ∫⁻ U, F (blockAverage G hr L U) ∂ϱ :=
  lintegral_map hF (measurable_blockAverage G hr L)

/-- `∫ F d(Tϱ) = ∫ F(M(U)) dϱ(U)`. -/
theorem integral_renorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ϱ : Measure (GField G (L * n))) {F : GField G n → E}
    (hF : AEStronglyMeasurable F (renorm G hr L ϱ)) :
    ∫ V, F V ∂renorm G hr L ϱ = ∫ U, F (blockAverage G hr L U) ∂ϱ :=
  integral_map (measurable_blockAverage G hr L).aemeasurable hF

/-- The renormalisation transformation `T` on complex measures: the image under the average.
The numerator `N_k` of [WL] `eq:numerator-integral` is a complex measure. -/
def renormComplex (ν : ComplexMeasure (GField G (L * n))) : ComplexMeasure (GField G n) :=
  ν.map (blockAverage G hr L)

/-- `(Tν)(s) = ν(M⁻¹(s))`. -/
theorem renormComplex_apply (ν : ComplexMeasure (GField G (L * n))) {s : Set (GField G n)}
    (hs : MeasurableSet s) : renormComplex G hr L ν s = ν (blockAverage G hr L ⁻¹' s) :=
  VectorMeasure.map_apply _ (measurable_blockAverage G hr L) hs

/-- `T` preserves the total mass of a complex measure. -/
@[simp]
theorem renormComplex_apply_univ (ν : ComplexMeasure (GField G (L * n))) :
    renormComplex G hr L ν Set.univ = ν Set.univ := by
  rw [renormComplex_apply G hr L ν MeasurableSet.univ, Set.preimage_univ]

/-- `T` is additive on complex measures. -/
theorem renormComplex_add (ν ν' : ComplexMeasure (GField G (L * n))) :
    renormComplex G hr L (ν + ν') = renormComplex G hr L ν + renormComplex G hr L ν' :=
  VectorMeasure.map_add _ _ _

/-- `T` is complex linear on complex measures. -/
theorem renormComplex_smul (c : ℂ) (ν : ComplexMeasure (GField G (L * n))) :
    renormComplex G hr L (c • ν) = c • renormComplex G hr L ν :=
  VectorMeasure.map_smul _

end Renorm

/-! ### The two integrals ([WL] `eq:two-integrals`) -/

section TwoIntegrals

variable (n : ℕ) [NeZero n] (β : ℝ)

/-- The bare density `ϱ₀ = exp (-g₀⁻² A)` times the measure `dU`, at `β = g₀⁻²`
(Core, `thm:inductive`; [WL] `eq:two-integrals`, without the constant `E`, which cancels). -/
def bareMeasure : Measure (GField G n) :=
  (haarField G n).withDensity fun V ↦ ENNReal.ofReal (gibbsWeight G β V)

/-- The integral `Z_K(𝒞) = ∫ f(U) ϱ₀(U) dU` of [WL] `eq:two-integrals`, for an observable
`f`. -/
def numerator (f : GField G n → ℂ) : ℂ :=
  ∫ V, (gibbsWeight G β V : ℂ) * f V ∂haarField G n

/-- The complex measure `N₀ dU = f ϱ₀ dU` of [WL] `eq:numerator-integral`. -/
def bareComplexMeasure (f : GField G n → ℂ) : ComplexMeasure (GField G n) :=
  (haarField G n).withDensityᵥ fun V ↦ (gibbsWeight G β V : ℂ) * f V

/-- The total mass of `ϱ₀ dU` is the partition function `Z_K`. -/
theorem bareMeasure_apply_univ :
    bareMeasure G n β Set.univ = ENNReal.ofReal (partitionFunction G n β) := by
  rw [bareMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    partitionFunction, ofReal_integral_eq_lintegral_ofReal (integrable_gibbsWeight G β)
      (Filter.Eventually.of_forall fun V ↦ (gibbsWeight_pos β V).le)]

instance : IsFiniteMeasure (bareMeasure G n β) :=
  ⟨by rw [bareMeasure_apply_univ]; exact ENNReal.ofReal_lt_top⟩

/-- The weight times a bounded measurable observable is integrable. -/
theorem integrable_gibbsWeight_mul {f : GField G n → ℂ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ V, ‖f V‖ ≤ C) :
    Integrable (fun V ↦ (gibbsWeight G β V : ℂ) * f V) (haarField G n) :=
  (integrable_gibbsWeight G β).ofReal.mul_bdd hf.aestronglyMeasurable
    (Filter.Eventually.of_forall hC)

/-- The total mass of `N₀ dU` is `Z_K(𝒞)`. -/
theorem bareComplexMeasure_apply_univ {f : GField G n → ℂ}
    (hf : Integrable (fun V ↦ (gibbsWeight G β V : ℂ) * f V) (haarField G n)) :
    bareComplexMeasure G n β f Set.univ = numerator G n β f := by
  rw [bareComplexMeasure, withDensityᵥ_apply hf MeasurableSet.univ, Measure.restrict_univ,
    numerator]

/-- [WL] `eq:two-integrals`: `𝔼_K[f] = Z_K(𝒞) / Z_K`. -/
theorem expect_eq_numerator_div (f : GField G n → ℂ) :
    expect G n β f = numerator G n β f / (partitionFunction G n β : ℂ) := rfl

end TwoIntegrals

/-- The expectation is the quotient of the total masses of the images `T N₀` and `T ϱ₀` under
one step of the renormalisation transformation ([WL] `eq:two-integrals` and
`eq:numerator-integral` at `k = 1`; Core, `thm:inductive`(i)). -/
theorem expect_eq_renormComplex_div_renorm [NeZero (L * n)] (β : ℝ)
    {f : GField G (L * n) → ℂ}
    (hf : Integrable (fun V ↦ (gibbsWeight G β V : ℂ) * f V) (haarField G (L * n))) :
    expect G (L * n) β f = renormComplex G hr L (bareComplexMeasure G (L * n) β f) Set.univ /
      ((renorm G hr L (bareMeasure G (L * n) β) Set.univ).toReal : ℂ) := by
  rw [renormComplex_apply_univ, renorm_apply_univ, bareComplexMeasure_apply_univ G _ β hf,
    bareMeasure_apply_univ, ENNReal.toReal_ofReal (partitionFunction_pos G β).le,
    expect_eq_numerator_div]

end WilsonLoop

namespace WilsonLoop

/-! ### Transport along an equality of sizes -/

section Cast

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)
  [NeZero L]

/-- The average commutes with the transport along an equality of sizes. -/
theorem blockAverage_cast {p p' : ℕ} [NeZero p] [NeZero p'] (h : p = p') (V : GField G (L * p)) :
    blockAverage G hr L (V.cast (congrArg (L * ·) h)) = (blockAverage G hr L V).cast h := by
  subst h
  rfl

end Cast

end WilsonLoop

end CoreLean
