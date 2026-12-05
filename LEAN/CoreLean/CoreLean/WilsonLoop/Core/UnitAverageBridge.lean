import CoreLean.WilsonLoop.Core.UnitAverage
import CoreLean.RelativeAverageParts

/-!
# The block average and upstream's `avgM`; the left side of `eq:unit-average` and `Q^{pl}`

Two encodings of the average of a bond of the coarse lattice (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:average`) meet in the step of the Core:

* ours, `CoreLean.Config.blockAverage r L U μ y` (`Proof/BlockAverage.lean`), at the bond of the
  lattice with `m` sites per side from `y` in the direction `μ`, read on the lattice with `L * m`
  sites per side at the image `L y = scaleSite L y`, with the two branches of `eq:average`: the
  logarithm on the ball `‖W - 1‖ ≤ r_G` where every loop of the bond lies in it (the set `𝒪_c`,
  `CoreLean.Config.AvgLoopsAt`), the straight transport `U([c])` elsewhere;
* upstream's `CoreLean.RelativeAverage.avgM V y μ h` (`RelativeAverageDefs.lean`), at the bond of
  length `L = 2h + 1` from the site `y` of the fine lattice, with the logarithm series `LogM` at
  every loop and no second branch.  It is the average of upstream's relative average
  (`def:relative-average`) and of `Q^{pl}` (`CoreLean.RelativeAverage.Qpl`,
  `prop:relative-average`(iii)).

On `𝒪_c` and for odd `L` the two are equal (`CoreLean.Config.blockAverage_eq_avgM`,
`Core/MultiscaleBridge.lean`).  The Core says that the linear part `Q̃` of the left side `F` of
`eq:unit-average` is `Q^{pl}(V^{(n)})` (`def:unit-average`(i)); this file proves it where the
loops of the bond lie strictly inside the ball (`CoreLean.Config.AvgLoopsLtAt`, an open subset
of `𝒪_c`), and proves the holomorphy of the block average and of `F` there from upstream's
holomorphy of `avgM`.

## Main definitions

* `CoreLean.RelativeAverage.avgRatioLog`: the function `B ↦ (1/i) Log(M(e^{iB}V)(c) M(V)(c)⁻¹)`
  whose linear part, divided by `L`, is upstream's `Q^{pl}(V)` (`Qpl_eq_smul_fderiv`).

## Main statements

* `CoreLean.Config.AvgLoopsLtAt.loopsGood`: the strict condition of radius `r ≤ 1` is upstream's
  `RelativeAverage.LoopsGood`.
* `CoreLean.Config.blockAverage_eventuallyEq_avgM`: `M = avgM` near a configuration at which the
  strict condition holds, for a continuous family of configurations.
* `CoreLean.Config.differentiableAt_blockAverage_apply`: the block average is holomorphic where
  the strict condition holds, for holomorphic families of configurations (Core,
  `lem:average-domain`(ii) in the form the proof of `lem:unit-average-bond` uses).
* `CoreLean.Config.differentiableAt_gauge_apply`,
  `CoreLean.AverageHolo.differentiableAt_moveC_apply`: gauge transforms and `e^{iB}U` of
  holomorphic families are holomorphic.
* `CoreLean.WilsonLoop.unitAvgLog_apply_eq_avgRatioLog`,
  `CoreLean.WilsonLoop.unitAvgLog_apply_eventuallyEq_avgRatioLog`: `F(B)(c)` is upstream's
  `avgRatioLog` where the loops of `V` and of `e^{iB}V` lie in `𝒪_c`.
* `CoreLean.WilsonLoop.unitQ_apply_eq_Qpl`, `unitQc_apply_eq_Qpl`: **`Q̃ = Q^{pl}(V)`**
  (`def:unit-average`(i)) at a bond whose loops lie strictly inside the ball of radius `r_G`.
* `CoreLean.WilsonLoop.differentiableAt_unitAvgLog_apply_comp`,
  `differentiableOn_unitAvgLog_apply_of_forall`: `F(B)(c)` is holomorphic, jointly in the
  configuration and in `B`, where the loops lie strictly inside the ball and the matrix under the
  logarithm lies within `1` of `1`.

## Implementation notes

* **The branch.**  Upstream's `avgM` never takes the second branch `U([c])` of `eq:average`; the
  block average takes it off `𝒪_c`.  The bridges therefore carry the hypothesis that the loops lie
  in the ball, closed (`AvgLoopsAt`) for an equality at one configuration, open (`AvgLoopsLtAt`)
  for an equality of germs, which derivatives need (`CoreLean.Config.eventually_avgLoopsLtAt`,
  `Core/BlockAverageLocality.lean`).
* **The centring and the block.**  Our block average is read at `scaleSite L y` with `L / 2`
  points on each side of the centre; upstream's `avgM V y μ h` at a fine site `y` with `h` points
  and the bond length `2h + 1`.  For odd `L`, `h = L / 2` and `2h + 1 = L`; the paths are the same
  (`AverageHolo.avgG`, `RelativeAverage.avgM_eq_avgG`).
* `Q^{pl}` is the derivative at `0` of `avgRatioLog` divided by `2h + 1`, by definition
  (`Qpl_eq_smul_fderiv`); the Core's `Q̃` is the derivative at `0` of `F` divided by `L`
  (`unitQ`).  They agree because the two functions agree near `0`.

## References

* Core, `def:average`, `eq:average`, `lem:average-domain`(ii), `def:relative-average`,
  `prop:relative-average`(iii), `def:unit-average`(i), `lem:unit-average-bond`(i).
-/

open Matrix Filter Topology

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open AverageHolo BlockPaths LatticePaths WilsonLoop

/-! ### `M = avgM` near a configuration of `𝒪_c`, and the holomorphy of `M` -/

namespace Config

variable {n : ℕ} {r : ℝ} {L : ℕ} {μ : Fin 4} {y : Site n}

/-- The strict condition of radius `r ≤ 1` at the loops of a bond is upstream's
`RelativeAverage.LoopsGood` (the loops lie in the domain of `Log`) at `L y`, for odd `L`. -/
theorem AvgLoopsLtAt.loopsGood (hL : Odd L) (hr : r ≤ 1) {U : Config N (L * n)}
    (h : U.AvgLoopsLtAt r L μ y) : RelativeAverage.LoopsGood U (scaleSite L y) μ (L / 2) := by
  intro x Γ Γ'
  have e : ((L : ℕ) : ℤ) = ((2 * (L / 2) + 1 : ℕ) : ℤ) := by
    rw [Nat.two_mul_div_two_add_one_of_odd hL]
  have hl := (h x Γ Γ').trans_le hr
  rw [e] at hl
  exact hl

variable {X : Type*} [TopologicalSpace X]

/-- Near a configuration at which the strict condition holds, along a family of configurations
with continuous values, the block average is upstream's `avgM` (`blockAverage_eq_avgM`). -/
theorem blockAverage_eventuallyEq_avgM [NeZero (L * n)] (hL : Odd L) {U : X → Config N (L * n)}
    {p₀ : X} (hU : ∀ σ w, ContinuousAt (fun p ↦ ((U p σ w : GLN) : Mat)) p₀)
    (h : (U p₀).AvgLoopsLtAt r L μ y) :
    (fun p ↦ (U p).blockAverage r L μ y) =ᶠ[𝓝 p₀]
      fun p ↦ RelativeAverage.avgM (U p) (scaleSite L y) μ (L / 2) :=
  (eventually_avgLoopsLtAt hU h).mono fun _ hp ↦ blockAverage_eq_avgM hL hp.avgLoopsAt

/-- **The block average is holomorphic where the loops lie strictly inside the ball** (Core,
`lem:average-domain`(ii), in the form of the proof of `lem:unit-average-bond`): for odd `L`,
`r ≤ 1` and a family of configurations with holomorphic values at `p₀` whose loops at the bond
`c` lie strictly inside the ball of radius `r` at `p₀`, `p ↦ M(U p)(c)` is holomorphic at `p₀`;
from upstream's `RelativeAverage.avgM_differentiableAt`.  The rest of `lem:average-domain`(ii)
as stated (that `M` maps a neighbourhood into `𝒪_c` and into `G^c`) is not proved here. -/
theorem differentiableAt_blockAverage_apply [NeZero (L * n)] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hL : Odd L) (hr : r ≤ 1) {U : E → Config N (L * n)} {p₀ : E}
    (hU : ∀ σ w, DifferentiableAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀)
    (h : (U p₀).AvgLoopsLtAt r L μ y) :
    DifferentiableAt ℂ (fun p ↦ (((U p).blockAverage r L μ y : GLN) : Mat)) p₀ := by
  have he := blockAverage_eventuallyEq_avgM hL (fun σ w ↦ (hU σ w).continuousAt) h
  exact (RelativeAverage.avgM_differentiableAt U hU _ μ (L / 2)
    (h.loopsGood hL hr)).congr_of_eventuallyEq (he.fun_comp fun W : GLN ↦ (W : Mat))

/-- The values on the positive bonds of the gauge transform `U(p)^g` by a fixed `g` are
holomorphic in `p` where those of `U(p)` are. -/
theorem differentiableAt_gauge_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {U : E → Config N n} {p₀ : E}
    (hU : ∀ σ w, DifferentiableAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀) (g : Site n → GLN)
    (σ : Fin 4) (w : Site n) :
    DifferentiableAt ℂ (fun p ↦ (((U p).gauge g σ w : GLN) : Mat)) p₀ := by
  simp only [gauge, Units.val_mul]
  exact ((differentiableAt_const _).mul (hU σ w)).mul (differentiableAt_const _)

end Config

/-- The values on the positive bonds of `e^{iB(p)} U(p)` are holomorphic in `p` where those of
`U(p)` and the form `B(p)` are.  This generalises upstream's
`RelativeAverage.moveC_differentiableAt` (a fixed configuration, `B(p) = p`). -/
theorem AverageHolo.differentiableAt_moveC_apply {n : ℕ} [NeZero n] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {U : E → Config N n} {B : E → Form1 N n} {p₀ : E}
    (hU : ∀ σ w, DifferentiableAt ℂ (fun p ↦ ((U p σ w : GLN) : Mat)) p₀)
    (hB : DifferentiableAt ℂ B p₀) (σ : Fin 4) (w : Site n) :
    DifferentiableAt ℂ (fun p ↦ ((moveC (U p) (B p) σ w : GLN) : Mat)) p₀ := by
  simp only [moveC, Units.val_mul, expU_val]
  have hBσw : DifferentiableAt ℂ (fun p ↦ B p σ w) p₀ :=
    differentiableAt_pi.1 (differentiableAt_pi.1 hB σ) w
  exact ((NormedSpace.exp_analytic _).differentiableAt.comp p₀ (hBσw.const_smul Complex.I)).mul
    (hU σ w)

/-! ### The function of `Q^{pl}` -/

namespace RelativeAverage

variable {n : ℕ} [NeZero n]

/-- **The left side of `eq:unit-average` with upstream's average**: the function
`B ↦ (1/i) Log(M(e^{iB}V)(c) M(V)(c)⁻¹)` at the bond `c` of length `2h + 1` from `y` in the
direction `μ`, with the average `avgM`; its linear part at `0`, divided by `2h + 1`, is
`Q^{pl}(V)` (`Qpl_eq_smul_fderiv`, Core `def:relative-average`, `prop:relative-average`(iii)).
It is not the logarithm `relLog` of the relative average, which carries the site factors.
It is meant to move to `RelativeAverageParts.lean`, with `Qpl` defined through it, when that file
is next touched. -/
def avgRatioLog (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) (B : Fin 4 → Site n → Mat) :
    Mat :=
  (1 / Complex.I : ℂ) • LogM ((avgM (moveC V B) y μ h * (avgM V y μ h)⁻¹ : GLN) : Mat)

omit [NeZero n] in
/-- `Q^{pl}(V)` is the linear part at `0` of `avgRatioLog`, divided by `2h + 1`. -/
theorem Qpl_eq_smul_fderiv (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    Qpl V y μ h = ((2 * h + 1 : ℕ) : ℂ)⁻¹ • fderiv ℂ (avgRatioLog V y μ h) 0 :=
  rfl

omit [NeZero n] in
/-- `avgRatioLog` vanishes at `B = 0`. -/
@[simp]
theorem avgRatioLog_zero (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    avgRatioLog V y μ h 0 = 0 := by
  simp [avgRatioLog, AverageHolo.moveC_zero, LogM_one]

end RelativeAverage

/-! ### `F` and `Q̃` through upstream's `avgM` -/

namespace WilsonLoop

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)] {V : Config N (L * m)} {μ : Fin 4}
  {y : Site m}

/-- **`F` is upstream's `avgRatioLog` on `𝒪_c`** (Core, `def:unit-average`(i)): where the loops
of the bond `c` of `V` and of `e^{iB}V` lie in the ball of radius `r_G`, the left side of
`eq:unit-average` at `c` is the function of upstream's `Q^{pl}(V)` at the image `L y` of the
first end of `c`, for odd `L`. -/
theorem unitAvgLog_apply_eq_avgRatioLog (hL : Odd L) {B : Form1 N (L * m)}
    (hV : V.AvgLoopsAt r L μ y) (hVB : (moveC V B).AvgLoopsAt r L μ y) :
    unitAvgLog r L V B μ y = RelativeAverage.avgRatioLog V (scaleSite L y) μ (L / 2) B := by
  rw [unitAvgLog, RelativeAverage.avgRatioLog, Config.blockAverage_eq_avgM hL hV,
    Config.blockAverage_eq_avgM hL hVB]

/-- Near a form `B₀` for which the loops of `e^{iB₀}V` lie strictly inside the ball, `F(·)(c)`
is upstream's `avgRatioLog`, if the loops of `V` lie in the ball. -/
theorem unitAvgLog_apply_eventuallyEq_avgRatioLog (hL : Odd L) {B₀ : Form1 N (L * m)}
    (hV : V.AvgLoopsAt r L μ y) (hVB : (moveC V B₀).AvgLoopsLtAt r L μ y) :
    (fun B ↦ unitAvgLog r L V B μ y) =ᶠ[𝓝 B₀]
      RelativeAverage.avgRatioLog V (scaleSite L y) μ (L / 2) :=
  (Config.eventually_avgLoopsLtAt (fun σ w ↦ (RelativeAverage.moveC_hV V B₀ σ w).continuousAt)
    hVB).mono fun _ hB ↦ unitAvgLog_apply_eq_avgRatioLog hL hV hB.avgLoopsAt

/-- **`Q̃ = Q^{pl}(V)`** (Core, `def:unit-average`(i)): at a bond `c` whose loops lie strictly
inside the ball of radius `r_G`, `(Q̃ B)(c)` is upstream's `Q^{pl}(V) B` at the image `L y` of
the first end of `c`, for odd `L` and every form `B`. -/
theorem unitQ_apply_eq_Qpl (hL : Odd L) (hV : V.AvgLoopsLtAt r L μ y) (B : Form1 N (L * m)) :
    unitQ r L V B μ y = RelativeAverage.Qpl V (scaleSite L y) μ (L / 2) B := by
  have he := unitAvgLog_apply_eventuallyEq_avgRatioLog (B₀ := 0) hL hV.avgLoopsAt
    (by rwa [AverageHolo.moveC_zero])
  rw [unitQ_apply, he.fderiv_eq, RelativeAverage.Qpl_eq_smul_fderiv,
    Nat.two_mul_div_two_add_one_of_odd hL, smul_apply]

/-- **`q_c` through `Q^{pl}`**: at a bond `c` whose loops lie strictly inside the ball of radius
`r_G`, `q_c Z = Q^{pl}(V)(δ_{b_0(c)} Z)` at the image `L y` of the first end of `c`. -/
theorem unitQc_apply_eq_Qpl (hL : Odd L) {c : Fin 4 × Site m}
    (hV : V.AvgLoopsLtAt r L c.1 c.2) (Z : Mat) :
    unitQc r L V c Z =
      RelativeAverage.Qpl V (scaleSite L c.2) c.1 (L / 2) (Form1.single (unitCentralBond L c) Z) :=
  unitQ_apply_eq_Qpl hL hV _

/-- **`F` is holomorphic, jointly in the configuration and the form** (Core, the first statement
of `lem:unit-average-bond`(i), from `lem:average-domain`(ii)): for odd `L` and `r ≤ 1`, along
families `V(p)`, `B(p)` holomorphic at `p₀`, `p ↦ F(B(p))(c)` formed with `V(p)` is holomorphic
at `p₀` if at `p₀` the loops of `c` of `V` and of `e^{iB}V` lie strictly inside the ball of
radius `r` and the matrix under the logarithm lies within `1` of `1`. -/
theorem differentiableAt_unitAvgLog_apply_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hL : Odd L) (hr : r ≤ 1) {V : E → Config N (L * m)}
    {B : E → Form1 N (L * m)} {p₀ : E}
    (hV : ∀ σ w, DifferentiableAt ℂ (fun p ↦ ((V p σ w : GLN) : Mat)) p₀)
    (hB : DifferentiableAt ℂ B p₀) (hV₀ : (V p₀).AvgLoopsLtAt r L μ y)
    (hVB₀ : (moveC (V p₀) (B p₀)).AvgLoopsLtAt r L μ y)
    (hlog : ‖(((moveC (V p₀) (B p₀)).blockAverage r L μ y * ((V p₀).blockAverage r L μ y)⁻¹ :
      GLN) : Mat) - 1‖ < 1) :
    DifferentiableAt ℂ (fun p ↦ unitAvgLog r L (V p) (B p) μ y) p₀ := by
  have h1 := Config.differentiableAt_blockAverage_apply hL hr
    (AverageHolo.differentiableAt_moveC_apply hV hB) hVB₀
  have h2 := RelativeAverage.inv_differentiableAt
    (Config.differentiableAt_blockAverage_apply hL hr hV hV₀)
  have hlogd : DifferentiableAt ℂ (LogM (N := N)) _ :=
    (analyticOnNhd_LogM (N := N) _ hlog).differentiableAt
  simp only [unitAvgLog, Units.val_mul] at hlogd ⊢
  exact (hlogd.comp p₀ (h1.mul h2)).const_smul (1 / Complex.I : ℂ)

/-- `F(·)(c)` is holomorphic on a set of forms `B` at which the loops of `c` of `e^{iB}V` lie
strictly inside the ball of radius `r` and the matrix under the logarithm lies within `1` of
`1`, if the loops of `V` do, for odd `L` and `r ≤ 1`. -/
theorem differentiableOn_unitAvgLog_apply_of_forall (hL : Odd L) (hr : r ≤ 1)
    {s : Set (Form1 N (L * m))} (hV : V.AvgLoopsLtAt r L μ y)
    (hs : ∀ B ∈ s, (moveC V B).AvgLoopsLtAt r L μ y ∧
      ‖(((moveC V B).blockAverage r L μ y * (V.blockAverage r L μ y)⁻¹ : GLN) : Mat) - 1‖ < 1) :
    DifferentiableOn ℂ (fun B ↦ unitAvgLog r L V B μ y) s := fun B hB ↦
  (differentiableAt_unitAvgLog_apply_comp (V := fun _ ↦ V) hL hr
    (fun _ _ ↦ differentiableAt_const _) differentiableAt_id hV (hs B hB).1
    (hs B hB).2).differentiableWithinAt

end WilsonLoop

end CoreLean
