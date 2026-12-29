module

public import CoreLean.MultiscaleAverages
public import CoreLean.WilsonLoop.Core.AverageCovariance
public import CoreLean.WilsonLoop.ForMathlib.Algebra.Ring.Parity

/-!
# The block averages and upstream's multiscale averages — `M = Mcfg`, `M^j = Mpow`, `𝒪`

Two encodings of the average of Core `def:average` (`Continuum Limit Drafts/BALABAN_CORE.tex`)
exist in `CoreLean`:

* ours, `CoreLean.WilsonLoop.blockAverage` (`Proof/BlockAverage.lean`), a map
  `GField G (L * n) → GField G n` with the domain `‖W - 1‖ ≤ r_G` and the series logarithm, which
  is `def:average` with both branches of `eq:average`, and its iterate
  `CoreLean.WilsonLoop.averagePow` (`Proof/IteratedAverage.lean`) on the lattices
  `fineSize L n j = L^j n`, with the domain `𝒪 = avgDomain` (`Core/BlockAverageLocality.lean`)
  on which every step takes the first branch;
* upstream's, `CoreLean.MultiscaleAverages.Mcfg` and `Mpow` (`MultiscaleAverages.lean`), on the
  lattices `nn h m k j = 2 L^{m + (k - j)}`, `L = 2h + 1`, with the domain `inN` and the
  logarithm `log` as parameters.  Upstream's retained layer (`RetainedGauge.averaged`,
  `RetainedVariational.DataFibre`, `Qseq`) uses `Mpow` with `inN = True` and `log = LogM`, the
  holomorphic average without the second branch of `eq:average`.

This file proves that they are the same map.

## Main statements

* `CoreLean.RelativeAverage.avgM_eq_avgG`, `CoreLean.Config.blockAverage_eq_avgM`: upstream's
  average `avgM` of a bond is `avgG` with the domain `True` and the series `LogM`, and on `𝒪_c`
  it is the block average, for odd `L`.
* `CoreLean.MultiscaleAverages.Mcfg_LogM_eq_avgM`, `Mpow_LogM_succ_apply`: upstream's holomorphic
  `Mcfg` and `Mpow` are `avgM`, read on the lattice `L · nn (j + 1)` at `scaleSite L y`.
* `CoreLean.MultiscaleAverages.Mcfg_inBall`: `Mcfg` with the domain and the logarithm of the
  Core is the block average, at every configuration.
* `CoreLean.MultiscaleAverages.Mcfg_gauge_of_conj`, `Mcfg_inBall_gauge`: `Mcfg` is gauge
  covariant, for a domain and a logarithm which are invariant, respectively covariant, under the
  conjugations by the values of the gauge transformation (`lem:average`(iii)).
* `CoreLean.MultiscaleAverages.Mcfg_LogM_of_avgLoopsAt`, `Mcfg_LogM_of_avgLoopsIn`: on `𝒪_c`
  the holomorphic `Mcfg` is the block average.
* `CoreLean.MultiscaleAverages.Mpow_LogM_of_avgLoopsIn`: the same for `Mpow`, level by level;
  `Mpow_LogM_of_avgLoopsIn'`, with the hypothesis on the holomorphic levels.
* `CoreLean.MultiscaleAverages.eventuallyEq_Mpow_LogM_inBall`: near a configuration whose loops of
  every level lie strictly inside the ball, along a family continuous in the holomorphic averages,
  the holomorphic `Mpow` is the Core's.
* `CoreLean.MultiscaleAverages.Mpow_inBall_one`: the Core's averages of the trivial configuration
  are trivial.
* `CoreLean.WilsonLoop.toConfig_blockAverage_cast`, `toConfig_blockAverage_eq_Mcfg`:
  `M = Mcfg` on gauge fields.
* `CoreLean.WilsonLoop.toConfig_averagePow`, `toConfig_averagePow_cast`: `M^j = Mpow` for
  `j ≤ k`, at every field.
* `CoreLean.WilsonLoop.mem_avgDomain_succ_iff`: `𝒪` read from the coarse end.
* `CoreLean.WilsonLoop.mem_avgDomain_iff_Mpow`: `𝒪` in upstream's terms, level by level.
* `CoreLean.WilsonLoop.toConfig_averagePow_eq_Mpow_LogM`: on `𝒪`, `M^j` is upstream's
  holomorphic `Mpow`.
* `CoreLean.WilsonLoop.Scales.cellNum_eq_nn`, `Scales.size_eq_nn`: the lattices `T^{(j)}` of a
  run are upstream's, with `h = Scales.blockRadius = (L - 1) / 2` (upstream's
  `SequenceAverages.hS`).
* `CoreLean.WilsonLoop.toConfig_fieldAverage_cast`,
  `toConfig_fieldAverage_cast_eq_Mpow_LogM`, `toConfig_blockAverage_cellNum`: the same on the
  lattices of a run.
* `CoreLean.WilsonLoop.up_eq_scaleSite`, `up_eq_cast_scaleSite`, `coarseIncl_cast_apply`,
  `coarseIncl_succ_cast`: upstream's `up` is `scaleSite` (along any identification of the
  lattices), and `coarseIncl` is the iterate of `up`;
  `CoreLean.WilsonLoop.Scales.up_cast_eq_cast_scaleSite`: the same on the lattices of a run.
* `CoreLean.WilsonLoop.Scales.isGaugeField_Mpow`: the averages of a gauge field, read on
  upstream's lattices, are gauge fields.

## Implementation notes

* **Sizes.** The sizes of the two encodings are equal only propositionally: `nn j = L · nn (j+1)`
  holds for `j < k` only (`nn_succ`), `fineSize L n j = L^j n` is a recursion on `j`, and
  upstream's own `N0 S = 2 L^{m + k}` (`SequenceAverages.N0_eq`) and `S.L = 2 hS + 1`
  (`SequenceAverages.L_eq`) are propositional.  No choice of our definitions can make them
  definitional, so the identifications go along `CoreLean.WilsonLoop.GField.cast`
  (`Lattice/GFieldCast.lean`) and its counterpart `CoreLean.Config.cast` for configurations
  (`Lattice/ConfigCast.lean`; `GField.toConfig_cast`).  The statements for an arbitrary
  presentation `L = 2h + 1`, `n = nn j` of the sizes (`toConfig_averagePow_cast`, …) let a user
  choose any equality proofs.
* **The two branches.** `Mcfg` with the domain `True` does not take the second branch
  `U([c])` of `eq:average` off `𝒪_c`, so upstream's `RetainedGauge.averaged` is the Core's `M^j`
  only on `𝒪` (`toConfig_averagePow_eq_Mpow_LogM`).  Here `𝒪` is global: every level, every
  bond.  The regular fields `𝔘(α₀)` of the Core control plaquettes only on the `Ω_j`
  (`def:regular-fields`(i)), so they need not lie in `𝒪`; for the fibres `𝔙(V)` only the
  averages feeding the bonds of each `Γ_j` matter.  The local, iterated version of
  `Mcfg_LogM_of_avgLoopsAt` on the backward cone of a bond, and its consequence for the
  constraints of `𝔙_W(V)`, are in `Core/LocalAverages.lean`
  (`CoreLean.MultiscaleAverages.Mpow_LogM_apply_of_cone`,
  `CoreLean.WilsonLoop.mem_constraintSet_iff_Mpow_LogM`).
* The block of `L = 2h + 1` points has `h = L / 2` points on each side of its centre in
  `Config.blockAverage`, and `h` in `Mcfg`; for odd `L` these agree.

## References

* Core, `def:average`, `eq:average-exponent`, `eq:average`, `def:block-paths`,
  `def:lattices`.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace CoreLean

open MultiscaleAverages AverageHolo BlockPaths

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open WilsonLoop

/-! ### One step: `M = Mcfg` -/

namespace AverageHolo

/-- The block average at the image `L y` of a coarse site, read in a lattice with `n = L p`
sites per side, is the block average of the configuration transported to the lattice with
`L p` sites per side at `scaleSite L y`. -/
theorem avgG_natCast_mul_eq_avgG_cast {L n p : ℕ} [NeZero n] [NeZero p] [NeZero (L * p)]
    (e : n = L * p) (inN : GLN → Prop) (log : GLN → Mat) (V : Config N n) (y : Site p)
    (κ : Fin 4) (h' : ℕ) (L' : ℤ) :
    avgG inN log V (fun ν ↦ ((L * (y ν).val : ℕ) : ZMod n)) κ h' L' =
      avgG inN log (V.cast e) (scaleSite L y) κ h' L' := by
  subst e
  rfl

end AverageHolo

/-- Upstream's average `avgM` with `Log` is the average `avgG` with the domain `True` and the
series `LogM`. -/
theorem RelativeAverage.avgM_eq_avgG {n : ℕ} [NeZero n] (V : Config N n) (y : Site n)
    (μ : Fin 4) (h : ℕ) :
    RelativeAverage.avgM V y μ h =
      avgG (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) V y μ h (2 * h + 1 : ℕ) := by
  unfold RelativeAverage.avgM
  rw [avgLogU_eq_avgLogZ, avgLogZ_eq_avgZ]
  rfl

/-- **On `𝒪_c` the block average is upstream's `avgM`** (Core, `def:average`, the first branch of
`eq:average`): for odd `L`, `M(U)(c)` at the bond `c` from `y` in the direction `μ` is
`avgM U (L y) μ (L / 2)`, the average with the series `LogM` at the image `L y` of `y`
(`Config.avgLoopsAt_iff_loopsIn`, `RelativeAverage.LoopsIn.avgG_eq_avgM`). -/
theorem Config.blockAverage_eq_avgM {r : ℝ} {L n : ℕ} [NeZero (L * n)] (hL : Odd L)
    {U : Config N (L * n)} {μ : Fin 4} {y : Site n} (hU : U.AvgLoopsAt r L μ y) :
    U.blockAverage r L μ y = RelativeAverage.avgM U (scaleSite L y) μ (L / 2) := by
  have e := ((Config.avgLoopsAt_iff_loopsIn hL).1 hU).avgG_eq_avgM (log := Average.logU)
    fun _ _ ↦ rfl
  rwa [Nat.two_mul_cast_div_two_add_one_of_odd hL] at e

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- The lattices `T^{(j)}` of upstream have at least two points per side. -/
theorem two_le_nn (h m k j : ℕ) : 2 ≤ nn h m k j :=
  Nat.le_mul_of_pos_right 2 (Nat.pow_pos (Nat.succ_pos _))

/-- **The average of upstream's `Mcfg` is the block average** `avgG` at `L y` of the
configuration transported to the lattice with `L · nn (j + 1)` sites per side, `L = 2h + 1`,
for any domain and logarithm. -/
theorem Mcfg_apply (hj : j < k) (inN : GLN → Prop) (log : GLN → Mat)
    (V : Config N (nn h m k j)) (κ : Fin 4) (y : Site (nn h m k (j + 1))) :
    Mcfg h m k inN log j V κ y =
      avgG inN log (V.cast (nn_succ h m k j hj)) (scaleSite (2 * h + 1) y) κ h
        ((2 * h + 1 : ℕ) : ℤ) := by
  rw [← avgG_natCast_mul_eq_avgG_cast]
  unfold Mcfg up
  push_cast
  rfl

variable {r : ℝ}

/-- **Upstream's `Mcfg` with the domain and logarithm of the Core is the block average**
(Core, `def:average`, both branches of `eq:average`): with the domain `‖W - 1‖ ≤ r` and the
logarithm `LogM` it is `M` of the configuration transported along `nn j = L · nn (j + 1)`,
`L = 2h + 1`, at every configuration. -/
theorem Mcfg_inBall (hj : j < k) (V : Config N (nn h m k j)) :
    Mcfg h m k (Average.InBall r) Average.logU j V =
      (V.cast (nn_succ h m k j hj)).blockAverage r (2 * h + 1) := by
  funext κ y
  rw [Mcfg_apply hj, Config.blockAverage, show (2 * h + 1) / 2 = h by omega]

/-- **Upstream's holomorphic average is `avgM`**, in the form of the block averages: `Mcfg` with
the domain `True` and the series `LogM` (the average of `RetainedGauge.averaged`) at the bond of
`T^{(j+1)}` from `y` is `avgM` at `scaleSite L y`, `L = 2h + 1`, of the configuration transported
to the lattice with `L · nn (j + 1)` sites per side (Core, `def:average`).  Upstream's
`MultiscaleAverages.Mcfg_LogM` is the same average read on `T^{(j)}` itself, at `up y`. -/
theorem Mcfg_LogM_eq_avgM (hj : j < k) (V : Config N (nn h m k j)) (κ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    Mcfg h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) j V κ y =
      RelativeAverage.avgM (V.cast (nn_succ h m k j hj)) (scaleSite (2 * h + 1) y) κ h := by
  rw [Mcfg_apply hj, RelativeAverage.avgM_eq_avgG]

/-- **On `𝒪_c`, upstream's holomorphic average is the block average**: where the loops of the
bond `c = (κ, y)` lie in the ball of radius `r` (the first branch of `eq:average`, Core
`def:average`), `Mcfg` with the domain `True` and the series `LogM` (upstream's
`RetainedGauge.averaged`, `Mcfg_LogM`) is the block average `M`. -/
theorem Mcfg_LogM_of_avgLoopsAt (hj : j < k) (V : Config N (nn h m k j)) (κ : Fin 4)
    (y : Site (nn h m k (j + 1)))
    (hV : (V.cast (nn_succ h m k j hj)).AvgLoopsAt r (2 * h + 1) κ y) :
    Mcfg h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) j V κ y =
      (V.cast (nn_succ h m k j hj)).blockAverage r (2 * h + 1) κ y := by
  have e := Config.blockAverage_eq_avgM ⟨h, rfl⟩ hV
  rw [show (2 * h + 1) / 2 = h by omega] at e
  rw [Mcfg_LogM_eq_avgM hj, e]

/-- Upstream's holomorphic average `Mcfg` is the block average `M` on `⋂_c 𝒪_c`. -/
theorem Mcfg_LogM_of_avgLoopsIn (hj : j < k) (V : Config N (nn h m k j))
    (hV : (V.cast (nn_succ h m k j hj)).AvgLoopsIn r (2 * h + 1)) :
    Mcfg h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) j V =
      (V.cast (nn_succ h m k j hj)).blockAverage r (2 * h + 1) :=
  funext fun κ ↦ funext fun y ↦ Mcfg_LogM_of_avgLoopsAt hj V κ y (hV κ y)

/-- **On `𝒪`, upstream's holomorphic iterated average is the iterated block average**: if, at
every level `i < j`, the loops of every bond of `T^{(i+1)}` of the averaged configuration lie in
the ball of radius `r` (the first branch of `eq:average` at every step), then `Mpow` with the
domain `True` and the series `LogM` (upstream's `RetainedGauge.averaged`) agrees with `Mpow`
with the domain and the logarithm of the Core up to the level `j`.  `Mpow_LogM_of_avgLoopsIn'`
takes the hypothesis on the holomorphic levels instead. -/
theorem Mpow_LogM_of_avgLoopsIn (U : Config N (nn h m k 0)) (hj : j ≤ k)
    (hU : ∀ i (hi : i < j), ((Mpow h m k (Average.InBall r) Average.logU U i).cast
      (nn_succ h m k i (by omega))).AvgLoopsIn r (2 * h + 1)) :
    Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U j =
      Mpow h m k (Average.InBall r) Average.logU U j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Mpow, Mpow, ih (by omega) fun i hi ↦ hU i (by omega), Mcfg_inBall (by omega)]
    exact Mcfg_LogM_of_avgLoopsIn (by omega) _ (hU j (by omega))

/-- **On `⋂_c 𝒪_c` at every level, read on the holomorphic averages, these are the Core's**: if
at every level `i < j` the loops of every bond of the holomorphic average `Mpow U i` lie in the
ball of radius `r`, then the holomorphic `Mpow U j` is the Core's `M^j(U)`.  This is
`Mpow_LogM_of_avgLoopsIn` with the hypothesis on the holomorphic averages instead of the Core's,
which agree at the lower levels. -/
theorem Mpow_LogM_of_avgLoopsIn' (U : Config N (nn h m k 0)) (hj : j ≤ k)
    (hU : ∀ i (hi : i < j), ((Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U i).cast
      (nn_succ h m k i (by omega))).AvgLoopsIn r (2 * h + 1)) :
    Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U j =
      Mpow h m k (Average.InBall r) Average.logU U j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    refine Mpow_LogM_of_avgLoopsIn U hj fun i hi ↦ ?_
    rw [← ih i hi (by omega) fun l hl ↦ hU l (by omega)]
    exact hU i hi

/-- **Near a configuration whose loops of every level lie strictly inside the ball, the Core's
averages are the holomorphic ones**: along a family whose holomorphic averages of the levels
`i < j` have values continuous at `p₀`, if at `p₀` the loops of every bond of the Core's `M^i`,
`i < j`, lie in the open ball of radius `r`, then `Mpow U(p) j` with the domain `True` and the
series `LogM` is the Core's `M^j(U(p))` for `p` near `p₀` (the strict condition is open,
`Config.eventually_avgLoopsLtAt`; `Mpow_LogM_of_avgLoopsIn'`). -/
theorem eventuallyEq_Mpow_LogM_inBall {X : Type*} [TopologicalSpace X]
    {U : X → Config N (nn h m k 0)} {p₀ : X} (hj : j ≤ k)
    (hc : ∀ i < j, ∀ σ w, ContinuousAt (fun p ↦
      ((Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U p) i σ w : GLN) : Mat)) p₀)
    (h₀ : ∀ i (hi : i < j) μ y, ((Mpow h m k (Average.InBall r) Average.logU (U p₀) i).cast
      (nn_succ h m k i (by omega))).AvgLoopsLtAt r (2 * h + 1) μ y) :
    ∀ᶠ p in 𝓝 p₀, Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U p) j =
      Mpow h m k (Average.InBall r) Average.logU (U p) j := by
  -- at `p₀` the holomorphic averages of the lower levels are the Core's
  have e₀ : ∀ i (hi : i < j), Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U p₀) i =
      Mpow h m k (Average.InBall r) Average.logU (U p₀) i := fun i hi ↦
    Mpow_LogM_of_avgLoopsIn _ (by omega) fun l hl μ y ↦ (h₀ l (by omega) μ y).avgLoopsAt
  -- near `p₀` the loops of the holomorphic averages of the lower levels lie in the open ball
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ (i : Fin j) μ y,
      ((Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (U p) i).cast
        (nn_succ h m k i (by omega))).AvgLoopsLtAt r (2 * h + 1) μ y := by
    refine eventually_all.2 fun i ↦ eventually_all.2 fun μ ↦ eventually_all.2 fun y ↦ ?_
    refine Config.eventually_avgLoopsLtAt (fun σ w ↦ ?_) (by rw [e₀ i i.2]; exact h₀ i i.2 μ y)
    simp only [Config.cast_apply]
    exact hc i i.2 σ _
  filter_upwards [hev] with p hp
  exact Mpow_LogM_of_avgLoopsIn' _ hj fun i hi μ y ↦
    (hp ⟨i, hi⟩ μ y).avgLoopsAt

/-- **The Core's averages of the trivial configuration are trivial**, at every level `j ≤ k` and
for every radius: each level is the block average of the level below (`Mcfg_inBall`), and the
block average of the trivial configuration is trivial (`Config.blockAverage_one`). -/
theorem Mpow_inBall_one (hj : j ≤ k) :
    Mpow h m k (Average.InBall r) Average.logU (1 : Config N (nn h m k 0)) j = 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have : NeZero ((2 * h + 1) * nn h m k (j + 1)) := ⟨by
      rw [← nn_succ h m k j (by omega)]; exact NeZero.ne _⟩
    rw [Mpow, Mcfg_inBall (by omega), ih (by omega), Config.cast_one, Config.blockAverage_one]

/-- Upstream's holomorphic iterated average at the level `j + 1` is `avgM` of the level `j`, in
the form of the block averages (`Mcfg_LogM_eq_avgM`). -/
theorem Mpow_LogM_succ_apply (hj : j < k) (U : Config N (nn h m k 0)) (κ : Fin 4)
    (y : Site (nn h m k (j + 1))) :
    Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U (j + 1) κ y =
      RelativeAverage.avgM ((Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) U j).cast
        (nn_succ h m k j hj)) (scaleSite (2 * h + 1) y) κ h :=
  Mcfg_LogM_eq_avgM hj _ κ y

end MultiscaleAverages

/-! ### The iterated average: `M^j = Mpow` -/

namespace WilsonLoop

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {h m k j : ℕ}

/-- **One step**: the block average of a gauge field of `T^{(j)}`, `j < k`, is upstream's
`Mcfg` with the domain and the logarithm of the Core (`def:average`). -/
theorem toConfig_blockAverage_cast (hj : j < k) (V : GField G (nn h m k j)) :
    (blockAverage G hr (2 * h + 1) (V.cast (nn_succ h m k j hj))).toConfig =
      Mcfg h m k (Average.InBall r) Average.logU j V.toConfig := by
  rw [Mcfg_inBall hj, ← GField.toConfig_cast]
  rfl

/-- The lattice `L` times finer than `T^{(j+1)}` is `T^{(j)}`, for any presentation `L = 2h + 1`,
`p = nn (j + 1)` of the sizes. -/
theorem mul_eq_nn {L p : ℕ} (hL : L = 2 * h + 1) (hp : p = nn h m k (j + 1)) (hj : j < k) :
    L * p = nn h m k j := by
  rw [hL, hp, nn_succ h m k j hj]

/-- `M = Mcfg` (`toConfig_blockAverage_cast`) for any presentation `L = 2h + 1`,
`p = nn (j + 1)` of the sizes. -/
theorem toConfig_blockAverage_eq_Mcfg {L p : ℕ} [NeZero L] [NeZero p] (hL : L = 2 * h + 1)
    (hp : p = nn h m k (j + 1)) (hj : j < k) (V : GField G (L * p)) :
    ((blockAverage G hr L V).cast hp).toConfig =
      Mcfg h m k (Average.InBall r) Average.logU j (V.cast (mul_eq_nn hL hp hj)).toConfig := by
  subst hL hp
  rw [← toConfig_blockAverage_cast hr hj, GField.cast_cast]
  rfl

/-- The lattice `j` steps finer than the lattice with `nn j = 2 L^{m + (k - j)}` sites per side,
`L = 2h + 1`, `j ≤ k`, is the lattice with `nn 0` sites per side. -/
theorem fineSize_nn (hj : j ≤ k) : fineSize (2 * h + 1) (nn h m k j) j = nn h m k 0 := by
  rw [fineSize_eq, nn, nn, mul_left_comm, ← pow_add]
  congr 2
  omega

/-- **The iterated average is upstream's `Mpow`** with the domain and the logarithm of the Core
(`def:average`): for `j ≤ k`, `M^j(U) = Mpow U j` at every gauge field `U` of the fine lattice,
`L = 2h + 1`. -/
theorem toConfig_averagePow (hj : j ≤ k) (V : GField G (fineSize (2 * h + 1) (nn h m k j) j)) :
    (averagePow G hr (2 * h + 1) j V).toConfig =
      Mpow h m k (Average.InBall r) Average.logU (V.cast (fineSize_nn hj)).toConfig j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hjk : j < k := by omega
    have e : fineSize (2 * h + 1) (nn h m k (j + 1)) (j + 1) =
        fineSize (2 * h + 1) (nn h m k j) j :=
      (fineSize_nn hj).trans (fineSize_nn hjk.le).symm
    have hV := ih hjk.le (V.cast e)
    rw [GField.cast_cast] at hV
    rw [Mpow, ← hV, ← toConfig_blockAverage_cast hr hjk, averagePow_succ',
      ← averagePow_cast hr (2 * h + 1) (nn_succ h m k j hjk), GField.cast_cast]

/-- The lattice `j` steps finer than `T^{(j)}` is the fine lattice `T^{(0)}` of upstream, for
any presentation `L = 2h + 1`, `n = nn j` of the sizes. -/
theorem fineSize_eq_nn {L n : ℕ} (hL : L = 2 * h + 1) (hn : n = nn h m k j) (hj : j ≤ k) :
    fineSize L n j = nn h m k 0 := by
  subst hL hn
  exact fineSize_nn hj

/-- `M^j = Mpow` (`toConfig_averagePow`) for any presentation `L = 2h + 1`, `n = nn j` of the
sizes, with the iterated average transported to the lattice `T^{(j)}` of upstream. -/
theorem toConfig_averagePow_cast {L n : ℕ} [NeZero L] [NeZero n] (hL : L = 2 * h + 1)
    (hn : n = nn h m k j) (hj : j ≤ k) (V : GField G (fineSize L n j)) :
    ((averagePow G hr L j V).cast hn).toConfig =
      Mpow h m k (Average.InBall r) Average.logU (V.cast (fineSize_eq_nn hL hn hj)).toConfig j := by
  subst hL hn
  exact toConfig_averagePow hr hj V

/-! ### The domain `𝒪` of the iterated average, read from the coarse end -/

section AvgDomain

variable (L : ℕ) [NeZero L]

omit [CompactSpace G.carrier] [NeZero L] in
/-- The loops of a configuration lie in the ball if and only if those of the transported
configuration do. -/
theorem avgLoopsIn_cast {p p' : ℕ} (e : p = p') (U : Config N (L * p)) :
    (U.cast (congrArg (L * ·) e)).AvgLoopsIn r L ↔ U.AvgLoopsIn r L := by
  subst e
  rfl

/-- The domain `𝒪` is invariant under the transport along an equality of sizes. -/
theorem cast_mem_avgDomain_iff {p p' : ℕ} [NeZero p] [NeZero p'] (e : p = p') (i : ℕ)
    (V : GField G (fineSize L p i)) :
    V.cast (congrArg (fineSize L · i) e) ∈ avgDomain hr L i ↔ V ∈ avgDomain hr L i := by
  subst e
  rfl

/-- **`𝒪` read from the coarse end**: a field lies in the domain of `M^{i+1}` if and only if
it lies in the domain of the first `i` steps, from the lattice `i + 1` steps finer to the
lattice `L` times finer, and the loops of the last step lie in the ball. -/
theorem mem_avgDomain_succ_iff {n : ℕ} [NeZero n] (i : ℕ) (V : GField G (fineSize L n (i + 1))) :
    V ∈ avgDomain hr L (i + 1) ↔
      V.cast (fineSize_succ_eq L n i) ∈ avgDomain hr L (n := L * n) i ∧
        (averagePow G hr L (n := L * n) i (V.cast (fineSize_succ_eq L n i))).toConfig.AvgLoopsIn
          r L := by
  induction i generalizing n with
  | zero =>
    simp only [avgDomain, Set.mem_ofPred_eq, Set.mem_univ, and_true, true_and]
    rfl
  | succ i ih =>
    have e : fineSize L n (i + 1) = fineSize L (L * n) i := fineSize_succ_eq L n i
    change V.toConfig.AvgLoopsIn r L ∧ blockAverage G hr L V ∈ avgDomain hr L (i + 1) ↔
      ((V.cast (fineSize_succ_eq L n (i + 1))).toConfig.AvgLoopsIn r L ∧
        blockAverage G hr L (V.cast (congrArg (L * ·) e)) ∈ avgDomain hr L i) ∧
        (averagePow G hr L (n := L * n) i (blockAverage G hr L
          (V.cast (congrArg (L * ·) e)))).toConfig.AvgLoopsIn r L
    rw [ih, ← blockAverage_cast hr L e V, and_assoc]
    refine and_congr_left' ((avgLoopsIn_cast L e V.toConfig).symm.trans ?_)
    rw [GField.toConfig_cast]
    exact Iff.rfl

/-- **`𝒪` in upstream's terms**: a field of the fine lattice lies in the domain `𝒪` of `M^j`,
`j ≤ k`, if and only if, at every level `i < j`, the loops of every bond of `T^{(i+1)}` of the
averaged configuration `Mpow U i` lie in the ball of radius `r`. -/
theorem mem_avgDomain_iff_Mpow (hj : j ≤ k) (V : GField G (fineSize (2 * h + 1) (nn h m k j) j)) :
    V ∈ avgDomain hr (2 * h + 1) j ↔ ∀ i (hi : i < j),
      ((Mpow h m k (Average.InBall r) Average.logU (V.cast (fineSize_nn hj)).toConfig i).cast
        (nn_succ h m k i (by omega))).AvgLoopsIn r (2 * h + 1) := by
  induction j with
  | zero => simp only [avgDomain, Set.mem_univ, Nat.not_lt_zero, IsEmpty.forall_iff, implies_true]
  | succ j ih =>
    have hjk : j < k := by omega
    have e : fineSize (2 * h + 1) (nn h m k (j + 1)) (j + 1) =
        fineSize (2 * h + 1) (nn h m k j) j :=
      (fineSize_nn hj).trans (fineSize_nn hjk.le).symm
    have hW : V.cast (fineSize_succ_eq (2 * h + 1) (nn h m k (j + 1)) j) =
        (V.cast e).cast (congrArg (fineSize (2 * h + 1) · j) (nn_succ h m k j hjk)) := by
      rw [GField.cast_cast]
    rw [mem_avgDomain_succ_iff, hW, cast_mem_avgDomain_iff hr _ (nn_succ h m k j hjk),
      averagePow_cast hr (2 * h + 1) (nn_succ h m k j hjk),
      GField.toConfig_cast, toConfig_averagePow hr hjk.le, ih hjk.le, GField.cast_cast]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · exact h1 i hi
      · exact h2
    · exact fun H ↦ ⟨fun i hi ↦ H i (by omega), H j (by omega)⟩

/-- **On `𝒪`, the iterated average is upstream's holomorphic `Mpow`** (`RetainedGauge.averaged`,
the domain `True` and the series `LogM`): for `j ≤ k` and a field in the domain `𝒪` of `M^j`,
`M^j(U) = Mpow U j`.  Off `𝒪` the two differ: `M^j` takes the second branch `U([c])` of
`eq:average` (Core, `def:average`), `Mpow` does not. -/
theorem toConfig_averagePow_eq_Mpow_LogM (hj : j ≤ k)
    (V : GField G (fineSize (2 * h + 1) (nn h m k j) j)) (hV : V ∈ avgDomain hr (2 * h + 1) j) :
    (averagePow G hr (2 * h + 1) j V).toConfig =
      Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat)) (V.cast (fineSize_nn hj)).toConfig j := by
  rw [toConfig_averagePow hr hj,
    Mpow_LogM_of_avgLoopsIn _ hj ((mem_avgDomain_iff_Mpow hr hj V).1 hV)]

/-- `M^j = Mpow` on `𝒪` (`toConfig_averagePow_eq_Mpow_LogM`) for any presentation `L = 2h + 1`,
`n = nn j` of the sizes. -/
theorem toConfig_averagePow_cast_eq_Mpow_LogM {L n : ℕ} [NeZero L] [NeZero n]
    (hL : L = 2 * h + 1) (hn : n = nn h m k j) (hj : j ≤ k) (V : GField G (fineSize L n j))
    (hV : V ∈ avgDomain hr L j) :
    ((averagePow G hr L j V).cast hn).toConfig =
      Mpow h m k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
        (V.cast (fineSize_eq_nn hL hn hj)).toConfig j := by
  subst hL hn
  exact toConfig_averagePow_eq_Mpow_LogM hr hj V hV

end AvgDomain

/-! ### The inclusion of the coarse lattices -/

/-- Reading a residue modulo `p` modulo `n = p` does not change it. -/
private theorem natCast_val_natCast {n p : ℕ} (e : n = p) (a : ℕ) :
    ((((a : ZMod p)).val : ℕ) : ZMod n) = (a : ZMod n) := by
  subst e
  simp

/-- **Upstream's `up` is `scaleSite`**: the site `L y` of `T^{(j)}` of a site `y` of `T^{(j+1)}`
is the image of `y` under `scaleSite L`, transported along `L · nn (j + 1) = nn j`. -/
theorem up_eq_scaleSite (hj : j < k) (y : Site (nn h m k (j + 1))) :
    up h m k j y = fun σ ↦ ((scaleSite (2 * h + 1) y σ).val : ZMod (nn h m k j)) := by
  funext σ
  exact (natCast_val_natCast (nn_succ h m k j hj) _).symm

/-- `scaleSite L` commutes with the transport along equalities of sizes. -/
theorem scaleSite_cast {n n' : ℕ} (L : ℕ) (e : n = n') (y : Site n) :
    scaleSite L (y.cast e) = (scaleSite L y).cast (congrArg (L * ·) e) := by
  subst e
  rfl

/-- **Upstream's `up` is `scaleSite` along a cast**: the site `L y` of `T^{(j)}` of a site `y` of
`T^{(j+1)}` is `scaleSite L y` of the unit lattice of `T^{(j+1)}`, for `L = 2h + 1`, transported
along any `e : L · nn (j + 1) = nn j`. -/
theorem up_eq_cast_scaleSite {L : ℕ} (hL : L = 2 * h + 1) (hj : j < k)
    (e : L * nn h m k (j + 1) = nn h m k j) (y : Site (nn h m k (j + 1))) :
    up h m k j y = (scaleSite L y).cast e := by
  subst hL
  rw [up_eq_scaleSite hj, Site.cast_eq_natCast_val]

/-- The inclusion `y ↦ L^j y` of `T^{(j)}` in the fine lattice `T^{(0)}` of upstream. -/
theorem coarseIncl_cast_apply (hj : j ≤ k) (y : Site (nn h m k j)) (σ : Fin 4) :
    (((coarseIncl (2 * h + 1) j y σ).val : ℕ) : ZMod (nn h m k 0)) =
      (((2 * h + 1) ^ j * (y σ).val : ℕ) : ZMod (nn h m k 0)) := by
  rw [coarseIncl_apply, natCast_val_natCast (fineSize_nn hj).symm]

/-- **`coarseIncl` is the iterated `up`**: the inclusion of `T^{(j+1)}` in the fine lattice is
upstream's `up` from `T^{(j+1)}` to `T^{(j)}` followed by the inclusion of `T^{(j)}`; with
`coarseIncl 0 = id` this determines it. -/
theorem coarseIncl_succ_cast (hj : j + 1 ≤ k) (y : Site (nn h m k (j + 1))) :
    (fun σ ↦ ((coarseIncl (2 * h + 1) (j + 1) y σ).val : ZMod (nn h m k 0))) =
      fun σ ↦ ((coarseIncl (2 * h + 1) j (up h m k j y) σ).val : ZMod (nn h m k 0)) := by
  funext σ
  rw [coarseIncl_cast_apply hj, coarseIncl_cast_apply (by omega), ZMod.natCast_eq_natCast_iff',
    ← fineSize_nn (h := h) (m := m) (j := j) (by omega), fineSize_eq, up, ZMod.val_natCast,
    Nat.mul_mod_mul_left, Nat.mod_mod, pow_succ, mul_assoc, Nat.mul_mod_mul_left]

/-! ### The scales of a run -/

namespace Scales

variable (S : Scales)

/-- The number `h = (L - 1) / 2` of points on each side of the centre of a block of `L = 2h + 1`
points; upstream's `SequenceAverages.hS` for the same `L`. -/
def blockRadius : ℕ := (S.L - 1) / 2

theorem L_eq_two_mul_blockRadius_add_one : S.L = 2 * S.blockRadius + 1 := by
  obtain ⟨a, ha⟩ := S.odd_L
  unfold blockRadius
  omega

/-- `2 h + 1 = L` in `ℝ`, with `h` the half-width of the blocks. -/
theorem two_mul_blockRadius_add_one_cast : (2 * (S.blockRadius : ℝ) + 1) = S.L := by
  exact_mod_cast S.L_eq_two_mul_blockRadius_add_one.symm

theorem L_div_two : S.L / 2 = S.blockRadius := by
  have := S.L_eq_two_mul_blockRadius_add_one
  omega

variable {S}

/-- **`cellNum = nn`**: the lattice `T^{(j)}`, `j ≤ k`, has upstream's number
`nn h m_𝕋 k j = 2 L^{m_𝕋 + (k - j)}` of points per side. -/
theorem cellNum_eq_nn {j : ℕ} (hj : j ≤ S.k) : S.cellNum j = nn S.blockRadius S.mT S.k j := by
  rw [cellNum, nn, ← S.L_eq_two_mul_blockRadius_add_one, Nat.add_sub_assoc hj]

variable (S)

/-- The fine lattice is upstream's lattice `T^{(0)}`. -/
theorem size_eq_nn : S.size = nn S.blockRadius S.mT S.k 0 := by
  rw [← S.cellNum_zero, cellNum_eq_nn (Nat.zero_le _)]

variable {S} in
/-- **Upstream's `up` is `scaleSite L` on the lattices of the scales**: the site `L y` of
`T^{(j)}` of a site `y` of `T^{(j+1)}`, `j + 1 ≤ k`, is the image of `y` in the unit lattice of
`T^{(j+1)}`, transported along `L · cellNum (j + 1) = nn j`. -/
theorem up_cast_eq_cast_scaleSite {j : ℕ} (hj : j + 1 ≤ S.k) (y : Site (S.cellNum (j + 1)))
    (e : S.L * S.cellNum (j + 1) = nn S.blockRadius S.mT S.k j) :
    up S.blockRadius S.mT S.k j (y.cast (cellNum_eq_nn hj)) = (scaleSite S.L y).cast e := by
  rw [up_eq_cast_scaleSite S.L_eq_two_mul_blockRadius_add_one hj
    ((congrArg (S.L * ·) (cellNum_eq_nn hj)).symm.trans e), scaleSite_cast, Site.cast_cast]

end Scales

/-- **The averages of the fine lattice are upstream's `Mpow`** with the domain and the logarithm
of the Core (`def:average`): for `j ≤ k`, `M^j(U)` on `T^{(j)}` is `Mpow U j`, the lattices being
identified along `cellNum = nn`. -/
theorem toConfig_fieldAverage_cast (S : Scales) {j : ℕ} (hj : j ≤ S.k) (V : GField G S.size) :
    ((fieldAverage S hr j hj V).cast (Scales.cellNum_eq_nn hj)).toConfig =
      Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU
        (V.cast S.size_eq_nn).toConfig j := by
  rw [fieldAverage, toConfig_averagePow_cast hr S.L_eq_two_mul_blockRadius_add_one
    (Scales.cellNum_eq_nn hj) hj, GField.cast_cast]

include hr in
/-- The averages `M^l(V)`, `l ≤ k`, of a gauge field, read on upstream's lattices, are gauge
fields. -/
theorem Scales.isGaugeField_Mpow (S : Scales) (V : GField G S.size) {l : ℕ} (hl : l ≤ S.k) :
    (Mpow S.blockRadius S.mT S.k (Average.InBall r) Average.logU (V.cast S.size_eq_nn).toConfig
      l).IsGaugeField := by
  rw [← toConfig_fieldAverage_cast hr S hl]
  exact (GField.isGField_toConfig _).gauge

/-- **On `𝒪`, the averages of the fine lattice are upstream's holomorphic `Mpow`**
(`RetainedGauge.averaged`): for `j ≤ k` and a field in the domain `𝒪` of `M^j`. -/
theorem toConfig_fieldAverage_cast_eq_Mpow_LogM (S : Scales) {j : ℕ} (hj : j ≤ S.k)
    (V : GField G S.size) (hV : V.cast (S.fineSize_cellNum (by omega)) ∈ avgDomain hr S.L j) :
    ((fieldAverage S hr j hj V).cast (Scales.cellNum_eq_nn hj)).toConfig =
      Mpow S.blockRadius S.mT S.k (fun _ ↦ True) (fun W ↦ LogM (W : Mat))
        (V.cast S.size_eq_nn).toConfig j := by
  rw [fieldAverage, toConfig_averagePow_cast_eq_Mpow_LogM hr
    S.L_eq_two_mul_blockRadius_add_one (Scales.cellNum_eq_nn hj) hj _ hV, GField.cast_cast]

/-- **One step on the lattices of a run**: the block average from `T^{(j)}` to `T^{(j+1)}`,
`j < k`, is upstream's `Mcfg` with the domain and the logarithm of the Core. -/
theorem toConfig_blockAverage_cellNum (S : Scales) {j : ℕ} (hj : j < S.k)
    (V : GField G (S.cellNum j)) :
    ((blockAverage G hr S.L (V.cast (S.L_mul_cellNum_succ (by omega)).symm)).cast
        (Scales.cellNum_eq_nn hj)).toConfig =
      Mcfg S.blockRadius S.mT S.k (Average.InBall r) Average.logU j
        (V.cast (Scales.cellNum_eq_nn hj.le)).toConfig := by
  rw [toConfig_blockAverage_eq_Mcfg hr S.L_eq_two_mul_blockRadius_add_one
    (Scales.cellNum_eq_nn hj) hj, GField.cast_cast]

end WilsonLoop

/-! ### The gauge covariance of `Mcfg` -/

namespace MultiscaleAverages

variable {h m k j : ℕ}

/-- **`lem:average`(iii) for one step of upstream's averages, for any domain and logarithm**
which are invariant, respectively covariant, under the conjugations by a subgroup `S`:
`M(V^u) = M(V)^{u ∘ L}` on `T^{(j+1)}`, for a gauge transformation with values in `S`
(`AverageHolo.avgG_gauge_of_conj`).  Upstream's `SFCov.Mcfg_gauge` is the case `S = ⊤`,
`inN = True`, `log = LogM`. -/
theorem Mcfg_gauge_of_conj {S : Subgroup GLN} {inN : GLN → Prop} {log : GLN → Mat}
    (hN : ∀ g ∈ S, ∀ W, inN (g * W * g⁻¹) ↔ inN W)
    (hlog : ∀ g ∈ S, ∀ W, inN W → log (g * W * g⁻¹) = Ad g (log W)) (hj : j < k)
    (V : Config N (nn h m k j)) {u : Site (nn h m k j) → GLN} (hu : ∀ x, u x ∈ S) :
    Mcfg h m k inN log j (V.gauge u) = (Mcfg h m k inN log j V).gauge (u ∘ up h m k j) := by
  funext κ y
  have e := AverageHolo.avgG_gauge_of_conj hN hlog (2 * h + 1)
    (V.cast (nn_succ h m k j hj)) (fun x ↦ u (x.cast (nn_succ h m k j hj).symm)) κ y (hu _)
  rw [show (2 * h + 1) / 2 = h by omega] at e
  rw [Mcfg_apply hj, Config.cast_gauge, e]
  simp only [Config.gauge, Function.comp_apply, Mcfg_apply hj,
    WilsonLoop.up_eq_cast_scaleSite rfl hj (nn_succ h m k j hj).symm]

/-- **`lem:average`(iii) for one step of the averages of the Core** (the ball of radius `r`, the
logarithm `logU`): `M(V^u) = M(V)^{u ∘ L}` on `T^{(j+1)}`, for a gauge transformation with values
in `G`. -/
theorem Mcfg_inBall_gauge {G : GaugeGroup N} {r : ℝ} (hj : j < k) (V : Config N (nn h m k j))
    {u : Site (nn h m k j) → GLN} (hu : ∀ x, u x ∈ G.carrier) :
    Mcfg h m k (Average.InBall r) Average.logU j (V.gauge u) =
      (Mcfg h m k (Average.InBall r) Average.logU j V).gauge (u ∘ up h m k j) :=
  Mcfg_gauge_of_conj Average.inBall_conj_of_mem (fun g _ W _ ↦ Average.logU_conj g W) hj V hu

end MultiscaleAverages

end CoreLean
