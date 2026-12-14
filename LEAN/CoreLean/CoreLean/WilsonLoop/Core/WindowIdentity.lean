import CoreLean.WilsonLoop.Core.ChainTorusSides
import CoreLean.WilsonLoop.Core.GaussianTotal
import CoreLean.WilsonLoop.Core.LevelBlochNormalisationAnalytic
import CoreLean.WilsonLoop.Core.LevelBlochTranslations
import CoreLean.WilsonLoop.Core.LevelLinearSetting
import CoreLean.WilsonLoop.Core.LevelOperatorsComplex
import CoreLean.WilsonLoop.Core.LevelStepLie
import CoreLean.WilsonLoop.Core.PlaneWaveCurves
import CoreLean.WilsonLoop.Core.TorusCharacters
import CoreLean.WilsonLoop.Core.TowerChart
import CoreLean.WilsonLoop.Core.TowerFibres
import CoreLean.WilsonLoop.Core.UniformInfiniteVolumeIntegrand
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochComponent
import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochTrace

/-!
# The window identity and the symbols of its parts

Supplement `S-prop:one-loop-window`, Step 1 (`S-eq:window-identity`), and the symbols of
`S-sec:symbols` which Step 2 takes as the limits of its parts along the chain.

On the torus `𝕋_m` of the chain for the step `k = n + 1`, at a momentum `p` of `T^{(k)}` (the label
`q`), the configuration `U(B)` in the Landau gauge of the top level is invariant under the
translations `T_p` of `T^{(k)}` which fix `B`, for `B` invariant under them, and the sum over the
levels of `log Z^{(j)}(U_k(e^{iB}))` telescopes on the Bloch cosets of `p`
(`eventually_sum_log_levelNormalisation_chainMinimiser_eq_add_levelBlochFunctional`) into
`Σ_j log Z^{(j)}_{ℤp} + F_k - F_0 + 𝒥_k`.  The identity holds only for the fields invariant under
`T_p`, and the source reads the polarisations of its parts on these fields.  Here each part is a
function of all the fields `B` of `T^{(k)}`, formed at the average of `B` over `T_p`
(`planeWaveAverage`), which projects onto the invariant fields and fixes the plane waves of `q`; the
symbols of the parts at the plane wave of `q` (`planeWaveSymbol`) are then the source's coset sums
`|T^{(k)}|⁻¹ Π^{(m)}`, and they add up to the symbol of the Gaussian total
(`polarisationSymbol_gaussianTotal_eq_window`, `S-eq:window-identity`).

## Main definitions

* `ZeroCouplingSetting.windowConfig P n m q B`: `U(B)` at the average of `B` over `T_p`.
* `windowCosetTerm`, `windowTopFunctional`, `windowBareFunctional`, `windowCurrentTerm`,
  `windowCurrent`: the parts `Σ_j log Z^{(j)}_{ℤp}`, `F_k`, `-F_0`, `𝒥^{(j)}` and `𝒥_k` of the
  window identity, as functions of the fields of `T^{(k)}`.
* `topWindowSymbol P n m p`, `currentWindowSymbol P j m θ`: the coset sums
  `|T^{(k)}|⁻¹ Π^{(m)}` of `F_k` and of `𝒥^{(j)}` on the torus `𝕋_m`, read at a momentum.
* `topLevelSymbol P n p`: the symbol `Π_{F_k}(p)` of `S-prop:top-level`, the limit along the chain
  of `topWindowSymbol`.
* `currentTermSymbol P j θ`: the symbol `Π^{(j)}_𝒥(θ)` of `S-prop:current-terms`, the limit along
  the chain of the step `j + 1`, whose top lattice is `T^{(j+1)}`, of `currentWindowSymbol`.

## Main statements

* `contDiffAt_gaussianTotal`: the Gaussian total is of class `C²` at `0`.
* `eventually_windowFunctional_eq_sum_levelBlochFeynmanFunctional`: near `0`, the coset sums of
  `F_j` are the closed form of `S-eq:two-brackets` on the blocks.
* `contDiffAt_windowFunctional`, `contDiffAt_windowCurrentTerm`: the coset sums of `F_j` and of
  `𝒥^{(j)}` are of class `C²` at `0` (`S-sec:symbols`, "Cosets": real-analytic near `U = 1`).
* `eventuallyEq_gaussianTotal_comp_planeWaveAverage`: the window identity for the functions.
* `polarisationSymbol_gaussianTotal_eq_window`: `S-eq:window-identity` for the symbols, at every
  label `q` (the source states it at `q ≠ 0`, which the proof does not use).
* `exists_isUniformInfiniteVolumeIntegrand_topWindowSymbol_eq_torusMean`: the coset sums of the
  top level are the means over the momenta of integrands with three singular points of degree `2`,
  with bounds uniform in the step
  (`S-sec:symbols`, "Symbols"; `S-prop:top-level` (e)); **sorried**.
* `IsWindowMomentum.momentumDist_pos`, `IsWindowMomentum.momentumDist_two_smul_pos`: a momentum
  `p` of the window has `d(p) > 0` and `d(2p) > 0`.
* `tendsto_topWindowSymbol_of_eventually_eq_torusMean`: coset sums of the top level which are means
  of an integrand converge to its integral along the chain.
* `tendsto_topWindowSymbol`: the coset sums of the top level converge along the chain, from the
  last statement and `S-lem:infinite-volume` along the chain
  (`IsInfiniteVolumeIntegrand.tendsto_torusMean_torusChain`).
* `tendsto_currentWindowSymbol`: the coset sums of the terms of the current converge along the
  chain (`S-lem:infinite-volume`); **sorried**.
* `currentTermSymbol_zero`: `Π^{(j)}_𝒥(0) = 0`.
* `exists_norm_topLevelSymbol_le`: `S-prop:top-level`, from the uniform bounds of the integrands
  (`IsUniformInfiniteVolumeIntegrand.exists_norm_infiniteVolumeIntegral_le`).

## Implementation notes

* The symbols `topLevelSymbol` and `currentTermSymbol` are limits (`limUnder`) of the coset sums
  at the labels of momentum `p` (`atMomentum`), so they are defined at the momenta of the tori of
  the chain, and are `0` at the other momenta (the momentum sums are then `0`); the source's
  symbols are the continuous infinite-volume symbols, which agree with them at the momenta of the
  chain (`S-lem:infinite-volume`).  The coset sums are formed only at the momenta `p ≢ 0`, as in
  `S-sec:symbols` ("Cosets"), and are `0` at `p ≡ 0`, where the source defines its symbols by
  continuity; so `currentTermSymbol j 0 = 0` (`currentTermSymbol_zero`), the value which
  `S-prop:current-terms` proves for the source's symbol.  Where a limit does not exist `limUnder`
  has an arbitrary value: the existence of the limits is stated separately
  (`tendsto_topWindowSymbol`, `tendsto_currentWindowSymbol`), at the momenta where the source
  asserts it, and the bounds `exists_norm_topLevelSymbol_le` and
  `exists_isCurrentTermSymbol_currentTermSymbol` are about the limits.
* The translations of `T^{(k)}` act on the levels through `levelTranslationHom` and
  `towerTranslationHom` (`Core/LevelBlochTranslations.lean`), the group of the characters being
  the top lattice itself.

## References

* Supplement `S-sec:symbols` ("Cosets", "Symbols"), `S-prop:one-loop-window` (Steps 1, 2),
  `S-prop:top-level`, `S-prop:current-terms`, `S-lem:infinite-volume`.
-/

open Filter Finset
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages StraightExtension

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-! ### The momenta of the window -/

/-- A momentum of the window is not a period: `d(p) > 0`. -/
theorem IsWindowMomentum.momentumDist_pos {p : Fin 4 → ℝ} (hp : IsWindowMomentum p) :
    0 < momentumDist (WithLp.toLp 2 p) :=
  momentumDist_toLp_pos_iff.2 hp.coe_ne_zero

/-- Twice a momentum of the window is not a period: `d(2p) > 0`. -/
theorem IsWindowMomentum.momentumDist_two_smul_pos {p : Fin 4 → ℝ} (hp : IsWindowMomentum p) :
    0 < momentumDist (2 • WithLp.toLp 2 p) := by
  rw [← WithLp.toLp_smul, momentumDist_toLp_pos_iff]
  simpa [two_mul] using hp.coe_two_mul_ne_zero

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The parts of the window identity -/

/-- **`U(B)` read on the fields of the cosets of `p`** (Supplement `S-prop:one-loop-window`,
Step 1; `S-sec:symbols`, "Cosets"): the configuration in the Landau gauge of the top level
(`chainLandauConfig`) at the average of `B` over the translations `T_p` of `T^{(n+1)}` which fix the
plane wave of `q` (`planeWaveAverage`).  It is invariant under `T_p`, and it is `U(B)` at the
fields invariant under `T_p`. -/
abbrev windowConfig (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    Config N (P.chainScales n m).size :=
  P.chainLandauConfig n m (planeWaveAverage _ q B)

/-- **The term of the cosets `ℤp` of the window identity** (Supplement `S-eq:window-identity`,
`Π^{(m)}_{ℤp}`): `Σ_{j ≤ n} log Z^{(j)}_{ℤp}(U(B))`, the restrictions of the normalisations of the
levels to the fields of the cosets `ℤp` (`levelBlochLogNormalisation` at `blochPair 0`). -/
def windowCosetTerm (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ j : Fin (n + 1), P.levelBlochLogNormalisation n m j j.is_le (P.levelTranslationHom n m j)
    (planeWave q) (P.windowConfig n m q B) ((planeWave q).blochPair 0)

/-- **The functional of the level `j` summed over the cosets `𝒪 ≠ ℤp`**, `F_j(U(B))`
(Supplement `S-def:level-functionals` on the cosets, `S-prop:one-loop-window`, Step 1):
`Σ_{𝒪 ≠ ℤp} F_{j,𝒪}(U(B))` (`levelBlochFunctional`). -/
def windowFunctional (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ O ∈ (planeWave q).nonzeroBlochPairs,
    P.levelBlochFunctional n m (P.towerTranslationHom n m) (planeWave q)
      (P.windowConfig n m q B) j O

/-- **The functional of the top level** `F_k(U(B))`, `k = n + 1`, summed over the cosets
`𝒪 ≠ ℤp` (Supplement `S-prop:top-level`, `S-eq:window-identity`: `Π^{(m)}_{F_k}`). -/
abbrev windowTopFunctional (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      ℝ :=
  P.windowFunctional n m q (n + 1)

/-- **The functional of the bare level with the sign of the window identity**, `-F_0(U(B))`,
summed over the cosets `𝒪 ≠ ℤp` (Supplement `S-eq:window-identity`: `Π^{(m)}_{-F_0}`). -/
abbrev windowBareFunctional (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      ℝ :=
  -P.windowFunctional n m q 0

/-- **The term `𝒥^{(j)}(U(B))` of the current of the level `j`**, summed over the cosets
`𝒪 ≠ ℤp` (Supplement `S-eq:current-term` on the cosets, `S-prop:one-loop-window`, Step 1):
`Σ_{𝒪 ≠ ℤp} 𝒥^{(j)}_𝒪(U(B))` (`levelBlochCurrentTerm`). -/
def windowCurrentTerm (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ O ∈ (planeWave q).nonzeroBlochPairs,
    P.levelBlochCurrentTerm n m (P.levelTranslationHom n m) (P.towerTranslationHom n m)
      (planeWave q) (P.windowConfig n m q B) j O

/-- **The current `𝒥_k(U(B)) = Σ_{j < k} 𝒥^{(j)}(U(B))`**, `k = n + 1`, summed over the cosets
`𝒪 ≠ ℤp` (Supplement `S-eq:window-identity`: `Π^{(m)}_{𝒥_k}`). -/
def windowCurrent (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ j ∈ range (n + 1), P.windowCurrentTerm n m q j B

/-! ### Regularity -/

/-- **The Gaussian total is of class `C²` at `0`**, in the regime, on every torus of the chain
which admits the step `n + 1`: each `log Z^{(j)}(U_{n+1}(e^{iB}))` is
(`contDiffAt_comp_chainMinimiser`, `contDiffAt_levelFunction`), `Z^{(j)}` being gauge invariant at
the minimal configurations of its level
(`eventually_levelNormalisation_gauge_levelMinimiser`). -/
theorem contDiffAt_gaussianTotal [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ContDiffAt ℝ 2 (P.gaussianTotal n m) 0 := by
  filter_upwards [contDiffAt_comp_chainMinimiser, contDiffAt_levelFunction]
    with P hC hf n m h
  change ContDiffAt ℝ 2 (fun B ↦ ∑ j : Fin (n + 1),
    Real.log (P.levelNormalisation n m j j.is_le (P.chainMinimiser n m B))) 0
  refine ContDiffAt.sum fun j _ ↦
    hC n m h j (fun U ↦ Real.log (P.levelNormalisation n m j j.is_le U)) ?_ (hf n m h j)
  exact (P.eventually_levelNormalisation_gauge_levelMinimiser h j).mono
    fun B' hB' u hu ↦ congrArg Real.log (hB' u hu)

/-- **The coset sums of the functionals of the levels in closed form near `0`** (Supplement
`S-sec:symbols`, "Cosets", with `S-eq:two-brackets`): in the regime, on every torus of the chain
which admits the step `n + 1`, at every label `q` of `T^{(n+1)}` and every level `j ≤ n + 1`, for
`B` near `0`, `F_j(U(B)) = Σ_{𝒪 ≠ ℤp} (-½ log det S - ½ log det(D̄_jᵀ S⁻¹ D̄_j))`, with
`S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ` on the block `𝒪` at `U(B)` (`levelBlochFeynmanFunctional`): the closed
form on the blocks (`eventually_levelBlochFunctional_chainLandauConfig_eq`) at the average of `B`
over `T_p`, which `T_p` fixes (`fieldEquiv_translation_planeWaveAverage`). -/
theorem eventually_windowFunctional_eq_sum_levelBlochFeynmanFunctional
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ j ≤ n + 1,
          P.windowFunctional n m q j =ᶠ[𝓝 0] fun B ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs,
            P.levelBlochFeynmanFunctional n m (P.towerTranslationHom n m) (planeWave q)
              (P.windowConfig n m q B) j O := by
  filter_upwards [eventually_levelBlochFunctional_chainLandauConfig_eq] with P hP n m h q j hj
  have hA : Tendsto (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q) (𝓝 0) (𝓝 0) := by
    simpa using (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q).continuous.tendsto 0
  filter_upwards [hA.eventually (hP n m h)] with B hB
  refine Finset.sum_congr rfl fun O hO ↦ ?_
  have := hB (AddMonoidHom.id _) (planeWave q)
    (fun y hy ↦ fieldEquiv_translation_planeWaveAverage hy B) O hO j hj
  simp only [AddMonoidHom.comp_id] at this
  exact this

/-- **The coset sums of the functionals of the levels are of class `C²` at `0`** (Supplement
`S-sec:symbols`, "Cosets": on a coset `𝒪 ≠ ℤp` the hypotheses `S-eq:linear-setting` persist for the
`T_p`-invariant backgrounds near `U = 1`, and "the operators are real-analytic functions of the
link variables", so that `F_{j,𝒪}` is real-analytic at `B = 0`): in the regime, on every torus of
the chain which admits the step `n + 1`, at every label `q` of `T^{(n+1)}`, `F_j(U(B))` is of class
`C²` at `B = 0` for every level `j ≤ n + 1`.  The source states it at the labels `q ≠ 0`, where
the cosets are formed; the proof needs no condition on `q`.

Near `0`, `F_j(U(B))` is the closed form `Σ_𝒪 (-½ log det S - ½ log det(D̄_jᵀ S⁻¹ D̄_j))` of
`S-eq:two-brackets` (`eventually_windowFunctional_eq_sum_levelBlochFeynmanFunctional`), and each
term is real analytic at `0`, the average over `T_p` being a continuous linear map onto the fields
fixed by `T_p` (`eventually_analyticAt_levelBlochFeynmanFunctional_chainLandauConfig`). -/
theorem contDiffAt_windowFunctional [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ j ≤ n + 1,
          ContDiffAt ℝ 2 (P.windowFunctional n m q j) 0 := by
  -- `F_j(U(B))` is the closed form of `S-eq:two-brackets` near `0`, which is analytic at `0`
  filter_upwards [eventually_windowFunctional_eq_sum_levelBlochFeynmanFunctional,
    eventually_analyticAt_levelBlochFeynmanFunctional_chainLandauConfig]
    with P hP hA n m h q j hj
  refine ContDiffAt.congr_of_eventuallyEq ?_ (hP n m h q j hj)
  refine (Finset.analyticAt_fun_sum _ fun O hO ↦ ?_).contDiffAt
  simpa only [AddMonoidHom.comp_id] using hA n m h (planeWaveAverage _ q) (AddMonoidHom.id _)
    (planeWave q) (fun B _ hy ↦ fieldEquiv_translation_planeWaveAverage hy B) O hO j hj

/-- **The coset sums of the terms of the current are of class `C²` at `0`** (Supplement
`S-sec:symbols`, "Cosets", and `S-eq:current-term`: `𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - (F_{j+1,𝒪} -
F_{j,𝒪})`, each term real-analytic at `B = 0` on a coset `𝒪 ≠ ℤp`): in the regime, on every torus
of the chain which admits the step `n + 1`, at every label `q` of `T^{(n+1)}`, `𝒥^{(j)}(U(B))` is
of class `C²` at `B = 0` for every level `j ≤ n`.  The source states it at the labels `q ≠ 0`;
the proof needs no condition on `q`.

Each term is `log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})` (`levelBlochCurrentTerm_eq`): the
logarithms of the normalisations are analytic at `0`
(`eventually_analyticAt_levelBlochLogNormalisation_chainLandauConfig`, at the average over `T_p`)
and the coset sums of the `F_j` are of class `C²` (`contDiffAt_windowFunctional`). -/
theorem contDiffAt_windowCurrentTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
          ∀ j ≤ n, ContDiffAt ℝ 2 (P.windowCurrentTerm n m q j) 0 := by
  filter_upwards [eventually_analyticAt_levelBlochLogNormalisation_chainLandauConfig,
    contDiffAt_windowFunctional] with P hZ hF n m h q j hj
  -- `𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})` on every coset
  have e : P.windowCurrentTerm n m q j = (fun B ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs,
      P.levelBlochLogNormalisation n m j hj (P.levelTranslationHom n m j) (planeWave q)
        (P.windowConfig n m q B) O) - P.windowFunctional n m q (j + 1) +
      P.windowFunctional n m q j := by
    funext B
    simp only [windowCurrentTerm, windowFunctional, Pi.add_apply, Pi.sub_apply,
      ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun O _ ↦ ?_
    rw [levelBlochCurrentTerm_eq (hj := hj)]
    ring
  rw [e]
  refine (ContDiffAt.sub ?_ (hF n m h q (j + 1) (by omega))).add (hF n m h q j (by omega))
  exact (Finset.analyticAt_fun_sum _ fun O hO ↦ hZ n m h (planeWaveAverage _ q) j hj _ _ O
    (mem_of_mem_erase hO)).contDiffAt

/-! ### The window identity -/

/-- **The window identity for the functions** (Supplement `S-prop:one-loop-window`, Step 1): in
the regime, on every torus of the chain which admits the step `n + 1`, at every label `q` of
`T^{(n+1)}`, near `B = 0` the Gaussian total at the average of `B` over `T_p` is
`Σ_j log Z^{(j)}_{ℤp} + F_k - F_0 + 𝒥_k` at `U(B)`: the telescoping on the cosets of `p`
(`eventually_sum_log_levelNormalisation_chainMinimiser_eq_add_levelBlochFunctional`) at the
averaged field, which is invariant under `T_p` (`fieldEquiv_translation_planeWaveAverage`). -/
theorem eventuallyEq_gaussianTotal_comp_planeWaveAverage [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
          P.gaussianTotal n m ∘ planeWaveAverage _ q =ᶠ[𝓝 0]
            P.windowCosetTerm n m q + P.windowTopFunctional n m q +
              P.windowBareFunctional n m q + P.windowCurrent n m q := by
  filter_upwards [eventually_sum_log_levelNormalisation_chainMinimiser_eq_add_levelBlochFunctional]
    with P hP n m h q
  have hA : Tendsto (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q) (𝓝 0) (𝓝 0) := by
    simpa using (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q).continuous.tendsto 0
  filter_upwards [hA.eventually (hP n m h)] with B hB
  have := hB (AddMonoidHom.id _) (planeWave q)
    (fun y hy ↦ fieldEquiv_translation_planeWaveAverage hy B)
  simp only [AddMonoidHom.comp_id] at this
  simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, gaussianTotal, this,
    windowCosetTerm, windowFunctional, windowCurrent, windowCurrentTerm]
  ring

/-- **The window identity for the symbols** (Supplement `S-eq:window-identity`, divided by
`|T^{(k)}|`): in the regime, on every torus of the chain which admits the step `n + 1`, at every
label `q` of `T^{(n+1)}`, the symbol `Π̂(p)` of the Gaussian total at `p = momentum q` is the
sum of the symbols at the plane wave of `q` of the parts of the window identity,
`|T^{(k)}|⁻¹ (Π^{(m)}_{ℤp} + Π^{(m)}_{F_k} + Π^{(m)}_{-F_0} + Π^{(m)}_{𝒥_k})`.
The source states it at the labels `q ≠ 0`; the proof needs no condition on `q`.

The symbol of the Gaussian total, invariant under the translations, is its symbol at the plane wave
(`planeWaveSymbol_eq_polarisationSymbol`), which does not change along the average over `T_p`
(`planeWaveSymbol_comp_planeWaveAverage`), and the window identity of the functions
(`eventuallyEq_gaussianTotal_comp_planeWaveAverage`) makes it additive over the parts, each of
class `C²` at `0` (`contDiffAt_windowFunctional`, `contDiffAt_windowCurrentTerm`; the term of
`ℤp` as the difference of the others and of the Gaussian total, `contDiffAt_gaussianTotal`). -/
theorem polarisationSymbol_gaussianTotal_eq_window [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
      (P.chainScales n m).AdmitsStep (L ^ P.e) (n + 1) →
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
          polarisationSymbol (P.gaussianTotal n m) (planeWave q) =
            planeWaveSymbol (P.windowCosetTerm n m q) q +
              planeWaveSymbol (P.windowTopFunctional n m q) q +
              planeWaveSymbol (P.windowBareFunctional n m q) q +
              planeWaveSymbol (P.windowCurrent n m q) q := by
  filter_upwards [contDiffAt_gaussianTotal, contDiffAt_windowFunctional,
    contDiffAt_windowCurrentTerm, eventuallyEq_gaussianTotal_comp_planeWaveAverage]
    with P hgT hF hJ hwin n m h q
  specialize hF n m h q
  specialize hJ n m h q
  have hgTA : ContDiffAt ℝ 2 (P.gaussianTotal n m ∘ planeWaveAverage _ q) 0 :=
    ContDiffAt.comp 0 (by rw [map_zero]; exact hgT n m h)
      (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q).contDiff.contDiffAt
  have htop : ContDiffAt ℝ 2 (P.windowTopFunctional n m q) 0 := hF (n + 1) le_rfl
  have hbare : ContDiffAt ℝ 2 (P.windowBareFunctional n m q) 0 := (hF 0 (Nat.zero_le _)).neg
  have hcur : ContDiffAt ℝ 2 (P.windowCurrent n m q) 0 :=
    ContDiffAt.sum fun j hj ↦ hJ j (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have hZ : ContDiffAt ℝ 2 (P.windowCosetTerm n m q) 0 := by
    refine ((hgTA.sub htop).sub hbare |>.sub hcur).congr_of_eventuallyEq ?_
    filter_upwards [hwin n m h q] with B hB
    simp only [hB, Pi.add_apply]
    ring
  rw [← planeWaveSymbol_eq_polarisationSymbol
      (.of_comp_translateBond (gaussianTotal_comp_translateBond P h)),
    ← planeWaveSymbol_comp_planeWaveAverage (hgT n m h), planeWaveSymbol_congr (hwin n m h q),
    planeWaveSymbol_add (F := P.windowCosetTerm n m q + P.windowTopFunctional n m q +
      P.windowBareFunctional n m q) ((hZ.add htop).add hbare) hcur,
    planeWaveSymbol_add (F := P.windowCosetTerm n m q + P.windowTopFunctional n m q)
      (hZ.add htop) hbare, planeWaveSymbol_add hZ htop]

/-! ### The symbols of the parts -/

/-- **The coset sum of the functional of the top level on the torus `𝕋_m`, at the momentum `p`**
(Supplement `S-prop:one-loop-window`, Step 2: `|T^{(k)}|⁻¹ Π^{(m)}_{F_k}`, `k = n + 1`): the symbol
of `F_k` (`windowTopFunctional`) at the plane wave of the label of momentum `p` of `T^{(k)}`; `0` at
the momenta of no label and at `p ≡ 0`, where no cosets are formed (`S-sec:symbols`, "Cosets"). -/
def topWindowSymbol (n m : ℕ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  atMomentum (fun q ↦ if q = 0 then 0 else planeWaveSymbol (P.windowTopFunctional n m q) q) p

/-- **The coset sum of the term of the current of the level `j` on the torus `𝕋_m` of the chain of
the step `j + 1`, at the momentum `θ`** (Supplement `S-sec:symbols`, "Symbols": `Π^N(θ)` for the
functional `𝒥^{(j)}` read on `T^{(j+1)}`): the symbol of `𝒥^{(j)}` (`windowCurrentTerm`) at the
plane wave of the label of momentum `θ` of `T^{(j+1)}`; `0` at the momenta of no label and at
`θ ≡ 0`, where no cosets are formed. -/
def currentWindowSymbol (j m : ℕ) (θ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  atMomentum (fun q ↦ if q = 0 then 0 else planeWaveSymbol (P.windowCurrentTerm j m q j) q) θ

/-- **The symbol `Π_{F_k}(p)` of the functional of the top level** (Supplement `S-prop:top-level`:
"the symbol at `p₀` of the polarisation of `B ↦ F_k(e^{ia₀𝓗_k(B)})`, the limit of the coset sums
of Section `S-sec:symbols`"), `k = n + 1`: the limit along the chain of the coset sums
`|T^{(k)}|⁻¹ Π^{(m)}_{F_k}` at the momentum `p` (`topWindowSymbol`), which exists at the momenta
`p ≢ 0`, `2p ≢ 0` of the chain (`tendsto_topWindowSymbol`). -/
def topLevelSymbol (n : ℕ) (p : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  limUnder atTop fun m ↦ P.topWindowSymbol n m p

/-- **The symbol `Π^{(j)}_𝒥(θ)` of the term of the current of the level `j`** (Supplement
`S-prop:current-terms`, `S-sec:symbols`: the symbol at `θ` of the polarisation of
`B ↦ 𝒥^{(j)}(U_{j+1}(e^{iB}))`, read on the lattice `T^{(j+1)}` of the level `j + 1`, the limit of
the coset sums of the tori): the limit along the chain of the step `j + 1`, whose top lattice is
`T^{(j+1)}`, of the coset sums at the momentum `θ` (`currentWindowSymbol`), which exists at the
momenta of the chain (`tendsto_currentWindowSymbol`). -/
def currentTermSymbol (j : ℕ) (θ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  limUnder atTop fun m ↦ P.currentWindowSymbol j m θ

/-- No cosets are formed at the momentum `0`. -/
theorem currentWindowSymbol_zero (j m : ℕ) : P.currentWindowSymbol j m 0 = 0 :=
  Finset.sum_eq_zero fun q hq ↦ by
    simp [momentum_eq_zero_iff.1 (Finset.mem_filter.1 hq).2]

/-- **`Π^{(j)}_𝒥(0) = 0`** (Supplement `S-prop:current-terms`, step (f) of its proof: "`Π^{(k)}_𝒥`
vanishes at `p ≡ 0`"): no cosets are formed at the momentum `0`. -/
@[simp]
theorem currentTermSymbol_zero (j : ℕ) : P.currentTermSymbol j 0 = 0 := by
  simp only [currentTermSymbol, currentWindowSymbol_zero]
  exact tendsto_const_nhds.limUnder_eq

/-- **The coset sums of the functional of the top level are means over the momenta of one
integrand** (Supplement `S-sec:symbols`, "Symbols": "the second-order coefficient in `t` of each
quantity of this section, restricted to `X_𝒪`, is `Σ_{p' ∈ 𝒪 ∪ (-𝒪)} 𝓜(p', p)`, where `𝓜` is the
one-loop integrand of its Bloch form … For `N` larger than the ranges of the local operators the
fibre of each operator at `U = 1` is its infinite-volume symbol … We put
`Π^N(p) := N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`"; `S-prop:top-level` (e): the integrand of `F_k` has the
singular points `0, ∓p₀`, "at each the singularity has the degree `2`", and "the constants `C` of
(b)–(d) do not depend on `p₀`", nor on `k`): in the regime there are integrands `𝓜_n`, one for
every step `n + 1`, with singularities of degree at most `2` at the points `p' ≡ 0, ∓p`
(`IsInfiniteVolumeIntegrand {-1, 0, 1} 2`), with bounds uniform in `n` on the compact sets of
momenta `p ≢ 0`, `2p ≢ 0` (`IsUniformInfiniteVolumeIntegrand`), such that, at every label `q` of
`T^{(n+1)}` on a torus `𝕋_{m₀}` of the chain with `q ≠ 0` and `2q ≠ 0`, of momentum `p`, the coset
sums `|T^{(n+1)}|⁻¹ Π^{(m)}_{F_{n+1}}` on the tori `𝕋_m`, `m` large, are the means
`N_m^{-4} Σ_{p' ∉ ℤp} 𝓜_n(p', p)` over the momenta of `T^{(n+1)}` on `𝕋_m`.  The uniformity in `n`
gives the bound of `S-prop:top-level` (`exists_norm_topLevelSymbol_le`).

The integrand is the fibre trace `tr(a(p')⁻¹v²) - tr(a(p')⁻¹v¹a(p' ± p)⁻¹v¹)` of the second-order
coefficient of the `log det` of the blocks, read on the Bloch fibres
(`Representation.ofReal_deriv_deriv_sum_log_det_blochBlockMap`), and the sum over the characters
off `ℤψ_q` is a mean over the momenta (`sum_not_mem_zmultiples_planeWave_eq_torusMean`).  The
hypothesis `2q ≠ 0` is that of `S-prop:top-level`; the sesquilinear symbol `W_q^* Π W_q`
(`planeWaveSymbol`), which has no `B₊B₊` terms, appears not to need it (tentative).
`IsInfiniteVolumeIntegrand {-1, 0, 1} 2` asks, for each `n`, for bounds uniform on the compact
sets of momenta `p ≢ 0`, which may contain points with `2p ≡ 0`: beyond the source's (e), which
takes `2p ≢ 0`.  It should still hold, since each term of the integrand is singular at only two of
the points `0, ∓p`.  The bounds uniform in `n` are asked on the compact sets of momenta `p ≢ 0`,
`2p ≢ 0` only, as in the source. -/
theorem exists_isUniformInfiniteVolumeIntegrand_topWindowSymbol_eq_torusMean
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L,
      ∃ M : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
        IsUniformInfiniteVolumeIntegrand {-1, 0, 1} 2
          {p | 0 < momentumDist p ∧ 0 < momentumDist (2 • p)} M ∧
        ∀ n m₀ : ℕ, ∀ q : Site ((P.chainScales n m₀).cellNum (n + 1)), q ≠ 0 → 2 • q ≠ 0 →
          ∀ᶠ m in atTop, P.topWindowSymbol n m (momentum q) =
            torusMean (momentumMultiples (torusMomentum q)) (M n · (torusMomentum q))
              ((P.chainScales n m).cellNum (n + 1)) := by
  -- The planned proof.  (i) The symbol at the plane wave of `q` is a sum of second derivatives
  -- of `F_k(U(B))` along the real plane waves `t ↦ t (ℜB) T_a`, `t ↦ t (ℑB) T_a`
  -- (`star_dotProduct_planeWaveSymbol_mulVec_eq_sum_deriv_deriv`).  (ii) Near `0`, `F_k(U(B))` is
  -- the closed form `Σ_{𝒪 ≠ ℤp} (-½ log det S - ½ log det(D̄ᵀ S⁻¹ D̄))` on the blocks
  -- (`eventually_windowFunctional_eq_sum_levelBlochFeynmanFunctional`), whose second derivative
  -- along a curve of operators commuting with `T_p` is the sum over the characters `χ ∉ ℤψ_q` of
  -- the fibre integrand `tr(Q_χ (bA'')~) - tr(Q_χ (bA'bA')~)` on the complex fields
  -- (`Representation.ofReal_deriv_deriv_sum_log_det_blochBlockMap_of_eventually`), whose
  -- translations complexify those of the real fields (`isComplexification_bondTranslationRep`),
  -- the operators being analytic in `B`.  (iii) A sum over the characters `χ ∉ ℤψ_q` is `N^4`
  -- times the mean over the momenta off `ℤp + 2πℤ^4`
  -- (`sum_not_mem_zmultiples_planeWave_eq_torusMean`); there
  -- the label `q` on `𝕋_{m₀}` is first lifted to the label of `T^{(n+1)}` on `𝕋_m` with the same
  -- momentum (`torusMomentum`), and the plane wave and the characters are those of `𝕋_m`.
  -- (iv) At `U = 1` the complex extensions of `h`, `Q̃_j`, `D̄_j` commute with all the
  -- translations (`isIntertwiningMap_extendHom_chainLevelStep_one`, …), so that with the
  -- fundamental chart of the translations `ψ_j` of `T^{(n+1)}` on the level `j`, whose cell
  -- `Fin 4 → Fin (L^{n+1-j})` does not depend on the torus (`ZeroCouplingSetting.towerChart`),
  -- they act on the Bloch waves through their fibres on a cell, and the fibres compose
  -- (`Representation.IsIntertwiningMap.blochFibre_comp`).  Every fibre trace `tr(Q_χ f̃)` is the
  -- trace of the fibre of `Q_χ f̃` (`Representation.fibreTrace_eq_trace_blochFibre`), of `f̃`
  -- itself when `f` commutes with the translations
  -- (`Representation.IsIntertwiningMap.fibreTrace_translation`).  The derivatives `A'`, `A''`
  -- commute with `T_p` only: they have the two-character components `Q_{χ'} A' W_χ` on the
  -- bonds of a cell (`Representation.blochComponent`, `ZeroCouplingSetting.towerBondChart`),
  -- which vanish unless `χ'` lies in the coset `χ + ℤψ_q`
  -- (`Representation.IsKerIntertwining.blochComponent_of_ne`), and `tr(Q_χ A'A')` is the sum
  -- over `χ'` of the traces of the products of the components
  -- (`Representation.trace_isotypicProj_comp_comp`).  The fibres of `h`, `Q̃_j`, `D̄_j` at
  -- `U = 1` do not depend on the torus: they are eventually the symbols of kernels of finite
  -- range (`HasFibreSymbol`, `kernelSymbol`, continuous by `continuous_kernelSymbol`;
  -- `ZeroCouplingSetting.exists_hasFibreSymbol_chainLevelStep_one` and its companions, from
  -- their locality, `exists_hasLimitKernel_chainLevelStep_one`; for `h(1) = 𝐇(1)`, that of the
  -- Hessian), and the symbols of the operators commuting with the translations of `T^{(n+1)}`
  -- (`isIntertwiningMap_translation_complexChainLevelStep_one`, …) compose
  -- (`HasFibreSymbol.comp`).  What remains: the source's finer rule that `A'` shifts the
  -- quasi-momentum by `±p` only (`χ' ∈ {χ ± ψ_q}`); the components of `A'`, `A''` likewise
  -- independent of the torus, so that the fibre integrand is `M(p', p)` for one `M`; and `M` has
  -- singularities of degree at most `2` at `0, ∓p`.
  have _ := @star_dotProduct_planeWaveSymbol_mulVec_eq_sum_deriv_deriv.{0}
  have _ := @Representation.ofReal_deriv_deriv_sum_log_det_blochBlockMap_of_eventually.{0, 0, 0}
  have _ := @isComplexification_bondTranslationRep.{0}
  have _ := @sum_not_mem_zmultiples_planeWave_eq_torusMean.{0}
  have _ := @ZeroCouplingSetting.isIntertwiningMap_extendHom_chainLevelStep_one.{0}
  have _ := @ZeroCouplingSetting.isIntertwiningMap_extendHom_chainLevelGaugeAction_one.{0}
  have _ := @ZeroCouplingSetting.isIntertwiningMap_extend_chainGaugeInvariantHessian_one.{0}
  have _ := @AddAction.FundamentalChart.ofFree.{0, 0}
  have _ := @Representation.IsIntertwiningMap.blochFibre_comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @Representation.fibreTrace_eq_trace_blochFibre.{0, 0, 0, 0, 0}
  have _ := @Representation.IsIntertwiningMap.fibreTrace_translation.{0, 0, 0, 0, 0}
  have _ := @ZeroCouplingSetting.towerChart
  have _ := @ZeroCouplingSetting.towerBondChart
  have _ := @ZeroCouplingSetting.exists_hasFibreSymbol_chainLevelStep_one
  have _ := @ZeroCouplingSetting.exists_hasFibreSymbol_chainLevelGaugeAction_one
  have _ := @ZeroCouplingSetting.exists_hasFibreSymbol_chainGaugeInvariantHessian_one
  have _ := @HasFibreSymbol.comp.{0, 0, 0, 0, 0, 0, 0, 0, 0, 0}
  have _ := @HasFibreSymbol.add.{0, 0, 0, 0, 0, 0, 0}
  have _ := @HasFibreSymbol.smul.{0, 0, 0, 0, 0, 0, 0}
  have _ := @continuous_kernelSymbol.{0, 0, 0, 0}
  have _ := @ZeroCouplingSetting.isIntertwiningMap_translation_complexChainLevelStep_one
  have _ := @ZeroCouplingSetting.isIntertwiningMap_translation_complexChainLevelGaugeAction_one
  have _ := @ZeroCouplingSetting.isIntertwiningMap_translation_complexChainGaugeInvariantHessian_one
  have _ := @Representation.trace_isotypicProj_comp_comp.{0, 0, 0, 0, 0, 0, 0}
  have _ := @Representation.IsKerIntertwining.blochComponent_of_ne.{0, 0, 0, 0, 0, 0, 0}
  sorry

/-- **Coset sums of the top level which are means of an integrand converge to its integral**
along the chain (`IsInfiniteVolumeIntegrand.tendsto_torusMean_torusChain`, Supplement
`S-lem:infinite-volume`): at a label `q ≠ 0` of `T^{(n+1)}` on a torus `𝕋_{m₀}` of the chain, if
the coset sums at the momentum of `q` are eventually the means of an integrand `𝓜` with
singularities of degree at most `2` at `0, ∓p`, they tend to `∫ 𝓜(p', p) dp' / (2π)^4`. -/
theorem tendsto_topWindowSymbol_of_eventually_eq_torusMean
    {M : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ}
    (hM : IsInfiniteVolumeIntegrand {-1, 0, 1} 2 M) {n m₀ : ℕ}
    {q : Site ((P.chainScales n m₀).cellNum (n + 1))} (hq : q ≠ 0)
    (hMeq : ∀ᶠ m in atTop, P.topWindowSymbol n m (momentum q) =
      torusMean (momentumMultiples (torusMomentum q)) (M · (torusMomentum q))
        ((P.chainScales n m).cellNum (n + 1))) :
    Tendsto (fun m ↦ P.topWindowSymbol n m (momentum q)) atTop
      (𝓝 (infiniteVolumeIntegral M (torusMomentum q))) :=
  have hp := torusMomentum_mem_torusMomenta q
  (hM.tendsto_torusMean_torusChain zero_le_two (by norm_num) hq (isClosed_momentumMultiples hp)
    (countable_momentumMultiples hp) subset_rfl).congr' (hMeq.mono fun _ h ↦ h.symm)

/-- **The coset sums of the functional of the top level converge along the chain** (Supplement
`S-lem:infinite-volume`, and the proof of `S-prop:top-level`: "the proof of
Lemma `S-lem:infinite-volume`, which applies verbatim to the three singular points, shows that the
coset sums converge"; Step 2 of `S-prop:one-loop-window`: "`|T^{(k)}|⁻¹ Π^{(m)}_{F_k}` converges to
`Π_{F_k}(p₀)`"): in the regime, for every step `n + 1` and every label `q` of `T^{(n+1)}` on a torus
`𝕋_{m₀}` of the chain with `q ≠ 0` and `2q ≠ 0` (`p ≢ 0`, `2p ≢ 0` modulo `2π` for
`p = momentum q`), the coset sums at `p` converge to `Π_{F_{n+1}}(p)` as `m → ∞`.

The coset sums are the means over the momenta of one integrand
(`exists_isUniformInfiniteVolumeIntegrand_topWindowSymbol_eq_torusMean`), which converge along the
chain (`tendsto_topWindowSymbol_of_eventually_eq_torusMean`). -/
theorem tendsto_topWindowSymbol [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m₀ : ℕ,
      ∀ q : Site ((P.chainScales n m₀).cellNum (n + 1)), q ≠ 0 → 2 • q ≠ 0 →
        Tendsto (fun m ↦ P.topWindowSymbol n m (momentum q)) atTop
          (𝓝 (P.topLevelSymbol n (momentum q))) := by
  filter_upwards [exists_isUniformInfiniteVolumeIntegrand_topWindowSymbol_eq_torusMean hsimple]
    with P ⟨M, hM, hMeq⟩ n m₀ q hq hq2
  have h := P.tendsto_topWindowSymbol_of_eventually_eq_torusMean
    (hM.isInfiniteVolumeIntegrand n) hq (hMeq n m₀ q hq hq2)
  rwa [topLevelSymbol, h.limUnder_eq]

/-- **The coset sums of the terms of the current converge along the chain** (Supplement
`S-lem:infinite-volume`; Step 2 of `S-prop:one-loop-window`: the sums of the levels "converge to
the alias sums of the symbols of `S-prop:current-terms`"): in the regime, for every level `j` and
every label `θ` of `T^{(j+1)}` on a torus `𝕋_{m₀}` of the chain of the step `j + 1`, the coset sums
at `momentum θ` converge to `Π^{(j)}_𝒥(momentum θ)` as `m → ∞`.  At `θ = 0` the coset sums vanish
(`currentWindowSymbol_zero`), and so does the limit. -/
theorem tendsto_currentWindowSymbol [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ j m₀ : ℕ,
      ∀ θ : Site ((P.chainScales j m₀).cellNum (j + 1)),
        Tendsto (fun m ↦ P.currentWindowSymbol j m (momentum θ)) atTop
          (𝓝 (P.currentTermSymbol j (momentum θ))) := by
  -- The planned proof, as for `tendsto_topWindowSymbol`: the coset sums are the means over the
  -- momenta of one integrand (the second-order coefficients of the `log det` of the blocks),
  -- which converge along the chain.  For the sesquilinear symbol the generic integrand appears
  -- to apply at every `θ ≠ 0`, `2θ ≡ 0` included (tentative).
  have _ := @Representation.ofReal_deriv_deriv_sum_log_det_blochBlockMap_of_eventually.{0, 0, 0}
  have _ := @sum_not_mem_zmultiples_planeWave_eq_torusMean.{0}
  have _ := @IsInfiniteVolumeIntegrand.tendsto_torusMean_torusChain.{0, 0}
  sorry

/-- **The functional of the top level** (Supplement `S-prop:top-level`): in the regime, for every
compact set `𝒦` of momenta with `p ≢ 0` and `2p ≢ 0` modulo `2π`, there is a number `C_T(𝒦)` with
`‖Π_{F_k}(p)‖ ≤ C_T(𝒦)` for every step `k = n + 1` and every `p ∈ 𝒦`.

The proof is (e) of the source: at a momentum of the chain, `Π_{F_k}(p)` is the integral of the
integrand `𝓜_n` of the coset sums (`tendsto_topWindowSymbol_of_eventually_eq_torusMean`), and the
bounds of the integrands, uniform in `n` and on `𝒦`
(`exists_isUniformInfiniteVolumeIntegrand_topWindowSymbol_eq_torusMean`), bound the integrals
(`IsUniformInfiniteVolumeIntegrand.exists_norm_infiniteVolumeIntegral_le`); at the other momenta
the symbol is `0`. -/
theorem exists_norm_topLevelSymbol_le [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ 𝒦 : Set (Fin 4 → ℝ), IsCompact 𝒦 →
      (∀ p ∈ 𝒦, IsWindowMomentum p) →
        ∃ CT, 0 ≤ CT ∧ ∀ n, ∀ p ∈ 𝒦, ‖P.topLevelSymbol n p‖ ≤ CT := by
  filter_upwards [exists_isUniformInfiniteVolumeIntegrand_topWindowSymbol_eq_torusMean hsimple]
    with P ⟨M, hM, hMeq⟩ 𝒦 h𝒦 hW
  -- the integrals of the integrands are bounded uniformly in `n` and on `𝒦`
  -- (`S-prop:top-level` (e))
  obtain ⟨C, hC⟩ := hM.exists_norm_infiniteVolumeIntegral_le (by norm_num)
    (L := WithLp.toLp 2 '' 𝒦)
    (by rintro _ ⟨p, hp, rfl⟩
        exact ⟨(hW p hp).momentumDist_pos, (hW p hp).momentumDist_two_smul_pos⟩)
    (h𝒦.image (PiLp.continuous_toLp 2 _))
  refine ⟨max C 0, le_max_right _ _, fun n p hp ↦ ?_⟩
  by_cases h : ∃ m₀, ∃ q : Site ((P.chainScales n m₀).cellNum (n + 1)), momentum q = p
  · -- at a momentum of the chain the symbol is the integral of the integrand
    obtain ⟨m₀, q, rfl⟩ := h
    obtain ⟨hq, hq2⟩ := isWindowMomentum_momentum_iff.1 (hW _ hp)
    rw [topLevelSymbol, (P.tendsto_topWindowSymbol_of_eventually_eq_torusMean
      (hM.isInfiniteVolumeIntegrand n) hq (hMeq n m₀ q hq hq2)).limUnder_eq]
    exact (hC n _ ⟨_, hp, toLp_momentum q⟩).trans (le_max_left _ _)
  · -- at the other momenta the coset sums vanish, and so does their limit
    have h0 : (fun m ↦ P.topWindowSymbol n m p) = fun _ ↦ 0 :=
      funext fun m ↦ atMomentum_eq_zero fun q hq ↦ h ⟨m, q, hq⟩
    rw [topLevelSymbol, h0, tendsto_const_nhds.limUnder_eq, norm_zero]
    exact le_max_right _ _

end ZeroCouplingSetting

end CoreLean.WilsonLoop
