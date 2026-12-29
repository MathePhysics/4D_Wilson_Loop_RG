module

public import CoreLean.WilsonLoop.Core.ChainAtMomentum
public import CoreLean.WilsonLoop.Core.GaussianTotal
public import CoreLean.WilsonLoop.Core.LevelBlochNormalisationAnalytic
public import CoreLean.WilsonLoop.Core.LevelBlochTranslations
public import CoreLean.WilsonLoop.Core.LevelFibreIntegrand
public import CoreLean.WilsonLoop.Core.LevelLinearSetting
public import CoreLean.WilsonLoop.Core.LevelOperatorsComplex
public import CoreLean.WilsonLoop.Core.LevelSplitSymbol
public import CoreLean.WilsonLoop.Core.LevelStepLie
public import CoreLean.WilsonLoop.Core.LevelTopSplitIntegrand
public import CoreLean.WilsonLoop.Core.OneLoopSymbol
public import CoreLean.WilsonLoop.Core.PlaneWaveCurves
public import CoreLean.WilsonLoop.Core.TorusCharacters
public import CoreLean.WilsonLoop.Core.TowerChart
public import CoreLean.WilsonLoop.Core.TowerFibres
public import CoreLean.WilsonLoop.Core.TowerRangeProjSymbol
public import CoreLean.WilsonLoop.Core.UniformInfiniteVolumeIntegrand
public import CoreLean.WilsonLoop.Core.VertexFamily
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochComponent
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.BlochTrace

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

* `windowCosetTerm`, `windowTopFunctional`, `windowBareFunctional`, `windowCurrentTerm`,
  `windowCurrent`: the parts `Σ_j log Z^{(j)}_{ℤp}`, `F_k`, `-F_0`, `𝒥^{(j)}` and `𝒥_k` of the
  window identity, as functions of the fields of `T^{(k)}`.
* `windowFunctionalOn`, `windowCurrentTermOn`: `F_j` and `𝒥^{(j)}` summed over a set of pairs of
  cosets, such as the fine pairs above the coarse cosets of `S-prop:one-loop-window`, Step 2.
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
* `eventually_hasPlaneWaveFibreSum_windowFunctional`: the symbols of the coset sums of `F_j` are
  the sums over the fibres of their one-loop integrands (`S-sec:symbols`, "Symbols");
  `eventually_hasPlaneWaveFibreSum_windowFunctionalOn`: the same pair by pair, on a set of pairs
  (`windowFunctionalOn`).
* `exists_isTorusSymbolAlong_levelSplitIntegrand`: the integrand of the split `S-eq:top-split` of
  the top level (`levelSplitIntegrand`) has symbols along the chains, integrands with three
  singular points of degree `2` and bounds uniform in the step (`S-sec:symbols`, "Symbols";
  `S-prop:top-level` (b)–(e)), from the vertex families of the three operators of the split
  (`Core/LevelSplitSymbol.lean`, whose bounds and vertex symbols are sorried).
* `exists_isTorusSymbolAlong_sum_eq_sum_levelFibreIntegrand`: so the integrand of the top level
  has the sums over the fibres of a representative with these symbols.
* `exists_isUniformInfiniteVolumeIntegrand_torusMean_eq_sum_levelFibreIntegrand`: so the sums over
  the fibres of the integrand of the top level are the means over the momenta of these
  integrands.
* `exists_isUniformInfiniteVolumeIntegrand_topWindowSymbol_eq_torusMean`: the coset sums of the
  top level are these means, on the later tori of the chain.
* `tendsto_topWindowSymbol`: the coset sums of the top level converge along the chain, from the
  last statement and `S-lem:infinite-volume` along the chain
  (`IsInfiniteVolumeIntegrand.tendsto_of_eventually_eq_torusMean_torusChain`).
* `windowCurrentTerm_eq_sum_sub_add`: `𝒥^{(j)} = log Z^{(j)} - (F_{j+1} - F_j)` on the cosets;
  `windowCurrentTermOn_eq_sum_sub_add` on a set of pairs.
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
  (`tendsto_topWindowSymbol`, and `tendsto_currentWindowSymbol` in
  `Core/CurrentWindowLimit.lean`), at the momenta where the source
  asserts it, and the bounds `exists_norm_topLevelSymbol_le` and
  `exists_isCurrentTermSymbol_currentTermSymbol` are about the limits.
* The translations of `T^{(k)}` act on the levels through `levelTranslationHom` and
  `towerTranslationHom` (`Core/LevelBlochTranslations.lean`), the group of the characters being
  the top lattice itself.

## References

* Supplement `S-sec:symbols` ("Cosets", "Symbols"), `S-prop:one-loop-window` (Steps 1, 2),
  `S-prop:top-level`, `S-prop:current-terms`, `S-lem:infinite-volume`.
-/

@[expose] public section

open Filter Finset
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup MultiscaleAverages StraightExtension

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-! ### The parts of the window identity -/

/-- **The term of the cosets `ℤp` of the window identity** (Supplement `S-eq:window-identity`,
`Π^{(m)}_{ℤp}`): `Σ_{j ≤ n} log Z^{(j)}_{ℤp}(U(B))`, the restrictions of the normalisations of the
levels to the fields of the cosets `ℤp` (`levelBlochLogNormalisation` at `blochPair 0`). -/
def windowCosetTerm (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ j : Fin (n + 1), P.levelBlochLogNormalisation n m j j.is_le (P.levelTranslationHom n m j)
    (planeWave q) (P.windowConfig n m q B) ((planeWave q).blochPair 0)

/-- **The functional of the level `j` summed over a set of pairs of cosets**, `F_j(U(B))` on the
pairs of `s` (Supplement `S-def:level-functionals` on the cosets; `S-prop:one-loop-window`, Step 2,
on the fine pairs above the coarse cosets): `Σ_{𝒪 ∈ s} F_{j,𝒪}(U(B))` (`levelBlochFunctional`).
On the pairs `𝒪 ≠ ℤp` it is `windowFunctional`. -/
def windowFunctionalOn (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ)
    (s : Finset (Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
      AddSubgroup.zmultiples (planeWave q))))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ O ∈ s, P.levelBlochFunctional n m (P.towerTranslationHom n m) (planeWave q)
    (P.windowConfig n m q B) j O

/-- **The functional of the level `j` summed over the cosets `𝒪 ≠ ℤp`**, `F_j(U(B))`
(Supplement `S-def:level-functionals` on the cosets, `S-prop:one-loop-window`, Step 1):
`Σ_{𝒪 ≠ ℤp} F_{j,𝒪}(U(B))` (`levelBlochFunctional`), the case of all the pairs `𝒪 ≠ ℤp` of
`windowFunctionalOn`. -/
def windowFunctional (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      ℝ :=
  P.windowFunctionalOn n m q j (planeWave q).nonzeroBlochPairs

@[simp]
theorem windowFunctionalOn_nonzeroBlochPairs (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    P.windowFunctionalOn n m q j (planeWave q).nonzeroBlochPairs = P.windowFunctional n m q j :=
  rfl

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

/-- **The term `𝒥^{(j)}(U(B))` of the current of the level `j` summed over a set of pairs of
cosets** (Supplement `S-eq:current-term` on the cosets; `S-prop:one-loop-window`, Step 2, on the
fine pairs above the coarse cosets): `Σ_{𝒪 ∈ s} 𝒥^{(j)}_𝒪(U(B))` (`levelBlochCurrentTerm`).  On
the pairs `𝒪 ≠ ℤp` it is `windowCurrentTerm`. -/
def windowCurrentTermOn (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ)
    (s : Finset (Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
      AddSubgroup.zmultiples (planeWave q))))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ O ∈ s, P.levelBlochCurrentTerm n m (P.levelTranslationHom n m) (P.towerTranslationHom n m)
    (planeWave q) (P.windowConfig n m q B) j O

/-- **The term `𝒥^{(j)}(U(B))` of the current of the level `j`**, summed over the cosets
`𝒪 ≠ ℤp` (Supplement `S-eq:current-term` on the cosets, `S-prop:one-loop-window`, Step 1):
`Σ_{𝒪 ≠ ℤp} 𝒥^{(j)}_𝒪(U(B))` (`levelBlochCurrentTerm`), the case of all the pairs `𝒪 ≠ ℤp` of
`windowCurrentTermOn`. -/
def windowCurrentTerm (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) →
      ℝ :=
  P.windowCurrentTermOn n m q j (planeWave q).nonzeroBlochPairs

@[simp]
theorem windowCurrentTermOn_nonzeroBlochPairs (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) (j : ℕ) :
    P.windowCurrentTermOn n m q j (planeWave q).nonzeroBlochPairs = P.windowCurrentTerm n m q j :=
  rfl

/-- **The current `𝒥_k(U(B)) = Σ_{j < k} 𝒥^{(j)}(U(B))`**, `k = n + 1`, summed over the cosets
`𝒪 ≠ ℤp` (Supplement `S-eq:window-identity`: `Π^{(m)}_{𝒥_k}`). -/
def windowCurrent (n m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1)))
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace G.lieInput_of_compactSpace) :
    ℝ :=
  ∑ j ∈ range (n + 1), P.windowCurrentTerm n m q j B

/-- **The term of the current on a set of pairs is `log Z^{(j)} - (F_{j+1} - F_j)` on these
pairs** (Supplement `S-eq:current-term`, summed over the pairs of `s`): at every level `j ≤ n`,
`Σ_{𝒪 ∈ s} 𝒥^{(j)}_𝒪(U(B))` is `Σ_{𝒪 ∈ s} log Z^{(j)}_𝒪(U(B))` (`levelBlochLogNormalisation`)
minus `F_{j+1}(U(B))` plus `F_j(U(B))` on `s` (`levelBlochCurrentTerm_eq`). -/
theorem windowCurrentTermOn_eq_sum_sub_add (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) {j : ℕ} (hj : j ≤ n)
    (s : Finset (Finset (AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ ⧸
      AddSubgroup.zmultiples (planeWave q)))) :
    P.windowCurrentTermOn n m q j s = (fun B ↦ ∑ O ∈ s,
      P.levelBlochLogNormalisation n m j hj (P.levelTranslationHom n m j) (planeWave q)
        (P.windowConfig n m q B) O) - P.windowFunctionalOn n m q (j + 1) s +
      P.windowFunctionalOn n m q j s := by
  funext B
  simp only [windowCurrentTermOn, windowFunctionalOn, Pi.add_apply, Pi.sub_apply,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun O _ ↦ ?_
  rw [levelBlochCurrentTerm_eq (hj := hj)]
  ring

/-- **The term of the current is `log Z^{(j)} - (F_{j+1} - F_j)` on the cosets** (Supplement
`S-eq:current-term`, summed over the cosets `𝒪 ≠ ℤp`): at every level `j ≤ n`, `𝒥^{(j)}(U(B))` is
`Σ_{𝒪 ≠ ℤp} log Z^{(j)}_𝒪(U(B))` (`levelBlochLogNormalisation`) minus `F_{j+1}(U(B))` plus
`F_j(U(B))` (`windowCurrentTermOn_eq_sum_sub_add` on all the pairs `𝒪 ≠ ℤp`). -/
theorem windowCurrentTerm_eq_sum_sub_add (n m : ℕ)
    (q : Site ((P.chainScales n m).cellNum (n + 1))) {j : ℕ} (hj : j ≤ n) :
    P.windowCurrentTerm n m q j = (fun B ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs,
      P.levelBlochLogNormalisation n m j hj (P.levelTranslationHom n m j) (planeWave q)
        (P.windowConfig n m q B) O) - P.windowFunctional n m q (j + 1) +
      P.windowFunctional n m q j :=
  P.windowCurrentTermOn_eq_sum_sub_add n m q hj _

/-! ### Regularity -/

/-- **The Gaussian total is of class `C²` at `0`**, in the regime, on every torus of the chain:
each `log Z^{(j)}(U_{n+1}(e^{iB}))` is
(`contDiffAt_comp_chainMinimiser`, `contDiffAt_levelFunction`), `Z^{(j)}` being gauge invariant at
the minimal configurations of its level (`eventually_levelNormalisation_gauge_levelMinimiser`). -/
theorem contDiffAt_gaussianTotal [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ContDiffAt ℝ 2 (P.gaussianTotal n m) 0 := by
  filter_upwards [contDiffAt_comp_chainMinimiser, contDiffAt_levelFunction]
    with P hC hf n m
  change ContDiffAt ℝ 2 (fun B ↦ ∑ j : Fin (n + 1),
    Real.log (P.levelNormalisation n m j j.is_le (P.chainMinimiser n m B))) 0
  refine ContDiffAt.sum fun j _ ↦
    hC n m j (fun U ↦ Real.log (P.levelNormalisation n m j j.is_le U)) ?_ (hf n m j)
  exact (P.eventually_levelNormalisation_gauge_levelMinimiser j).mono
    fun B' hB' u hu ↦ congrArg Real.log (hB' u hu)

/-- **The functionals of the levels on a set of pairs in closed form near `0`** (Supplement
`S-sec:symbols`, "Cosets", with `S-eq:two-brackets`): in the regime, on every torus of the chain,
at every label `q` of `T^{(n+1)}`, every level `j ≤ n + 1` and every
set `s` of pairs `𝒪 ≠ ℤp`, for `B` near `0`,
`Σ_{𝒪 ∈ s} F_{j,𝒪}(U(B)) = Σ_{𝒪 ∈ s} (-½ log det S - ½ log det(D̄_jᵀ S⁻¹ D̄_j))`, with
`S = Q_j (h + D Dᵀ)⁻¹ Q_jᵀ` on the block `𝒪` at `U(B)` (`levelBlochFeynmanFunctional`): the closed
form on the blocks (`eventually_levelBlochFunctional_chainLandauConfig_eq`) at the average of `B`
over `T_p`, which `T_p` fixes (`fieldEquiv_translation_planeWaveAverage`). -/
theorem eventually_windowFunctionalOn_eq_sum_levelBlochFeynmanFunctional
    [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ j ≤ n + 1,
          ∀ s ⊆ (planeWave q).nonzeroBlochPairs,
          P.windowFunctionalOn n m q j s =ᶠ[𝓝 0] fun B ↦ ∑ O ∈ s,
            P.levelBlochFeynmanFunctional n m (P.towerTranslationHom n m) (planeWave q)
              (P.windowConfig n m q B) j O := by
  filter_upwards [eventually_levelBlochFunctional_chainLandauConfig_eq] with P hP n m q j hj s hs
  filter_upwards [(tendsto_planeWaveAverage_nhds_zero _ q).eventually (hP n m)] with B hB
  refine Finset.sum_congr rfl fun O hO ↦ ?_
  have := hB (AddMonoidHom.id _) (planeWave q)
    (fun y hy ↦ fieldEquiv_translation_planeWaveAverage hy B) O (hs hO) j hj
  simp only [AddMonoidHom.comp_id] at this
  exact this

/-- **The coset sums of the functionals of the levels in closed form near `0`** (Supplement
`S-sec:symbols`, "Cosets", with `S-eq:two-brackets`): in the regime, on every torus of the chain,
at every label `q` of `T^{(n+1)}` and every level `j ≤ n + 1`, for
`B` near `0`, `F_j(U(B)) = Σ_{𝒪 ≠ ℤp} (-½ log det S - ½ log det(D̄_jᵀ S⁻¹ D̄_j))`
(`eventually_windowFunctionalOn_eq_sum_levelBlochFeynmanFunctional` on all the pairs
`𝒪 ≠ ℤp`). -/
theorem eventually_windowFunctional_eq_sum_levelBlochFeynmanFunctional
    [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ j ≤ n + 1,
          P.windowFunctional n m q j =ᶠ[𝓝 0] fun B ↦ ∑ O ∈ (planeWave q).nonzeroBlochPairs,
            P.levelBlochFeynmanFunctional n m (P.towerTranslationHom n m) (planeWave q)
              (P.windowConfig n m q B) j O := by
  filter_upwards [eventually_windowFunctionalOn_eq_sum_levelBlochFeynmanFunctional]
    with P hP n m q j hj
  exact hP n m q j hj _ subset_rfl

/-- **The coset sums of the functionals of the levels are of class `C²` at `0`** (Supplement
`S-sec:symbols`, "Cosets": on a coset `𝒪 ≠ ℤp` the hypotheses `S-eq:linear-setting` persist for the
`T_p`-invariant backgrounds near `U = 1`, and "the operators are real-analytic functions of the
link variables", so that `F_{j,𝒪}` is real-analytic at `B = 0`): in the regime, on every torus of
the chain, at every label `q` of `T^{(n+1)}`, `F_j(U(B))` is of class
`C²` at `B = 0` for every level `j ≤ n + 1`.  The source states it at the labels `q ≠ 0`, where
the cosets are formed; the proof needs no condition on `q`.

Near `0`, `F_j(U(B))` is the closed form `Σ_𝒪 (-½ log det S - ½ log det(D̄_jᵀ S⁻¹ D̄_j))` of
`S-eq:two-brackets` (`eventually_windowFunctional_eq_sum_levelBlochFeynmanFunctional`), and each
term is real analytic at `0`, the average over `T_p` being a continuous linear map onto the fields
fixed by `T_p` (`eventually_analyticAt_levelBlochFeynmanFunctional_chainLandauConfig`). -/
theorem contDiffAt_windowFunctional [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ j ≤ n + 1,
          ContDiffAt ℝ 2 (P.windowFunctional n m q j) 0 := by
  -- `F_j(U(B))` is the closed form of `S-eq:two-brackets` near `0`, which is analytic at `0`
  filter_upwards [eventually_windowFunctional_eq_sum_levelBlochFeynmanFunctional,
    eventually_analyticAt_levelBlochFeynmanFunctional_chainLandauConfig]
    with P hP hA n m q j hj
  refine ContDiffAt.congr_of_eventuallyEq ?_ (hP n m q j hj)
  refine (Finset.analyticAt_fun_sum _ fun O hO ↦ ?_).contDiffAt
  simpa only [AddMonoidHom.comp_id] using hA n m (planeWaveAverage _ q) (AddMonoidHom.id _)
    (planeWave q) (fun B _ hy ↦ fieldEquiv_translation_planeWaveAverage hy B) O hO j hj

/-- **The coset sums of the terms of the current are of class `C²` at `0`** (Supplement
`S-sec:symbols`, "Cosets", and `S-eq:current-term`: `𝒥^{(j)}_𝒪 = log Z^{(j)}_𝒪 - (F_{j+1,𝒪} -
F_{j,𝒪})`, each term real-analytic at `B = 0` on a coset `𝒪 ≠ ℤp`): in the regime, on every torus
of the chain, at every label `q` of `T^{(n+1)}`, `𝒥^{(j)}(U(B))` is
of class `C²` at `B = 0` for every level `j ≤ n`.  The source states it at the labels `q ≠ 0`;
the proof needs no condition on `q`.

Each term is `log Z^{(j)}_𝒪 - (F_{j+1,𝒪} - F_{j,𝒪})` (`windowCurrentTerm_eq_sum_sub_add`): the
logarithms of the normalisations are analytic at `0`
(`eventually_analyticAt_levelBlochLogNormalisation_chainLandauConfig`, at the average over `T_p`)
and the coset sums of the `F_j` are of class `C²` (`contDiffAt_windowFunctional`). -/
theorem contDiffAt_windowCurrentTerm [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
          ∀ j ≤ n, ContDiffAt ℝ 2 (P.windowCurrentTerm n m q j) 0 := by
  filter_upwards [eventually_analyticAt_levelBlochLogNormalisation_chainLandauConfig,
    contDiffAt_windowFunctional] with P hZ hF n m q j hj
  rw [P.windowCurrentTerm_eq_sum_sub_add n m q hj]
  refine (ContDiffAt.sub ?_ (hF n m q (j + 1) (by omega))).add (hF n m q j (by omega))
  exact (Finset.analyticAt_fun_sum _ fun O hO ↦ hZ n m (planeWaveAverage _ q) j hj _ _ O
    (mem_of_mem_erase hO)).contDiffAt

/-! ### The window identity -/

/-- **The window identity for the functions** (Supplement `S-prop:one-loop-window`, Step 1): in
the regime, on every torus of the chain, at every label `q` of
`T^{(n+1)}`, near `B = 0` the Gaussian total at the average of `B` over `T_p` is
`Σ_j log Z^{(j)}_{ℤp} + F_k - F_0 + 𝒥_k` at `U(B)`: the telescoping on the cosets of `p`
(`eventually_sum_log_levelNormalisation_chainMinimiser_eq_add_levelBlochFunctional`) at the
averaged field, which is invariant under `T_p` (`fieldEquiv_translation_planeWaveAverage`). -/
theorem eventuallyEq_gaussianTotal_comp_planeWaveAverage [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
          P.gaussianTotal n m ∘ planeWaveAverage _ q =ᶠ[𝓝 0]
            P.windowCosetTerm n m q + P.windowTopFunctional n m q +
              P.windowBareFunctional n m q + P.windowCurrent n m q := by
  filter_upwards [eventually_sum_log_levelNormalisation_chainMinimiser_eq_add_levelBlochFunctional]
    with P hP n m q
  filter_upwards [(tendsto_planeWaveAverage_nhds_zero _ q).eventually (hP n m)] with B hB
  have := hB (AddMonoidHom.id _) (planeWave q)
    (fun y hy ↦ fieldEquiv_translation_planeWaveAverage hy B)
  simp only [AddMonoidHom.comp_id] at this
  simp only [Function.comp_apply, Pi.add_apply, Pi.neg_apply, gaussianTotal, this,
    windowCosetTerm, windowFunctional, windowFunctionalOn, windowCurrent, windowCurrentTerm,
    windowCurrentTermOn]
  ring

/-- **The window identity for the symbols** (Supplement `S-eq:window-identity`, divided by
`|T^{(k)}|`): in the regime, on every torus of the chain, at every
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
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)),
          polarisationSymbol (P.gaussianTotal n m) (planeWave q) =
            planeWaveSymbol (P.windowCosetTerm n m q) q +
              planeWaveSymbol (P.windowTopFunctional n m q) q +
              planeWaveSymbol (P.windowBareFunctional n m q) q +
              planeWaveSymbol (P.windowCurrent n m q) q := by
  filter_upwards [contDiffAt_gaussianTotal, contDiffAt_windowFunctional,
    contDiffAt_windowCurrentTerm, eventuallyEq_gaussianTotal_comp_planeWaveAverage]
    with P hgT hF hJ hwin n m q
  specialize hF n m q
  specialize hJ n m q
  have hgTA : ContDiffAt ℝ 2 (P.gaussianTotal n m ∘ planeWaveAverage _ q) 0 :=
    ContDiffAt.comp 0 (by rw [map_zero]; exact hgT n m)
      (planeWaveAverage (LieSpace G.lieInput_of_compactSpace) q).contDiff.contDiffAt
  have htop : ContDiffAt ℝ 2 (P.windowTopFunctional n m q) 0 := hF (n + 1) le_rfl
  have hbare : ContDiffAt ℝ 2 (P.windowBareFunctional n m q) 0 := (hF 0 (Nat.zero_le _)).neg
  have hcur : ContDiffAt ℝ 2 (P.windowCurrent n m q) 0 :=
    ContDiffAt.sum fun j hj ↦ hJ j (Nat.lt_succ_iff.1 (mem_range.1 hj))
  have hZ : ContDiffAt ℝ 2 (P.windowCosetTerm n m q) 0 := by
    refine ((hgTA.sub htop).sub hbare |>.sub hcur).congr_of_eventuallyEq ?_
    filter_upwards [hwin n m q] with B hB
    simp only [hB, Pi.add_apply]
    ring
  rw [← planeWaveSymbol_eq_polarisationSymbol
      (.of_comp_translateBond (gaussianTotal_comp_translateBond P)),
    ← planeWaveSymbol_comp_planeWaveAverage (hgT n m), planeWaveSymbol_congr (hwin n m q),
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

/-- **The functionals of the levels on a set of pairs have their one-loop integrands on the
characters of these pairs as sums over the fibres** (Supplement `S-sec:symbols`, "Symbols", pair by
pair): in the regime, on every torus of the chain, at every label `q`
of `T^{(n+1)}`, every level `j ≤ n + 1` and every set `s` of pairs `𝒪 ≠ ℤp`,
`Σ_{𝒪 ∈ s} F_{j,𝒪}(U(B))` is of class `C²` at `0` and its symbol at `q` is `K⁻⁴ Σ_χ 𝓜_j(χ)` over
the characters `χ` of the pairs of `s`, for `𝓜_j = levelFibreIntegrand`: near `0` it is the closed
form of `S-eq:two-brackets` (`eventually_windowFunctionalOn_eq_sum_levelBlochFeynmanFunctional`),
which has these sums (`eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional_of_subset`).
-/
theorem eventually_hasPlaneWaveFibreSum_windowFunctionalOn [ConnectedSpace G.carrier] :
    ∀ᶠ P : ZeroCouplingSetting G L in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ j ≤ n + 1,
          ∀ s ⊆ (planeWave q).nonzeroBlochPairs,
          HasPlaneWaveFibreSum (P.windowFunctionalOn n m q j s) q
            ({χ | (planeWave q).blochPair χ ∈ s}.indicator (P.levelFibreIntegrand n m q j)) := by
  filter_upwards [eventually_windowFunctionalOn_eq_sum_levelBlochFeynmanFunctional,
    eventually_hasPlaneWaveFibreSum_sum_levelBlochFeynmanFunctional_of_subset]
    with P hW hF n m q j hj s hs
  exact (hF n m q j hj s hs).congr (hW n m q j hj s hs)

/-- **The coset sums of the functionals of the levels have their one-loop integrands as sums over
the fibres** (Supplement `S-sec:symbols`, "Symbols": `Π^N(p) = N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`): in
the regime, on every torus of the chain, at every label `q` of
`T^{(n+1)}` and every level `j ≤ n + 1`, `F_j(U(B))` is of class `C²` at `0` and
`Π̂_{F_j}(q) = K⁻⁴ Σ_{χ ∉ ℤψ_q} 𝓜_j(χ)` for `𝓜_j = levelFibreIntegrand`
(`eventually_hasPlaneWaveFibreSum_windowFunctionalOn` on all the pairs `𝒪 ≠ ℤp`). -/
theorem eventually_hasPlaneWaveFibreSum_windowFunctional [ConnectedSpace G.carrier] :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m : ℕ,
        ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), ∀ j ≤ n + 1,
          HasPlaneWaveFibreSum (P.windowFunctional n m q j) q (P.levelFibreIntegrand n m q j) := by
  filter_upwards [eventually_hasPlaneWaveFibreSum_windowFunctionalOn] with P hP n m q j hj
  exact (hP n m q j hj _ subset_rfl).of_indicator_nonzeroBlochPairs

/-- **The integrand of the split of the top level has uniform symbols** (Supplement
`S-prop:top-level` (b)–(e); `S-sec:symbols`, "Symbols": "the second-order coefficient in `t` of
each quantity of this section, restricted to `X_𝒪`, is `Σ_{p' ∈ 𝒪 ∪ (-𝒪)} 𝓜(p', p)`, where `𝓜`
is the one-loop integrand of its Bloch form … For `N` larger than the ranges of the local
operators the fibre of each operator at `U = 1` is its infinite-volume symbol";
`S-prop:top-level` (e): the integrand of `F_k` has the singular points `0, ∓p₀`, "at each the
singularity has the degree `2`", and "the constants `C` of (b)–(d) do not depend on `p₀`", nor on
`k`): in the regime there are functions `g_{n,m}(q, χ)` on the labels and the characters of the top
lattice `T^{(n+1)}` of the tori `𝕋_m` of the chain of the step `n + 1`, and integrands `𝓜_n` with
singularities of degree at most `2` at the points `p' ≡ 0, ∓p`, with bounds uniform in `n` on the
compact sets of momenta `p ≢ 0`, `2p ≢ 0` (`IsUniformInfiniteVolumeIntegrand`), such that

* `𝓜_n` is the symbol of `g_n` along the chain (`IsTorusSymbolAlong`): for `m` large,
  `g_{n,m}(q, ψ_{q'}) = 𝓜_n(p_{q'}, p_q)` at the labels `q ≠ 0`, `q' ∉ ℤq`;
* for `m` large, at every label `q` with `q ≠ 0` and `2q ≠ 0`, `g_{n,m}(q, ·)` is the one-loop
  integrand of the split `S-eq:top-split` of the top level (`levelSplitIntegrand`) at the fibres
  `χ ∉ ℤψ_q`.

So off the labels with `2q = 0`, which the source's (e) excludes, `levelSplitIntegrand` has the
symbol `𝓜_n`.  The hypothesis `2q ≠ 0` is that of `S-prop:top-level`; the proof does not use it
for the symbol, which `levelSplitIntegrand` has at all the labels `q ≠ 0`
(`eventually_exists_isTorusSymbolAlong_levelSplitIntegrand`): the vertices are read at the complex
plane waves `e^{±ip·x}` separately, and the sesquilinear symbol `W_q^* Π W_q` (`planeWaveSymbol`)
has no `B₊B₊` terms.  `IsInfiniteVolumeIntegrand {-1, 0, 1} 2` asks, for each `n`, for bounds
uniform on the compact sets of momenta `p ≢ 0`, which may contain points with `2p ≡ 0`: beyond the
source's (e), which takes `2p ≢ 0`, but expected to hold there too (tentative), each term of the
integrand being singular at only two of the points `0, ∓p` (see
`eventually_isUniformInfiniteVolumeIntegrand_of_isTorusSymbolAlong_levelSplitIntegrand`).  The
bounds uniform in `n` are asked on the compact sets of momenta `p ≢ 0`, `2p ≢ 0` only, as in the
source.

The witness `g` is `levelSplitIntegrand` itself: it has a symbol along the chain
(`eventually_exists_isTorusSymbolAlong_levelSplitIntegrand`, from the vertex families of the three
operators of the split), and every family of its symbols has the bounds of `S-prop:top-level`
(c)–(e) (`eventually_isUniformInfiniteVolumeIntegrand_of_isTorusSymbolAlong_levelSplitIntegrand`,
sorried).  The proof does not use the simplicity of `G` (`_hsimple`); the hypothesis is kept, as
in the statements built on this one, until it is dropped from all of them. -/
theorem exists_isTorusSymbolAlong_levelSplitIntegrand
    [ConnectedSpace G.carrier] (_hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L,
      ∃ (g : ∀ n m : ℕ, Site ((P.chainScales n m).cellNum (n + 1)) →
          AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
        (M : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ),
        IsUniformInfiniteVolumeIntegrand {-1, 0, 1} 2
          {p | 0 < momentumDist p ∧ 0 < momentumDist (2 • p)} M ∧
        (∀ n, IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {-1, 0, 1}
          (fun m q' q ↦ g n m q (planeWave q')) (M n)) ∧
        ∀ n, ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → 2 • q ≠ 0 →
          ∀ χ ∉ AddSubgroup.zmultiples (planeWave q),
            g n m q χ = P.levelSplitIntegrand n m q (n + 1) χ := by
  filter_upwards [eventually_exists_isTorusSymbolAlong_levelSplitIntegrand,
    eventually_isUniformInfiniteVolumeIntegrand_of_isTorusSymbolAlong_levelSplitIntegrand]
    with P hM hB
  choose M hM using fun n ↦ hM n (n + 1) le_rfl
  exact ⟨fun n m q χ ↦ P.levelSplitIntegrand n m q (n + 1) χ, M, hB M hM, hM,
    fun n ↦ .of_forall fun _ _ _ _ _ _ ↦ rfl⟩

/-- **The integrand of the top level has the sums over the fibres of a representative with
uniform symbols** (Supplement `S-sec:symbols`, "Symbols"; `S-prop:top-level` (a), (e)): in the
regime there are functions `g_{n,m}(q, χ)` on the labels and the characters of the top lattice
`T^{(n+1)}` of the tori `𝕋_m` of the chain of the step `n + 1`, and integrands `𝓜_n` with
singularities of degree at most `2` at the points `p' ≡ 0, ∓p`, with bounds uniform in `n` on the
compact sets of momenta `p ≢ 0`, `2p ≢ 0` (`IsUniformInfiniteVolumeIntegrand`), such that

* `𝓜_n` is the symbol of `g_n` along the chain (`IsTorusSymbolAlong`);
* for `m` large, at every label `q` with `q ≠ 0` and `2q ≠ 0`, the sums of `g_{n,m}(q, ·)` and of
  the one-loop integrand of the top level (`levelFibreIntegrand`) over the fibres `χ ∉ ℤψ_q`
  agree.

The witness is the integrand of the source's representative `S-eq:top-split` of the closed form,
on the fixed transverse space `T₀` (`levelSplitIntegrand`,
`exists_isTorusSymbolAlong_levelSplitIntegrand`), which has the sums over the fibres of
`levelFibreIntegrand`, the integrand of the representative `S-eq:two-brackets`
(`eventually_sum_levelSplitIntegrand_eq_sum_levelFibreIntegrand`): both are the symbol of the
functional of the top level at `q`.  `levelFibreIntegrand` itself has, by a hand estimate not
checked in Lean, singularities of degree `4` at `p' = 0` (see `Core/LevelFibreIntegrand.lean`). -/
theorem exists_isTorusSymbolAlong_sum_eq_sum_levelFibreIntegrand
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L,
      ∃ (g : ∀ n m : ℕ, Site ((P.chainScales n m).cellNum (n + 1)) →
          AddChar (Site ((P.chainScales n m).cellNum (n + 1))) ℂ → Matrix (Fin 4) (Fin 4) ℂ)
        (M : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ),
        IsUniformInfiniteVolumeIntegrand {-1, 0, 1} 2
          {p | 0 < momentumDist p ∧ 0 < momentumDist (2 • p)} M ∧
        (∀ n, IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {-1, 0, 1}
          (fun m q' q ↦ g n m q (planeWave q')) (M n)) ∧
        ∀ n, ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → 2 • q ≠ 0 →
          ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q), g n m q χ =
            ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
              P.levelFibreIntegrand n m q (n + 1) χ := by
  filter_upwards [exists_isTorusSymbolAlong_levelSplitIntegrand hsimple,
    eventually_sum_levelSplitIntegrand_eq_sum_levelFibreIntegrand]
    with P ⟨g, M, hM, hg, hgs⟩ hsum
  refine ⟨g, M, hM, hg, fun n ↦ ?_⟩
  filter_upwards [hgs n] with m hm q hq hq2
  rw [Finset.sum_congr rfl fun χ hχ ↦ hm q hq hq2 χ (Finset.mem_filter.1 hχ).2]
  exact hsum n m q (n + 1) le_rfl

/-- **The sums over the fibres of the integrand of the top level are means over the momenta of
one integrand** (Supplement `S-sec:symbols`, "Symbols": "We put
`Π^N(p) := N^{-4} Σ_{p' ∉ ℤp} 𝓜(p', p)`"; `S-prop:top-level` (e)): in the regime there are
integrands `𝓜_n`, one for every step `n + 1`, with singularities of degree at most `2` at the
points `p' ≡ 0, ∓p` (`IsInfiniteVolumeIntegrand {-1, 0, 1} 2`), with bounds uniform in `n` on the
compact sets of momenta `p ≢ 0`, `2p ≢ 0` (`IsUniformInfiniteVolumeIntegrand`), such that on the
tori `𝕋_m` of the chain, `m` large, at every label `q` of `T^{(n+1)}` with `q ≠ 0` and `2q ≠ 0`,
of momentum `p`, the mean `N_m^{-4} Σ_{p' ∉ ℤp} 𝓜_n(p', p)` over the momenta of `T^{(n+1)}` is
`N_m^{-4} Σ_{χ ∉ ℤψ_q}` of the one-loop integrand of the top level (`levelFibreIntegrand`).

`𝓜_n` is the symbol of a representative with the same sums over the fibres
(`exists_isTorusSymbolAlong_sum_eq_sum_levelFibreIntegrand`), whose sums are the means of its
symbol (`IsTorusSymbolAlong.eventually_torusMean_eq_of_eventually_sum_eq`). -/
theorem exists_isUniformInfiniteVolumeIntegrand_torusMean_eq_sum_levelFibreIntegrand
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L,
      ∃ M : ℕ → EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) → Matrix (Fin 4) (Fin 4) ℂ,
        IsUniformInfiniteVolumeIntegrand {-1, 0, 1} 2
          {p | 0 < momentumDist p ∧ 0 < momentumDist (2 • p)} M ∧
        ∀ n, ∀ᶠ m in atTop, ∀ q : Site ((P.chainScales n m).cellNum (n + 1)), q ≠ 0 → 2 • q ≠ 0 →
          torusMean (momentumMultiples (torusMomentum q)) (M n · (torusMomentum q))
              ((P.chainScales n m).cellNum (n + 1)) =
            (((P.chainScales n m).cellNum (n + 1) : ℂ) ^ 4)⁻¹ •
              ∑ χ with χ ∉ AddSubgroup.zmultiples (planeWave q),
                P.levelFibreIntegrand n m q (n + 1) χ := by
  filter_upwards [exists_isTorusSymbolAlong_sum_eq_sum_levelFibreIntegrand hsimple]
    with P ⟨g, M, hM, hg, hsum⟩
  exact ⟨M, hM, fun n ↦ (hg n).eventually_torusMean_eq_of_eventually_sum_eq
    (R := fun _ q ↦ 2 • q ≠ 0) (hsum n)⟩

/-- **The coset sums of the functional of the top level are means over the momenta of one
integrand** (Supplement `S-sec:symbols`, "Symbols", and `S-prop:top-level` (e)): in the regime
there are integrands `𝓜_n`, one for every step `n + 1`, with singularities of degree at most `2`
at the points `p' ≡ 0, ∓p` (`IsInfiniteVolumeIntegrand {-1, 0, 1} 2`), with bounds uniform in `n`
on the compact sets of momenta `p ≢ 0`, `2p ≢ 0` (`IsUniformInfiniteVolumeIntegrand`), such that,
at every label `q` of `T^{(n+1)}` on a torus `𝕋_{m₀}` of the chain with `q ≠ 0` and `2q ≠ 0`, of
momentum `p`, the coset sums `|T^{(n+1)}|⁻¹ Π^{(m)}_{F_{n+1}}` on the tori `𝕋_m`, `m` large, are
the means `N_m^{-4} Σ_{p' ∉ ℤp} 𝓜_n(p', p)` over the momenta of `T^{(n+1)}` on `𝕋_m`.  The
uniformity in `n` gives the bound of `S-prop:top-level` (`exists_norm_topLevelSymbol_le`).

On `𝕋_m`, `m` large, the coset sum at `p` is the value at the label `q'` of `T^{(n+1)}` with the
momentum of `q` (`Scales.eventually_atMomentum_eq_of_torusMomentum_eq`), the symbol of `F_{n+1}`
at `q'`, which is the sum over the fibres of its
one-loop integrand (`eventually_hasPlaneWaveFibreSum_windowFunctional`), and that sum is the mean
of `𝓜_n` (`exists_isUniformInfiniteVolumeIntegrand_torusMean_eq_sum_levelFibreIntegrand`). -/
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
  filter_upwards [exists_isUniformInfiniteVolumeIntegrand_torusMean_eq_sum_levelFibreIntegrand
    hsimple, eventually_hasPlaneWaveFibreSum_windowFunctional] with P ⟨M, hM, hmean⟩ hF
  refine ⟨M, hM, fun n m₀ q hq hq2 ↦ Scales.eventually_atMomentum_eq_of_torusMomentum_eq ?_⟩
  -- at the labels of `T^{(n+1)}` on the later tori with the momentum of `q`
  filter_upwards [hmean n] with m hm q' hq'
  have hp : momentum q' = momentum q := by
    rw [momentum_eq_ofLp_torusMomentum, hq', momentum_eq_ofLp_torusMomentum]
  have hw := isWindowMomentum_momentum_iff.2 ⟨hq, hq2⟩
  rw [ite_eq_right (hw.label_ne_zero hp), (hF n m q' (n + 1) le_rfl).planeWaveSymbol_eq,
    ← hq', hm q' (hw.label_ne_zero hp) (hw.two_nsmul_label_ne_zero hp)]

/-- **The coset sums of the functional of the top level converge along the chain** (Supplement
`S-lem:infinite-volume`, and the proof of `S-prop:top-level`: "the proof of
Lemma `S-lem:infinite-volume`, which applies verbatim to the three singular points, shows that the
coset sums converge"; Step 2 of `S-prop:one-loop-window`: "`|T^{(k)}|⁻¹ Π^{(m)}_{F_k}` converges to
`Π_{F_k}(p₀)`"): in the regime, for every step `n + 1` and every label `q` of `T^{(n+1)}` on a torus
`𝕋_{m₀}` of the chain with `q ≠ 0` and `2q ≠ 0` (`p ≢ 0`, `2p ≢ 0` modulo `2π` for
`p = momentum q`), the coset sums at `p` converge to `Π_{F_{n+1}}(p)` as `m → ∞`.

The coset sums are the means over the momenta of one integrand
(`exists_isUniformInfiniteVolumeIntegrand_topWindowSymbol_eq_torusMean`), which converge along the
chain (`IsInfiniteVolumeIntegrand.tendsto_of_eventually_eq_torusMean_torusChain`). -/
theorem tendsto_topWindowSymbol [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ n m₀ : ℕ,
      ∀ q : Site ((P.chainScales n m₀).cellNum (n + 1)), q ≠ 0 → 2 • q ≠ 0 →
        Tendsto (fun m ↦ P.topWindowSymbol n m (momentum q)) atTop
          (𝓝 (P.topLevelSymbol n (momentum q))) := by
  filter_upwards [exists_isUniformInfiniteVolumeIntegrand_topWindowSymbol_eq_torusMean hsimple]
    with P ⟨M, hM, hMeq⟩ n m₀ q hq hq2
  have h := (hM.isInfiniteVolumeIntegrand n).tendsto_of_eventually_eq_torusMean_torusChain
    zero_le_two (by norm_num) hq (hMeq n m₀ q hq hq2)
  rwa [topLevelSymbol, h.limUnder_eq]

/-- **The functional of the top level** (Supplement `S-prop:top-level`): in the regime, for every
compact set `𝒦` of momenta with `p ≢ 0` and `2p ≢ 0` modulo `2π`, there is a number `C_T(𝒦)` with
`‖Π_{F_k}(p)‖ ≤ C_T(𝒦)` for every step `k = n + 1` and every `p ∈ 𝒦`.

The proof is (e) of the source: at a momentum of the chain, `Π_{F_k}(p)` is the integral of the
integrand `𝓜_n` of the coset sums
(`IsInfiniteVolumeIntegrand.tendsto_of_eventually_eq_torusMean_torusChain`), and the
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
    have h := (hM.isInfiniteVolumeIntegrand n).tendsto_of_eventually_eq_torusMean_torusChain
      zero_le_two (by norm_num) hq (hMeq n m₀ q hq hq2)
    rw [topLevelSymbol, h.limUnder_eq]
    exact (hC n _ ⟨_, hp, toLp_momentum q⟩).trans (le_max_left _ _)
  · -- at the other momenta the coset sums vanish, and so does their limit
    have h0 : (fun m ↦ P.topWindowSymbol n m p) = fun _ ↦ 0 :=
      funext fun m ↦ atMomentum_eq_zero fun q hq ↦ h ⟨m, q, hq⟩
    rw [topLevelSymbol, h0, tendsto_const_nhds.limUnder_eq, norm_zero]
    exact le_max_right _ _

end ZeroCouplingSetting

end CoreLean.WilsonLoop
